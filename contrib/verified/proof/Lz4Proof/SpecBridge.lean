import Lz4.Basic
import Lz4.Block
import Lz4Proof.BlockSpec
import Lz4Proof.Decompress64k.Entry
import Lz4Proof.DecompressNoDict.Entry
import Lz4Proof.PublicAPIs
import Lz4Proof.PublicAPIsNoDict

/-!
# Formal Bridge Between ProofCert `BlockSpec` and Public Executable `Lz4.Block`

Connects the relational block specification used by the ProofCert C decoder proofs
(`Lz4Proof.Lz4DecodesBlock` / `Lz4Proof.Lz4DecodesPartialBlock`) directly to the
executable Lean 4 specification from `lz4/lz4` (`contrib/verified/spec/Lz4/{Basic,Block}.lean`):

1. `lz4DecodesBlock_iff_decodeBlock_loose`:
   Exact equivalence (`↔`) between `Lz4DecodesBlock prefix_ src out` and
   `Lz4.decodeBlock Lz4.loosestConfig (ByteArray.mk prefix_.toArray) none (ByteArray.mk src.toArray) = .ok out.toArray`.
2. `lz4DecodesBlock_implies_decodeBlock_bounded_loose`:
   Bounded version with `some cap` when `out.length ≤ cap`.
3. `lz4DecodesPartialBlock_implies_decodeBlockPartial_loose`:
   Direct implication from `Lz4DecodesPartialBlock prefix_ src maxOut out` (with `out.length ≤ maxOut`)
   to `Lz4.decodeBlockPartial Lz4.loosestConfig (ByteArray.mk prefix_.toArray) maxOut (ByteArray.mk src.toArray) = .ok out.toArray`.
4. End-to-end `Transport.SpecOK` corollaries `LZ4_decompress_safe_withPrefix64k_ok_spec` and
   `LZ4_decompress_safe_partial_withPrefix64k_ok_spec` stated directly against `Lz4.decodeBlock`
   and `Lz4.decodeBlockPartial`.
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP
open SafeCompCert.Compress.MemSpec (BytesIn)

/-! ## ByteArray / List conversion helpers -/

private abbrev toBA (xs : List UInt8) : ByteArray := ByteArray.mk xs.toArray

private theorem toBA_size (xs : List UInt8) : (toBA xs).size = xs.length := by
  simp [ByteArray.size]

private theorem toBA_getElem (xs : List UInt8) (i : Nat) (hi : i < (toBA xs).size) :
    (toBA xs)[i]'hi = xs[i]'(by simpa [toBA_size] using hi) := by
  rfl

private theorem list_drop_eq_cons {xs : List UInt8} {i : Nat} (hi : i < xs.length) :
    xs.drop i = xs[i]'hi :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih (by simp at hi; omega)

/-! ## 1. `Lz4.readVarLen` ↔ `readVarLenSpec`, `Lz4.decodeFieldLen` ↔ `DecodeLen` -/

theorem readVarLen_iff_readVarLenSpec (src : List UInt8) (ip acc total ip' : Nat) :
    Lz4.readVarLen (toBA src) ip acc = .ok (total, ip') ↔
    ∃ addl consumed,
      readVarLenSpec (src.drop ip) = some (addl, consumed) ∧
      total = acc + addl ∧
      ip' = ip + consumed := by
  unfold Lz4.readVarLen
  by_cases hlt : ip < (toBA src).size
  · rw [dite_eq_left hlt]
    have hlt' : ip < src.length := by simpa [toBA_size] using hlt
    rw [list_drop_eq_cons hlt']
    dsimp only
    rw [toBA_getElem src ip hlt]
    by_cases h255 : (src[ip]'hlt').toNat = 255
    · have hbeq : ((src[ip]'hlt').toNat == 255) = true := by simp [h255]
      rw [ite_eq_left hbeq, h255, readVarLenSpec_cons_255 h255]
      rw [readVarLen_iff_readVarLenSpec src (ip + 1) (acc + 255) total ip']
      constructor
      · rintro ⟨addl, consumed, hr, htot, hip'⟩
        refine ⟨255 + addl, consumed + 1, ?_, by omega, by omega⟩
        simp [hr]
      · rintro ⟨addl, consumed, hr, htot, hip'⟩
        cases hsp : readVarLenSpec (src.drop (ip + 1)) with
        | none => rw [hsp] at hr; simp at hr
        | some p =>
          rw [hsp] at hr
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
          rcases hr with ⟨rfl, rfl⟩
          exact ⟨p.1, p.2, by simp, by omega, by omega⟩
    · have hbeq : ¬(((src[ip]'hlt').toNat == 255) = true) := by simp [h255]
      rw [ite_eq_right hbeq, readVarLenSpec_cons_ne h255]
      constructor
      · intro h; cases h
        exact ⟨(src[ip]'hlt').toNat, 1, rfl, rfl, rfl⟩
      · rintro ⟨addl, consumed, hr, htot, hip'⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl⟩
        rw [htot, hip']
  · rw [dite_eq_right hlt]
    have hge : src.length ≤ ip := by rw [toBA_size] at hlt; omega
    rw [List.drop_eq_nil_of_le hge]
    simp [readVarLenSpec]
termination_by (toBA src).size - ip

theorem decodeFieldLen_iff_decodeLen (src : List UInt8) (ip nibble base total ip' : Nat)
    (hnib : nibble ≤ 15) :
    Lz4.decodeFieldLen (toBA src) ip nibble base = .ok (total, ip') ↔
    base ≤ total ∧ DecodeLen src nibble ip (total - base) ip' := by
  unfold Lz4.decodeFieldLen DecodeLen
  by_cases h15 : nibble = 15
  · subst h15
    simp only [beq_self_eq_true, ite_true, show ¬((15 : Nat) < 15) by decide, ite_false]
    rw [readVarLen_iff_readVarLenSpec]
    constructor
    · rintro ⟨addl, consumed, hr, htot, hip'⟩
      refine ⟨by omega, addl, consumed, hr, by omega, hip'⟩
    · rintro ⟨hge, addl, consumed, hr, hlen, hip'⟩
      exact ⟨addl, consumed, hr, by omega, hip'⟩
  · have hlt15 : nibble < 15 := by omega
    have hne : ¬((nibble == 15) = true) := by simp [h15]
    rw [ite_eq_right hne, ite_eq_left hlt15]
    constructor
    · intro h; cases h; exact ⟨by omega, by omega, rfl⟩
    · rintro ⟨hge, hlen, hip'⟩
      have htot : nibble + base = total := by omega
      rw [htot, hip']

/-! ## 2. `copyLiterals`, `copyZeros`, `copyMatchBytes` ↔ `List` specifications -/

private theorem copyLiterals_go_toList (src : List UInt8) (ip ll : Nat)
    (hIn : ip + ll ≤ (toBA src).size) (i : Nat) (hi : i ≤ ll) (acc : Array UInt8) :
    (Lz4.copyLiterals.go (toBA src) ip ll hIn i acc).toList =
    acc.toList ++ (src.drop (ip + i)).take (ll - i) := by
  unfold Lz4.copyLiterals.go
  by_cases hlt : i < ll
  · rw [dite_eq_left hlt]
    have hih := copyLiterals_go_toList src ip ll hIn (i + 1) (by omega)
      (acc.push ((toBA src)[ip + i]'(by omega)))
    rw [hih, Array.toList_push, List.append_assoc]
    congr 1
    have hsrc_lt : ip + i < src.length := by rw [toBA_size] at hIn; omega
    have hsub : ll - i = (ll - (i + 1)) + 1 := by omega
    rw [list_drop_eq_cons hsrc_lt, hsub, List.take_succ_cons, toBA_getElem src (ip + i) (by omega)]
    simp [Nat.add_assoc]
  · rw [dite_eq_right hlt]
    have h0 : ll - i = 0 := by omega
    simp [h0]
termination_by ll - i

theorem copyLiterals_toList (src : List UInt8) (ip ll : Nat) (out : List UInt8)
    (hIn : ip + ll ≤ (toBA src).size) :
    (Lz4.copyLiterals (toBA src) ip ll out.toArray hIn).toList =
    out ++ (src.drop ip).take ll := by
  unfold Lz4.copyLiterals
  simpa using copyLiterals_go_toList src ip ll hIn 0 (Nat.zero_le _) out.toArray

private theorem copyZeros_go_toList (n i : Nat) (hi : i ≤ n) (acc : Array UInt8) :
    (Lz4.copyZeros.go n i acc).toList = acc.toList ++ List.replicate (n - i) 0 := by
  unfold Lz4.copyZeros.go
  by_cases hlt : i < n
  · rw [ite_eq_left hlt]
    have hih := copyZeros_go_toList n (i + 1) (by omega) (acc.push 0)
    rw [hih, Array.toList_push, List.append_assoc]
    congr 1
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    rw [hsub, List.replicate_succ]
    simp
  · rw [ite_eq_right hlt]
    have h0 : n - i = 0 := by omega
    simp [h0]
termination_by n - i

theorem copyZeros_toList (n : Nat) (out : List UInt8) :
    (Lz4.copyZeros n out.toArray).toList = out ++ List.replicate n 0 := by
  unfold Lz4.copyZeros
  simpa using copyZeros_go_toList n 0 (Nat.zero_le _) out.toArray

/-- Rotating a non-empty period `p1` by 1 (`p2 = p1.drop 1 ++ [p1[0]]`) advances `copyMatchOut` by 1. -/
private theorem copyMatchOut_rotate_step (p1 : List UInt8) (hpos : 0 < p1.length) (k : Nat) :
    let b := p1[0]'hpos
    let p2 := p1.drop 1 ++ [b]
    b :: copyMatchOut p2 k = copyMatchOut p1 (k + 1) := by
  intro b p2
  have hp2_len : p2.length = p1.length := by simp [p2]; omega
  unfold copyMatchOut
  rw [copyMatchAcc_eq_periodic p2 (by omega), copyMatchAcc_eq_periodic p1 hpos]
  apply List.ext_getElem
  · simp [periodicList_length]
  · intro m hm1 hm2
    cases m with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_drop, periodicList, List.getElem_map,
        List.getElem_range]
      rw [Nat.add_zero, Nat.mod_self, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos]
      rfl
    | succ m' =>
      simp only [List.getElem_cons_succ, List.getElem_drop, periodicList, List.getElem_map,
        List.getElem_range]
      have hmod1 : (p2.length + m') % p2.length = m' % p1.length := by
        rw [hp2_len, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      have hmod2 : (p1.length + (m' + 1)) % p1.length = (m' + 1) % p1.length := by
        rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      rw [hmod1, hmod2]
      have hr_lt : m' % p1.length < p1.length := Nat.mod_lt m' hpos
      have hr2_lt : (m' + 1) % p1.length < p1.length := Nat.mod_lt (m' + 1) hpos
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hr2_lt]
      simp only [Option.getD_some]
      by_cases hlast : m' % p1.length + 1 < p1.length
      · have hmod_next : (m' + 1) % p1.length = m' % p1.length + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p1.length), Nat.mod_eq_of_lt hlast]
        have hd_lt : m' % p1.length < (p1.drop 1).length := by simp; omega
        simp only [p2, List.getElem_append_left hd_lt, List.getElem_drop, hmod_next]
        congr 1; omega
      · have hrem : m' % p1.length = p1.length - 1 := by omega
        have hmod_next : (m' + 1) % p1.length = 0 := by
          have h1' : (m' % p1.length + 1) % p1.length = 0 := by
            rw [hrem, show p1.length - 1 + 1 = p1.length by omega, Nat.mod_self]
          simpa [Nat.add_mod] using h1'
        have hd_ge : (p1.drop 1).length ≤ p1.length - 1 := by simp
        simp only [p2, hrem, hmod_next]
        rw [List.getElem_append_right hd_ge]
        simp only [List.length_drop, Nat.sub_self, List.getElem_singleton]
        rfl

private theorem copyMatchBytesGo_toList (prefix_ : List UInt8) (offset ml : Nat)
    (hpos : 0 < offset) (i : Nat) (hi : i ≤ ml) (acc : Array UInt8)
    (hB : offset ≤ (toBA prefix_).size + acc.size) :
    (Lz4.copyMatchBytesGo (toBA prefix_) offset ml hpos i acc hB).toList =
    acc.toList ++ copyMatchOut ((prefix_ ++ acc.toList).drop ((prefix_ ++ acc.toList).length - offset)) (ml - i) := by
  unfold Lz4.copyMatchBytesGo
  by_cases hlt : i < ml
  · rw [dite_eq_left hlt]
    dsimp only
    let pos := (toBA prefix_).size + acc.size - offset
    let b : UInt8 :=
      if hDict : pos < (toBA prefix_).size then
        (toBA prefix_)[pos]'hDict
      else
        acc[pos - (toBA prefix_).size]'(by omega)
    have hB' : offset ≤ (toBA prefix_).size + (acc.push b).size := by simp [Array.size_push]; omega
    have hih := copyMatchBytesGo_toList prefix_ offset ml hpos (i + 1) (by omega) (acc.push b) hB'
    rw [hih, Array.toList_push]
    have hhist_len : (prefix_ ++ acc.toList).length = (toBA prefix_).size + acc.size := by
      simp [toBA_size]
    have hpos_eq : pos = (prefix_ ++ acc.toList).length - offset := by simp [pos, hhist_len]
    have hpos_lt : pos < (prefix_ ++ acc.toList).length := by omega
    have hb_eq : b = (prefix_ ++ acc.toList)[pos]'hpos_lt := by
      dsimp only [b]
      by_cases hDict : pos < (toBA prefix_).size
      · rw [dite_eq_left hDict, toBA_getElem]
        have hlt_pre : pos < prefix_.length := by simpa [toBA_size] using hDict
        rw [List.getElem_append_left hlt_pre]
      · rw [dite_eq_right hDict]
        have hge_pre : prefix_.length ≤ pos := by rw [toBA_size] at hDict; omega
        rw [List.getElem_append_right hge_pre]
        simp [toBA_size]
    let p1 := (prefix_ ++ acc.toList).drop ((prefix_ ++ acc.toList).length - offset)
    have hp1_len : p1.length = offset := by
      dsimp only [p1]; rw [List.length_drop, hhist_len]; omega
    have hp1_pos : 0 < p1.length := by omega
    have hp1_0 : p1[0]'hp1_pos = b := by
      have hdrop0 : p1[0]'hp1_pos = (prefix_ ++ acc.toList)[(prefix_ ++ acc.toList).length - offset + 0]'(by omega) :=
        List.getElem_drop
      rw [hdrop0, hb_eq]
      congr 1; omega
    have hp2_eq : (prefix_ ++ (acc.toList ++ [b])).drop ((prefix_ ++ (acc.toList ++ [b])).length - offset) =
        p1.drop 1 ++ [p1[0]'hp1_pos] := by
      rw [hp1_0, ← List.append_assoc]
      have hlen2 : ((prefix_ ++ acc.toList) ++ [b]).length = (prefix_ ++ acc.toList).length + 1 := by
        simp [Nat.add_assoc]
      rw [hlen2, show (prefix_ ++ acc.toList).length + 1 - offset = ((prefix_ ++ acc.toList).length - offset) + 1 by omega,
          List.drop_append_of_le_length (by omega)]
      simp only [p1, List.drop_drop]
    have hsub : ml - i = (ml - (i + 1)) + 1 := by omega
    have hrot := copyMatchOut_rotate_step p1 hp1_pos (ml - (i + 1))
    rw [hsub, List.append_assoc, hp2_eq]
    congr 1
    rw [← hp1_0]
    exact hrot
  · rw [dite_eq_right hlt]
    have h0 : ml - i = 0 := by omega
    simp [h0, copyMatchOut, copyMatchAcc]
termination_by ml - i

theorem copyMatchBytes_toList (prefix_ : List UInt8) (offset ml : Nat) (out : List UInt8)
    (hpos : 0 < offset) (hB : offset ≤ (toBA prefix_).size + out.toArray.size) :
    (Lz4.copyMatchBytes (toBA prefix_) offset ml out.toArray hpos hB).toList =
    out ++ copyMatchOut ((prefix_ ++ out).drop ((prefix_ ++ out).length - offset)) ml := by
  unfold Lz4.copyMatchBytes
  simpa using copyMatchBytesGo_toList prefix_ offset ml hpos 0 (Nat.zero_le _) out.toArray hB

theorem execMatch_loose_iff (prefix_ : List UInt8) (offset ml : Nat) (out res : List UInt8) :
    Lz4.execMatch Lz4.loosestConfig (toBA prefix_) none offset ml out.toArray = .ok res.toArray ↔
    offset ≤ (prefix_ ++ out).length ∧ res = out ++ applyMatch (prefix_ ++ out) offset ml := by
  unfold Lz4.execMatch applyMatch
  simp only [Lz4.withinLimit, ite_true, Lz4.loosestConfig]
  by_cases h0 : offset = 0
  · rw [dite_eq_left h0, ite_eq_left h0]
    simp only [h0, Nat.zero_le, true_and, Except.ok.injEq]
    constructor
    · intro h
      have hl := congrArg Array.toList h
      rw [copyZeros_toList] at hl
      simpa using hl.symm
    · intro h; subst h
      apply Array.toList_inj.mp
      simpa using copyZeros_toList ml out
  · rw [dite_eq_right h0, ite_eq_right h0]
    have hsz : (toBA prefix_).size + out.toArray.size = (prefix_ ++ out).length := by
      simp [toBA_size]
    by_cases hB : offset ≤ (toBA prefix_).size + out.toArray.size
    · rw [dite_eq_left hB]
      have hB' : offset ≤ (prefix_ ++ out).length := by omega
      simp only [hB', true_and, Except.ok.injEq]
      constructor
      · intro h
        have hl := congrArg Array.toList h
        rw [copyMatchBytes_toList] at hl
        simpa using hl.symm
      · intro h; subst h
        apply Array.toList_inj.mp
        simpa using copyMatchBytes_toList prefix_ offset ml out (by omega) hB
    · rw [dite_eq_right hB]
      constructor
      · intro h; cases h
      · intro ⟨hB', _⟩; omega

theorem execMatchPartial_loose_iff (prefix_ : List UInt8) (offset copyML : Nat) (out res : List UInt8) :
    Lz4.execMatchPartial Lz4.loosestConfig (toBA prefix_) offset copyML out.toArray = .ok res.toArray ↔
    offset ≤ (prefix_ ++ out).length ∧ res = out ++ applyMatch (prefix_ ++ out) offset copyML := by
  unfold Lz4.execMatchPartial applyMatch
  simp only [Lz4.loosestConfig]
  by_cases h0 : offset = 0
  · rw [dite_eq_left h0, ite_eq_left h0]
    simp only [h0, Nat.zero_le, true_and, ite_true, Except.ok.injEq]
    constructor
    · intro h
      have hl := congrArg Array.toList h
      rw [copyZeros_toList] at hl
      simpa using hl.symm
    · intro h; subst h
      apply Array.toList_inj.mp
      simpa using copyZeros_toList copyML out
  · rw [dite_eq_right h0, ite_eq_right h0]
    have hsz : (toBA prefix_).size + out.toArray.size = (prefix_ ++ out).length := by
      simp [toBA_size]
    by_cases hB : offset ≤ (toBA prefix_).size + out.toArray.size
    · rw [dite_eq_left hB]
      have hB' : offset ≤ (prefix_ ++ out).length := by omega
      simp only [hB', true_and, Except.ok.injEq]
      constructor
      · intro h
        have hl := congrArg Array.toList h
        rw [copyMatchBytes_toList] at hl
        simpa using hl.symm
      · intro h; subst h
        apply Array.toList_inj.mp
        simpa using copyMatchBytes_toList prefix_ offset copyML out (by omega) hB
    · rw [dite_eq_right hB]
      constructor
      · intro h; cases h
      · intro ⟨hB', _⟩; omega

/-! ## 3. Complete-Block Equivalence (`Lz4DecodesBlock ↔ Lz4.decodeBlock loosestConfig`) -/

private theorem u8_shr4_eq_div16 (tok : UInt8) : tok.toNat >>> Lz4.mlBits = tok.toNat / 16 := by
  simp [Lz4.mlBits, Nat.shiftRight_eq_div_pow]

private theorem u8_and15_eq_mod16 (tok : UInt8) : tok.toNat &&& Lz4.mlMask = tok.toNat % 16 := by
  simp [Lz4.mlMask, Nat.and_two_pow_sub_one_eq_mod (n := 4)]

private theorem readLE16_eq_readLE16Nat (src : List UInt8) (ip : Nat)
    (h : ip + 2 ≤ (toBA src).size) (b0 b1 : UInt8)
    (hb0 : src[ip]? = some b0) (hb1 : src[ip + 1]? = some b1) :
    Lz4.readLE16 (toBA src) ip h = readLE16Nat b0 b1 := by
  unfold Lz4.readLE16 readLE16Nat
  dsimp only
  rw [toBA_getElem src ip (by omega), toBA_getElem src (ip + 1) (by omega)]
  have hlt0 : ip < src.length := by rw [toBA_size] at h; omega
  have hlt1 : ip + 1 < src.length := by rw [toBA_size] at h; omega
  rw [List.getElem?_eq_getElem hlt0] at hb0
  rw [List.getElem?_eq_getElem hlt1] at hb1
  cases hb0; cases hb1
  omega

/-- Stepping `decodeSequences` backwards along one `Lz4SeqStep` (for any `hm, lms`). -/
private theorem decodeSequences_of_seqStep {prefix_ src : List UInt8}
    {ip1 ip2 : Nat} {out1 out2 finalOut : List UInt8}
    (hstep : Lz4SeqStep prefix_ src ip1 out1 ip2 out2)
    (hrest : ∀ hm' lms', Lz4.decodeSequences Lz4.loosestConfig (toBA prefix_) none (toBA src) ip2 out2.toArray hm' lms' =
      .ok finalOut.toArray) :
    ∀ hm lms, Lz4.decodeSequences Lz4.loosestConfig (toBA prefix_) none (toBA src) ip1 out1.toArray hm lms =
      .ok finalOut.toArray := by
  intro hm lms
  obtain ⟨tok, ll, ipAfterLL, b0, b1, ml, ipAfterML,
    hip_lt, htok, hdecLL, hipOff_lt, hb0, hb1, hdecML, hml4, hipML_le, hoff_le, hip2_eq, hout2_eq⟩ := hstep
  have hTokBA : ip1 < (toBA src).size := by simpa [toBA_size] using hip_lt
  unfold Lz4.decodeSequences
  rw [dite_eq_left hTokBA]
  dsimp only
  rw [toBA_getElem src ip1 hTokBA]
  have htok_eq : src[ip1]'hip_lt = tok := by
    rw [List.getElem?_eq_getElem hip_lt] at htok; exact Option.some.inj htok
  rw [htok_eq, u8_shr4_eq_div16]
  have hLL_ok : Lz4.decodeFieldLen (toBA src) (ip1 + 1) (tok.toNat / 16) 0 = .ok (ll, ipAfterLL) := by
    rw [decodeFieldLen_iff_decodeLen src (ip1 + 1) (tok.toNat / 16) 0 ll ipAfterLL
      (by have := tok.toNat_lt; omega)]
    exact ⟨Nat.zero_le _, by simpa using hdecLL⟩
  rw [hLL_ok]
  dsimp only
  have hLitIn : ipAfterLL + ll ≤ (toBA src).size := by rw [toBA_size]; omega
  rw [dite_eq_left hLitIn]
  simp only [Lz4.withinLimit, ite_true]
  have hNotEnd : ¬((ipAfterLL + ll == (toBA src).size) = true) := by
    rw [toBA_size]; simp; omega
  rw [ite_eq_right hNotEnd]
  have hOffIn : ipAfterLL + ll + 2 ≤ (toBA src).size := by rw [toBA_size]; omega
  rw [dite_eq_left hOffIn]
  rw [u8_and15_eq_mod16]
  have hML_ok : Lz4.decodeFieldLen (toBA src) (ipAfterLL + ll + 2) (tok.toNat % 16) Lz4.minMatch =
      .ok (ml, ipAfterML) := by
    rw [decodeFieldLen_iff_decodeLen src (ipAfterLL + ll + 2) (tok.toNat % 16) Lz4.minMatch ml ipAfterML
      (by omega)]
    exact ⟨hml4, hdecML⟩
  rw [hML_ok]
  dsimp only
  have hOut1Eq : Lz4.copyLiterals (toBA src) ipAfterLL ll out1.toArray hLitIn =
      (out1 ++ (src.drop ipAfterLL).take ll).toArray := by
    apply Array.toList_inj.mp
    simpa using copyLiterals_toList src ipAfterLL ll out1 hLitIn
  rw [hOut1Eq, readLE16_eq_readLE16Nat src (ipAfterLL + ll) hOffIn b0 b1 hb0 hb1]
  have hEx : Lz4.execMatch Lz4.loosestConfig (toBA prefix_) none (readLE16Nat b0 b1) ml
      (out1 ++ (src.drop ipAfterLL).take ll).toArray = .ok out2.toArray := by
    rw [execMatch_loose_iff]
    exact ⟨by simpa [List.append_assoc] using hoff_le, by simpa [List.append_assoc] using hout2_eq⟩
  rw [hEx]
  dsimp only
  rw [← hip2_eq]
  exact hrest true _

/-- Final literal-only sequence (`Lz4LastLit`) gives `decodeSequences loosestConfig = .ok out.toArray`. -/
private theorem decodeSequences_of_lastLit {prefix_ src : List UInt8}
    {ip : Nat} {mid out : List UInt8}
    (hlast : Lz4LastLit src ip mid out) :
    ∀ hm lms, Lz4.decodeSequences Lz4.loosestConfig (toBA prefix_) none (toBA src) ip mid.toArray hm lms =
      .ok out.toArray := by
  intro hm lms
  obtain ⟨tok, ll, ipAfterLL, hip_lt, htok, hdecLL, hend, hout⟩ := hlast
  have hTokBA : ip < (toBA src).size := by simpa [toBA_size] using hip_lt
  unfold Lz4.decodeSequences
  rw [dite_eq_left hTokBA]
  dsimp only
  rw [toBA_getElem src ip hTokBA]
  have htok_eq : src[ip]'hip_lt = tok := by
    rw [List.getElem?_eq_getElem hip_lt] at htok; exact Option.some.inj htok
  rw [htok_eq, u8_shr4_eq_div16]
  have hLL_ok : Lz4.decodeFieldLen (toBA src) (ip + 1) (tok.toNat / 16) 0 = .ok (ll, ipAfterLL) := by
    rw [decodeFieldLen_iff_decodeLen src (ip + 1) (tok.toNat / 16) 0 ll ipAfterLL
      (by have := tok.toNat_lt; omega)]
    exact ⟨Nat.zero_le _, by simpa using hdecLL⟩
  rw [hLL_ok]
  dsimp only
  have hLitIn : ipAfterLL + ll ≤ (toBA src).size := by rw [toBA_size]; omega
  rw [dite_eq_left hLitIn]
  simp only [Lz4.withinLimit, ite_true]
  have hEnd : (ipAfterLL + ll == (toBA src).size) = true := by rw [toBA_size]; simp [hend]
  rw [ite_eq_left hEnd]
  have hchk : Lz4.checkEndOfBlock Lz4.loosestConfig hm lms ll
      (Lz4.copyLiterals (toBA src) ipAfterLL ll mid.toArray hLitIn).size = .ok () := by
    simp [Lz4.checkEndOfBlock, Lz4.loosestConfig]
  rw [hchk]
  dsimp only
  congr 1
  apply Array.toList_inj.mp
  simpa [hout] using copyLiterals_toList src ipAfterLL ll mid hLitIn

/-- Stepping `decodeSequences` backwards along any `Lz4Steps` chain. -/
private theorem decodeSequences_of_steps {prefix_ src : List UInt8}
    {ip1 ip2 : Nat} {out1 out2 finalOut : List UInt8}
    (hsteps : Lz4Steps prefix_ src ip1 out1 ip2 out2)
    (hrest : ∀ hm' lms', Lz4.decodeSequences Lz4.loosestConfig (toBA prefix_) none (toBA src) ip2 out2.toArray hm' lms' =
      .ok finalOut.toArray) :
    ∀ hm lms, Lz4.decodeSequences Lz4.loosestConfig (toBA prefix_) none (toBA src) ip1 out1.toArray hm lms =
      .ok finalOut.toArray := by
  induction hsteps with
  | refl => exact hrest
  | step _ hstep ih => exact ih (decodeSequences_of_seqStep hstep hrest)

/-- Reverse direction: any `.ok` result of `Lz4.decodeSequences loosestConfig` induces `Lz4Steps` + `Lz4LastLit`. -/
private theorem lz4Decodes_of_decodeSequences {prefix_ src : List UInt8}
    {ip : Nat} {out finalOut : List UInt8} {hm : Bool} {lms : Nat}
    (hprev : Lz4Steps prefix_ src 0 [] ip out)
    (h : Lz4.decodeSequences Lz4.loosestConfig (toBA prefix_) none (toBA src) ip out.toArray hm lms =
      .ok finalOut.toArray) :
    Lz4DecodesBlock prefix_ src finalOut := by
  unfold Lz4.decodeSequences at h
  split at h
  · rename_i hTokBA
    have hip_lt : ip < src.length := by simpa [toBA_size] using hTokBA
    dsimp only at h
    rw [toBA_getElem src ip hTokBA] at h
    let tok : UInt8 := src[ip]'hip_lt
    rw [u8_shr4_eq_div16] at h
    split at h
    · cases h
    · rename_i ll ip2 hLL
      have hdecLL : DecodeLen src (tok.toNat / 16) (ip + 1) ll ip2 := by
        have := (decodeFieldLen_iff_decodeLen src (ip + 1) (tok.toNat / 16) 0 ll ip2
          (by have := tok.toNat_lt; omega)).mp hLL
        simpa using this.2
      split at h
      · rename_i hLitIn
        simp only [Lz4.withinLimit, ite_true] at h
        let lits := (src.drop ip2).take ll
        have hOut1Eq : Lz4.copyLiterals (toBA src) ip2 ll out.toArray hLitIn = (out ++ lits).toArray := by
          apply Array.toList_inj.mp
          simpa [lits] using copyLiterals_toList src ip2 ll out hLitIn
        rw [hOut1Eq] at h
        split at h
        · rename_i hEnd
          have hchk : Lz4.checkEndOfBlock Lz4.loosestConfig hm lms ll (out ++ lits).toArray.size = .ok () := by
            simp [Lz4.checkEndOfBlock, Lz4.loosestConfig]
          rw [hchk] at h
          dsimp only at h
          have hfin : out ++ lits = finalOut := by
            have := Except.ok.inj h
            exact Array.toList_inj.mpr (by simpa using this)
          have hend : ip2 + ll = src.length := by rw [toBA_size] at hEnd; simpa using hEnd
          exact ⟨ip, out, hprev, tok, ll, ip2, hip_lt,
            List.getElem?_eq_getElem hip_lt, hdecLL, hend, hfin.symm⟩
        · rename_i hNotEnd
          split at h
          · rename_i hOffIn
            rw [u8_and15_eq_mod16] at h
            split at h
            · cases h
            · rename_i ml ip5 hML
              have ⟨hml4, hdecML⟩ := (decodeFieldLen_iff_decodeLen src (ip2 + ll + 2)
                (tok.toNat % 16) Lz4.minMatch ml ip5 (by omega)).mp hML
              split at h
              · cases h
              · rename_i out2Arr hEx
                have _ := Lz4.decodeFieldLen_ip_le hLL
                have _ := Lz4.decodeFieldLen_ip_le hML
                have hip5_lt : ip5 < src.length := by
                  unfold Lz4.decodeSequences at h
                  split at h
                  · rename_i hlt5; simpa [toBA_size] using hlt5
                  · cases h
                have hipOff_lt : ip2 + ll + 2 < src.length := by omega
                let b0 : UInt8 := src[ip2 + ll]'(by omega)
                let b1 : UInt8 := src[ip2 + ll + 1]'(by omega)
                have hOffEq : Lz4.readLE16 (toBA src) (ip2 + ll) hOffIn = readLE16Nat b0 b1 :=
                  readLE16_eq_readLE16Nat src (ip2 + ll) hOffIn b0 b1
                    (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
                rw [hOffEq] at hEx
                have hEx' : Lz4.execMatch Lz4.loosestConfig (toBA prefix_) none (readLE16Nat b0 b1) ml
                    (out ++ lits).toArray = .ok out2Arr.toList.toArray := by
                  simpa using hEx
                have ⟨hoff_le, hout2⟩ := (execMatch_loose_iff prefix_ (readLE16Nat b0 b1) ml (out ++ lits) out2Arr.toList).mp hEx'
                have hStep : Lz4SeqStep prefix_ src ip out ip5 out2Arr.toList :=
                  ⟨tok, ll, ip2, b0, b1, ml, ip5, hip_lt, List.getElem?_eq_getElem hip_lt,
                    hdecLL, hipOff_lt, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
                    hdecML, hml4, by omega, by simpa [lits, List.append_assoc] using hoff_le, rfl,
                    by simpa [lits, List.append_assoc] using hout2⟩
                have h' : Lz4.decodeSequences Lz4.loosestConfig (toBA prefix_) none (toBA src) ip5
                    out2Arr.toList.toArray true (out ++ lits).toArray.size = .ok finalOut.toArray := by
                  simpa using h
                exact lz4Decodes_of_decodeSequences (.step hprev hStep) h'
          · cases h
      · cases h
  · cases h
termination_by (toBA src).size - ip

/-- Exact equivalence (`↔`) between ProofCert's `Lz4DecodesBlock` and the public executable
    specification `Lz4.decodeBlock Lz4.loosestConfig` (unbounded) from `contrib/verified/`. -/
theorem lz4DecodesBlock_iff_decodeBlock_loose (prefix_ src out : List UInt8) :
    Lz4DecodesBlock prefix_ src out ↔
    Lz4.decodeBlock Lz4.loosestConfig (ByteArray.mk prefix_.toArray) none (ByteArray.mk src.toArray) = .ok out.toArray := by
  constructor
  · rintro ⟨ip, mid, hsteps, hlast⟩
    have hip_lt : ip < src.length := by
      obtain ⟨_, _, _, hip_lt, _⟩ := hlast; exact hip_lt
    have hsrc_pos : 0 < src.length := Nat.lt_of_le_of_lt (Nat.zero_le ip) hip_lt
    have hne : ¬(((toBA src).size == 0) = true) := by
      rw [toBA_size]; simp; intro heq; subst heq; simp at hsrc_pos
    unfold Lz4.decodeBlock
    rw [ite_eq_right hne]
    exact decodeSequences_of_steps hsteps (decodeSequences_of_lastLit hlast) false 0
  · intro h
    unfold Lz4.decodeBlock at h
    split at h
    · cases h
    · exact lz4Decodes_of_decodeSequences (.refl 0 []) h

/-- Size monotonicity of `Lz4.decodeSequences loosestConfig` (unbounded). -/
private theorem decodeSequences_size_le {prefix_ src : List UInt8}
    (ip : Nat) (o f : Array UInt8) (hm : Bool) (lms : Nat)
    (h : Lz4.decodeSequences Lz4.loosestConfig (toBA prefix_) none (toBA src) ip o hm lms = .ok f) :
    o.size ≤ f.size := by
  unfold Lz4.decodeSequences at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · rename_i ll ip2 hLL
      split at h
      · rename_i hLitIn
        simp only [Lz4.withinLimit, ite_true] at h
        have h1sz : o.size ≤ (Lz4.copyLiterals (toBA src) ip2 ll o hLitIn).size := by
          have hto := copyLiterals_toList src ip2 ll o.toList hLitIn
          have h2 := congrArg List.length hto
          simp only [Array.length_toList, List.length_append] at h2
          rw [Array.toArray_toList] at h2
          omega
        split at h
        · have hchk : Lz4.checkEndOfBlock Lz4.loosestConfig hm lms ll
              (Lz4.copyLiterals (toBA src) ip2 ll o hLitIn).size = .ok () := by
            simp [Lz4.checkEndOfBlock, Lz4.loosestConfig]
          rw [hchk] at h; dsimp only at h
          have heq := Except.ok.inj h
          rw [← heq]; exact h1sz
        · split at h
          · rename_i hOffIn
            split at h
            · cases h
            · rename_i ml ip5 hML
              split at h
              · cases h
              · rename_i o2 hEx
                have _ := Lz4.decodeFieldLen_ip_le hLL
                have _ := Lz4.decodeFieldLen_ip_le hML
                have h2sz : (Lz4.copyLiterals (toBA src) ip2 ll o hLitIn).size ≤ o2.size := by
                  have hEx' : Lz4.execMatch Lz4.loosestConfig (toBA prefix_) none
                      (Lz4.readLE16 (toBA src) (ip2 + ll) hOffIn) ml
                      (Lz4.copyLiterals (toBA src) ip2 ll o hLitIn).toList.toArray = .ok o2.toList.toArray := by
                    simpa using hEx
                  obtain ⟨_, ho2⟩ := (execMatch_loose_iff prefix_ (Lz4.readLE16 (toBA src) (ip2 + ll) hOffIn) ml
                      (Lz4.copyLiterals (toBA src) ip2 ll o hLitIn).toList o2.toList).mp hEx'
                  have := congrArg List.length ho2
                  simp only [Array.length_toList, List.length_append] at this
                  omega
                exact Nat.le_trans h1sz (Nat.le_trans h2sz (decodeSequences_size_le ip5 o2 f true _ h))
          · cases h
      · cases h
  · cases h
termination_by (toBA src).size - ip

/-- Lifting an unbounded `decodeSequences` acceptance to a bounded `some cap` when `finalOut.length ≤ cap`. -/
private theorem decodeSequences_bounded_of_unbounded {prefix_ src : List UInt8} {cap : Nat}
    {ip : Nat} {out finalOut : List UInt8} {hm : Bool} {lms : Nat}
    (hcap : finalOut.length ≤ cap)
    (h : Lz4.decodeSequences Lz4.loosestConfig (toBA prefix_) none (toBA src) ip out.toArray hm lms =
      .ok finalOut.toArray) :
    Lz4.decodeSequences Lz4.loosestConfig (toBA prefix_) (some cap) (toBA src) ip out.toArray hm lms =
      .ok finalOut.toArray := by
  unfold Lz4.decodeSequences at h ⊢
  split at h
  · rename_i hTokBA
    rw [dite_eq_left hTokBA]
    dsimp only at h ⊢
    split at h
    · cases h
    · rename_i ll ip2 hLL
      split at h
      · rename_i hLitIn
        rw [dite_eq_left hLitIn]
        simp only [Lz4.withinLimit, ite_true] at h
        have hOut1Sz : (Lz4.copyLiterals (toBA src) ip2 ll out.toArray hLitIn).size = out.length + ll := by
          have hto := copyLiterals_toList src ip2 ll out hLitIn
          have h2 := congrArg List.length hto
          rw [Array.length_toList, List.length_append, List.length_take, List.length_drop] at h2
          rw [toBA_size] at hLitIn
          omega
        split at h
        · rename_i hEnd
          have hchk : Lz4.checkEndOfBlock Lz4.loosestConfig hm lms ll
              (Lz4.copyLiterals (toBA src) ip2 ll out.toArray hLitIn).size = .ok () := by
            simp [Lz4.checkEndOfBlock, Lz4.loosestConfig]
          rw [hchk] at h; dsimp only at h
          have heq := Except.ok.inj h
          have hfeq : (Lz4.copyLiterals (toBA src) ip2 ll out.toArray hLitIn).size = finalOut.length := by
            rw [heq]; simp
          have hlim : Lz4.withinLimit (out.toArray.size + ll) (some cap) = true := by
            simp [Lz4.withinLimit]; omega
          rw [ite_eq_left hlim, ite_eq_left hEnd, hchk]
          dsimp only; exact h
        · rename_i hNotEnd
          split at h
          · rename_i hOffIn
            split at h
            · cases h
            · rename_i ml ip5 hML
              split at h
              · cases h
              · rename_i o2 hEx
                have _ := Lz4.decodeFieldLen_ip_le hLL
                have _ := Lz4.decodeFieldLen_ip_le hML
                have ho2_le : o2.size ≤ finalOut.length := by
                  have := decodeSequences_size_le ip5 o2 finalOut.toArray true _ h
                  simpa using this
                have hEx' : Lz4.execMatch Lz4.loosestConfig (toBA prefix_) none
                    (Lz4.readLE16 (toBA src) (ip2 + ll) hOffIn) ml
                    (Lz4.copyLiterals (toBA src) ip2 ll out.toArray hLitIn).toList.toArray = .ok o2.toList.toArray := by
                  simpa using hEx
                obtain ⟨hoff, ho2eq⟩ := (execMatch_loose_iff prefix_ (Lz4.readLE16 (toBA src) (ip2 + ll) hOffIn) ml
                    (Lz4.copyLiterals (toBA src) ip2 ll out.toArray hLitIn).toList o2.toList).mp hEx'
                have ho2sz : o2.size = out.length + ll + ml := by
                  have h2 := congrArg List.length ho2eq
                  rw [Array.length_toList, List.length_append, applyMatch_length hoff, Array.length_toList, hOut1Sz] at h2
                  exact h2
                have hlim1 : Lz4.withinLimit (out.toArray.size + ll) (some cap) = true := by
                  simp [Lz4.withinLimit]; omega
                have hlim2 : Lz4.withinLimit ((Lz4.copyLiterals (toBA src) ip2 ll out.toArray hLitIn).size + ml) (some cap) = true := by
                  simp [Lz4.withinLimit]; omega
                rw [ite_eq_left hlim1, ite_eq_right hNotEnd, dite_eq_left hOffIn]
                have hExB : Lz4.execMatch Lz4.loosestConfig (toBA prefix_) (some cap)
                    (Lz4.readLE16 (toBA src) (ip2 + ll) hOffIn) ml
                    (Lz4.copyLiterals (toBA src) ip2 ll out.toArray hLitIn) = .ok o2 := by
                  unfold Lz4.execMatch at hEx ⊢
                  simp only [Lz4.withinLimit, ite_true] at hEx
                  rw [ite_eq_left hlim2]
                  exact hEx
                rw [hExB]; dsimp only
                have h' : Lz4.decodeSequences Lz4.loosestConfig (toBA prefix_) none (toBA src) ip5
                    o2.toList.toArray true (Lz4.copyLiterals (toBA src) ip2 ll out.toArray hLitIn).size =
                    .ok finalOut.toArray := by simpa using h
                have ih := decodeSequences_bounded_of_unbounded hcap h'
                simpa using ih
          · cases h
      · cases h
  · cases h
termination_by (toBA src).size - ip

/-- Bounded complete-block bridge: `Lz4DecodesBlock` with `out.length ≤ cap` implies
    `Lz4.decodeBlock Lz4.loosestConfig (some cap) = .ok out.toArray`. -/
theorem lz4DecodesBlock_implies_decodeBlock_bounded_loose (prefix_ src out : List UInt8) (cap : Nat)
    (h : Lz4DecodesBlock prefix_ src out) (hcap : out.length ≤ cap) :
    Lz4.decodeBlock Lz4.loosestConfig (ByteArray.mk prefix_.toArray) (some cap) (ByteArray.mk src.toArray) = .ok out.toArray := by
  have hunb := (lz4DecodesBlock_iff_decodeBlock_loose prefix_ src out).mp h
  unfold Lz4.decodeBlock at hunb ⊢
  split at hunb
  · cases hunb
  · rename_i hne
    rw [ite_eq_right hne]
    exact decodeSequences_bounded_of_unbounded hcap hunb

/-! ## 4. Partial-Block Bridge (`Lz4DecodesPartialBlock → Lz4.decodeBlockPartial loosestConfig`) -/

/-- Monotonicity of output length along `Lz4SeqStep`. -/
private theorem seqStep_prefix {prefix_ src : List UInt8} {ip1 ip2 : Nat} {out1 out2 : List UInt8}
    (h : Lz4SeqStep prefix_ src ip1 out1 ip2 out2) :
    ∃ ext, out2 = out1 ++ ext := by
  obtain ⟨_, ll, ipAfterLL, b0, b1, ml, _, _, _, _, _, _, _, _, _, _, _, _, hout2⟩ := h
  exact ⟨(src.drop ipAfterLL).take ll ++ applyMatch (prefix_ ++ out1 ++ (src.drop ipAfterLL).take ll) (readLE16Nat b0 b1) ml,
    by simpa [List.append_assoc] using hout2⟩

/-- Stepping `decodeSequencesPartial` backwards along one `Lz4SeqStep`. -/
private theorem decodeSequencesPartial_of_seqStep {prefix_ src : List UInt8} {maxOut : Nat}
    {ip1 ip2 : Nat} {out1 out2 finalOut : List UInt8}
    (hout1_lt : out1.length < maxOut)
    (hstep : Lz4SeqStep prefix_ src ip1 out1 ip2 out2)
    (hcont : (maxOut ≤ out2.length → finalOut = out2.take maxOut) ∧
             (out2.length < maxOut →
               Lz4.decodeSequencesPartial Lz4.loosestConfig (toBA prefix_) maxOut (toBA src) ip2 out2.toArray =
                 .ok finalOut.toArray)) :
    Lz4.decodeSequencesPartial Lz4.loosestConfig (toBA prefix_) maxOut (toBA src) ip1 out1.toArray =
      .ok finalOut.toArray := by
  obtain ⟨tok, ll, ipAfterLL, b0, b1, ml, ipAfterML,
    hip_lt, htok, hdecLL, hipOff_lt, hb0, hb1, hdecML, hml4, hipML_le, hoff_le, hip2_eq, hout2_eq⟩ := hstep
  have hTokBA : ip1 < (toBA src).size := by simpa [toBA_size] using hip_lt
  have htok_ba : (toBA src)[ip1]'hTokBA = tok := by
    rw [toBA_getElem src ip1 hTokBA]
    rw [List.getElem?_eq_getElem hip_lt] at htok; exact Option.some.inj htok
  have hLL_ok : Lz4.decodeFieldLen (toBA src) (ip1 + 1) (((toBA src)[ip1]'hTokBA).toNat >>> Lz4.mlBits) 0 =
      .ok (ll, ipAfterLL) := by
    rw [htok_ba, u8_shr4_eq_div16, decodeFieldLen_iff_decodeLen src (ip1 + 1) (tok.toNat / 16) 0 ll ipAfterLL
      (by have := tok.toNat_lt; omega)]
    exact ⟨Nat.zero_le _, by simpa using hdecLL⟩
  unfold Lz4.decodeSequencesPartial
  rw [dite_eq_left hTokBA]
  dsimp only
  split
  · rename_i heq; rw [hLL_ok] at heq; cases heq
  · rename_i ll' ip2' heq
    rw [hLL_ok] at heq; cases heq
    let lits := (src.drop ipAfterLL).take ll
    have hlits_len : lits.length = ll := by simp [lits, List.length_take, List.length_drop]; omega
    let copyLen := min ll (min ((toBA src).size - ipAfterLL) (maxOut - out1.toArray.size))
    have hLitInP : ipAfterLL + copyLen ≤ (toBA src).size := by rw [toBA_size]; omega
    have hOut1P : (Lz4.copyLiterals (toBA src) ipAfterLL copyLen out1.toArray hLitInP).toList =
        out1 ++ (src.drop ipAfterLL).take copyLen := copyLiterals_toList src ipAfterLL copyLen out1 hLitInP
    have hOut1PSz : (Lz4.copyLiterals (toBA src) ipAfterLL copyLen out1.toArray hLitInP).size =
        out1.length + copyLen := by
      have h2 := congrArg List.length hOut1P
      rw [Array.length_toList, List.length_append, List.length_take, List.length_drop] at h2
      rw [toBA_size] at hLitInP
      omega
    by_cases hReachLit : maxOut ≤ out1.length + ll
    · -- Literals alone reach `maxOut`!
      have hCL : copyLen = maxOut - out1.length := by
        show min ll (min ((toBA src).size - ipAfterLL) (maxOut - out1.toArray.size)) = maxOut - out1.length
        rw [toBA_size]; simp; omega
      have hEqMax : ((Lz4.copyLiterals (toBA src) ipAfterLL copyLen out1.toArray hLitInP).size == maxOut) = true := by
        rw [hOut1PSz, hCL]; simp; omega
      rw [ite_eq_left hEqMax]
      congr 1
      have hout2_ge : maxOut ≤ out2.length := by
        rw [hout2_eq, List.length_append, List.length_append, hlits_len]; omega
      have hfin := hcont.1 hout2_ge
      apply Array.toList_inj.mp
      rw [hOut1P, List.toList_toArray, hfin, hout2_eq, List.append_assoc, List.take_append]
      have h1 : out1.take maxOut = out1 := List.take_of_length_le (by omega)
      rw [h1, hCL, List.take_append_of_le_length (by rw [hlits_len]; omega)]
      simp only [List.take_take, show min (maxOut - out1.length) ll = maxOut - out1.length by omega]
    · -- Literals stay strictly below `maxOut`
      have hCL : copyLen = ll := by
        show min ll (min ((toBA src).size - ipAfterLL) (maxOut - out1.toArray.size)) = ll
        rw [toBA_size]; simp; omega
      have hNeMax : ¬(((Lz4.copyLiterals (toBA src) ipAfterLL copyLen out1.toArray hLitInP).size == maxOut) = true) := by
        rw [hOut1PSz, hCL]; simp; omega
      rw [ite_eq_right hNeMax]
      have hNotTail : ¬((toBA src).size - (ipAfterLL + copyLen) ≤ 2) := by
        rw [toBA_size, hCL]; omega
      rw [dite_eq_right hNotTail]
      have hIp3Eq : ipAfterLL + copyLen = ipAfterLL + ll := by rw [hCL]
      have hOut1Eq : Lz4.copyLiterals (toBA src) ipAfterLL copyLen out1.toArray hLitInP = (out1 ++ lits).toArray := by
        apply Array.toList_inj.mp
        simpa [lits, hCL] using hOut1P
      have hOffEq : Lz4.readLE16 (toBA src) (ipAfterLL + copyLen) (by omega) = readLE16Nat b0 b1 := by
        have := readLE16_eq_readLE16Nat src (ipAfterLL + ll) (by rw [toBA_size]; omega) b0 b1 hb0 hb1
        simpa [hIp3Eq] using this
      have hML_ok : Lz4.decodeFieldLen (toBA src) (ipAfterLL + copyLen + 2)
          (((toBA src)[ip1]'hTokBA).toNat &&& Lz4.mlMask) Lz4.minMatch = .ok (ml, ipAfterML) := by
        rw [htok_ba, u8_and15_eq_mod16, hIp3Eq,
            decodeFieldLen_iff_decodeLen src (ipAfterLL + ll + 2) (tok.toNat % 16) Lz4.minMatch ml ipAfterML
              (by omega)]
        exact ⟨hml4, hdecML⟩
      split
      · rename_i heq2; rw [hML_ok] at heq2; cases heq2
      · rename_i ml' ip5' heq2
        rw [hML_ok] at heq2; cases heq2
        rw [hOut1Eq, hOffEq]
        let copyML := min ml (maxOut - (out1 ++ lits).toArray.size)
        have hoff_le' : readLE16Nat b0 b1 ≤ (prefix_ ++ (out1 ++ lits)).length := by
          simpa [lits, List.append_assoc] using hoff_le
        have hExP : Lz4.execMatchPartial Lz4.loosestConfig (toBA prefix_) (readLE16Nat b0 b1) copyML (out1 ++ lits).toArray =
            .ok ((out1 ++ lits) ++ applyMatch (prefix_ ++ (out1 ++ lits)) (readLE16Nat b0 b1) copyML).toArray := by
          rw [execMatchPartial_loose_iff]
          exact ⟨hoff_le', rfl⟩
        rw [hExP]
        dsimp only
        have hMatLen : (applyMatch (prefix_ ++ (out1 ++ lits)) (readLE16Nat b0 b1) copyML).length = copyML :=
          applyMatch_length hoff_le'
        have hOut2FullLen : out2.length = out1.length + ll + ml := by
          rw [hout2_eq, List.length_append, List.length_append, hlits_len,
              applyMatch_length (by simpa [List.append_assoc] using hoff_le)]
        by_cases hReachMatch : maxOut ≤ out1.length + ll + ml
        · -- Match reaches `maxOut`!
          have hCML : copyML = maxOut - (out1.length + ll) := by
            show min ml (maxOut - (out1 ++ lits).toArray.size) = maxOut - (out1.length + ll)
            simp [hlits_len]; omega
          have hEq2 : (((out1 ++ lits) ++ applyMatch (prefix_ ++ (out1 ++ lits)) (readLE16Nat b0 b1) copyML).toArray.size == maxOut) = true := by
            have htot : ((out1 ++ lits) ++ applyMatch (prefix_ ++ (out1 ++ lits)) (readLE16Nat b0 b1) copyML).length = maxOut := by
              rw [List.length_append, List.length_append, hlits_len, hMatLen, hCML]; omega
            rw [List.size_toArray, htot, beq_self_eq_true]
          rw [ite_eq_left hEq2]
          congr 1
          have hfin := hcont.1 (by omega)
          apply Array.toList_inj.mp
          rw [List.toList_toArray, List.toList_toArray, hfin, hout2_eq, List.take_append]
          have h1 : (out1 ++ lits).take maxOut = out1 ++ lits := List.take_of_length_le (by simp [hlits_len]; omega)
          rw [h1]
          congr 1
          have hsub : maxOut - (out1 ++ lits).length = copyML := by simp [hlits_len, hCML]
          rw [hsub]
          have hle_ml : copyML ≤ ml := Nat.min_le_left _ _
          have ht := (applyMatch_take hoff_le' hle_ml).symm
          simpa [lits, List.append_assoc] using ht
        · -- Match stays strictly below `maxOut`: continue to `ipAfterML`
          have hCML : copyML = ml := by
            show min ml (maxOut - (out1 ++ lits).toArray.size) = ml
            simp [hlits_len]; omega
          have hSameOut2 : (out1 ++ lits) ++ applyMatch (prefix_ ++ (out1 ++ lits)) (readLE16Nat b0 b1) copyML = out2 := by
            rw [hCML, hout2_eq]; simp [lits, List.append_assoc]
          rw [hSameOut2]
          have hNe2 : ¬((out2.toArray.size == maxOut) = true) := by simp [hOut2FullLen]; omega
          rw [ite_eq_right hNe2, ← hip2_eq]
          exact hcont.2 (by omega)

/-- Stepping `decodeSequencesPartial` backwards along any `Lz4Steps` chain. -/
private theorem decodeSequencesPartial_of_steps {prefix_ src : List UInt8} {maxOut : Nat}
    {ip1 ip2 : Nat} {out1 out2 finalOut : List UInt8}
    (hout1_lt : out1.length < maxOut)
    (hsteps : Lz4Steps prefix_ src ip1 out1 ip2 out2)
    (hcont : (maxOut ≤ out2.length → finalOut = out2.take maxOut) ∧
             (out2.length < maxOut →
               Lz4.decodeSequencesPartial Lz4.loosestConfig (toBA prefix_) maxOut (toBA src) ip2 out2.toArray =
                 .ok finalOut.toArray)) :
    Lz4.decodeSequencesPartial Lz4.loosestConfig (toBA prefix_) maxOut (toBA src) ip1 out1.toArray =
      .ok finalOut.toArray := by
  induction hsteps with
  | refl => exact hcont.2 hout1_lt
  | step hprev hstep ih =>
    rename_i ip_b out_b ip_c out_c
    refine ih ⟨?_, ?_⟩
    · intro hge
      obtain ⟨ext, hext⟩ := seqStep_prefix hstep
      have hge_c : maxOut ≤ out_c.length := by rw [hext, List.length_append]; omega
      rw [hcont.1 hge_c, hext, List.take_append_of_le_length hge]
    · intro hlt_b
      exact decodeSequencesPartial_of_seqStep hlt_b hstep hcont

/-- Bridge for partial block decoding: `Lz4DecodesPartialBlock` with `out.length ≤ maxOut` implies
    `Lz4.decodeBlockPartial Lz4.loosestConfig maxOut = .ok out.toArray`. -/
theorem lz4DecodesPartialBlock_implies_decodeBlockPartial_loose
    (prefix_ src : List UInt8) (maxOut : Nat) (out : List UInt8)
    (h : Lz4DecodesPartialBlock prefix_ src maxOut out)
    (hlen : out.length ≤ maxOut) :
    Lz4.decodeBlockPartial Lz4.loosestConfig (ByteArray.mk prefix_.toArray) maxOut (ByteArray.mk src.toArray) = .ok out.toArray := by
  unfold Lz4.decodeBlockPartial
  simp only [Lz4.loosestConfig, Bool.false_eq_true, ite_false]
  by_cases hm0 : maxOut = 0
  · subst hm0
    have hout0 : out = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hout0
    simp
  · have hmaxPos : 0 < maxOut := by omega
    rw [ite_eq_right (by simp [hm0])]
    rcases h with ⟨hm0', _⟩ | ⟨ip, mid, hsteps, hfinal⟩
    · omega
    · have hsrcNe : ¬(((toBA src).size == 0) = true) := by
        have hpos : 0 < src.length := by
          rcases hfinal with ⟨_, _, _, hip, _⟩ | ⟨_, _, ⟨_, _, _, _, _, _, _, hip, _⟩, _⟩
          · exact Nat.lt_of_le_of_lt (Nat.zero_le _) hip
          · exact Nat.lt_of_le_of_lt (Nat.zero_le _) hip
        rw [toBA_size]; simp; intro heq; subst heq; simp at hpos
      rw [ite_eq_right hsrcNe]
      refine decodeSequencesPartial_of_steps (by simp; omega) hsteps ⟨?_, ?_⟩
      · -- Case `maxOut ≤ mid.length`
        intro hge
        rcases hfinal with ⟨_, ll, ipAfterLL, _, _, _, _, hout_eq, _⟩ | ⟨_, fullOut, hstep, _, hout_eq⟩
        · have hmid_le : mid.length ≤ out.length := by rw [hout_eq, List.length_append]; omega
          have hmid_eq : mid.length = maxOut := by omega
          have hzero : maxOut - mid.length = 0 := by omega
          have hmin0 : min (min ll (src.length - ipAfterLL)) (maxOut - mid.length) = 0 := by rw [hzero]; simp
          rw [hout_eq, hmin0, List.take_zero, List.append_nil, List.take_of_length_le (by omega)]
        · obtain ⟨ext, hext⟩ := seqStep_prefix hstep
          rw [hout_eq, hext, List.take_append_of_le_length hge]
      · -- Case `mid.length < maxOut`
        intro hmid_lt
        rcases hfinal with ⟨tok, ll, ipAfterLL, hip_lt, htok, hdecLL, hipAfter_le, hout_eq, hstop⟩ |
          ⟨ip', fullOut, hstep, hfull_ge, hout_eq⟩
        · -- Stopped in literals
          have hTokBA : ip < (toBA src).size := by simpa [toBA_size] using hip_lt
          have htok_ba : (toBA src)[ip]'hTokBA = tok := by
            rw [toBA_getElem src ip hTokBA]
            rw [List.getElem?_eq_getElem hip_lt] at htok; exact Option.some.inj htok
          have hLL_ok : Lz4.decodeFieldLen (toBA src) (ip + 1) (((toBA src)[ip]'hTokBA).toNat >>> Lz4.mlBits) 0 =
              .ok (ll, ipAfterLL) := by
            rw [htok_ba, u8_shr4_eq_div16, decodeFieldLen_iff_decodeLen src (ip + 1) (tok.toNat / 16) 0 ll ipAfterLL
              (by have := tok.toNat_lt; omega)]
            exact ⟨Nat.zero_le _, by simpa using hdecLL⟩
          unfold Lz4.decodeSequencesPartial
          rw [dite_eq_left hTokBA]
          dsimp only
          split
          · rename_i heq; rw [hLL_ok] at heq; cases heq
          · rename_i ll' ip2' heq
            rw [hLL_ok] at heq; cases heq
            have hMinEq : min ll (min ((toBA src).size - ipAfterLL) (maxOut - mid.toArray.size)) =
                min (min ll (src.length - ipAfterLL)) (maxOut - mid.length) := by
              rw [toBA_size]; simp [Nat.min_assoc]
            have hLitIn : ipAfterLL + min ll (min ((toBA src).size - ipAfterLL) (maxOut - mid.toArray.size)) ≤ (toBA src).size := by
              rw [toBA_size]; omega
            have hOut1Eq : Lz4.copyLiterals (toBA src) ipAfterLL
                (min ll (min ((toBA src).size - ipAfterLL) (maxOut - mid.toArray.size))) mid.toArray hLitIn =
                out.toArray := by
              apply Array.toList_inj.mp
              rw [copyLiterals_toList, hMinEq, List.toList_toArray, hout_eq]
            rw [hOut1Eq]
            rcases hstop with hfull | htail
            · have hEq : (out.toArray.size == maxOut) = true := by
                have hlen_out : out.length = mid.length + min (min ll (src.length - ipAfterLL)) (maxOut - mid.length) := by
                  rw [hout_eq, List.length_append, List.length_take, List.length_drop]; omega
                simp only [List.size_toArray, hlen_out, hfull, beq_self_eq_true]
              rw [ite_eq_left hEq]
            · by_cases hEq : (out.toArray.size == maxOut) = true
              · rw [ite_eq_left hEq]
              · rw [ite_eq_right hEq]
                have hTail : (toBA src).size - (ipAfterLL + min ll (min ((toBA src).size - ipAfterLL) (maxOut - mid.toArray.size))) ≤ 2 := by
                  rw [hMinEq, toBA_size]; exact htail
                rw [dite_eq_left hTail]
        · -- Stopped in a match (`Lz4SeqStep` truncated to `maxOut`)
          exact decodeSequencesPartial_of_seqStep hmid_lt hstep ⟨fun _ => hout_eq, fun hlt => by omega⟩

/-! ## 5. End-to-End Corollaries Stated Directly Against `Lz4.decodeBlock` / `Lz4.decodeBlockPartial` -/

/-- Postcondition for `LZ4_decompress_safe_withPrefix64k` stated directly against the public
    executable specification `Lz4.decodeBlock Lz4.loosestConfig` from `contrib/verified/`. -/
def DecompressSafe64kSpecPost (x : Decompress64k.Decompress64kArgs) (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  t = E0 ∧
  (∃ ret : Int,
    -2 ^ 31 ≤ ret ∧ ret < 2 ^ 31 ∧
    v = .Vint (Wrd.repr 32 ret) ∧
    (0 ≤ ret →
      ret ≤ (Decompress64k.outCap x : Int) ∧
      ∃ out : List UInt8,
        out.length = ret.toNat ∧
        Lz4.decodeBlock Lz4.loosestConfig
          (ByteArray.mk x.prefix64k.toArray)
          (some (Decompress64k.outCap x))
          (ByteArray.mk x.srcBytes.toArray) = .ok out.toArray ∧
        BytesIn m' x.bDst x.dstOff out)) ∧
  Modif (Decompress64k.outFootprint x) m m'

def decompressSafeWithPrefix64kExecSpec : WP.Spec where
  X := Decompress64k.Decompress64kArgs
  Pre := fun m args x =>
    x.partialDecode = false ∧
    args = [.Vptr x.bSrc (Ptrofs.repr x.srcOff),
            .Vptr x.bDst (Ptrofs.repr x.dstOff),
            .Vint (Wrd.repr 32 x.srcSize),
            .Vint (Wrd.repr 32 x.outputSize)] ∧
    Decompress64k.Decompress64kValid m x
  Post := fun x _ m t v m' => DecompressSafe64kSpecPost x m m' t v

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_withPrefix64k` (`lib/lz4.c`)
    directly against `Lz4.decodeBlock Lz4.loosestConfig` from `contrib/verified/spec/Lz4/Block.lean`. -/
theorem LZ4_decompress_safe_withPrefix64k_ok_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_withPrefix64k
      (decompressSafeWithPrefix64kExecSpec.full ge fdC_LZ4_decompress_safe_withPrefix64k) := by
  have hbase := Decompress64k.LZ4_decompress_safe_withPrefix64k_ok S hS hC
  refine ⟨fun m args x hp t s hrun => hbase.1 m args x hp t s hrun,
          fun m args x hp t v m' hrun => ?_⟩
  have hpost := hbase.2 m args x hp t v m' hrun
  have hpd : x.partialDecode = false := hp.1.1
  rcases hpost with ⟨rfl, ⟨ret, hlo, hhi, rfl, hok⟩, hmod⟩
  refine ⟨rfl, ⟨ret, hlo, hhi, rfl, fun hge => ?_⟩, hmod⟩
  obtain ⟨hcap, out, hlen, hdec, hbytes⟩ := hok hge
  unfold Decompress64k.DecodesSpec at hdec
  rw [hpd] at hdec
  simp only [Bool.false_eq_true, ite_false] at hdec
  exact ⟨hcap, out, hlen,
    lz4DecodesBlock_implies_decodeBlock_bounded_loose x.prefix64k x.srcBytes out (Decompress64k.outCap x)
      hdec (by omega),
    hbytes⟩

/-- Postcondition for `LZ4_decompress_safe_partial_withPrefix64k` stated directly against the public
    executable specification `Lz4.decodeBlockPartial Lz4.loosestConfig` from `contrib/verified/`. -/
def DecompressSafePartial64kSpecPost (y : Decompress64k.DecompressPartial64kArgs)
    (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  let x := y.toGeneric
  t = E0 ∧
  (∃ ret : Int,
    -2 ^ 31 ≤ ret ∧ ret < 2 ^ 31 ∧
    v = .Vint (Wrd.repr 32 ret) ∧
    (0 ≤ ret →
      ret ≤ (Decompress64k.outCap x : Int) ∧
      ∃ out : List UInt8,
        out.length = ret.toNat ∧
        Lz4.decodeBlockPartial Lz4.loosestConfig
          (ByteArray.mk x.prefix64k.toArray)
          (Decompress64k.outCap x)
          (ByteArray.mk x.srcBytes.toArray) = .ok out.toArray ∧
        BytesIn m' x.bDst x.dstOff out)) ∧
  Modif (Decompress64k.outFootprint x) m m'

def decompressSafePartialWithPrefix64kExecSpec : WP.Spec where
  X := Decompress64k.DecompressPartial64kArgs
  Pre := fun m args y =>
    args = [.Vptr y.bSrc (Ptrofs.repr y.srcOff),
            .Vptr y.bDst (Ptrofs.repr y.dstOff),
            .Vint (Wrd.repr 32 y.srcSize),
            .Vint (Wrd.repr 32 y.targetOutputSize),
            .Vint (Wrd.repr 32 y.dstCapacity)] ∧
    -2 ^ 31 ≤ y.targetOutputSize ∧ y.targetOutputSize < 2 ^ 31 ∧
    -2 ^ 31 ≤ y.dstCapacity ∧ y.dstCapacity < 2 ^ 31 ∧
    Decompress64k.Decompress64kValid m y.toGeneric
  Post := fun y _ m t v m' => DecompressSafePartial64kSpecPost y m m' t v

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_partial_withPrefix64k` (`lib/lz4.c`)
    directly against `Lz4.decodeBlockPartial Lz4.loosestConfig` from `contrib/verified/spec/Lz4/Block.lean`. -/
theorem LZ4_decompress_safe_partial_withPrefix64k_ok_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_partial_withPrefix64k
      (decompressSafePartialWithPrefix64kExecSpec.full ge fdC_LZ4_decompress_safe_partial_withPrefix64k) := by
  have hbase := Decompress64k.LZ4_decompress_safe_partial_withPrefix64k_ok S hS hC
  refine ⟨fun m args y hp t s hrun => hbase.1 m args y hp t s hrun,
          fun m args y hp t v m' hrun => ?_⟩
  have hpost := hbase.2 m args y hp t v m' hrun
  rcases hpost with ⟨rfl, ⟨ret, hlo, hhi, rfl, hok⟩, hmod⟩
  refine ⟨rfl, ⟨ret, hlo, hhi, rfl, fun hge => ?_⟩, hmod⟩
  obtain ⟨hcap, out, hlen, hdec, hbytes⟩ := hok hge
  unfold Decompress64k.DecodesSpec at hdec
  simp only [Decompress64k.DecompressPartial64kArgs.toGeneric, ite_true] at hdec
  exact ⟨hcap, out, hlen,
    lz4DecodesPartialBlock_implies_decodeBlockPartial_loose _ _ _ out hdec (by omega),
    hbytes⟩

/-- Postcondition for `LZ4_decompress_safe_usingDict` stated directly against `Lz4.decodeBlock`. -/
def DecompressSafeUsingDictSpecPost (y : DecompressUsingDictArgs) (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  if y.dictSize < 0 then
    t = E0 ∧ v = .Vint (Wrd.repr 32 (-1)) ∧ Pure m m'
  else
    DecompressSafe64kSpecPost y.x m m' t v

def decompressSafeUsingDictExecSpec : WP.Spec where
  X := DecompressUsingDictArgs
  Pre := decompressSafeUsingDictSpec.Pre
  Post := fun y _ m t v m' => DecompressSafeUsingDictSpecPost y m m' t v

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_usingDict` (`lib/lz4.c`) directly
    against `Lz4.decodeBlock Lz4.loosestConfig` (for `dictSize < 0` and contiguous `≥ 64 KiB - 1`
    prefixes). -/
theorem LZ4_decompress_safe_usingDict_ok_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_usingDict
      (decompressSafeUsingDictExecSpec.full ge fdC_LZ4_decompress_safe_usingDict) := by
  have hbase := LZ4_decompress_safe_usingDict_ok S hS hC
  refine ⟨fun m args y hp t s hrun => hbase.1 m args y hp t s hrun,
          fun m args y hp t v m' hrun => ?_⟩
  have hpost := hbase.2 m args y hp t v m' hrun
  change DecompressSafeUsingDictSpecPost y m m' t v
  unfold DecompressSafeUsingDictSpecPost
  change DecompressUsingDictPost y m m' t v at hpost
  unfold DecompressUsingDictPost at hpost
  by_cases hneg : y.dictSize < 0
  · rw [ite_eq_left hneg] at hpost ⊢; exact hpost
  · rw [ite_eq_right hneg] at hpost ⊢
    rcases hp.1.2.2.2 with hneg' | ⟨_, hpd_f, _, _, _⟩
    · exact absurd hneg' hneg
    · rcases hpost with ⟨rfl, ⟨ret, hlo, hhi, rfl, hok⟩, hmod⟩
      refine ⟨rfl, ⟨ret, hlo, hhi, rfl, fun hge => ?_⟩, hmod⟩
      obtain ⟨hcap, out, hlen, hdec, hbytes⟩ := hok hge
      unfold Decompress64k.DecodesSpec at hdec
      rw [hpd_f] at hdec
      simp only [Bool.false_eq_true, ite_false] at hdec
      exact ⟨hcap, out, hlen,
        lz4DecodesBlock_implies_decodeBlock_bounded_loose y.x.prefix64k y.x.srcBytes out
          (Decompress64k.outCap y.x) hdec (by omega),
        hbytes⟩

/-- Postcondition for `LZ4_decompress_safe_partial_usingDict` stated directly against
    `Lz4.decodeBlockPartial`. -/
def DecompressSafePartialUsingDictSpecPost (z : DecompressPartialUsingDictArgs)
    (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  if z.dictSize < 0 then
    t = E0 ∧ v = .Vint (Wrd.repr 32 (-1)) ∧ Pure m m'
  else
    DecompressSafePartial64kSpecPost z.y m m' t v

def decompressSafePartialUsingDictExecSpec : WP.Spec where
  X := DecompressPartialUsingDictArgs
  Pre := decompressSafePartialUsingDictSpec.Pre
  Post := fun z _ m t v m' => DecompressSafePartialUsingDictSpecPost z m m' t v

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_partial_usingDict` (`lib/lz4.c`) directly
    against `Lz4.decodeBlockPartial Lz4.loosestConfig` (for `dictSize < 0` and contiguous
    `≥ 64 KiB - 1` prefixes). -/
theorem LZ4_decompress_safe_partial_usingDict_ok_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_partial_usingDict
      (decompressSafePartialUsingDictExecSpec.full ge fdC_LZ4_decompress_safe_partial_usingDict) := by
  have hbase := LZ4_decompress_safe_partial_usingDict_ok S hS hC
  refine ⟨fun m args z hp t s hrun => hbase.1 m args z hp t s hrun,
          fun m args z hp t v m' hrun => ?_⟩
  have hpost := hbase.2 m args z hp t v m' hrun
  change DecompressSafePartialUsingDictSpecPost z m m' t v
  unfold DecompressSafePartialUsingDictSpecPost
  change DecompressPartialUsingDictPost z m m' t v at hpost
  unfold DecompressPartialUsingDictPost at hpost
  by_cases hneg : z.dictSize < 0
  · rw [ite_eq_left hneg] at hpost ⊢; exact hpost
  · rw [ite_eq_right hneg] at hpost ⊢
    rcases hpost with ⟨rfl, ⟨ret, hlo, hhi, rfl, hok⟩, hmod⟩
    refine ⟨rfl, ⟨ret, hlo, hhi, rfl, fun hge => ?_⟩, hmod⟩
    obtain ⟨hcap, out, hlen, hdec, hbytes⟩ := hok hge
    unfold Decompress64k.DecodesSpec at hdec
    simp only [Decompress64k.DecompressPartial64kArgs.toGeneric, ite_true] at hdec
    exact ⟨hcap, out, hlen,
      lz4DecodesPartialBlock_implies_decodeBlockPartial_loose _ _ _ out hdec (by omega),
      hbytes⟩

/-- Postcondition for `LZ4_decompress_safe_continue` (rolling contiguous `prefixSize ≥ 64 KiB - 1`
    mode) stated directly against `Lz4.decodeBlock Lz4.loosestConfig`. -/
def DecompressSafeContinueSpecPost (y : DecompressContinueArgs) (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  t = E0 ∧
  (∃ ret : Int,
    -2 ^ 31 ≤ ret ∧ ret < 2 ^ 31 ∧
    v = .Vint (Wrd.repr 32 ret) ∧
    (0 ≤ ret →
      ret ≤ (Decompress64k.outCap y.x : Int) ∧
      ∃ out : List UInt8,
        out.length = ret.toNat ∧
        Lz4.decodeBlock Lz4.loosestConfig
          (ByteArray.mk y.x.prefix64k.toArray)
          (some (Decompress64k.outCap y.x))
          (ByteArray.mk y.x.srcBytes.toArray) = .ok out.toArray ∧
        BytesIn m' y.x.bDst y.x.dstOff out) ∧
    (ret ≤ 0 →
      StreamDecodeState m' y.bStream y.sOff
        y.extDictVal (.Vptr y.x.bDst (Ptrofs.repr y.x.dstOff)) y.extDictSize y.prefixSize) ∧
    (0 < ret →
      StreamDecodeState m' y.bStream y.sOff
        y.extDictVal (.Vptr y.x.bDst (Ptrofs.repr ((y.x.dstOff : Int) + ret)))
        y.extDictSize (y.prefixSize + ret.toNat))) ∧
  Modif (continueFootprint y) m m'

def decompressSafeContinueExecSpec : WP.Spec where
  X := DecompressContinueArgs
  Pre := decompressSafeContinueSpec.Pre
  Post := fun y _ m t v m' => DecompressSafeContinueSpecPost y m m' t v

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_continue` (`lib/lz4.c`) directly against
    `Lz4.decodeBlock Lz4.loosestConfig` in the contiguous rolling `prefixSize ≥ 64 KiB - 1` mode. -/
theorem LZ4_decompress_safe_continue_ok_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_continue
      (decompressSafeContinueExecSpec.full ge fdC_LZ4_decompress_safe_continue) := by
  have hbase := LZ4_decompress_safe_continue_ok S hS hC
  refine ⟨fun m args y hp t s hrun => hbase.1 m args y hp t s hrun,
          fun m args y hp t v m' hrun => ?_⟩
  have hpost := hbase.2 m args y hp t v m' hrun
  rcases hpost with ⟨rfl, ⟨ret, hlo, hhi, rfl, hok, hle0, hpos⟩, hmod⟩
  refine ⟨rfl, ⟨ret, hlo, hhi, rfl, fun hge => ?_, hle0, hpos⟩, hmod⟩
  obtain ⟨hcap, out, hlen, hdec, hbytes⟩ := hok hge
  exact ⟨hcap, out, hlen,
    lz4DecodesBlock_implies_decodeBlock_bounded_loose y.x.prefix64k y.x.srcBytes out
      (Decompress64k.outCap y.x) hdec (by omega),
    hbytes⟩

/-! ## 5. End-to-end `SpecOK` bridges for `noDict` / `withSmallPrefix` public APIs -/

/-- Postcondition for `LZ4_decompress_safe` stated directly against the executable Lean 4
    specification `Lz4.decodeBlock Lz4.loosestConfig ByteArray.empty` (no dictionary). -/
def DecompressSafeSpecPost (x : DecompressNoDict.DecompressNoDictArgs)
    (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  t = E0 ∧
  (∃ ret : Int,
    -2 ^ 31 ≤ ret ∧ ret < 2 ^ 31 ∧
    v = .Vint (Wrd.repr 32 ret) ∧
    (0 ≤ ret →
      ret ≤ (DecompressNoDict.outCap x : Int) ∧
      ∃ out : List UInt8,
        out.length = ret.toNat ∧
        Lz4.decodeBlock Lz4.loosestConfig ByteArray.empty
          (some (DecompressNoDict.outCap x))
          (ByteArray.mk x.srcBytes.toArray) = .ok out.toArray ∧
        BytesIn m' x.bDst x.dstOff out)) ∧
  Modif (DecompressNoDict.outFootprint x) m m'

def decompressSafeExecSpec : WP.Spec where
  X := DecompressNoDict.DecompressNoDictArgs
  Pre := DecompressNoDict.decompressSafeSpec.Pre
  Post := fun x _ m t v m' => DecompressSafeSpecPost x m m' t v

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe` (`lib/lz4.c`) directly against
    `Lz4.decodeBlock Lz4.loosestConfig ByteArray.empty` on **all inputs** (valid and malicious). -/
theorem LZ4_decompress_safe_ok_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe
      (decompressSafeExecSpec.full ge fdC_LZ4_decompress_safe) := by
  have hbase := DecompressNoDict.LZ4_decompress_safe_ok S hS hC
  refine ⟨fun m args x hp t s hrun => hbase.1 m args x hp t s hrun,
          fun m args x hp t v m' hrun => ?_⟩
  have hpost := hbase.2 m args x hp t v m' hrun
  rcases hp.1 with ⟨hpd_f, hpre_empty, _, _⟩
  rcases hpost with ⟨rfl, ⟨ret, hlo, hhi, rfl, hok⟩, hmod⟩
  refine ⟨rfl, ⟨ret, hlo, hhi, rfl, fun hge => ?_⟩, hmod⟩
  obtain ⟨hcap, out, hlen, hdec, hbytes⟩ := hok hge
  unfold DecompressNoDict.DecodesSpec at hdec
  rw [hpd_f] at hdec
  simp only [Bool.false_eq_true, ite_false] at hdec
  have hba : ByteArray.mk x.prefixBytes.toArray = ByteArray.empty := by
    rw [hpre_empty]; rfl
  have hbr := lz4DecodesBlock_implies_decodeBlock_bounded_loose x.prefixBytes x.srcBytes out
    (DecompressNoDict.outCap x) hdec (by omega)
  rw [hba] at hbr
  exact ⟨hcap, out, hlen, hbr, hbytes⟩

/-- Postcondition for `LZ4_decompress_safe_partial` stated directly against the executable Lean 4
    specification `Lz4.decodeBlockPartial Lz4.loosestConfig ByteArray.empty`. -/
def DecompressSafePartialSpecPost (y : DecompressNoDict.DecompressPartialNoDictArgs)
    (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  t = E0 ∧
  (∃ ret : Int,
    -2 ^ 31 ≤ ret ∧ ret < 2 ^ 31 ∧
    v = .Vint (Wrd.repr 32 ret) ∧
    (0 ≤ ret →
      ret ≤ (DecompressNoDict.outCap y.toGeneric : Int) ∧
      ∃ out : List UInt8,
        out.length = ret.toNat ∧
        Lz4.decodeBlockPartial Lz4.loosestConfig ByteArray.empty
          (DecompressNoDict.outCap y.toGeneric)
          (ByteArray.mk y.srcBytes.toArray) = .ok out.toArray ∧
        BytesIn m' y.bDst y.dstOff out)) ∧
  Modif (DecompressNoDict.outFootprint y.toGeneric) m m'

def decompressSafePartialExecSpec : WP.Spec where
  X := DecompressNoDict.DecompressPartialNoDictArgs
  Pre := DecompressNoDict.decompressSafePartialSpec.Pre
  Post := fun y _ m t v m' => DecompressSafePartialSpecPost y m m' t v

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_partial` (`lib/lz4.c`) directly against
    `Lz4.decodeBlockPartial Lz4.loosestConfig ByteArray.empty` on **all inputs**. -/
theorem LZ4_decompress_safe_partial_ok_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_partial
      (decompressSafePartialExecSpec.full ge fdC_LZ4_decompress_safe_partial) := by
  have hbase := DecompressNoDict.LZ4_decompress_safe_partial_ok S hS hC
  refine ⟨fun m args y hp t s hrun => hbase.1 m args y hp t s hrun,
          fun m args y hp t v m' hrun => ?_⟩
  have hpost := hbase.2 m args y hp t v m' hrun
  rcases hp.1 with ⟨hpre_empty, _, _⟩
  rcases hpost with ⟨rfl, ⟨ret, hlo, hhi, rfl, hok⟩, hmod⟩
  refine ⟨rfl, ⟨ret, hlo, hhi, rfl, fun hge => ?_⟩, hmod⟩
  obtain ⟨hcap, out, hlen, hdec, hbytes⟩ := hok hge
  unfold DecompressNoDict.DecodesSpec at hdec
  simp only [DecompressNoDict.DecompressPartialNoDictArgs.toGeneric, ite_true] at hdec
  have hba : ByteArray.mk y.prefixBytes.toArray = ByteArray.empty := by
    rw [hpre_empty]; rfl
  have hbr := lz4DecodesPartialBlock_implies_decodeBlockPartial_loose y.prefixBytes y.srcBytes
    (DecompressNoDict.outCap y.toGeneric) out hdec (by omega)
  rw [hba] at hbr
  exact ⟨hcap, out, hlen, hbr, hbytes⟩

/-- Postcondition for `LZ4_decompress_safe_withSmallPrefix` stated directly against
    `Lz4.decodeBlock Lz4.loosestConfig` with arbitrary contiguous prefix `x.prefixBytes`. -/
def DecompressSafeWithSmallPrefixSpecPost (x : DecompressNoDict.DecompressNoDictArgs)
    (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  t = E0 ∧
  (∃ ret : Int,
    -2 ^ 31 ≤ ret ∧ ret < 2 ^ 31 ∧
    v = .Vint (Wrd.repr 32 ret) ∧
    (0 ≤ ret →
      ret ≤ (DecompressNoDict.outCap x : Int) ∧
      ∃ out : List UInt8,
        out.length = ret.toNat ∧
        Lz4.decodeBlock Lz4.loosestConfig
          (ByteArray.mk x.prefixBytes.toArray)
          (some (DecompressNoDict.outCap x))
          (ByteArray.mk x.srcBytes.toArray) = .ok out.toArray ∧
        BytesIn m' x.bDst x.dstOff out)) ∧
  Modif (DecompressNoDict.outFootprint x) m m'

def decompressSafeWithSmallPrefixExecSpec : WP.Spec where
  X := DecompressNoDict.DecompressNoDictArgs
  Pre := DecompressNoDict.decompressSafeWithSmallPrefixSpec.Pre
  Post := fun x _ m t v m' => DecompressSafeWithSmallPrefixSpecPost x m m' t v

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_withSmallPrefix` (`lib/lz4.c`) directly
    against `Lz4.decodeBlock Lz4.loosestConfig` on **all inputs**. -/
theorem LZ4_decompress_safe_withSmallPrefix_ok_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_withSmallPrefix
      (decompressSafeWithSmallPrefixExecSpec.full ge fdC_LZ4_decompress_safe_withSmallPrefix) := by
  have hbase := DecompressNoDict.LZ4_decompress_safe_withSmallPrefix_ok S hS hC
  refine ⟨fun m args x hp t s hrun => hbase.1 m args x hp t s hrun,
          fun m args x hp t v m' hrun => ?_⟩
  have hpost := hbase.2 m args x hp t v m' hrun
  rcases hp.1 with ⟨hpd_f, _, _⟩
  rcases hpost with ⟨rfl, ⟨ret, hlo, hhi, rfl, hok⟩, hmod⟩
  refine ⟨rfl, ⟨ret, hlo, hhi, rfl, fun hge => ?_⟩, hmod⟩
  obtain ⟨hcap, out, hlen, hdec, hbytes⟩ := hok hge
  unfold DecompressNoDict.DecodesSpec at hdec
  rw [hpd_f] at hdec
  simp only [Bool.false_eq_true, ite_false] at hdec
  exact ⟨hcap, out, hlen,
    lz4DecodesBlock_implies_decodeBlock_bounded_loose x.prefixBytes x.srcBytes out
      (DecompressNoDict.outCap x) hdec (by omega),
    hbytes⟩

/-- Postcondition for `LZ4_decompress_safe_partial_withSmallPrefix` stated directly against
    `Lz4.decodeBlockPartial Lz4.loosestConfig` with arbitrary contiguous prefix `y.prefixBytes`. -/
def DecompressSafePartialWithSmallPrefixSpecPost (y : DecompressNoDict.DecompressPartialNoDictArgs)
    (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  t = E0 ∧
  (∃ ret : Int,
    -2 ^ 31 ≤ ret ∧ ret < 2 ^ 31 ∧
    v = .Vint (Wrd.repr 32 ret) ∧
    (0 ≤ ret →
      ret ≤ (DecompressNoDict.outCap y.toGeneric : Int) ∧
      ∃ out : List UInt8,
        out.length = ret.toNat ∧
        Lz4.decodeBlockPartial Lz4.loosestConfig
          (ByteArray.mk y.prefixBytes.toArray)
          (DecompressNoDict.outCap y.toGeneric)
          (ByteArray.mk y.srcBytes.toArray) = .ok out.toArray ∧
        BytesIn m' y.bDst y.dstOff out)) ∧
  Modif (DecompressNoDict.outFootprint y.toGeneric) m m'

def decompressSafePartialWithSmallPrefixExecSpec : WP.Spec where
  X := DecompressNoDict.DecompressPartialNoDictArgs
  Pre := DecompressNoDict.decompressSafePartialWithSmallPrefixSpec.Pre
  Post := fun y _ m t v m' => DecompressSafePartialWithSmallPrefixSpecPost y m m' t v

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_partial_withSmallPrefix` (`lib/lz4.c`)
    directly against `Lz4.decodeBlockPartial Lz4.loosestConfig` on **all inputs**. -/
theorem LZ4_decompress_safe_partial_withSmallPrefix_ok_spec (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_partial_withSmallPrefix
      (decompressSafePartialWithSmallPrefixExecSpec.full ge fdC_LZ4_decompress_safe_partial_withSmallPrefix) := by
  have hbase := DecompressNoDict.LZ4_decompress_safe_partial_withSmallPrefix_ok S hS hC
  refine ⟨fun m args y hp t s hrun => hbase.1 m args y hp t s hrun,
          fun m args y hp t v m' hrun => ?_⟩
  have hpost := hbase.2 m args y hp t v m' hrun
  rcases hpost with ⟨rfl, ⟨ret, hlo, hhi, rfl, hok⟩, hmod⟩
  refine ⟨rfl, ⟨ret, hlo, hhi, rfl, fun hge => ?_⟩, hmod⟩
  obtain ⟨hcap, out, hlen, hdec, hbytes⟩ := hok hge
  unfold DecompressNoDict.DecodesSpec at hdec
  simp only [DecompressNoDict.DecompressPartialNoDictArgs.toGeneric, ite_true] at hdec
  exact ⟨hcap, out, hlen,
    lz4DecodesPartialBlock_implies_decodeBlockPartial_loose y.prefixBytes y.srcBytes
      (DecompressNoDict.outCap y.toGeneric) out hdec (by omega),
    hbytes⟩

/-- Postcondition for `LZ4_decompress_safe_usingDict` (`dictSize < 0`, `dictSize == 0`, and
    `0 < dictSize < 65535` contiguous prefix) stated directly against `Lz4.decodeBlock`. -/
def DecompressSafeUsingDictNoDictSpecPost (y : DecompressUsingDictNoDictArgs)
    (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  if y.dictSize < 0 then
    t = E0 ∧ v = .Vint (Wrd.repr 32 (-1)) ∧ Pure m m'
  else
    DecompressSafeWithSmallPrefixSpecPost y.x m m' t v

def decompressSafeUsingDictNoDictExecSpec : WP.Spec where
  X := DecompressUsingDictNoDictArgs
  Pre := decompressSafeUsingDictNoDictSpec.Pre
  Post := fun y _ m t v m' => DecompressSafeUsingDictNoDictSpecPost y m m' t v

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_usingDict` (`lib/lz4.c`) directly
    against `Lz4.decodeBlock Lz4.loosestConfig` for `dictSize < 0`, `dictSize == 0` (including
    `dictStart == NULL`), and `0 < dictSize < 65535` contiguous prefix. -/
theorem LZ4_decompress_safe_usingDict_noDict_ok_spec (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_usingDict
      (decompressSafeUsingDictNoDictExecSpec.full ge fdC_LZ4_decompress_safe_usingDict) := by
  have hbase := LZ4_decompress_safe_usingDict_noDict_ok S hS hC
  refine ⟨fun m args y hp t s hrun => hbase.1 m args y hp t s hrun,
          fun m args y hp t v m' hrun => ?_⟩
  have hpost := hbase.2 m args y hp t v m' hrun
  change DecompressSafeUsingDictNoDictSpecPost y m m' t v
  unfold DecompressSafeUsingDictNoDictSpecPost
  change DecompressUsingDictNoDictPost y m m' t v at hpost
  unfold DecompressUsingDictNoDictPost at hpost
  by_cases hneg : y.dictSize < 0
  · rw [ite_eq_left hneg] at hpost ⊢; exact hpost
  · rw [ite_eq_right hneg] at hpost ⊢
    rcases hp.1 with ⟨_, _, _, _, hcases⟩
    have hpd_f : y.x.partialDecode = false := by
      rcases hcases with h | ⟨_, h, _⟩ | ⟨_, _, h, _⟩
      · exact absurd h hneg
      · exact h
      · exact h
    rcases hpost with ⟨rfl, ⟨ret, hlo, hhi, rfl, hok⟩, hmod⟩
    refine ⟨rfl, ⟨ret, hlo, hhi, rfl, fun hge => ?_⟩, hmod⟩
    obtain ⟨hcap, out, hlen, hdec, hbytes⟩ := hok hge
    unfold DecompressNoDict.DecodesSpec at hdec
    rw [hpd_f] at hdec; simp only [Bool.false_eq_true, ite_false] at hdec
    exact ⟨hcap, out, hlen,
      lz4DecodesBlock_implies_decodeBlock_bounded_loose y.x.prefixBytes y.x.srcBytes out
        (DecompressNoDict.outCap y.x) hdec (by omega),
      hbytes⟩

/-- Postcondition for `LZ4_decompress_safe_partial_usingDict` (`dictSize < 0`, `dictSize == 0`,
    and `0 < dictSize < 65535` contiguous prefix) stated directly against
    `Lz4.decodeBlockPartial`. -/
def DecompressSafePartialUsingDictNoDictSpecPost (z : DecompressPartialUsingDictNoDictArgs)
    (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  if z.dictSize < 0 then
    t = E0 ∧ v = .Vint (Wrd.repr 32 (-1)) ∧ Pure m m'
  else
    DecompressSafePartialWithSmallPrefixSpecPost z.y m m' t v

def decompressSafePartialUsingDictNoDictExecSpec : WP.Spec where
  X := DecompressPartialUsingDictNoDictArgs
  Pre := decompressSafePartialUsingDictNoDictSpec.Pre
  Post := fun z _ m t v m' => DecompressSafePartialUsingDictNoDictSpecPost z m m' t v

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_partial_usingDict` (`lib/lz4.c`)
    directly against `Lz4.decodeBlockPartial Lz4.loosestConfig` for `dictSize < 0`,
    `dictSize == 0` (including `dictStart == NULL`), and `0 < dictSize < 65535` contiguous
    prefix. -/
theorem LZ4_decompress_safe_partial_usingDict_noDict_ok_spec (S : ExtSpec)
    (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_partial_usingDict
      (decompressSafePartialUsingDictNoDictExecSpec.full ge fdC_LZ4_decompress_safe_partial_usingDict) := by
  have hbase := LZ4_decompress_safe_partial_usingDict_noDict_ok S hS hC
  refine ⟨fun m args z hp t s hrun => hbase.1 m args z hp t s hrun,
          fun m args z hp t v m' hrun => ?_⟩
  have hpost := hbase.2 m args z hp t v m' hrun
  change DecompressSafePartialUsingDictNoDictSpecPost z m m' t v
  unfold DecompressSafePartialUsingDictNoDictSpecPost
  change DecompressPartialUsingDictNoDictPost z m m' t v at hpost
  unfold DecompressPartialUsingDictNoDictPost at hpost
  by_cases hneg : z.dictSize < 0
  · rw [ite_eq_left hneg] at hpost ⊢; exact hpost
  · rw [ite_eq_right hneg] at hpost ⊢
    rcases hpost with ⟨rfl, ⟨ret, hlo, hhi, rfl, hok⟩, hmod⟩
    refine ⟨rfl, ⟨ret, hlo, hhi, rfl, fun hge => ?_⟩, hmod⟩
    obtain ⟨hcap, out, hlen, hdec, hbytes⟩ := hok hge
    unfold DecompressNoDict.DecodesSpec at hdec
    simp only [DecompressNoDict.DecompressPartialNoDictArgs.toGeneric, ite_true] at hdec
    exact ⟨hcap, out, hlen,
      lz4DecodesPartialBlock_implies_decodeBlockPartial_loose z.y.prefixBytes z.y.srcBytes
        (DecompressNoDict.outCap z.y.toGeneric) out hdec (by omega),
      hbytes⟩

/-- Postcondition for `LZ4_decompress_safe_continue` (`prefixSize == 0` initial call and rolling
    `0 < prefixSize < 65535`, `extDictSize == 0` small-prefix calls) stated directly against
    `Lz4.decodeBlock Lz4.loosestConfig`. -/
def DecompressSafeContinueNoDictSpecPost (y : DecompressContinueNoDictArgs)
    (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  t = E0 ∧
  (∃ ret : Int,
    -2 ^ 31 ≤ ret ∧ ret < 2 ^ 31 ∧
    v = .Vint (Wrd.repr 32 ret) ∧
    (0 ≤ ret →
      ret ≤ (DecompressNoDict.outCap y.x : Int) ∧
      ∃ out : List UInt8,
        out.length = ret.toNat ∧
        Lz4.decodeBlock Lz4.loosestConfig
          (ByteArray.mk y.x.prefixBytes.toArray)
          (some (DecompressNoDict.outCap y.x))
          (ByteArray.mk y.x.srcBytes.toArray) = .ok out.toArray ∧
        BytesIn m' y.x.bDst y.x.dstOff out) ∧
    (ret ≤ 0 →
      StreamDecodeState m' y.bStream y.sOff
        y.extDictVal y.prefixEndVal y.extDictSize y.x.prefixBytes.length) ∧
    (0 < ret →
      StreamDecodeState m' y.bStream y.sOff
        y.extDictVal (.Vptr y.x.bDst (Ptrofs.repr ((y.x.dstOff : Int) + ret)))
        y.extDictSize (y.x.prefixBytes.length + ret.toNat))) ∧
  Modif (continueNoDictFootprint y) m m'

def decompressSafeContinueNoDictExecSpec : WP.Spec where
  X := DecompressContinueNoDictArgs
  Pre := decompressSafeContinueNoDictSpec.Pre
  Post := fun y _ m t v m' => DecompressSafeContinueNoDictSpecPost y m m' t v

/-- End-to-end `Transport.SpecOK` for `LZ4_decompress_safe_continue` (`lib/lz4.c`) directly
    against `Lz4.decodeBlock Lz4.loosestConfig` for both the initial `prefixSize == 0` block
    and rolling contiguous small-prefix (`0 < prefixSize < 65535`, `extDictSize == 0`) blocks. -/
theorem LZ4_decompress_safe_continue_noDict_ok_spec (S : ExtSpec) (hS : LocalStore.ExtHides S)
    (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_decompress_safe_continue
      (decompressSafeContinueNoDictExecSpec.full ge fdC_LZ4_decompress_safe_continue) := by
  have hbase := LZ4_decompress_safe_continue_noDict_ok S hS hC
  refine ⟨fun m args y hp t s hrun => hbase.1 m args y hp t s hrun,
          fun m args y hp t v m' hrun => ?_⟩
  have hpost := hbase.2 m args y hp t v m' hrun
  rcases hpost with ⟨rfl, ⟨ret, hlo, hhi, rfl, hok, hle0, hpos⟩, hmod⟩
  refine ⟨rfl, ⟨ret, hlo, hhi, rfl, fun hge => ?_, hle0, hpos⟩, hmod⟩
  obtain ⟨hcap, out, hlen, hdec, hbytes⟩ := hok hge
  exact ⟨hcap, out, hlen,
    lz4DecodesBlock_implies_decodeBlock_bounded_loose y.x.prefixBytes y.x.srcBytes out
      (DecompressNoDict.outCap y.x) hdec (by omega),
    hbytes⟩

end Lz4Proof
