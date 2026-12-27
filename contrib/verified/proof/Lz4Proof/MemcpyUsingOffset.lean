import Lz4Proof.Program.Consts
import Lz4Proof.WildCopy

/-!
# Verification of `LZ4_write32`, `LZ4_memcpy_using_offset_base`, and `LZ4_memcpy_using_offset`

Proves absence of undefined behavior, exact periodic match-copy semantics, and memory framing
directly on:
- `fn_LZ4_write32`
- `fn_LZ4_memcpy_using_offset_base`
- `fn_LZ4_memcpy_using_offset`

from `lib/lz4.c`, composing `memcpy_ok`, `memset_ok`, and `LZ4_wildCopy8_overlap_ok`.
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP

/-! ## `LZ4_write32` -/

structure Write32Args where
  bDst : Block
  dst : Nat
  val : Nat

def write32Spec : WP.Spec where
  X := Write32Args
  Pre := fun m args x =>
    args = [.Vptr x.bDst (Ptrofs.repr x.dst), .Vint (Wrd.repr 32 x.val)] ∧
    Mem.rangePerm m x.bDst x.dst (x.dst + 4) .Cur .Writable = true ∧
    x.dst + 4 < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
    (x.val = 0 → BytesIn m' x.bDst x.dst [0, 0, 0, 0]) ∧
    Modif (rng x.bDst x.dst (x.dst + 4)) m m'

private theorem byteMv_of_byte (w : Byte) :
    Memval.Byte w = byteMv (UInt8.ofNat (Wrd.unsigned w).toNat) := by
  unfold byteMv
  congr 1
  have hw : w.toNat < 256 := w.isLt
  have hnat : (UInt8.ofNat (Wrd.unsigned w).toNat).toNat = w.toNat := by
    change (Wrd.unsigned w).toNat % 256 = w.toNat
    simp only [Wrd.unsigned, Int.toNat_natCast]
    exact Nat.mod_eq_of_lt hw
  rw [hnat]
  apply BitVec.eq_of_toNat_eq
  simp only [Wrd.repr, BitVec.toNat_ofInt]
  omega

private theorem step_void_zero {c : Ctx} {Q : Trace → Val → Mem → Prop} {f : Function} {e : CEnv}
    {k : Cont} {n : Nat} {t : Trace} {m : Mem}
    (hw : Wp c Q n t (.ExprState f (.Eval (.Vint (Wrd.repr 32 0)) T12) k e m)) :
    Wp c Q n t (.ExprState f (.Ecast (.Eval (.Vint (Wrd.repr 32 0)) T17) T12) k e m) :=
  wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
    (hev := ev_cast (.esr_val _ _) (by rfl)) hw

private theorem zero_bytes_of_decode_u32 {w0 w1 w2 w3 : Byte}
    (h : decodeVal .Mint32 [.Byte w0, .Byte w1, .Byte w2, .Byte w3] = .Vint (Wrd.repr 32 0)) :
    w0.toNat = 0 ∧ w1.toNat = 0 ∧ w2.toNat = 0 ∧ w3.toNat = 0 := by
  simp only [decodeVal, projBytes, Option.map_some, decodeInt, revIfBe, Archi.bigEndian,
    Bool.false_eq_true, ite_false, Val.Vint.injEq] at h
  have h0 := w0.isLt; have h1 := w1.isLt; have h2 := w2.isLt; have h3 := w3.isLt
  have hsum : intOfBytes [w0, w1, w2, w3] =
      (w0.toNat : Int) + 256 * ((w1.toNat : Int) + 256 * ((w2.toNat : Int) + 256 * (w3.toNat : Int))) := by
    simp only [intOfBytes, Wrd.unsigned]
    omega
  have hrep2 : (Wrd.repr 32 (intOfBytes [w0, w1, w2, w3])).toNat = 0 := by
    have := congrArg BitVec.toNat h
    simpa [Wrd.repr] using this
  rw [hsum] at hrep2
  simp only [Wrd.repr, BitVec.toNat_ofInt] at hrep2
  omega

private theorem bytesIn_of_store_u32 {m : Mem} {b : Block} {v : Int}
    (hload : Mem.load .Mint32 m b 0 = some (.Vint (Wrd.repr 32 v))) :
    ∃ bs : List UInt8, bs.length = 4 ∧ BytesIn m b 0 bs ∧ (v = 0 → bs = [0, 0, 0, 0]) := by
  unfold Mem.load at hload
  split at hload
  · rename_i hval
    have hrp : Mem.rangePerm m b 0 4 .Cur .Readable = true := by
      unfold Mem.validAccess at hval
      exact (Bool.and_eq_true_iff.1 hval).1
    have hdec := Option.some.inj hload
    generalize hmvs_def : Mem.getN (sizeChunkNat .Mint32) 0 (m.memContents.get b) = mvs at hdec
    have hlen : mvs.length = 4 := by
      rw [← hmvs_def]; rfl
    have hlb : Mem.loadbytes m b 0 4 = some mvs := by
      unfold Mem.loadbytes
      have hrp' : Mem.rangePerm m b 0 (0 + 4) .Cur .Readable = true := hrp
      simp only [hrp', ite_true]
      exact congrArg some hmvs_def
    have hbytes : ∃ bs : List UInt8, bs.length = 4 ∧ mvs = bs.map byteMv ∧
        (v = 0 → bs = [0, 0, 0, 0]) := by
      match mvs, hlen, hdec with
      | [.Byte w0, .Byte w1, .Byte w2, .Byte w3], _, hdec =>
        refine ⟨[UInt8.ofNat (Wrd.unsigned w0).toNat, UInt8.ofNat (Wrd.unsigned w1).toNat,
                 UInt8.ofNat (Wrd.unsigned w2).toNat, UInt8.ofNat (Wrd.unsigned w3).toNat],
                 rfl, ?_, fun hv0 => ?_⟩
        · simp only [List.map_cons, List.map_nil, ← byteMv_of_byte]
        · subst hv0
          obtain ⟨hw0, hw1, hw2, hw3⟩ := zero_bytes_of_decode_u32 hdec
          simp only [Wrd.unsigned, Int.toNat_natCast, hw0, hw1, hw2, hw3]; rfl
      | [.Undef, _, _, _], _, hdec
      | [.Fragment _ _ _, _, _, _], _, hdec
      | [.Byte _, .Undef, _, _], _, hdec
      | [.Byte _, .Fragment _ _ _, _, _], _, hdec
      | [.Byte _, .Byte _, .Undef, _], _, hdec
      | [.Byte _, .Byte _, .Fragment _ _ _, _], _, hdec
      | [.Byte _, .Byte _, .Byte _, .Undef], _, hdec
      | [.Byte _, .Byte _, .Byte _, .Fragment _ _ _], _, hdec =>
        simp only [decodeVal, projBytes, Archi.ptr64, ite_true] at hdec; cases hdec
      | [], hlen, _
      | [_], hlen, _
      | [_, _], hlen, _
      | [_, _, _], hlen, _
      | _ :: _ :: _ :: _ :: _ :: _, hlen, _ =>
        cases hlen
    obtain ⟨bs, hbs_len, rfl, hzero⟩ := hbytes
    exact ⟨bs, hbs_len, by unfold BytesIn; rw [hbs_len]; exact hlb, hzero⟩
  · cases hload

theorem LZ4_write32_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_write32 write32Spec := by
  rintro m₀ args ⟨bDst, dst0, val⟩ ⟨rfl, hW0, hdBound⟩ hflat n
  dsimp only at hW0 hdBound
  step_entry LZ4_write32
  have hbDst_lt : bDst < m₀.nextblock :=
    (block_of_rangePerm hwf₀ hW0 (by omega)).2
  have hW_m : Mem.rangePerm m bDst dst0 (dst0 + 4) .Cur .Writable = true := by mem_fact
  -- Extract the 4 bytes of local parameter `value` at `(m₀.nextblock + 1, 0)`
  have hval_load : Mem.load .Mint32 m (m₀.nextblock + 1) 0 =
      some (.Vint (Wrd.repr 32 val)) := by
    obtain ⟨_, hslot⟩ := hL.frame.blk 1 (by decide)
    obtain ⟨chunk, hcm, hld⟩ := hslot (.Vint (Wrd.repr 32 val)) rfl
    have hce : chunk = .Mint32 := by
      dsimp only [decls, fn_LZ4_write32, T0, accessMode] at hcm
      cases hcm; rfl
    rwa [hce] at hld
  obtain ⟨bs, hbs_len, hbs_in, hbs_zero⟩ := bytesIn_of_store_u32 hval_load
  have hw_d : Mem.weakValidPointer m bDst dst0 = true :=
    weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega)
  have hw_s : Mem.weakValidPointer m (m₀.nextblock + 1) 0 = true :=
    weakValid_of_bytesIn hbs_in (by omega) (by rw [hbs_len]; omega) (by rw [hbs_len]; omega)
  have hne_blk : m₀.nextblock + 1 ≠ bDst := by bomega
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨bDst, dst0, m₀.nextblock + 1, 0, bs⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by rw [hbs_len]; step_val, hbs_in,
      by rw [hbs_len]; exact hW_m, hw_d, hw_s,
      Or.inl hne_blk, by rw [hbs_len]; omega, by rw [hbs_len]; omega⟩
  step_after ⟨rfl, -, hcopied, hmod⟩
  rw [hbs_len] at hmod
  step_link hmod
  csp_steps
  step_ret_void
  refine ⟨rfl, rfl, fun hv0 => ?_, by step_frame⟩
  rw [hbs_zero (by omega)] at hcopied
  exact hcopied

theorem LZ4_write32_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_write32 (write32Spec.full ge fdC_LZ4_write32) :=
  (LZ4_write32_body S hS hC).ok

/-! ## Pure arithmetic facts for `inc32Table`, `dec64Table`, and `periodicList` -/

/-- The 4 key invariants of `inc32table` and `dec64table` for all `1 ≤ k < 8`:
    1. `inc ≤ k` (so `srcPtr + inc ≤ dstPtr` and `srcPtr + inc` is inside `[src0, dst0]`).
    2. `4 ≤ k + 4 - inc` and `k ∣ (k + 4 - inc)` (disjoint + periodic 4-byte copy at `dst+4`).
    3. `0 ≤ (inc : Int) - dec` and `(inc : Int) - dec ≤ k` (so `srcPtr'' ∈ [src0, dst0]`).
    4. `8 ≤ k + 8 - ((inc : Int) - dec).toNat` and `k ∣ (k + 8 - ((inc : Int) - dec).toNat)`
       (disjoint + periodic 8-byte copy at `dst+8` and `LZ4_wildCopy8` at `dst+16`). -/
theorem inc32_dec64_props : ∀ k (hk1 : 1 ≤ k) (hk8 : k < 8),
    let inc := inc32Table[k]'(by simpa [inc32Table] using hk8)
    let dec := dec64Table[k]'(by simpa [dec64Table] using hk8)
    inc ≤ k ∧
    4 ≤ k + 4 - inc ∧
    k ∣ (k + 4 - inc) ∧
    0 ≤ (inc : Int) - dec ∧
    (inc : Int) - dec ≤ (k : Int) ∧
    8 ≤ k + 8 - ((inc : Int) - dec).toNat ∧
    k ∣ (k + 8 - ((inc : Int) - dec).toNat) := by
  intro k hk1 hk8
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [inc32Table, dec64Table]; try decide)

/-- Appending the single byte at index `i` of `periodicList pref (pref.length + i)` extends it
    to `periodicList pref (pref.length + (i + 1))`. -/
theorem periodicList_append_byte (pref : List UInt8) (hp : 0 < pref.length) (i : Nat) :
    periodicList pref (pref.length + i) ++
      [(periodicList pref (pref.length + i))[i]'(by rw [periodicList_length]; omega)] =
    periodicList pref (pref.length + (i + 1)) := by
  apply List.ext_getElem
  · simp [periodicList_length]; omega
  · intro j hj _
    by_cases hlt : j < pref.length + i
    · rw [List.getElem_append_left (by rw [periodicList_length]; exact hlt)]
      simp [periodicList]
    · have hjeq : j = pref.length + i := by
        simp only [List.length_append, periodicList_length, List.length_singleton] at hj
        omega
      subst hjeq
      rw [List.getElem_append_right (by rw [periodicList_length]; omega)]
      simp only [periodicList_length, Nat.sub_self, List.getElem_singleton]
      simp only [periodicList, List.getElem_map, List.getElem_range]
      have hmod : (pref.length + i) % pref.length = i % pref.length := by
        rw [Nat.add_comm, Nat.add_mod_right]
      rw [hmod]

/-- When `pref.length ∣ d` and `d ≤ total`, dropping the first `total - d` bytes of
    `periodicList pref total` and repeating with `copyMatchOut` extends `periodicList pref total`
    to `periodicList pref (total + m)`. -/
theorem periodicList_append_copyMatchOut_drop (pref : List UInt8) (_hp : 0 < pref.length)
    {total d m : Nat} (hdvd : pref.length ∣ d) (hdpos : 0 < d) (hdle : d ≤ total) :
    periodicList pref total ++ copyMatchOut ((periodicList pref total).drop (total - d)) m =
      periodicList pref (total + m) := by
  let p' := (periodicList pref total).drop (total - d)
  have hp'_len : p'.length = d := by simp [p', periodicList_length]; omega
  have hp'_pos : 0 < p'.length := by omega
  unfold copyMatchOut
  rw [copyMatchAcc_eq_periodic p' hp'_pos m]
  apply List.ext_getElem
  · simp [periodicList_length, hp'_len]; omega
  · intro i hi _
    by_cases hlt : i < total
    · rw [List.getElem_append_left (by rw [periodicList_length]; exact hlt)]
      simp [periodicList]
    · rw [List.getElem_append_right (by rw [periodicList_length]; omega)]
      simp only [List.getElem_drop, periodicList, List.getElem_map, List.getElem_range,
        List.length_map, List.length_range]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      have hidx_lt : (p'.length + (i - total)) % p'.length < p'.length := Nat.mod_lt _ hp'_pos
      have hplen_eq : (List.drop (total - d) (List.map (fun i => pref.getD (i % pref.length) 0) (List.range total))).length = p'.length := rfl
      rw [hplen_eq, List.getElem?_eq_getElem hidx_lt]
      simp only [Option.getD_some, p', List.getElem_drop, periodicList, List.getElem_map,
        List.getElem_range, List.getD_eq_getElem?_getD]
      congr 1
      rcases hdvd with ⟨q, hq⟩
      have hmod1 : (p'.length + (i - total)) % p'.length = (i - total) % d := by
        rw [hp'_len, Nat.add_comm, Nat.add_mod_right]
      have hmod2 : ((total - d) + (i - total) % d) % pref.length = i % pref.length := by
        have h1 : (total - d + (i - total) % d) % pref.length =
            (total - d + (i - total)) % pref.length := by
          have hd_mod : ((i - total) % d) % pref.length = (i - total) % pref.length := by
            rw [hq]; exact Nat.mod_mul_right_mod (i - total) pref.length q
          rw [Nat.add_mod, hd_mod, ← Nat.add_mod]
        rw [h1]
        have h2 : total - d + (i - total) + d = i := by omega
        calc (total - d + (i - total)) % pref.length
            = (total - d + (i - total) + pref.length * q) % pref.length := by
                rw [Nat.add_mul_mod_self_left]
          _ = i % pref.length := by rw [← hq, h2]
      have hidx_eq : (total - d + (((periodicList pref total).drop (total - d)).length + (i - total)) %
          ((periodicList pref total).drop (total - d)).length) % pref.length = i % pref.length := by
        change (total - d + (p'.length + (i - total)) % p'.length) % pref.length = i % pref.length
        rw [hmod1, hmod2]
      exact congrArg (pref[·]?) hidx_eq

/-- Appending an 8-byte periodic block `periodicList pref 8` when `pref.length ∣ 8` and
    `pref.length ∣ w` extends `periodicList pref w` to `periodicList pref (w + 8)`. -/
theorem periodicList_append_block8 (pref : List UInt8) (_hp : 0 < pref.length)
    {w : Nat} (_hd8 : pref.length ∣ 8) (hdw : pref.length ∣ w) :
    periodicList pref w ++ periodicList pref 8 = periodicList pref (w + 8) := by
  apply List.ext_getElem
  · simp [periodicList_length]
  · intro i hi _
    by_cases hlt : i < w
    · rw [List.getElem_append_left (by rw [periodicList_length]; exact hlt)]
      simp [periodicList]
    · rw [List.getElem_append_right (by rw [periodicList_length]; omega)]
      simp only [periodicList, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      rcases hdw with ⟨qw, hqw⟩
      have hmod : (i - w) % pref.length = i % pref.length := by
        have hiw : (i - w) + pref.length * qw = i := by omega
        have h := Nat.add_mul_mod_self_left (i - w) pref.length qw
        rw [hiw] at h
        exact h.symm
      rw [hmod]

/-- Helper for `periodicList` of length 8 when `pref.length = 1`: `List.replicate 8 pref[0]`. -/
theorem periodicList_8_of_len1 {pref : List UInt8} (h1 : pref.length = 1) :
    List.replicate 8 (pref[0]'(by omega)) = periodicList pref 8 := by
  apply List.ext_getElem
  · simp [periodicList_length]
  · intro i hi _
    simp only [List.getElem_replicate, periodicList, List.getElem_map, h1, Nat.mod_one]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < pref.length)]
    rfl

/-- Helper for `periodicList` of length 8 when `pref.length = 2`: `(pref ++ pref) ++ (pref ++ pref)`. -/
theorem periodicList_8_of_len2 {pref : List UInt8} (h2 : pref.length = 2) :
    (pref ++ pref) ++ (pref ++ pref) = periodicList pref 8 := by
  rcases pref with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at h2
  simp [periodicList, List.range, List.range.loop]

/-- Helper for `periodicList` of length 8 when `pref.length = 4`: `pref ++ pref`. -/
theorem periodicList_8_of_len4 {pref : List UInt8} (h4 : pref.length = 4) :
    pref ++ pref = periodicList pref 8 := by
  rcases pref with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h4
  simp [periodicList, List.range, List.range.loop]

/-! ## Helper for single byte store `dstPtr[i] = srcPtr[i]` -/

private theorem load_byte_of_bytesIn' {m : Mem} {b : Block} {base : Int} {bs : List UInt8}
    (h : BytesIn m b base bs) {i : Nat} (hi : i < bs.length) :
    Mem.load .Mint8unsigned m b (base + (i : Int)) =
      some (.Vint (Wrd.repr 32 (bs[i]'hi).toNat)) :=
  LibMem.load_byte_of_loadbytes h hi

private theorem bytesIn_store_byte_append {m m' : Mem} {b : Block} {base : Nat}
    {bs : List UInt8} {byte : UInt8}
    (hwf : Mem.Wf m) (hb : 1 ≤ b) (hBytes : BytesIn m b base bs)
    (hst : Mem.store .Mint8unsigned m b ((base + bs.length : Nat) : Int)
      (.Vint (Wrd.repr 32 byte.toNat)) = some m') :
    BytesIn m' b base (bs ++ [byte]) := by
  -- Preserve `bs` across the store at `base + bs.length`
  have hprev : BytesIn m' b base bs :=
    (link_store hb hst).bytesIn hwf hBytes fun i h1 h2 ⟨_, hlo, _⟩ => by omega
  -- Prove the new byte at `base + bs.length`
  have hnew : BytesIn m' b ((base : Int) + (bs.length : Int)) [byte] := by
    have h1 := LibMem.loadbytes_store hb hst
    have hoffs : ((base + bs.length : Nat) : Int) = (base : Int) + (bs.length : Int) := by omega
    rw [hoffs] at h1
    have henc : encodeVal .Mint8unsigned (.Vint (Wrd.repr 32 byte.toNat)) = [byteMv byte] := by
      simp only [encodeVal, injBytes, encodeInt, byteMv,
        LibMem.unsigned_repr (by omega : (0 : Int) ≤ byte.toNat)
          (by have := byte.toNat_lt; omega : (byte.toNat : Int) < 2 ^ 32)]
      rfl
    rw [henc] at h1
    simpa [BytesIn] using h1
  exact bytesIn_append hprev hnew

/-! ## Pointer arithmetic helpers for `srcPtr += (U32)u` and `srcPtr -= (int)d` -/

private theorem ptrofs_mul_one (x : Int) :
    Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.repr x) = Ptrofs.repr x := by
  simp only [Ptrofs.mul, Ptrofs.repr, mul_repr, Int.one_mul]

private theorem semAdd_T3_i32 (ce : CompositeEnv) {b : Block} {s : Int} {i : Nat}
    (hi : i < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce .Oadd (.Vptr b (Ptrofs.repr s)) T3 (.Vint (Wrd.repr 32 i)) T17 m =
      some (.Vptr b (Ptrofs.repr (s + (i : Int)))) := by
  unfold semBinaryOperation semAdd
  rw [show classifyAdd T3 T17 = AddCase.pi T2 .Signed from rfl]
  simp only [semAddPtrInt]
  rw [show sizeof ce T2 = 1 from rfl]
  have hpt : ptrofsOfInt .Signed (Wrd.repr 32 i) = Ptrofs.repr (i : Int) := by
    simp only [ptrofsOfInt, Ptrofs.ofInts, Ptrofs.repr]
    rw [LibMem.signed_repr32 (z := (i : Int)) (by omega) (by omega)]
  rw [hpt, ptrofs_mul_one]
  simp only [Ptrofs.add, Ptrofs.repr, add_repr]

private theorem semAdd_T3_u32 (ce : CompositeEnv) {b : Block} {s : Int} {u : Nat}
    (hu : u < 2 ^ 32) (m : Mem) :
    semBinaryOperation ce .Oadd (.Vptr b (Ptrofs.repr s)) T3 (.Vint (Wrd.repr 32 u)) T0 m =
      some (.Vptr b (Ptrofs.repr (s + (u : Int)))) := by
  unfold semBinaryOperation semAdd
  rw [show classifyAdd T3 T0 = AddCase.pi T2 .Unsigned from rfl]
  simp only [semAddPtrInt]
  rw [show sizeof ce T2 = 1 from rfl]
  have hpt : ptrofsOfInt .Unsigned (Wrd.repr 32 u) = Ptrofs.repr (u : Int) := by
    simp only [ptrofsOfInt, Ptrofs.ofIntu, Ptrofs.ofInt, Ptrofs.repr,
      LibMem.unsigned_repr (by omega : (0 : Int) ≤ u) (by omega : (u : Int) < 2 ^ 32)]
  rw [hpt, ptrofs_mul_one]
  simp only [Ptrofs.add, Ptrofs.repr, add_repr]

private theorem semSub_T3_i32 (ce : CompositeEnv) {b : Block} {s d : Int}
    (hd : -2 ^ 31 ≤ d ∧ d < 2 ^ 31) (m : Mem) :
    semBinaryOperation ce .Osub (.Vptr b (Ptrofs.repr s)) T3 (.Vint (Wrd.repr 32 d)) T17 m =
      some (.Vptr b (Ptrofs.repr (s - d))) := by
  unfold semBinaryOperation semSub
  rw [show classifySub T3 T17 = SubCase.pi T2 .Signed from rfl]
  simp only []
  rw [show sizeof ce T2 = 1 from rfl]
  have hpt : ptrofsOfInt .Signed (Wrd.repr 32 d) = Ptrofs.repr d := by
    simp only [ptrofsOfInt, Ptrofs.ofInts, Ptrofs.repr]
    rw [LibMem.signed_repr32 (z := d) (by omega) (by omega)]
  rw [hpt, ptrofs_mul_one]
  simp only [Ptrofs.sub, Ptrofs.repr, sub_repr]

/-! ## `LZ4_memcpy_using_offset_base` -/

/-- Exact number of bytes written by `LZ4_memcpy_using_offset_base(dst, src, dstEnd, offset)`. -/
def baseWrittenLen (dst dstEnd : Nat) : Nat :=
  if dst + 16 < dstEnd then 16 + wildCopyLen 8 (dst + 16) dstEnd else 16

theorem baseWrittenLen_ge16 (dst dstEnd : Nat) : 16 ≤ baseWrittenLen dst dstEnd := by
  unfold baseWrittenLen; split <;> omega

theorem baseWrittenLen_covers (dst dstEnd : Nat) : dstEnd ≤ dst + baseWrittenLen dst dstEnd := by
  unfold baseWrittenLen
  split
  · rename_i hlt
    have hge := wildCopyLen_ge (K := 8) (dst := dst + 16) (dstEnd := dstEnd) (by omega)
    unfold wildCopyLen
    simp only [hlt, ite_true]
    have hdiv : dstEnd - (dst + 16) ≤ 8 * ((dstEnd - (dst + 16) + 8 - 1) / 8) := by
      have := Nat.div_add_mod (dstEnd - (dst + 16) + 7) 8
      have := Nat.mod_lt (dstEnd - (dst + 16) + 7) (by omega : 0 < 8)
      omega
    omega
  · omega

/-- Arguments for `LZ4_memcpy_using_offset_base` and `LZ4_memcpy_using_offset`. -/
structure MemcpyOffsetArgs where
  b : Block
  dst : Nat
  src : Nat
  dstEnd : Nat
  offset : Nat
  pref : List UInt8

/-- Specification of `LZ4_memcpy_using_offset_base(dstPtr, srcPtr, dstEnd, offset)`. -/
def memcpyUsingOffsetBaseSpec : WP.Spec where
  X := MemcpyOffsetArgs
  Pre := fun m args x =>
    args = [.Vptr x.b (Ptrofs.repr x.dst), .Vptr x.b (Ptrofs.repr x.src),
      .Vptr x.b (Ptrofs.repr x.dstEnd), .Vlong (Wrd.repr 64 x.offset)] ∧
    Lz4Consts m ∧
    x.b ≠ inc32table_blk ∧ x.b ≠ dec64table_blk ∧ x.b ≠ rvl_error_blk ∧
    0 < x.offset ∧
    x.src + x.offset = x.dst ∧
    x.pref.length = x.offset ∧
    BytesIn m x.b x.src x.pref ∧
    Mem.rangePerm m x.b x.dst (x.dst + baseWrittenLen x.dst x.dstEnd) .Cur .Writable = true ∧
    Mem.weakValidPointer m x.b x.dstEnd = true ∧
    x.dst + baseWrittenLen x.dst x.dstEnd < 2 ^ 64 ∧
    x.dstEnd < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
    BytesIn m' x.b x.dst (copyMatchOut x.pref (baseWrittenLen x.dst x.dstEnd)) ∧
    Modif (rng x.b x.dst (x.dst + baseWrittenLen x.dst x.dstEnd)) m m'

/-- Helper: execute `dstPtr[i] = srcPtr[i]` at step `i ∈ {0, 1, 2, 3}` during `offset < 8`. -/
private theorem step_byte_copy_periodic {c : Ctx} {Q : Trace → Val → Mem → Prop}
    {f : Function} {e : CEnv} {k : Cont} {n : Nat} {m : Mem}
    {b bDstVar bSrcVar : Block} {dst0 src0 offset i : Nat} {pref : List UInt8}
    {vDstId vSrcId : Ident}
    (hwf : Mem.Wf m)
    (hb : 1 ≤ b)
    (heDst : e.get vDstId = some (bDstVar, T3))
    (heSrc : e.get vSrcId = some (bSrcVar, T3))
    (hlDst : Mem.load .Mptr m bDstVar 0 = some (.Vptr b (Ptrofs.repr dst0)))
    (hlSrc : Mem.load .Mptr m bSrcVar 0 = some (.Vptr b (Ptrofs.repr src0)))
    (hsrc_dst : src0 + offset = dst0)
    (hplen : pref.length = offset)
    (hppos : 0 < offset)
    (hBytes : BytesIn m b src0 (periodicList pref (offset + i)))
    (hW : Mem.rangePerm m b dst0 (dst0 + 4) .Cur .Writable = true)
    (hi : i < 4)
    (hdBound : dst0 + 4 < 2 ^ 64)
    (hcont : ∀ m',
      Mem.store .Mint8unsigned m b ((dst0 + i : Nat) : Int)
        (.Vint (Wrd.repr 32
          ((periodicList pref (offset + i))[i]'(by rw [periodicList_length]; omega)).toNat)) =
        some m' →
      BytesIn m' b src0 (periodicList pref (offset + (i + 1))) →
      Wp c Q n E0 (.ExprState f
        (.Eval (.Vint (Wrd.repr 32
          ((periodicList pref (offset + i))[i]'(by rw [periodicList_length]; omega)).toNat)) T2)
        k e m')) :
    Wp c Q n E0 (.ExprState f
      (.Eassign
        (.Ederef (.Ebinop .Oadd (.Evalof (.Evar vDstId T3) T3) (.Eval (.Vint (Wrd.repr 32 i)) T17) T3) T2)
        (.Evalof (.Ederef (.Ebinop .Oadd (.Evalof (.Evar vSrcId T3) T3) (.Eval (.Vint (Wrd.repr 32 i)) T17) T3) T2) T2)
        T2)
      k e m) := by
  let byte := (periodicList pref (offset + i))[i]'(by rw [periodicList_length]; omega)
  have hload_src : Mem.load .Mint8unsigned m b ((src0 + i : Nat) : Int) =
      some (.Vint (Wrd.repr 32 byte.toNat)) := by
    have h := load_byte_of_bytesIn' hBytes (i := i) (by rw [periodicList_length]; omega)
    have hoff : (src0 : Int) + (i : Int) = ((src0 + i : Nat) : Int) := by omega
    rwa [hoff] at h
  have hst_ex : ∃ m', Mem.store .Mint8unsigned m b ((dst0 + i : Nat) : Int)
      (.Vint (Wrd.repr 32 byte.toNat)) = some m' := by
    have hva : Mem.validAccess m .Mint8unsigned b ((dst0 + i : Nat) : Int) .Writable = true := by
      unfold Mem.validAccess
      refine Bool.and_eq_true_iff.2 ⟨?_, by simp [MemoryChunk.align, zdivides, zmod]⟩
      exact rangePerm_sub hW (by omega) (by simp [MemoryChunk.size]; omega)
    unfold Mem.store
    simp only [hva, ite_true]
    exact ⟨_, rfl⟩
  obtain ⟨m', hst⟩ := hst_ex
  have hadd_dst : semBinaryOperation c.ge.genvCenv .Oadd (.Vptr b (Ptrofs.repr dst0)) T3
      (.Vint (Wrd.repr 32 i)) T17 m = some (.Vptr b (Ptrofs.repr ((dst0 + i : Nat) : Int))) := by
    have h := semAdd_T3_i32 c.ge.genvCenv (b := b) (s := dst0) (i := i) (by omega) m
    have hoff : (dst0 : Int) + (i : Int) = ((dst0 + i : Nat) : Int) := by omega
    rwa [hoff] at h
  have hadd_src : semBinaryOperation c.ge.genvCenv .Oadd (.Vptr b (Ptrofs.repr src0)) T3
      (.Vint (Wrd.repr 32 i)) T17 m = some (.Vptr b (Ptrofs.repr ((src0 + i : Nat) : Int))) := by
    have h := semAdd_T3_i32 c.ge.genvCenv (b := b) (s := src0) (i := i) (by omega) m
    have hoff : (src0 : Int) + (i : Int) = ((src0 + i : Nat) : Int) := by omega
    rwa [hoff] at h
  have hlv_dst : Cstrategy.EvalSimpleLvalue c.ge e m
      (.Ederef (.Ebinop .Oadd (.Evalof (.Evar vDstId T3) T3) (.Eval (.Vint (Wrd.repr 32 i)) T17) T3) T2)
      b (Ptrofs.repr ((dst0 + i : Nat) : Int)) .Full :=
    lv_deref (ty := T2) (ev_binop (ty := T3)
      (ev_load (ty := T3) (.esl_var_local vDstId T3 bDstVar heDst) rfl rfl rfl
        (by simp only [Mem.loadv, show Ptrofs.zero.unsigned = 0 from rfl]; exact hlDst))
      (.esr_val _ _) hadd_dst)
  have hrv_src : Cstrategy.EvalSimpleRvalue c.ge e m
      (.Evalof (.Ederef (.Ebinop .Oadd (.Evalof (.Evar vSrcId T3) T3) (.Eval (.Vint (Wrd.repr 32 i)) T17) T3) T2) T2)
      (.Vint (Wrd.repr 32 byte.toNat)) :=
    ev_load (ty := T2)
      (lv_deref (ty := T2) (ev_binop (ty := T3)
        (ev_load (ty := T3) (.esl_var_local vSrcId T3 bSrcVar heSrc) rfl rfl rfl
          (by simp only [Mem.loadv, show Ptrofs.zero.unsigned = 0 from rfl]; exact hlSrc))
        (.esr_val _ _) hadd_src))
      rfl rfl rfl
      (by
        simp only [Mem.loadv, ptrofs_unsigned_repr (⟨by omega, by omega⟩ : UR 64 ((src0 + i : Nat) : Int))]
        exact hload_src)
  have hcast : semCast (.Vint (Wrd.repr 32 byte.toNat)) T2 T2 m =
      some (.Vint (Wrd.repr 32 byte.toNat)) := by
    simp only [semCast, classifyCast, T2, castIntInt]
    congr 2
    have hlt := byte.toNat_lt
    unfold Wrd.zeroExt
    simp only [show ¬((8 : Int) ≤ 0) by decide, ite_false]
    rw [LibMem.unsigned_repr (by omega : (0 : Int) ≤ byte.toNat) (by omega : (byte.toNat : Int) < 2 ^ 32)]
    have hz : zmod (byte.toNat : Int) (twoPowerNat (Int.toNat 8)) = (byte.toNat : Int) := by
      have h256 : twoPowerNat (Int.toNat 8) = 256 := rfl
      rw [h256]
      unfold zmod
      have hlt256 : (byte.toNat : Int) < 256 := Int.ofNat_lt.2 hlt
      exact Int.fmod_eq_of_lt (Int.natCast_nonneg _) hlt256
    rw [hz]
  have hassign : AssignLoc c.ge T2 m b (Ptrofs.repr ((dst0 + i : Nat) : Int)) .Full
      (.Vint (Wrd.repr 32 byte.toNat)) E0 m' (.Vint (Wrd.repr 32 byte.toNat)) :=
    .assign_loc_value (.Vint (Wrd.repr 32 byte.toNat)) .Mint8unsigned m' rfl rfl
      (by
        simp only [Mem.storev, ptrofs_unsigned_repr (⟨by omega, by omega⟩ : UR 64 ((dst0 + i : Nat) : Int))]
        exact hst)
  have hBytes' : BytesIn m' b src0 (periodicList pref (offset + (i + 1))) := by
    have hst' : Mem.store .Mint8unsigned m b
        ((src0 + (periodicList pref (offset + i)).length : Nat) : Int)
        (.Vint (Wrd.repr 32 byte.toNat)) = some m' := by
      have : src0 + (periodicList pref (offset + i)).length = dst0 + i := by
        rw [periodicList_length]; omega
      rwa [this]
    have happ := bytesIn_store_byte_append hwf hb hBytes hst'
    have heq := periodicList_append_byte pref (by omega) i
    have hfull : periodicList pref (offset + i) ++ [byte] =
        periodicList pref (offset + (i + 1)) := by
      have h1 : periodicList pref (pref.length + i) = periodicList pref (offset + i) := by
        rw [hplen]
      have h2 : periodicList pref (pref.length + (i + 1)) = periodicList pref (offset + (i + 1)) := by
        rw [hplen]
      have hbyte_eq :
          (periodicList pref (pref.length + i))[i]'(by rw [periodicList_length]; omega) = byte := by
        simp [byte, hplen]
      rw [← h1, ← h2, ← hbyte_eq]
      exact heq
    rwa [hfull] at happ
  exact wp_assign_at (C := id) rfl hlv_dst hrv_src hcast hassign rfl rfl (hcont m' hst hBytes')

private theorem loc_load_T3 {ge : CGenv} {f : Function} {e : CEnv} {m₀ m : Mem} {W : Mem.LocPred}
    {vs : List (Option Val)} (hL : Loc ge f e m₀ W m vs) (j : Nat) (hj : j < (decls f).length)
    (hty : (decls f)[j].2 = T3) {v : Val} (hv : vs[j]'(hL.frame.len ▸ hj) = some v) :
    Mem.load .Mptr m (m₀.nextblock + j) 0 = some v := by
  obtain ⟨_, hslot⟩ := hL.frame.blk j hj
  obtain ⟨chunk, hcm, hld⟩ := hslot v (by rw [List.getElem?_eq_getElem (hL.frame.len ▸ hj), hv])
  have hce : chunk = .Mptr := by
    rw [hty] at hcm
    dsimp only [T3, accessMode] at hcm
    cases hcm; rfl
  rwa [hce] at hld

private theorem rangePerm_of_lblock {m : Mem} {b : Block} {sz : Int}
    (h : LBlock m b sz) : Mem.rangePerm m b 0 sz .Cur .Writable = true :=
  (rangePerm_iff m b .Cur .Writable 0 sz).2 fun o h1 h2 =>
    perm_of_freeable (h.perm o h1 h2)

private theorem consts_of_loc {ge : CGenv} {f : Function} {e : CEnv} {m₀ m : Mem}
    {b : Block} {lo hi : Int} {vs : List (Option Val)}
    (hL : Loc ge f e m₀ (rng b lo hi) m vs) (hC : Lz4Consts m₀)
    (hbInc : b ≠ inc32table_blk) (hbDec : b ≠ dec64table_blk) (hbRvl : b ≠ rvl_error_blk) :
    Lz4Consts m := by
  obtain ⟨hInc_lt, hDec_lt, hRvl_lt⟩ := hC.blocks hL.wf₀
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · exact load_unchanged hL.fr (by simp [Mem.validBlock]; bomega)
      (fun _ _ _ => ⟨hInc_lt, fun ⟨hEq, _, _⟩ => hbInc hEq.symm⟩) (hC.inc32 i hi)
  · exact load_unchanged hL.fr (by simp [Mem.validBlock]; bomega)
      (fun _ _ _ => ⟨hDec_lt, fun ⟨hEq, _, _⟩ => hbDec hEq.symm⟩) (hC.dec64 i hi)
  · exact load_unchanged hL.fr (by simp [Mem.validBlock]; bomega)
      (fun _ _ _ => ⟨hRvl_lt, fun ⟨hEq, _, _⟩ => hbRvl hEq.symm⟩) hC.rvlErr

private theorem periodicList_self_here (pref : List UInt8) :
    periodicList pref pref.length = pref := by
  apply List.ext_getElem
  · simp [periodicList_length]
  · intro i hi _
    simp only [periodicList, List.getElem_map, List.getElem_range]
    have hi' : i < pref.length := by simpa [periodicList_length] using hi
    rw [Nat.mod_eq_of_lt hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    rfl

theorem LZ4_memcpy_using_offset_base_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_memcpy_using_offset_base memcpyUsingOffsetBaseSpec := by
  rintro m₀ args ⟨b, dst0, src0, dstEnd, offset, pref⟩
    ⟨rfl, hConsts0, hbInc, hbDec, hbRvl, hoffPos, hsrcDst, hplen, hPref0, hW0, hwEnd0, hdBound, hendBound⟩
    hflat n
  dsimp only at hConsts0 hbInc hbDec hbRvl hoffPos hsrcDst hplen hPref0 hW0 hwEnd0 hdBound hendBound
  let totalLen := baseWrittenLen dst0 dstEnd
  have htotal_ge16 : 16 ≤ totalLen := baseWrittenLen_ge16 dst0 dstEnd
  have hppos : 0 < pref.length := by omega
  have hb_pos : 1 ≤ b := (block_of_bytesIn hflat.1 hPref0 (by omega)).1
  step_entry LZ4_memcpy_using_offset_base
  -- Establish `BytesIn m b src0 (periodicList pref offset)` and `Lz4Consts m`
  have hBytes0 : BytesIn m b src0 (periodicList pref offset) := by
    have hm : BytesIn m b src0 pref := by mem_fact
    have heq : periodicList pref offset = pref := by rw [← hplen]; exact periodicList_self_here pref
    rwa [heq]
  -- Shared post-branch continuation after writing first 8 bytes:
  -- `srcPtr` is now `src0 + sShift` with `dist = (offset + 8) - sShift`,
  -- `8 ≤ dist`, `offset ∣ dist`, `sShift ≤ offset`, `dstPtr = dst0` (before `dstPtr += 8`).
  have htail :
      ∀ (m : Mem) (sShift : Nat),
        sShift ≤ offset →
        8 ≤ offset + 8 - sShift →
        offset ∣ (offset + 8 - sShift) →
        BytesIn m b src0 (periodicList pref (offset + 8)) →
        Loc ge fn_LZ4_memcpy_using_offset_base e m₀ (rng b dst0 (dst0 + totalLen)) m
          [some (.Vptr b (Ptrofs.repr dst0)),
           some (.Vptr b (Ptrofs.repr ((src0 + sShift : Nat) : Int))),
           some (.Vptr b (Ptrofs.repr dstEnd)),
           some (.Vlong (Wrd.repr 64 offset))] →
        PermsGe (fun _ _ => True) m₀ m →
        Mem.Wf m →
        m₀.nextblock + 3 < m.nextblock →
        Wp (ctx S hS) (memcpyUsingOffsetBaseSpec.Post ⟨b, dst0, src0, dstEnd, offset, pref⟩
            [.Vptr b (Ptrofs.repr dst0), .Vptr b (Ptrofs.repr src0),
             .Vptr b (Ptrofs.repr dstEnd), .Vlong (Wrd.repr 64 offset)] m₀)
          n E0
          (.ExprState fn_LZ4_memcpy_using_offset_base
            (.Eassignop .Oadd (.Evar 98210535181 T3) (.Eval (.Vint (Wrd.repr 32 8)) T17) T3 T3)
            (.Kdo (.Kseq
              (.Ssequence
                (.Sdo (.Ecall (.Evalof (.Evar 105649365910 T25) T25)
                  (.Econs (.Evalof (.Evar 98210535181 T3) T3)
                    (.Econs (.Evalof (.Evar 98210465500 T3) T3)
                      (.Econs (.Eval (.Vint (Wrd.repr 32 8)) T17) .Enil))) T13))
                (.Sifthenelse
                  (.Ebinop .Ogt (.Evalof (.Evar 83074602765 T3) T3)
                    (.Ebinop .Oadd (.Evalof (.Evar 98210535181 T3) T3)
                      (.Eval (.Vint (Wrd.repr 32 8)) T17) T3) T17)
                  (.Sdo (.Ecall (.Evalof (.Evar 342548410098505062305647 T32) T32)
                    (.Econs (.Ebinop .Oadd (.Evalof (.Evar 98210535181 T3) T3)
                        (.Eval (.Vint (Wrd.repr 32 8)) T17) T3)
                      (.Econs (.Ebinop .Oadd (.Evalof (.Evar 98210465500 T3) T3)
                          (.Eval (.Vint (Wrd.repr 32 8)) T17) T3)
                        (.Econs (.Evalof (.Evar 83074602765 T3) T3) .Enil))) T12))
                  .Sskip))
              .Kstop)) e m) := by
    intro m sShift hsle hdist8 hdvd hBytes8 hL hK hwf hnext
    -- `dstPtr += 8;`
    step_assignop
    -- `LZ4_memcpy(dstPtr, srcPtr, 8);` -> writes bytes `[dst0 + 8, dst0 + 16)`
    have hW_m : Mem.rangePerm m b dst0 (dst0 + totalLen) .Cur .Writable = true := by mem_fact
    let chunk8 := ((periodicList pref (offset + 8)).drop sShift).take 8
    have hc8_len : chunk8.length = 8 := by
      simp [chunk8, List.length_take, List.length_drop, periodicList_length]; omega
    have hc8_in : BytesIn m b ((src0 + sShift : Nat) : Int) chunk8 := by
      have hw := bytesIn_window hBytes8 sShift 8 (by rw [periodicList_length]; omega)
      have hoff : (src0 : Int) + (sShift : Int) = ((src0 + sShift : Nat) : Int) := by omega
      rwa [hoff] at hw
    have hW8 : Mem.rangePerm m b ((dst0 + 8 : Nat) : Int)
        (((dst0 + 8 : Nat) : Int) + chunk8.length) .Cur .Writable = true :=
      rangePerm_sub hW_m (by omega) (by rw [hc8_len]; omega)
    have hw_d8 : Mem.weakValidPointer m b ((dst0 + 8 : Nat) : Int) = true :=
      weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega)
    have hw_s8 : Mem.weakValidPointer m b ((src0 + sShift : Nat) : Int) = true :=
      weakValid_of_bytesIn hBytes8 (by omega) (by rw [periodicList_length]; omega)
        (by rw [periodicList_length]; omega)
    csp_steps
    csp_call (memcpy_ok S hC)
    refine ⟨⟨b, dst0 + 8, b, src0 + sShift, chunk8⟩, ?_, ?_⟩
    · spec_open
      refine ⟨by rw [hc8_len]; step_val, hc8_in, hW8, hw_d8, hw_s8,
        Or.inr (Or.inl (by rw [hc8_len]; omega)),
        by rw [hc8_len]; omega, by rw [hc8_len]; omega⟩
    step_after ⟨rfl, -, hcopied8, hmod8⟩
    rw [hc8_len] at hmod8
    have hprev8 : BytesIn m' b src0 (periodicList pref (offset + 8)) :=
      hmod8.bytesIn hwf hBytes8 fun i h1 h2 ⟨_, hlo, _⟩ => by
        rw [periodicList_length] at h2; omega
    step_link hmod8
    have hBytes16 : BytesIn m b src0 (periodicList pref (offset + 16)) := by
      have happ := bytesIn_append hprev8 (by
        rw [periodicList_length]
        have : (src0 : Int) + ((offset + 8 : Nat) : Int) = ((dst0 + 8 : Nat) : Int) := by omega
        rw [this]
        exact hcopied8)
      have heq := periodicList_append_slice pref (total := offset + 8)
        (avail := offset + 8 - sShift) (m := 8) (by rwa [hplen]) (by omega) hdist8
      have hdrop : offset + 8 - (offset + 8 - sShift) = sShift := by omega
      have hsum : offset + 8 + 8 = offset + 16 := by omega
      rw [hdrop, hsum] at heq
      rwa [heq] at happ
    -- `if (dstEnd > dstPtr + 8)`
    have hL_norm :
        Loc ge fn_LZ4_memcpy_using_offset_base e m₀ (rng b dst0 (dst0 + totalLen)) m
          [some (.Vptr b (Ptrofs.repr ((dst0 + 8 : Nat) : Int))),
           some (.Vptr b (Ptrofs.repr ((src0 + sShift : Nat) : Int))),
           some (.Vptr b (Ptrofs.repr dstEnd)),
           some (.Vlong (Wrd.repr 64 offset))] := by
      loc_weaken
    replace hL := hL_norm
    csp_steps
    have hW_m2 : Mem.rangePerm m b dst0 (dst0 + totalLen) .Cur .Writable = true := by mem_fact
    have hw_d16 : Mem.weakValidPointer m b ((dst0 + 16 : Nat) : Int) = true :=
      weakValid_of_rangePerm_le hW_m2 (by omega) (by omega) (by omega)
    have hw_end : Mem.weakValidPointer m b dstEnd = true := weakValid_of_permsGe hK hwEnd0
    have hadd_d16 : semBinaryOperation ge.genvCenv .Oadd
        (.Vptr b (Ptrofs.repr ((dst0 + 8 : Nat) : Int))) T3 (.Vint (Wrd.repr 32 8)) T17 m =
        some (.Vptr b (Ptrofs.repr ((dst0 + 16 : Nat) : Int))) := by
      have h := semAdd_T3_i32 ge.genvCenv (b := b)
        (s := ((dst0 + 8 : Nat) : Int)) (i := 8) (by omega) m
      have hoff : ((dst0 + 8 : Nat) : Int) + ((8 : Nat) : Int) = ((dst0 + 16 : Nat) : Int) := by omega
      rwa [hoff] at h
    have hGt := semGt_T3 ge.genvCenv (m := m) (b := b)
      (x := (dstEnd : Int)) (y := ((dst0 + 16 : Nat) : Int))
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_end hw_d16
    have hev_gt : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Ogt (.Evalof (.Evar 83074602765 T3) T3)
          (.Ebinop .Oadd (.Evalof (.Evar 98210535181 T3) T3)
            (.Eval (.Vint (Wrd.repr 32 8)) T17) T3) T17)
        (Val.ofBool (decide (((dst0 + 16 : Nat) : Int) < (dstEnd : Int)))) :=
      ev_binop (ty := T17)
        (ev_loc hL (x := 83074602765) (by decide) rfl rfl rfl rfl rfl)
        (ev_binop (ty := T3)
          (ev_loc hL (x := 98210535181) (by decide) rfl rfl rfl rfl rfl)
          (.esr_val _ _) hadd_d16)
        hGt
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_gt) ?_
    have hbv_gt : boolVal (Val.ofBool (decide (((dst0 + 16 : Nat) : Int) < (dstEnd : Int)))) T17 m =
        some (decide (((dst0 + 16 : Nat) : Int) < (dstEnd : Int))) := by
      cases decide (((dst0 + 16 : Nat) : Int) < (dstEnd : Int)) <;> rfl
    refine wp_val_if hbv_gt (fun hgt_b => ?_) (fun hgt_b => ?_)
    · have hgt : ((dst0 + 16 : Nat) : Int) < (dstEnd : Int) := of_decide_eq_true hgt_b
      have htot_eq : totalLen = 16 + wildCopyLen 8 (dst0 + 16) dstEnd := by
        simp only [totalLen, baseWrittenLen, show dst0 + 16 < dstEnd by omega, ite_true]
      let dist := offset + 8 - sShift
      let pref' := (periodicList pref (offset + 16)).drop (offset + 16 - dist)
      have hp'_len : pref'.length = dist := by
        simp [pref', periodicList_length]; omega
      have hpref'_in : BytesIn m b ((src0 + (sShift + 8) : Nat) : Int) pref' := by
        have hw := bytesIn_window hBytes16 (sShift + 8) dist (by rw [periodicList_length]; omega)
        have hdrop_eq : offset + 16 - dist = sShift + 8 := by omega
        have htake_eq : ((periodicList pref (offset + 16)).drop (sShift + 8)).take dist = pref' := by
          rw [← hdrop_eq]
          exact List.take_of_length_le (by simp [periodicList_length]; omega)
        rw [htake_eq] at hw
        have hoff : (src0 : Int) + ((sShift + 8 : Nat) : Int) =
            ((src0 + (sShift + 8) : Nat) : Int) := by omega
        rwa [hoff] at hw
      have hW_wc : Mem.rangePerm m b ((dst0 + 16 : Nat) : Int)
          (((dst0 + 16 : Nat) : Int) + wildCopyLen 8 (dst0 + 16) dstEnd) .Cur .Writable = true :=
        rangePerm_sub hW_m2 (by omega) (by omega)
      csp_steps
      csp_call (LZ4_wildCopy8_overlap_ok S hS hC)
      refine ⟨⟨b, dst0 + 16, src0 + (sShift + 8), dstEnd, pref'⟩, ?_, ?_⟩
      · spec_open
        refine ⟨by step_val, by omega, by rw [hp'_len]; omega, hpref'_in, hW_wc, hw_end,
          by omega, by omega⟩
      step_after ⟨rfl, -, hwc_bytes, hmod_wc⟩
      have hprev16 : BytesIn m' b src0 (periodicList pref (offset + 16)) :=
        hmod_wc.bytesIn hwf hBytes16 fun i h1 h2 ⟨_, hlo, _⟩ => by
          rw [periodicList_length] at h2; omega
      step_link hmod_wc
      have hBytesFull : BytesIn m b src0 (periodicList pref (offset + totalLen)) := by
        have happ := bytesIn_append hprev16 (by
          rw [periodicList_length]
          have : (src0 : Int) + ((offset + 16 : Nat) : Int) = ((dst0 + 16 : Nat) : Int) := by omega
          rw [this]
          exact hwc_bytes)
        have heq := periodicList_append_copyMatchOut_drop pref hppos
          (total := offset + 16) (d := dist) (m := wildCopyLen 8 (dst0 + 16) dstEnd)
          (by rwa [hplen]) (by omega) (by omega)
        have hsum : offset + 16 + wildCopyLen 8 (dst0 + 16) dstEnd = offset + totalLen := by omega
        rw [heq, hsum] at happ
        exact happ
      csp_steps
      step_ret_void
      refine ⟨rfl, rfl, ?_, by step_frame⟩
      have hwin := bytesIn_window hBytesFull offset totalLen (by rw [periodicList_length]; omega)
      have hoff : (src0 : Int) + (offset : Int) = (dst0 : Int) := by omega
      rw [hoff] at hwin
      unfold copyMatchOut
      rw [copyMatchAcc_eq_periodic pref hppos totalLen]
      have htake : ((periodicList pref (offset + totalLen)).drop offset).take totalLen =
          (periodicList pref (pref.length + totalLen)).drop pref.length := by
        rw [← hplen]; exact List.take_of_length_le (by simp [periodicList_length])
      rwa [htake] at hwin
    · have hgt : ¬(((dst0 + 16 : Nat) : Int) < (dstEnd : Int)) := of_decide_eq_false hgt_b
      -- `dstEnd ≤ dst0 + 16`: done, `totalLen = 16`
      have htot_eq : totalLen = 16 := by
        simp only [totalLen, baseWrittenLen, show ¬(dst0 + 16 < dstEnd) by omega, ite_false]
      csp_steps
      step_ret_void
      refine ⟨rfl, rfl, ?_, by step_frame⟩
      change BytesIn m b dst0 (copyMatchOut pref totalLen)
      rw [htot_eq]
      have hwin := bytesIn_window hBytes16 offset 16 (by rw [periodicList_length]; omega)
      have hoff : (src0 : Int) + (offset : Int) = (dst0 : Int) := by omega
      rw [hoff] at hwin
      unfold copyMatchOut
      rw [copyMatchAcc_eq_periodic pref hppos 16]
      have htake : ((periodicList pref (offset + 16)).drop offset).take 16 =
          (periodicList pref (pref.length + 16)).drop pref.length := by
        rw [← hplen]; exact List.take_of_length_le (by simp [periodicList_length])
      rwa [htake] at hwin
  -- Main branch: skip `((void)0)` from `assert(...)`, then `if (unlikely(offset < 8))`
  csp_steps
  refine step_void_zero ?_
  have hNe0 := semNe_ofBool_zero ge.genvCenv (decide ((offset : Int) < 8)) m
  csp_steps
  step_if hlt8
  · -- Branch `offset < 8`: `1 ≤ offset < 8`
    have hoff_lt8 : offset < 8 := by omega
    obtain ⟨hinc_le, hdist1_ge4, hdvd1, hsh_ge0, hsh_le, hdist2_ge8, hdvd2⟩ :=
      inc32_dec64_props offset hoffPos hoff_lt8
    let inc := inc32Table[offset]'(by simpa [inc32Table] using hoff_lt8)
    let dec := dec64Table[offset]'(by simpa [dec64Table] using hoff_lt8)
    -- `LZ4_write32(dstPtr, 0);`
    have hW_m : Mem.rangePerm m b dst0 (dst0 + totalLen) .Cur .Writable = true := by mem_fact
    csp_steps
    csp_call (LZ4_write32_ok S hS hC)
    refine ⟨⟨b, dst0, 0⟩, ?_, ?_⟩
    · spec_open
      exact ⟨by step_val, rangePerm_sub hW_m (by omega) (by omega), by omega⟩
    step_after ⟨rfl, -, _, hmod_w32⟩
    have hBytes_after_w32 : BytesIn m' b src0 (periodicList pref (offset + 0)) := by
      have h := hmod_w32.bytesIn hwf hBytes0 fun i h1 h2 ⟨_, hlo, _⟩ => by
        rw [periodicList_length] at h2; omega
      simpa using h
    step_link hmod_w32
    -- 4 single-byte copies: `dstPtr[0..3] = srcPtr[0..3]`
    have hW4_0 : Mem.rangePerm m b dst0 (dst0 + 4) .Cur .Writable = true :=
      rangePerm_sub (by mem_fact) (by omega) (by omega)
    csp_steps
    refine step_byte_copy_periodic (i := 0) hwf hb_pos (hL.env (j := 0) (by decide)) (hL.env (j := 1) (by decide))
      (loc_load_T3 hL 0 (by decide) rfl rfl)
      (loc_load_T3 hL 1 (by decide) rfl rfl)
      hsrcDst hplen hoffPos hBytes_after_w32 hW4_0 (by decide) (by omega) fun m' hst0 hBytes1 => ?_
    have hlink0 := link_store hb_pos hst0
    step_link hlink0
    have hW4_1 : Mem.rangePerm m b dst0 (dst0 + 4) .Cur .Writable = true :=
      rangePerm_sub (by mem_fact) (by omega) (by omega)
    csp_steps
    refine step_byte_copy_periodic (i := 1) hwf hb_pos (hL.env (j := 0) (by decide)) (hL.env (j := 1) (by decide))
      (loc_load_T3 hL 0 (by decide) rfl rfl)
      (loc_load_T3 hL 1 (by decide) rfl rfl)
      hsrcDst hplen hoffPos hBytes1 hW4_1 (by decide) (by omega) fun m' hst1 hBytes2 => ?_
    have hlink1 := link_store hb_pos hst1
    step_link hlink1
    have hW4_2 : Mem.rangePerm m b dst0 (dst0 + 4) .Cur .Writable = true :=
      rangePerm_sub (by mem_fact) (by omega) (by omega)
    csp_steps
    refine step_byte_copy_periodic (i := 2) hwf hb_pos (hL.env (j := 0) (by decide)) (hL.env (j := 1) (by decide))
      (loc_load_T3 hL 0 (by decide) rfl rfl)
      (loc_load_T3 hL 1 (by decide) rfl rfl)
      hsrcDst hplen hoffPos hBytes2 hW4_2 (by decide) (by omega) fun m' hst2 hBytes3 => ?_
    have hlink2 := link_store hb_pos hst2
    step_link hlink2
    have hW4_3 : Mem.rangePerm m b dst0 (dst0 + 4) .Cur .Writable = true :=
      rangePerm_sub (by mem_fact) (by omega) (by omega)
    csp_steps
    refine step_byte_copy_periodic (i := 3) hwf hb_pos (hL.env (j := 0) (by decide)) (hL.env (j := 1) (by decide))
      (loc_load_T3 hL 0 (by decide) rfl rfl)
      (loc_load_T3 hL 1 (by decide) rfl rfl)
      hsrcDst hplen hoffPos hBytes3 hW4_3 (by decide) (by omega) fun m' hst3 hBytes4 => ?_
    have hlink3 := link_store hb_pos hst3
    step_link hlink3
    -- `srcPtr += inc32table[offset];`
    have hL_w4 :
        Loc ge fn_LZ4_memcpy_using_offset_base e m₀ (rng b dst0 (dst0 + totalLen)) m
          [some (.Vptr b (Ptrofs.repr dst0)),
           some (.Vptr b (Ptrofs.repr src0)),
           some (.Vptr b (Ptrofs.repr dstEnd)),
           some (.Vlong (Wrd.repr 64 offset))] := by
      loc_weaken
    replace hL := hL_w4
    have hConsts_m : Lz4Consts m := consts_of_loc hL hConsts0 hbInc hbDec hbRvl
    have hinc_le' : inc ≤ offset := hinc_le
    have hload_inc : Mem.load .Mint32 m inc32table_blk (4 * (offset : Int)) =
        some (.Vint (Wrd.repr 32 inc)) := by
      simpa using hConsts_m.inc32 offset (by simpa [inc32Table] using hoff_lt8)
    have hload_inc_v : Mem.loadv .Mint32 m (.Vptr inc32table_blk (Ptrofs.repr (4 * (offset : Int)))) =
        some (.Vint (Wrd.repr 32 inc)) := by
      simp only [Mem.loadv, ptrofs_unsigned_repr (⟨by omega, by omega⟩ : UR 64 (4 * (offset : Int)))]
      exact hload_inc
    have hadd_inc : semBinaryOperation ge.genvCenv .Oadd
        (.Vptr b (Ptrofs.repr src0)) T3 (.Vint (Wrd.repr 32 inc)) T0 m =
        some (.Vptr b (Ptrofs.repr ((src0 + inc : Nat) : Int))) := by
      have h := semAdd_T3_u32 ge.genvCenv (b := b) (s := src0) (u := inc) (by omega) m
      have hoff : (src0 : Int) + (inc : Int) = ((src0 + inc : Nat) : Int) := by omega
      rwa [hoff] at h
    csp_steps
    step_assignop
    -- `LZ4_memcpy(dstPtr + 4, srcPtr, 4);`
    have hW_m4 : Mem.rangePerm m b dst0 (dst0 + totalLen) .Cur .Writable = true := by mem_fact
    let chunk4 := ((periodicList pref (offset + 4)).drop inc).take 4
    have hc4_len : chunk4.length = 4 := by
      simp [chunk4, List.length_take, List.length_drop, periodicList_length]; omega
    have hc4_in : BytesIn m b ((src0 + inc : Nat) : Int) chunk4 := by
      have hw := bytesIn_window hBytes4 inc 4 (by rw [periodicList_length]; omega)
      have hoff : (src0 : Int) + (inc : Int) = ((src0 + inc : Nat) : Int) := by omega
      rwa [hoff] at hw
    have hW4 : Mem.rangePerm m b ((dst0 + 4 : Nat) : Int)
        (((dst0 + 4 : Nat) : Int) + chunk4.length) .Cur .Writable = true :=
      rangePerm_sub hW_m4 (by omega) (by rw [hc4_len]; omega)
    have hw_d4 : Mem.weakValidPointer m b ((dst0 + 4 : Nat) : Int) = true :=
      weakValid_of_rangePerm_le hW_m4 (by omega) (by omega) (by omega)
    have hw_s4 : Mem.weakValidPointer m b ((src0 + inc : Nat) : Int) = true :=
      weakValid_of_bytesIn hBytes4 (by omega) (by rw [periodicList_length]; omega)
        (by rw [periodicList_length]; omega)
    csp_steps
    csp_call (memcpy_ok S hC)
    refine ⟨⟨b, dst0 + 4, b, src0 + inc, chunk4⟩, ?_, ?_⟩
    · spec_open
      refine ⟨by rw [hc4_len]; step_val, hc4_in, hW4, hw_d4, hw_s4,
        Or.inr (Or.inl (by rw [hc4_len]; omega)),
        by rw [hc4_len]; omega, by rw [hc4_len]; omega⟩
    step_after ⟨rfl, -, hcopied4, hmod4⟩
    rw [hc4_len] at hmod4
    have hprev4 : BytesIn m' b src0 (periodicList pref (offset + 4)) :=
      hmod4.bytesIn hwf hBytes4 fun i h1 h2 ⟨_, hlo, _⟩ => by
        rw [periodicList_length] at h2; omega
    step_link hmod4
    have hBytes8 : BytesIn m b src0 (periodicList pref (offset + 8)) := by
      have happ := bytesIn_append hprev4 (by
        rw [periodicList_length]
        have : (src0 : Int) + ((offset + 4 : Nat) : Int) = ((dst0 + 4 : Nat) : Int) := by omega
        rw [this]
        exact hcopied4)
      have heq := periodicList_append_slice pref (total := offset + 4)
        (avail := offset + 4 - inc) (m := 4) (by rwa [hplen]) (by omega) hdist1_ge4
      have hdrop : offset + 4 - (offset + 4 - inc) = inc := by omega
      have hsum : offset + 4 + 4 = offset + 8 := by omega
      rw [hdrop, hsum] at heq
      rwa [heq] at happ
    -- `srcPtr -= dec64table[offset];`
    have hL_w8 :
        Loc ge fn_LZ4_memcpy_using_offset_base e m₀ (rng b dst0 (dst0 + totalLen)) m
          [some (.Vptr b (Ptrofs.repr dst0)),
           some (.Vptr b (Ptrofs.repr ((src0 + inc : Nat) : Int))),
           some (.Vptr b (Ptrofs.repr dstEnd)),
           some (.Vlong (Wrd.repr 64 offset))] := by
      loc_weaken
    replace hL := hL_w8
    have hConsts_m2 : Lz4Consts m := consts_of_loc hL hConsts0 hbInc hbDec hbRvl
    have hload_dec : Mem.load .Mint32 m dec64table_blk (4 * (offset : Int)) =
        some (.Vint (Wrd.repr 32 dec)) := by
      simpa using hConsts_m2.dec64 offset (by simpa [dec64Table] using hoff_lt8)
    have hload_dec_v : Mem.loadv .Mint32 m (.Vptr dec64table_blk (Ptrofs.repr (4 * (offset : Int)))) =
        some (.Vint (Wrd.repr 32 dec)) := by
      simp only [Mem.loadv, ptrofs_unsigned_repr (⟨by omega, by omega⟩ : UR 64 (4 * (offset : Int)))]
      exact hload_dec
    have hdec_range : -2 ^ 31 ≤ dec ∧ dec < 2 ^ 31 := by
      have hcases : offset = 1 ∨ offset = 2 ∨ offset = 3 ∨ offset = 4 ∨
          offset = 5 ∨ offset = 6 ∨ offset = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [dec, dec64Table]
    let sShift := ((inc : Int) - dec).toNat
    have hsub_dec : semBinaryOperation ge.genvCenv .Osub
        (.Vptr b (Ptrofs.repr ((src0 + inc : Nat) : Int))) T3 (.Vint (Wrd.repr 32 dec)) T17 m =
        some (.Vptr b (Ptrofs.repr ((src0 + sShift : Nat) : Int))) := by
      have h := semSub_T3_i32 ge.genvCenv (b := b) (s := ((src0 + inc : Nat) : Int))
        (d := dec) hdec_range m
      have hoff : ((src0 + inc : Nat) : Int) - dec = ((src0 + sShift : Nat) : Int) := by
        simp only [sShift]; omega
      rwa [hoff] at h
    csp_steps
    step_assignop
    csp_steps
    exact htail m sShift (by simp only [sShift]; omega) hdist2_ge8 hdvd2 hBytes8
      (by loc_weaken) (by pk_weaken) hwf hnext
  · -- Branch `offset ≥ 8`: `LZ4_memcpy(dstPtr, srcPtr, 8); srcPtr += 8;`
    have hoff_ge8 : 8 ≤ offset := by omega
    have hW_m : Mem.rangePerm m b dst0 (dst0 + totalLen) .Cur .Writable = true := by mem_fact
    let chunk8 := (periodicList pref offset).take 8
    have hc8_len : chunk8.length = 8 := by simp [chunk8, periodicList_length]; omega
    have hc8_in : BytesIn m b src0 chunk8 := by
      simpa [chunk8] using bytesIn_window hBytes0 0 8 (by rw [periodicList_length]; omega)
    have hW8 : Mem.rangePerm m b dst0 (dst0 + chunk8.length) .Cur .Writable = true :=
      rangePerm_sub hW_m (by omega) (by rw [hc8_len]; omega)
    have hw_d : Mem.weakValidPointer m b dst0 = true :=
      weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega)
    have hw_s : Mem.weakValidPointer m b src0 = true :=
      weakValid_of_bytesIn hBytes0 (by omega) (by rw [periodicList_length]; omega)
        (by rw [periodicList_length]; omega)
    csp_steps
    csp_call (memcpy_ok S hC)
    refine ⟨⟨b, dst0, b, src0, chunk8⟩, ?_, ?_⟩
    · spec_open
      refine ⟨by rw [hc8_len]; step_val, hc8_in, hW8, hw_d, hw_s,
        Or.inr (Or.inl (by rw [hc8_len]; omega)),
        by rw [hc8_len]; omega, by rw [hc8_len]; omega⟩
    step_after ⟨rfl, -, hcopied8, hmod8⟩
    rw [hc8_len] at hmod8
    have hprev : BytesIn m' b src0 (periodicList pref offset) :=
      hmod8.bytesIn hwf hBytes0 fun i h1 h2 ⟨_, hlo, _⟩ => by
        rw [periodicList_length] at h2; omega
    step_link hmod8
    have hBytes8 : BytesIn m b src0 (periodicList pref (offset + 8)) := by
      have happ := bytesIn_append hprev (by
        rw [periodicList_length]
        have : (src0 : Int) + (offset : Int) = (dst0 : Int) := by omega
        rw [this]
        exact hcopied8)
      have heq := periodicList_append_slice pref (total := offset)
        (avail := offset) (m := 8) (by rw [hplen]; exact ⟨1, by omega⟩) (by omega) hoff_ge8
      have hdrop : offset - offset = 0 := by omega
      rw [hdrop, List.drop_zero] at heq
      have hchunk : (periodicList pref offset).take 8 = chunk8 := rfl
      rw [hchunk] at heq
      rwa [heq] at happ
    csp_steps
    step_assignop
    csp_steps
    exact htail m 8 hoff_ge8 (by omega) ⟨1, by omega⟩ hBytes8
      (by loc_weaken) (by pk_weaken) hwf hnext

theorem LZ4_memcpy_using_offset_base_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_memcpy_using_offset_base
      (memcpyUsingOffsetBaseSpec.full ge fdC_LZ4_memcpy_using_offset_base) :=
  (LZ4_memcpy_using_offset_base_body S hS hC).ok

/-! ## `LZ4_memcpy_using_offset` -/

/-- Exact number of bytes written by `LZ4_memcpy_using_offset(dst, src, dstEnd, offset)`. -/
def memcpyUsingOffsetLen (offset dst dstEnd : Nat) : Nat :=
  if offset = 1 ∨ offset = 2 ∨ offset = 4 then wildCopyLen 8 dst dstEnd
  else baseWrittenLen dst dstEnd

theorem memcpyUsingOffsetLen_le_base (offset dst dstEnd : Nat) :
    memcpyUsingOffsetLen offset dst dstEnd ≤ baseWrittenLen dst dstEnd := by
  unfold memcpyUsingOffsetLen baseWrittenLen
  split
  · split
    · rename_i hlt
      unfold wildCopyLen
      have hlt0 : dst < dstEnd := by omega
      simp only [hlt0, hlt, ite_true]
      have : (dstEnd - dst + 7) / 8 = 2 + (dstEnd - (dst + 16) + 7) / 8 := by omega
      omega
    · rename_i hle
      unfold wildCopyLen
      split <;> omega
  · exact Nat.le_refl _

theorem memcpyUsingOffsetLen_covers (offset dst dstEnd : Nat) :
    dstEnd ≤ dst + memcpyUsingOffsetLen offset dst dstEnd := by
  unfold memcpyUsingOffsetLen
  split
  · unfold wildCopyLen
    split
    · rename_i hlt
      have := Nat.div_add_mod (dstEnd - dst + 7) 8
      have := Nat.mod_lt (dstEnd - dst + 7) (by omega : 0 < 8)
      omega
    · omega
  · exact baseWrittenLen_covers dst dstEnd

/-- Specification of `LZ4_memcpy_using_offset(dstPtr, srcPtr, dstEnd, offset)`. -/
def memcpyUsingOffsetSpec : WP.Spec where
  X := MemcpyOffsetArgs
  Pre := fun m args x =>
    args = [.Vptr x.b (Ptrofs.repr x.dst), .Vptr x.b (Ptrofs.repr x.src),
      .Vptr x.b (Ptrofs.repr x.dstEnd), .Vlong (Wrd.repr 64 x.offset)] ∧
    Lz4Consts m ∧
    x.b ≠ inc32table_blk ∧ x.b ≠ dec64table_blk ∧ x.b ≠ rvl_error_blk ∧
    0 < x.offset ∧
    x.src + x.offset = x.dst ∧
    x.pref.length = x.offset ∧
    BytesIn m x.b x.src x.pref ∧
    Mem.rangePerm m x.b x.dst (x.dst + memcpyUsingOffsetLen x.offset x.dst x.dstEnd) .Cur .Writable = true ∧
    Mem.weakValidPointer m x.b x.dstEnd = true ∧
    x.dst + memcpyUsingOffsetLen x.offset x.dst x.dstEnd < 2 ^ 64 ∧
    x.dstEnd < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
    BytesIn m' x.b x.dst (copyMatchOut x.pref (memcpyUsingOffsetLen x.offset x.dst x.dstEnd)) ∧
    Modif (rng x.b x.dst (x.dst + memcpyUsingOffsetLen x.offset x.dst x.dstEnd)) m m'

private theorem loc_drop_fresh {ge : CGenv} {f : Function} {e : CEnv} {m₀ m : Mem}
    {W W' : Mem.LocPred} {vs : List (Option Val)}
    (hL : Loc ge f e m₀ W m vs)
    (hsub : ∀ b o, b < m₀.nextblock → W b o → W' b o) :
    Loc ge f e m₀ W' m vs := by
  refine ⟨hL.frame, ?_, hL.wf₀, hL.next, hL.ent⟩
  exact Mem.unchangedOn_mono hL.fr fun b o h _ => ⟨h.1, fun hw => h.2 (hsub b o h.1 hw)⟩

theorem LZ4_memcpy_using_offset_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_memcpy_using_offset memcpyUsingOffsetSpec := by
  rintro m₀ args ⟨b, dst0, src0, dstEnd, offset, pref⟩
    ⟨rfl, hConsts0, hbInc, hbDec, hbRvl, hoffPos, hsrcDst, hplen, hPref0, hW0, hwEnd0, hdBound, hendBound⟩
    hflat n
  dsimp only at hConsts0 hbInc hbDec hbRvl hoffPos hsrcDst hplen hPref0 hW0 hwEnd0 hdBound hendBound
  have hb_lt : b < m₀.nextblock := (block_of_bytesIn hflat.1 hPref0 (by omega)).2
  have hppos : 0 < pref.length := by omega
  step_entry LZ4_memcpy_using_offset
  -- Block of local array `BYTE v[8]` (variable 95, at index 4 of `decls`)
  let bv : Block := m₀.nextblock + 4
  have hbv_ne : bv ≠ b := by dsimp [bv]; bomega
  have hW_v0 : Mem.rangePerm m bv 0 8 .Cur .Writable = true := by
    have hlb : LBlock m bv (sizeof ge.genvCenv T33) := (hL.frame.blk 4 (by decide)).1
    have hsz : sizeof ge.genvCenv T33 = 8 := rfl
    rw [hsz] at hlb
    exact rangePerm_of_lblock hlb
  -- Shared continuation after `case 1`, `case 2`, or `case 4` populates `v[0..7] = periodicList pref 8`:
  have hafter_switch :
      ∀ (m : Mem),
        (offset = 1 ∨ offset = 2 ∨ offset = 4) →
        BytesIn m bv 0 (periodicList pref 8) →
        Loc ge fn_LZ4_memcpy_using_offset e m₀
          (rng b dst0 (dst0 + memcpyUsingOffsetLen offset dst0 dstEnd)) m
          [some (.Vptr b (Ptrofs.repr dst0)),
           some (.Vptr b (Ptrofs.repr src0)),
           some (.Vptr b (Ptrofs.repr dstEnd)),
           some (.Vlong (Wrd.repr 64 offset)),
           none] →
        PermsGe (fun _ _ => True) m₀ m →
        Mem.Wf m →
        m₀.nextblock + 4 < m.nextblock →
        Wp (ctx S hS) (memcpyUsingOffsetSpec.Post ⟨b, dst0, src0, dstEnd, offset, pref⟩
            [.Vptr b (Ptrofs.repr dst0), .Vptr b (Ptrofs.repr src0),
             .Vptr b (Ptrofs.repr dstEnd), .Vlong (Wrd.repr 64 offset)] m₀)
          n E0
          (.ExprState fn_LZ4_memcpy_using_offset
            (.Ecall (.Evalof (.Evar 105649365910 T25) T25)
              (.Econs (.Evalof (.Evar 98210535181 T3) T3)
                (.Econs (.Evalof (.Evar 95 T33) T33)
                  (.Econs (.Eval (.Vint (Wrd.repr 32 8)) T17) .Enil))) T13)
            (.Kdo (.Kseq
              (.Ssequence
                (.Sdo (.Eassignop .Oadd (.Evar 98210535181 T3) (.Eval (.Vint (Wrd.repr 32 8)) T17) T3 T3))
                (.Swhile (.Ebinop .Olt (.Evalof (.Evar 98210535181 T3) T3)
                    (.Evalof (.Evar 83074602765 T3) T3) T17)
                  (.Ssequence
                    (.Sdo (.Ecall (.Evalof (.Evar 105649365910 T25) T25)
                      (.Econs (.Evalof (.Evar 98210535181 T3) T3)
                        (.Econs (.Evalof (.Evar 95 T33) T33)
                          (.Econs (.Eval (.Vint (Wrd.repr 32 8)) T17) .Enil))) T13))
                    (.Sdo (.Eassignop .Oadd (.Evar 98210535181 T3)
                      (.Eval (.Vint (Wrd.repr 32 8)) T17) T3 T3)))))
              .Kstop)) e m) := by
    intro m h124 hv8 hL hK hwf hnext
    have hlen_wc : memcpyUsingOffsetLen offset dst0 dstEnd = wildCopyLen 8 dst0 dstEnd := by
      simp only [memcpyUsingOffsetLen, h124, ite_true]
    have hK8 : 0 < (8 : Nat) := by omega
    have htot_ge8 : 8 ≤ wildCopyLen 8 dst0 dstEnd := wildCopyLen_ge hK8
    have hdvd8 : pref.length ∣ 8 := by
      rw [hplen]
      rcases h124 with rfl | rfl | rfl <;> decide
    -- First `LZ4_memcpy(dstPtr, v, 8); dstPtr += 8;`
    have hW_m : Mem.rangePerm m b dst0 (dst0 + wildCopyLen 8 dst0 dstEnd) .Cur .Writable = true := by
      rw [← hlen_wc]; mem_fact
    have hW8 : Mem.rangePerm m b dst0 (dst0 + (periodicList pref 8).length) .Cur .Writable = true :=
      rangePerm_sub hW_m (by omega) (by rw [periodicList_length]; omega)
    have hw_d : Mem.weakValidPointer m b dst0 = true :=
      weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega)
    have hw_v : Mem.weakValidPointer m bv 0 = true :=
      weakValid_of_bytesIn hv8 (by omega) (by rw [periodicList_length]; omega)
        (by rw [periodicList_length]; omega)
    csp_call (memcpy_ok S hC)
    refine ⟨⟨b, dst0, bv, 0, periodicList pref 8⟩, ?_, ?_⟩
    · spec_open
      have hidx95 : idx fn_LZ4_memcpy_using_offset 95 = 4 := rfl
      refine ⟨by rw [periodicList_length]; dsimp [bv]; rw [hidx95]; step_val, hv8, hW8, hw_d, hw_v,
        Or.inl hbv_ne, by rw [periodicList_length]; omega, by rw [periodicList_length]; omega⟩
    step_after ⟨rfl, -, hcopied0, hmod0⟩
    rw [periodicList_length] at hmod0
    have hv8' : BytesIn m' bv 0 (periodicList pref 8) :=
      hmod0.bytesIn hwf hv8 fun i h1 h2 ⟨hbEq, _, _⟩ => hbv_ne hbEq
    step_link hmod0
    csp_steps
    step_assignop
    csp_steps
    -- `while (dstPtr < dstEnd) { LZ4_memcpy(dstPtr, v, 8); dstPtr += 8; }`
    let I : Trace → Mem → Prop := fun t m =>
      t = E0 ∧
      ∃ (w : Nat),
        8 ∣ w ∧ 0 < w ∧ w ≤ wildCopyLen 8 dst0 dstEnd ∧
        BytesIn m bv 0 (periodicList pref 8) ∧
        BytesIn m b dst0 (periodicList pref w) ∧
        Loc ge fn_LZ4_memcpy_using_offset e m₀
          (rng b dst0 (dst0 + memcpyUsingOffsetLen offset dst0 dstEnd)) m
          [some (.Vptr b (Ptrofs.repr ((dst0 + w : Nat) : Int))),
           some (.Vptr b (Ptrofs.repr src0)),
           some (.Vptr b (Ptrofs.repr dstEnd)),
           some (.Vlong (Wrd.repr 64 offset)),
           none] ∧
        PermsGe (fun _ _ => True) m₀ m ∧
        Mem.Wf m ∧
        m₀.nextblock + 4 < m.nextblock
    have hI0 : I E0 m :=
      ⟨rfl, 8, ⟨1, rfl⟩, by omega, htot_ge8, hv8', hcopied0,
        by loc_weaken, by pk_weaken, hwf, hnext⟩
    refine wp_while_inv I hI0 ?_
    rintro N hN ih _ m ⟨rfl, w, hdvd_w, hwpos, hwle, hv_m, hDone, hL, hK, hwf, hnext⟩ j hj
    have hW_cur : Mem.rangePerm m b dst0 (dst0 + wildCopyLen 8 dst0 dstEnd) .Cur .Writable = true := by
      rw [← hlen_wc]; mem_fact
    have hw_cur : Mem.weakValidPointer m b ((dst0 + w : Nat) : Int) = true :=
      weakValid_of_rangePerm_le hW_cur (by omega) (by omega) (by omega)
    have hw_end : Mem.weakValidPointer m b dstEnd = true := weakValid_of_permsGe hK hwEnd0
    have hLt := semLt_T3 ge.genvCenv (m := m) (b := b)
      (x := ((dst0 + w : Nat) : Int)) (y := (dstEnd : Int))
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_cur hw_end
    csp_steps
    step_if hlt
    · -- `dst0 + w < dstEnd`: copy another 8 bytes from `v`
      have hw8 : w + 8 ≤ wildCopyLen 8 dst0 dstEnd := wildCopyLen_step hK8 hdvd_w (by omega)
      have hW_step : Mem.rangePerm m b ((dst0 + w : Nat) : Int)
          (((dst0 + w : Nat) : Int) + (periodicList pref 8).length) .Cur .Writable = true :=
        rangePerm_sub hW_cur (by omega) (by rw [periodicList_length]; omega)
      have hw_vcur : Mem.weakValidPointer m bv 0 = true :=
        weakValid_of_bytesIn hv_m (by omega) (by rw [periodicList_length]; omega)
          (by rw [periodicList_length]; omega)
      csp_steps
      csp_call (memcpy_ok S hC)
      refine ⟨⟨b, dst0 + w, bv, 0, periodicList pref 8⟩, ?_, ?_⟩
      · spec_open
        refine ⟨by rw [periodicList_length]; step_val, hv_m, hW_step, hw_cur, hw_vcur,
          Or.inl hbv_ne, by rw [periodicList_length]; omega, by rw [periodicList_length]; omega⟩
      step_after ⟨rfl, -, hcopied, hmod⟩
      rw [periodicList_length] at hmod
      have hv_next : BytesIn m' bv 0 (periodicList pref 8) :=
        hmod.bytesIn hwf hv_m fun i h1 h2 ⟨hbEq, _, _⟩ => hbv_ne hbEq
      have hprev : BytesIn m' b dst0 (periodicList pref w) :=
        hmod.bytesIn hwf hDone fun i h1 h2 ⟨_, hlo, _⟩ => by
          rw [periodicList_length] at h2; omega
      step_link hmod
      have hDone' : BytesIn m b dst0 (periodicList pref (w + 8)) := by
        have happ := bytesIn_append hprev (by
          rw [periodicList_length]
          have : (dst0 : Int) + (w : Int) = ((dst0 + w : Nat) : Int) := by omega
          rw [this]
          exact hcopied)
        have hdvd_pw : pref.length ∣ w := Nat.dvd_trans hdvd8 hdvd_w
        rwa [periodicList_append_block8 pref hppos hdvd8 hdvd_pw] at happ
      csp_steps
      step_assignop
      csp_steps
      have hdvd_w' : 8 ∣ (w + 8) := by rcases hdvd_w with ⟨q, rfl⟩; exact ⟨q + 1, by omega⟩
      exact ih _ _ ⟨rfl, w + 8, hdvd_w', by omega, hw8, hv_next, hDone',
        by loc_weaken, by pk_weaken, hwf, hnext⟩ j hj
    · -- `dstEnd ≤ dst0 + w`: loop done, `w = wildCopyLen 8 dst0 dstEnd`
      have hfull : w = wildCopyLen 8 dst0 dstEnd :=
        wildCopyLen_stop hK8 hdvd_w hwpos hwle (by omega)
      csp_steps
      step_ret_void
      refine ⟨rfl, rfl, ?_, by step_frame⟩
      rw [hlen_wc, ← hfull]
      -- `copyMatchOut pref w = periodicList pref w` because `pref.length ∣ w`? No,
      -- `copyMatchOut pref w = (periodicList pref (pref.length + w)).drop pref.length = periodicList pref w`!
      unfold copyMatchOut
      rw [copyMatchAcc_eq_periodic pref hppos w]
      have hdrop : (periodicList pref (pref.length + w)).drop pref.length = periodicList pref w := by
        apply List.ext_getElem
        · simp [periodicList_length]
        · intro i hi _
          simp only [List.getElem_drop, periodicList, List.getElem_map, List.getElem_range]
          have hmod : (pref.length + i) % pref.length = i % pref.length := by
            rw [Nat.add_comm, Nat.add_mod_right]
          rw [hmod]
      rwa [hdrop]
  -- Skip `((void)0)` from `assert(...)`, then evaluate `switch (offset)`
  csp_steps
  refine step_void_zero ?_
  csp_steps
  refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
    (hev := ev_loc hL (x := 100100273112) (by decide) rfl rfl rfl rfl rfl) ?_
  -- `semSwitchArg (.Vlong (Wrd.repr 64 offset)) T8 = some (offset : Int)`
  have hsw : semSwitchArg (.Vlong (Wrd.repr 64 offset)) T8 = some (offset : Int) := by
    unfold semSwitchArg
    simp only [T8, LibMem.unsigned_repr (by omega : (0 : Int) ≤ offset)
      (by omega : (offset : Int) < 2 ^ 64)]
  refine wp_val_switch hsw ?_
  by_cases h1 : offset = 1
  · -- `case 1`: `memset(v, *srcPtr, 8); break;`
    subst h1
    simp only [selectSwitch]
    have hPref_m : BytesIn m b src0 pref := by mem_fact
    have hload0 : Mem.load .Mint8unsigned m b src0 =
        some (.Vint (Wrd.repr 32 (pref[0]'(by omega)).toNat)) := by
      simpa using load_byte_of_bytesIn' hPref_m (i := 0) (by omega)
    have hload0_v : Mem.loadv .Mint8unsigned m (.Vptr b (Ptrofs.repr src0)) =
        some (.Vint (Wrd.repr 32 (pref[0]'(by omega)).toNat)) := by
      simp only [Mem.loadv, ptrofs_unsigned_repr (⟨by omega, by omega⟩ : UR 64 src0)]
      exact hload0
    have hw_v : Mem.weakValidPointer m bv 0 = true :=
      weakValid_of_rangePerm_le hW_v0 (by omega) (by omega) (by omega)
    csp_steps
    csp_call (memset_ok S hC)
    refine ⟨⟨bv, 0, pref[0]'(by omega), 8⟩, ?_, ?_⟩
    · spec_open
      exact ⟨by dsimp [bv, idx, decls, fn_LZ4_memcpy_using_offset]; step_val, hW_v0, hw_v, by omega⟩
    step_after ⟨rfl, -, hset, hmod⟩
    step_link hmod
    have hv8 : BytesIn m bv 0 (periodicList pref 8) := by
      rwa [periodicList_8_of_len1 hplen] at hset
    csp_steps
    have hL_clean := loc_drop_fresh (W' := rng b dst0 (dst0 + memcpyUsingOffsetLen 1 dst0 dstEnd))
      hL fun b' o hlt hw => by
      rcases hw with hfalse | ⟨hEq, _, _⟩
      · exact False.elim hfalse
      · dsimp [bv] at hEq; exfalso; bomega
    exact hafter_switch m (Or.inl rfl) hv8 hL_clean (by pk_weaken) hwf hnext
  · by_cases h2 : offset = 2
    · -- `case 2`: `memcpy(v, src, 2); memcpy(&v[2], src, 2); memcpy(&v[4], v, 4); break;`
      subst h2
      simp only [selectSwitch]
      have hPref_m : BytesIn m b src0 pref := by mem_fact
      have hw_v0 : Mem.weakValidPointer m bv 0 = true :=
        weakValid_of_rangePerm_le hW_v0 (by omega) (by omega) (by omega)
      have hw_s0 : Mem.weakValidPointer m b src0 = true :=
        weakValid_of_bytesIn hPref_m (by omega) (by omega) (by omega)
      -- 1) `memcpy(v, src, 2)`
      csp_steps
      csp_call (memcpy_ok S hC)
      refine ⟨⟨bv, 0, b, src0, pref⟩, ?_, ?_⟩
      · spec_open
        exact ⟨by rw [hplen]; dsimp [bv, idx, decls, fn_LZ4_memcpy_using_offset]; step_val, hPref_m,
          rangePerm_sub hW_v0 (by omega) (by rw [hplen]; omega),
          hw_v0, hw_s0, Or.inl hbv_ne.symm, by rw [hplen]; omega, by rw [hplen]; omega⟩
      step_after ⟨rfl, -, hv02, hmod1⟩
      rw [hplen] at hmod1
      step_link hmod1
      -- 2) `memcpy(&v[2], src, 2)`
      have hPref_m2 : BytesIn m b src0 pref := by mem_fact
      have hW_v2 : Mem.rangePerm m bv 0 8 .Cur .Writable = true := by
        have hlb : LBlock m bv (sizeof ge.genvCenv T33) := (hL.frame.blk 4 (by decide)).1
        have hsz : sizeof ge.genvCenv T33 = 8 := rfl
        rw [hsz] at hlb
        exact rangePerm_of_lblock hlb
      have hw_v2 : Mem.weakValidPointer m bv 2 = true :=
        weakValid_of_rangePerm_le hW_v2 (by omega) (by omega) (by omega)
      have hw_s2 : Mem.weakValidPointer m b src0 = true :=
        weakValid_of_bytesIn hPref_m2 (by omega) (by omega) (by omega)
      csp_steps
      csp_call (memcpy_ok S hC)
      refine ⟨⟨bv, 2, b, src0, pref⟩, ?_, ?_⟩
      · spec_open
        exact ⟨by rw [hplen]; dsimp [bv, idx, decls, fn_LZ4_memcpy_using_offset]; step_val, hPref_m2,
          rangePerm_sub hW_v2 (by omega) (by rw [hplen]; omega),
          hw_v2, hw_s2, Or.inl hbv_ne.symm, by rw [hplen]; omega, by rw [hplen]; omega⟩
      step_after ⟨rfl, -, hv24, hmod2⟩
      rw [hplen] at hmod2
      have hv02' : BytesIn m' bv 0 pref :=
        hmod2.bytesIn hwf hv02 fun i h1 h2 ⟨_, hlo, _⟩ => by omega
      step_link hmod2
      have hv04 : BytesIn m bv 0 (pref ++ pref) := by
        have happ := bytesIn_append hv02' (by simpa [hplen] using hv24)
        exact happ
      -- 3) `memcpy(&v[4], v, 4)`
      have hW_v3 : Mem.rangePerm m bv 0 8 .Cur .Writable = true := by
        have hlb : LBlock m bv (sizeof ge.genvCenv T33) := (hL.frame.blk 4 (by decide)).1
        have hsz : sizeof ge.genvCenv T33 = 8 := rfl
        rw [hsz] at hlb
        exact rangePerm_of_lblock hlb
      have hw_v4 : Mem.weakValidPointer m bv 4 = true :=
        weakValid_of_rangePerm_le hW_v3 (by omega) (by omega) (by omega)
      have hw_v0' : Mem.weakValidPointer m bv 0 = true :=
        weakValid_of_bytesIn hv04 (by omega) (by simp [hplen]) (by simp [hplen])
      csp_steps
      csp_call (memcpy_ok S hC)
      refine ⟨⟨bv, 4, bv, 0, pref ++ pref⟩, ?_, ?_⟩
      · spec_open
        have hidx95 : idx fn_LZ4_memcpy_using_offset 95 = 4 := rfl
        have hlen4 : (pref ++ pref).length = 4 := by simp [hplen]
        exact ⟨by rw [hlen4]; dsimp [bv]; rw [hidx95]; step_val, hv04,
          rangePerm_sub hW_v3 (by omega) (by simp [hplen]),
          hw_v4, hw_v0', Or.inr (Or.inl (by simp [hplen])),
          by simp [hplen], by simp [hplen]⟩
      step_after ⟨rfl, -, hv48, hmod3⟩
      have hpp_len : (pref ++ pref).length = 4 := by simp [hplen]
      rw [hpp_len] at hmod3
      have hv04' : BytesIn m' bv 0 (pref ++ pref) :=
        hmod3.bytesIn hwf hv04 fun i h1 h2 ⟨_, hlo, _⟩ => by omega
      step_link hmod3
      have hv8 : BytesIn m bv 0 (periodicList pref 8) := by
        have happ := bytesIn_append hv04' (by simpa [hpp_len] using hv48)
        rwa [periodicList_8_of_len2 hplen] at happ
      csp_steps
      have hL_clean := loc_drop_fresh (W' := rng b dst0 (dst0 + memcpyUsingOffsetLen 2 dst0 dstEnd))
        hL fun b' o hlt hw => by
        rcases hw with ((hfalse | ⟨hEq, _, _⟩) | ⟨hEq, _, _⟩) | ⟨hEq, _, _⟩
        · exact False.elim hfalse
        · dsimp [bv] at hEq; exfalso; bomega
        · dsimp [bv] at hEq; exfalso; bomega
        · dsimp [bv] at hEq; exfalso; bomega
      exact hafter_switch m (Or.inr (Or.inl rfl)) hv8 hL_clean (by pk_weaken) hwf hnext
    · by_cases h4 : offset = 4
      · -- `case 4`: `memcpy(v, src, 4); memcpy(&v[4], src, 4); break;`
        subst h4
        simp only [selectSwitch]
        have hPref_m : BytesIn m b src0 pref := by mem_fact
        have hw_v0 : Mem.weakValidPointer m bv 0 = true :=
          weakValid_of_rangePerm_le hW_v0 (by omega) (by omega) (by omega)
        have hw_s0 : Mem.weakValidPointer m b src0 = true :=
          weakValid_of_bytesIn hPref_m (by omega) (by omega) (by omega)
        csp_steps
        csp_call (memcpy_ok S hC)
        refine ⟨⟨bv, 0, b, src0, pref⟩, ?_, ?_⟩
        · spec_open
          exact ⟨by rw [hplen]; dsimp [bv, idx, decls, fn_LZ4_memcpy_using_offset]; step_val, hPref_m,
            rangePerm_sub hW_v0 (by omega) (by rw [hplen]; omega),
            hw_v0, hw_s0, Or.inl hbv_ne.symm, by rw [hplen]; omega, by rw [hplen]; omega⟩
        step_after ⟨rfl, -, hv04, hmod1⟩
        rw [hplen] at hmod1
        step_link hmod1
        have hPref_m2 : BytesIn m b src0 pref := by mem_fact
        have hW_v2 : Mem.rangePerm m bv 0 8 .Cur .Writable = true := by
          have hlb : LBlock m bv (sizeof ge.genvCenv T33) := (hL.frame.blk 4 (by decide)).1
          have hsz : sizeof ge.genvCenv T33 = 8 := rfl
          rw [hsz] at hlb
          exact rangePerm_of_lblock hlb
        have hw_v4 : Mem.weakValidPointer m bv 4 = true :=
          weakValid_of_rangePerm_le hW_v2 (by omega) (by omega) (by omega)
        have hw_s2 : Mem.weakValidPointer m b src0 = true :=
          weakValid_of_bytesIn hPref_m2 (by omega) (by omega) (by omega)
        csp_steps
        csp_call (memcpy_ok S hC)
        refine ⟨⟨bv, 4, b, src0, pref⟩, ?_, ?_⟩
        · spec_open
          exact ⟨by rw [hplen]; dsimp [bv, idx, decls, fn_LZ4_memcpy_using_offset]; step_val, hPref_m2,
            rangePerm_sub hW_v2 (by omega) (by rw [hplen]; omega),
            hw_v4, hw_s2, Or.inl hbv_ne.symm, by rw [hplen]; omega, by rw [hplen]; omega⟩
        step_after ⟨rfl, -, hv48, hmod2⟩
        rw [hplen] at hmod2
        have hv04' : BytesIn m' bv 0 pref :=
          hmod2.bytesIn hwf hv04 fun i h1 h2 ⟨_, hlo, _⟩ => by omega
        step_link hmod2
        have hv8 : BytesIn m bv 0 (periodicList pref 8) := by
          have happ := bytesIn_append hv04' (by simpa [hplen] using hv48)
          rwa [periodicList_8_of_len4 hplen] at happ
        csp_steps
        have hL_clean := loc_drop_fresh (W' := rng b dst0 (dst0 + memcpyUsingOffsetLen 4 dst0 dstEnd))
          hL fun b' o hlt hw => by
          rcases hw with (hfalse | ⟨hEq, _, _⟩) | ⟨hEq, _, _⟩
          · exact False.elim hfalse
          · dsimp [bv] at hEq; exfalso; bomega
          · dsimp [bv] at hEq; exfalso; bomega
        exact hafter_switch m (Or.inr (Or.inr rfl)) hv8 hL_clean (by pk_weaken) hwf hnext
      · -- `default`: `LZ4_memcpy_using_offset_base(dstPtr, srcPtr, dstEnd, offset); return;`
        have hne1 : ((1 : Int) == (offset : Int)) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        have hne2 : ((2 : Int) == (offset : Int)) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        have hne4 : ((4 : Int) == (offset : Int)) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        simp only [selectSwitch, selectSwitchCase, selectSwitchDefault, hne1, hne2, hne4]
        have hlen_base : memcpyUsingOffsetLen offset dst0 dstEnd = baseWrittenLen dst0 dstEnd := by
          simp [memcpyUsingOffsetLen, h1, h2, h4]
        have hConsts_m : Lz4Consts m :=
          consts_of_loc (hL.mono (W' := rng b dst0 (dst0 + baseWrittenLen dst0 dstEnd))
            (fun _ _ h => False.elim h)) hConsts0 hbInc hbDec hbRvl
        have hPref_m : BytesIn m b src0 pref := by mem_fact
        have hW_m : Mem.rangePerm m b dst0 (dst0 + baseWrittenLen dst0 dstEnd) .Cur .Writable = true := by
          rw [← hlen_base]; mem_fact
        have hw_end : Mem.weakValidPointer m b dstEnd = true := weakValid_of_permsGe hK hwEnd0
        csp_steps
        csp_call (LZ4_memcpy_using_offset_base_ok S hS hC)
        refine ⟨⟨b, dst0, src0, dstEnd, offset, pref⟩, ?_, ?_⟩
        · spec_open
          exact ⟨by step_val, hConsts_m, hbInc, hbDec, hbRvl, hoffPos, hsrcDst, hplen,
            hPref_m, hW_m, hw_end, by omega, by omega⟩
        step_after ⟨rfl, -, hbase_bytes, hmod_base⟩
        step_link hmod_base
        csp_steps
        apply wp_ret_none_loc' hL rfl
        intro m' hu' hu''
        have hmodif := ret_modif hL hK hu' hu''
        have hlink' := ret_link hwf hu''
        mem_advance hlink' hwf m
        spec_open
        refine ⟨rfl, rfl, ?_, by rw [hlen_base]; step_frame⟩
        rw [hlen_base]
        exact hbase_bytes

theorem LZ4_memcpy_using_offset_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_memcpy_using_offset
      (memcpyUsingOffsetSpec.full ge fdC_LZ4_memcpy_using_offset) :=
  (LZ4_memcpy_using_offset_body S hS hC).ok

/-! ## `offset = 0` case for `LZ4_memcpy_using_offset_base` and `LZ4_memcpy_using_offset`

When a malicious block specifies `offset == 0` (`srcPtr == dstPtr`), `LZ4_write32(dstPtr, 0)`
initializes `[dst, dst + 4)` to zeros and the subsequent disjoint copies propagate zeros
across the entire written range without any UB. -/

structure MemcpyOffsetZeroArgs where
  b : Block
  dst : Nat
  dstEnd : Nat

def memcpyUsingOffsetZeroSpec : WP.Spec where
  X := MemcpyOffsetZeroArgs
  Pre := fun m args x =>
    args = [.Vptr x.b (Ptrofs.repr x.dst), .Vptr x.b (Ptrofs.repr x.dst),
      .Vptr x.b (Ptrofs.repr x.dstEnd), .Vlong (Wrd.repr 64 0)] ∧
    Lz4Consts m ∧
    x.b ≠ inc32table_blk ∧ x.b ≠ dec64table_blk ∧ x.b ≠ rvl_error_blk ∧
    Mem.rangePerm m x.b x.dst (x.dst + baseWrittenLen x.dst x.dstEnd) .Cur .Writable = true ∧
    Mem.weakValidPointer m x.b x.dstEnd = true ∧
    x.dst + baseWrittenLen x.dst x.dstEnd < 2 ^ 64 ∧
    x.dstEnd < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
    BytesIn m' x.b x.dst (List.replicate (baseWrittenLen x.dst x.dstEnd) 0) ∧
    Modif (rng x.b x.dst (x.dst + baseWrittenLen x.dst x.dstEnd)) m m'

private theorem copyMatchOut_replicate_zero {k n : Nat} (hk : 0 < k) :
    copyMatchOut (List.replicate k 0) n = List.replicate n 0 := by
  have hpos : 0 < (List.replicate k (0 : UInt8)).length := by simpa using hk
  unfold copyMatchOut
  rw [copyMatchAcc_eq_periodic _ hpos n]
  apply List.ext_getElem
  · simp [periodicList_length]
  · intro i hi _
    simp only [List.getElem_drop, periodicList, List.getElem_map, List.getElem_range,
      List.getElem_replicate]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
      have := Nat.mod_lt (k + i) hk
      simpa using this)]
    simp

private theorem step_byte_copy_zero {c : Ctx} {Q : Trace → Val → Mem → Prop}
    {f : Function} {e : CEnv} {k : Cont} {n : Nat} {m : Mem}
    {b bDstVar bSrcVar : Block} {dst0 i : Nat}
    {vDstId vSrcId : Ident}
    (hwf : Mem.Wf m)
    (hb : 1 ≤ b)
    (heDst : e.get vDstId = some (bDstVar, T3))
    (heSrc : e.get vSrcId = some (bSrcVar, T3))
    (hlDst : Mem.load .Mptr m bDstVar 0 = some (.Vptr b (Ptrofs.repr dst0)))
    (hlSrc : Mem.load .Mptr m bSrcVar 0 = some (.Vptr b (Ptrofs.repr dst0)))
    (hBytes : BytesIn m b dst0 [0, 0, 0, 0])
    (hW : Mem.rangePerm m b dst0 (dst0 + 4) .Cur .Writable = true)
    (hi : i < 4)
    (hdBound : dst0 + 4 < 2 ^ 64)
    (hcont : ∀ m', Mem.store .Mint8unsigned m b ((dst0 + i : Nat) : Int)
      (.Vint (Wrd.repr 32 0)) = some m' →
      BytesIn m' b dst0 [0, 0, 0, 0] →
      Wp c Q n E0 (.ExprState f (.Eval (.Vint (Wrd.repr 32 0)) T2) k e m')) :
    Wp c Q n E0 (.ExprState f
      (.Eassign
        (.Ederef (.Ebinop .Oadd (.Evalof (.Evar vDstId T3) T3) (.Eval (.Vint (Wrd.repr 32 i)) T17) T3) T2)
        (.Evalof (.Ederef (.Ebinop .Oadd (.Evalof (.Evar vSrcId T3) T3) (.Eval (.Vint (Wrd.repr 32 i)) T17) T3) T2) T2)
        T2)
      k e m) := by
  have hbyte_eq : ([0, 0, 0, 0] : List UInt8)[i]'(by simp; omega) = 0 := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  have hload_src : Mem.load .Mint8unsigned m b ((dst0 + i : Nat) : Int) =
      some (.Vint (Wrd.repr 32 0)) := by
    have h := load_byte_of_bytesIn' hBytes (i := i) (by simp; omega)
    rw [hbyte_eq] at h
    have hoff : (dst0 : Int) + (i : Int) = ((dst0 + i : Nat) : Int) := by omega
    rwa [hoff] at h
  have hva_w : Mem.validAccess m .Mint8unsigned b ((dst0 + i : Nat) : Int) .Writable = true := by
    unfold Mem.validAccess
    refine Bool.and_eq_true_iff.2 ⟨?_, by simp [MemoryChunk.align, zdivides, zmod]⟩
    exact rangePerm_sub hW (by omega) (by simp [MemoryChunk.size]; omega)
  have hst_ex : ∃ m', Mem.store .Mint8unsigned m b ((dst0 + i : Nat) : Int)
      (.Vint (Wrd.repr 32 0)) = some m' := by
    unfold Mem.store; simp only [hva_w, ite_true]; exact ⟨_, rfl⟩
  obtain ⟨m', hst⟩ := hst_ex
  have hadd : semBinaryOperation c.ge.genvCenv .Oadd
      (.Vptr b (Ptrofs.repr dst0)) T3 (.Vint (Wrd.repr 32 i)) T17 m =
      some (.Vptr b (Ptrofs.repr ((dst0 + i : Nat) : Int))) := by
    have h := semAdd_T3_i32 c.ge.genvCenv (b := b) (s := dst0) (i := i) (by omega) m
    have hoff : (dst0 : Int) + (i : Int) = ((dst0 + i : Nat) : Int) := by omega
    rwa [hoff] at h
  have hlv_dst : Cstrategy.EvalSimpleLvalue c.ge e m
      (.Ederef (.Ebinop .Oadd (.Evalof (.Evar vDstId T3) T3) (.Eval (.Vint (Wrd.repr 32 i)) T17) T3) T2)
      b (Ptrofs.repr ((dst0 + i : Nat) : Int)) .Full :=
    lv_deref (ty := T2) (ev_binop (ty := T3)
      (ev_load (ty := T3) (.esl_var_local vDstId T3 bDstVar heDst) rfl rfl rfl
        (by simp only [Mem.loadv, show Ptrofs.zero.unsigned = 0 from rfl]; exact hlDst))
      (.esr_val _ _) hadd)
  have hrv_src : Cstrategy.EvalSimpleRvalue c.ge e m
      (.Evalof (.Ederef (.Ebinop .Oadd (.Evalof (.Evar vSrcId T3) T3) (.Eval (.Vint (Wrd.repr 32 i)) T17) T3) T2) T2)
      (.Vint (Wrd.repr 32 0)) :=
    ev_load (ty := T2)
      (lv_deref (ty := T2) (ev_binop (ty := T3)
        (ev_load (ty := T3) (.esl_var_local vSrcId T3 bSrcVar heSrc) rfl rfl rfl
          (by simp only [Mem.loadv, show Ptrofs.zero.unsigned = 0 from rfl]; exact hlSrc))
        (.esr_val _ _) hadd))
      rfl rfl rfl
      (by
        simp only [Mem.loadv, ptrofs_unsigned_repr (⟨by omega, by omega⟩ : UR 64 ((dst0 + i : Nat) : Int))]
        exact hload_src)
  have hcast : semCast (.Vint (Wrd.repr 32 0)) T2 T2 m = some (.Vint (Wrd.repr 32 0)) := by
    simp only [semCast, classifyCast, T2, castIntInt]; rfl
  have hassign : AssignLoc c.ge T2 m b (Ptrofs.repr ((dst0 + i : Nat) : Int)) .Full
      (.Vint (Wrd.repr 32 0)) E0 m' (.Vint (Wrd.repr 32 0)) :=
    .assign_loc_value (.Vint (Wrd.repr 32 0)) .Mint8unsigned m' rfl rfl (by
      simp only [Mem.storev, ptrofs_unsigned_repr (⟨by omega, by omega⟩ : UR 64 ((dst0 + i : Nat) : Int))]
      exact hst)
  have hBytes' : BytesIn m' b dst0 [0, 0, 0, 0] := by
    have hunch_other : ∀ j : Nat, j < 4 → j ≠ i →
        BytesIn m' b ((dst0 + j : Nat) : Int) [0] := by
      intro j hj hne
      have h1 := bytesIn_window hBytes j 1 (by simp; omega)
      have htake : (([0, 0, 0, 0] : List UInt8).drop j).take 1 = [0] := by
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      rw [htake] at h1
      have hoff : (dst0 : Int) + (j : Int) = ((dst0 + j : Nat) : Int) := by omega
      rw [hoff] at h1
      exact (link_store hb hst).bytesIn hwf h1 fun o hlo hhi ⟨_, hlo2, hhi2⟩ => by
        simp only [List.length_singleton, MemoryChunk.size] at hhi hhi2; omega
    have hst_at : BytesIn m' b ((dst0 + i : Nat) : Int) [0] := by
      have h1 := LibMem.loadbytes_store hb hst
      have henc : encodeVal .Mint8unsigned (.Vint (Wrd.repr 32 0)) = [byteMv 0] := rfl
      rw [henc] at h1
      simpa [BytesIn] using h1
    have hb_each : ∀ j : Nat, j < 4 → BytesIn m' b ((dst0 + j : Nat) : Int) [0] := fun j hj => by
      by_cases hji : j = i
      · subst hji; exact hst_at
      · exact hunch_other j hj hji
    have h01 := bytesIn_append (hb_each 0 (by omega))
      (by rw [show ((dst0 + 0 : Nat) : Int) + ([0] : List UInt8).length = ((dst0 + 1 : Nat) : Int) by simp]; exact hb_each 1 (by omega))
    have h23 := bytesIn_append (hb_each 2 (by omega))
      (by rw [show ((dst0 + 2 : Nat) : Int) + ([0] : List UInt8).length = ((dst0 + 3 : Nat) : Int) by simp; omega]; exact hb_each 3 (by omega))
    have h0123 := bytesIn_append h01
      (by rw [show ((dst0 + 0 : Nat) : Int) + ([0] ++ [0] : List UInt8).length = ((dst0 + 2 : Nat) : Int) by simp]; exact h23)
    simpa using h0123
  exact wp_assign_at (C := id) rfl hlv_dst hrv_src hcast hassign rfl rfl (hcont m' hst hBytes')

theorem LZ4_memcpy_using_offset_base_zero_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_memcpy_using_offset_base memcpyUsingOffsetZeroSpec := by
  rintro m₀ args ⟨b, dst0, dstEnd⟩
    ⟨rfl, hConsts0, hbInc, hbDec, hbRvl, hW0, hwEnd0, hdBound, hendBound⟩ hflat n
  dsimp only at hConsts0 hbInc hbDec hbRvl hW0 hwEnd0 hdBound hendBound
  let totalLen := baseWrittenLen dst0 dstEnd
  have htotal_ge16 : 16 ≤ totalLen := baseWrittenLen_ge16 dst0 dstEnd
  have hb_pos : 1 ≤ b := (block_of_rangePerm hflat.1 hW0 (by omega)).1
  step_entry LZ4_memcpy_using_offset_base
  -- Skip `((void)0)` from `assert(...)`, then `if (unlikely(offset < 8))`
  csp_steps
  refine step_void_zero ?_
  have hNe0 := semNe_ofBool_zero ge.genvCenv (decide ((0 : Int) < 8)) m
  csp_steps
  step_if hlt8
  · -- `LZ4_write32(dstPtr, 0)`
    have hW_m : Mem.rangePerm m b dst0 (dst0 + totalLen) .Cur .Writable = true := by mem_fact
    csp_steps
    csp_call (LZ4_write32_ok S hS hC)
    refine ⟨⟨b, dst0, 0⟩, ?_, ?_⟩
    · spec_open
      exact ⟨by step_val, rangePerm_sub hW_m (by omega) (by omega), by omega⟩
    step_after ⟨rfl, -, hZeros4, hmod_w32⟩
    have hZ4 := hZeros4 rfl
    step_link hmod_w32
    -- 4 single-byte copies `dstPtr[0..3] = srcPtr[0..3]` (all 0)
    have hW4_0 : Mem.rangePerm m b dst0 (dst0 + 4) .Cur .Writable = true :=
      rangePerm_sub (by mem_fact) (by omega) (by omega)
    csp_steps
    refine step_byte_copy_zero (i := 0) hwf hb_pos (hL.env (j := 0) (by decide)) (hL.env (j := 1) (by decide))
      (loc_load_T3 hL 0 (by decide) rfl rfl) (loc_load_T3 hL 1 (by decide) rfl rfl)
      hZ4 hW4_0 (by decide) (by omega) fun m' hst0 hZ4_1 => ?_
    have hlink0 := link_store hb_pos hst0
    step_link hlink0
    have hW4_1 : Mem.rangePerm m b dst0 (dst0 + 4) .Cur .Writable = true :=
      rangePerm_sub (by mem_fact) (by omega) (by omega)
    csp_steps
    refine step_byte_copy_zero (i := 1) hwf hb_pos (hL.env (j := 0) (by decide)) (hL.env (j := 1) (by decide))
      (loc_load_T3 hL 0 (by decide) rfl rfl) (loc_load_T3 hL 1 (by decide) rfl rfl)
      hZ4_1 hW4_1 (by decide) (by omega) fun m' hst1 hZ4_2 => ?_
    have hlink1 := link_store hb_pos hst1
    step_link hlink1
    have hW4_2 : Mem.rangePerm m b dst0 (dst0 + 4) .Cur .Writable = true :=
      rangePerm_sub (by mem_fact) (by omega) (by omega)
    csp_steps
    refine step_byte_copy_zero (i := 2) hwf hb_pos (hL.env (j := 0) (by decide)) (hL.env (j := 1) (by decide))
      (loc_load_T3 hL 0 (by decide) rfl rfl) (loc_load_T3 hL 1 (by decide) rfl rfl)
      hZ4_2 hW4_2 (by decide) (by omega) fun m' hst2 hZ4_3 => ?_
    have hlink2 := link_store hb_pos hst2
    step_link hlink2
    have hW4_3 : Mem.rangePerm m b dst0 (dst0 + 4) .Cur .Writable = true :=
      rangePerm_sub (by mem_fact) (by omega) (by omega)
    csp_steps
    refine step_byte_copy_zero (i := 3) hwf hb_pos (hL.env (j := 0) (by decide)) (hL.env (j := 1) (by decide))
      (loc_load_T3 hL 0 (by decide) rfl rfl) (loc_load_T3 hL 1 (by decide) rfl rfl)
      hZ4_3 hW4_3 (by decide) (by omega) fun m' hst3 hZ4_4 => ?_
    have hlink3 := link_store hb_pos hst3
    step_link hlink3
    -- `srcPtr += inc32table[0]` (`0`)
    have hL_w4 :
        Loc ge fn_LZ4_memcpy_using_offset_base e m₀ (rng b dst0 (dst0 + totalLen)) m
          [some (.Vptr b (Ptrofs.repr dst0)),
           some (.Vptr b (Ptrofs.repr dst0)),
           some (.Vptr b (Ptrofs.repr dstEnd)),
           some (.Vlong (Wrd.repr 64 0))] := by
      loc_weaken
    replace hL := hL_w4
    have hConsts_m : Lz4Consts m := consts_of_loc hL hConsts0 hbInc hbDec hbRvl
    have hload_inc : Mem.load .Mint32 m inc32table_blk (4 * (0 : Int)) =
        some (.Vint (Wrd.repr 32 0)) := by
      simpa [inc32Table] using hConsts_m.inc32 0 (by decide)
    have hload_inc_v : Mem.loadv .Mint32 m (.Vptr inc32table_blk (Ptrofs.repr (4 * (0 : Int)))) =
        some (.Vint (Wrd.repr 32 0)) := by
      simp only [Mem.loadv, ptrofs_unsigned_repr (⟨by omega, by omega⟩ : UR 64 (4 * (0 : Int)))]
      exact hload_inc
    have hadd_inc : semBinaryOperation ge.genvCenv .Oadd
        (.Vptr b (Ptrofs.repr dst0)) T3 (.Vint (Wrd.repr 32 0)) T0 m =
        some (.Vptr b (Ptrofs.repr dst0)) := by
      have h := semAdd_T3_u32 ge.genvCenv (b := b) (s := dst0) (u := 0) (by omega) m
      simpa using h
    csp_steps
    step_assignop
    -- `LZ4_memcpy(dstPtr + 4, srcPtr, 4)`
    have hW_m4 : Mem.rangePerm m b dst0 (dst0 + totalLen) .Cur .Writable = true := by mem_fact
    csp_steps
    csp_call (memcpy_ok S hC)
    refine ⟨⟨b, dst0 + 4, b, dst0, [0, 0, 0, 0]⟩, ?_, ?_⟩
    · spec_open
      refine ⟨by step_val, hZ4_4, rangePerm_sub hW_m4 (by omega) (by simp; omega),
        weakValid_of_rangePerm_le hW_m4 (by omega) (by omega) (by omega),
        weakValid_of_bytesIn hZ4_4 (by omega) (by simp; omega) (by simp),
        Or.inr (Or.inl (by simp)), by simp; omega, by simp; omega⟩
    step_after ⟨rfl, -, hcop4, hmod4⟩
    simp only [List.length_cons, List.length_nil] at hmod4
    have hprev4 : BytesIn m' b dst0 [0, 0, 0, 0] :=
      hmod4.bytesIn hwf hZ4_4 fun i h1 h2 ⟨_, hlo, _⟩ => by simp at h2; omega
    step_link hmod4
    have hZ8 : BytesIn m b dst0 (List.replicate 8 0) := by
      have happ := bytesIn_append hprev4 (by
        rw [show (dst0 : Int) + ([0, 0, 0, 0] : List UInt8).length = ((dst0 + 4 : Nat) : Int) by simp]
        exact hcop4)
      exact happ
    -- `srcPtr -= dec64table[0]` (`0`)
    have hL_c4 :
        Loc ge fn_LZ4_memcpy_using_offset_base e m₀ (rng b dst0 (dst0 + totalLen)) m
          [some (.Vptr b (Ptrofs.repr dst0)),
           some (.Vptr b (Ptrofs.repr dst0)),
           some (.Vptr b (Ptrofs.repr dstEnd)),
           some (.Vlong (Wrd.repr 64 0))] := by
      loc_weaken
    replace hL := hL_c4
    have hConsts_m2 : Lz4Consts m := consts_of_loc hL hConsts0 hbInc hbDec hbRvl
    have hload_dec : Mem.load .Mint32 m dec64table_blk (4 * (0 : Int)) =
        some (.Vint (Wrd.repr 32 0)) := by
      simpa [dec64Table] using hConsts_m2.dec64 0 (by decide)
    have hload_dec_v : Mem.loadv .Mint32 m (.Vptr dec64table_blk (Ptrofs.repr (4 * (0 : Int)))) =
        some (.Vint (Wrd.repr 32 0)) := by
      simp only [Mem.loadv, ptrofs_unsigned_repr (⟨by omega, by omega⟩ : UR 64 (4 * (0 : Int)))]
      exact hload_dec
    have hsub_dec : semBinaryOperation ge.genvCenv .Osub
        (.Vptr b (Ptrofs.repr dst0)) T3 (.Vint (Wrd.repr 32 0)) T17 m =
        some (.Vptr b (Ptrofs.repr dst0)) := by
      have h := semSub_T3_i32 ge.genvCenv (b := b) (s := dst0) (d := 0) ⟨by omega, by omega⟩ m
      simpa using h
    csp_steps
    step_assignop
    -- `dstPtr += 8;`
    csp_steps
    step_assignop
    -- `LZ4_memcpy(dstPtr, srcPtr, 8)` (`dst0 + 8` <- `dst0`)
    have hW_m8 : Mem.rangePerm m b dst0 (dst0 + totalLen) .Cur .Writable = true := by mem_fact
    csp_steps
    csp_call (memcpy_ok S hC)
    refine ⟨⟨b, dst0 + 8, b, dst0, List.replicate 8 0⟩, ?_, ?_⟩
    · spec_open
      refine ⟨by step_val, hZ8, rangePerm_sub hW_m8 (by omega) (by simp; omega),
        weakValid_of_rangePerm_le hW_m8 (by omega) (by omega) (by omega),
        weakValid_of_bytesIn hZ8 (by omega) (by simp; omega) (by simp),
        Or.inr (Or.inl (by simp)), by simp; omega, by simp; omega⟩
    step_after ⟨rfl, -, hcop8, hmod8⟩
    simp only [List.length_replicate] at hmod8
    have hprev8 : BytesIn m' b dst0 (List.replicate 8 0) :=
      hmod8.bytesIn hwf hZ8 fun i h1 h2 ⟨_, hlo, _⟩ => by simp at h2; omega
    step_link hmod8
    have hZ16 : BytesIn m b dst0 (List.replicate 16 0) := by
      have happ := bytesIn_append hprev8 (by
        rw [show (dst0 : Int) + (List.replicate 8 (0 : UInt8)).length = ((dst0 + 8 : Nat) : Int) by simp]
        exact hcop8)
      exact happ
    -- `if (dstEnd > dstPtr + 8)` (`dstEnd > dst0 + 16`)
    have hL_norm :
        Loc ge fn_LZ4_memcpy_using_offset_base e m₀ (rng b dst0 (dst0 + totalLen)) m
          [some (.Vptr b (Ptrofs.repr ((dst0 + 8 : Nat) : Int))),
           some (.Vptr b (Ptrofs.repr dst0)),
           some (.Vptr b (Ptrofs.repr dstEnd)),
           some (.Vlong (Wrd.repr 64 0))] := by
      loc_weaken
    replace hL := hL_norm
    csp_steps
    have hW_m2 : Mem.rangePerm m b dst0 (dst0 + totalLen) .Cur .Writable = true := by mem_fact
    have hw_d16 : Mem.weakValidPointer m b ((dst0 + 16 : Nat) : Int) = true :=
      weakValid_of_rangePerm_le hW_m2 (by omega) (by omega) (by omega)
    have hw_end : Mem.weakValidPointer m b dstEnd = true := weakValid_of_permsGe hK hwEnd0
    have hadd_d16 : semBinaryOperation ge.genvCenv .Oadd
        (.Vptr b (Ptrofs.repr ((dst0 + 8 : Nat) : Int))) T3 (.Vint (Wrd.repr 32 8)) T17 m =
        some (.Vptr b (Ptrofs.repr ((dst0 + 16 : Nat) : Int))) := by
      have h := semAdd_T3_i32 ge.genvCenv (b := b)
        (s := ((dst0 + 8 : Nat) : Int)) (i := 8) (by omega) m
      have hoff : ((dst0 + 8 : Nat) : Int) + ((8 : Nat) : Int) = ((dst0 + 16 : Nat) : Int) := by omega
      rwa [hoff] at h
    have hGt := semGt_T3 ge.genvCenv (m := m) (b := b)
      (x := (dstEnd : Int)) (y := ((dst0 + 16 : Nat) : Int))
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hw_end hw_d16
    have hev_gt : Cstrategy.EvalSimpleRvalue ge e m
        (.Ebinop .Ogt (.Evalof (.Evar 83074602765 T3) T3)
          (.Ebinop .Oadd (.Evalof (.Evar 98210535181 T3) T3)
            (.Eval (.Vint (Wrd.repr 32 8)) T17) T3) T17)
        (Val.ofBool (decide (((dst0 + 16 : Nat) : Int) < (dstEnd : Int)))) :=
      ev_binop (ty := T17)
        (ev_loc hL (x := 83074602765) (by decide) rfl rfl rfl rfl rfl)
        (ev_binop (ty := T3)
          (ev_loc hL (x := 98210535181) (by decide) rfl rfl rfl rfl rfl)
          (.esr_val _ _) hadd_d16)
        hGt
    refine wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h) (hev := hev_gt) ?_
    have hbv_gt : boolVal (Val.ofBool (decide (((dst0 + 16 : Nat) : Int) < (dstEnd : Int)))) T17 m =
        some (decide (((dst0 + 16 : Nat) : Int) < (dstEnd : Int))) := by
      cases decide (((dst0 + 16 : Nat) : Int) < (dstEnd : Int)) <;> rfl
    refine wp_val_if hbv_gt (fun hgt_b => ?_) (fun hgt_b => ?_)
    · have hgt : ((dst0 + 16 : Nat) : Int) < (dstEnd : Int) := of_decide_eq_true hgt_b
      have htot_eq : totalLen = 16 + wildCopyLen 8 (dst0 + 16) dstEnd := by
        simp only [totalLen, baseWrittenLen, show dst0 + 16 < dstEnd by omega, ite_true]
      have hZ8_hi : BytesIn m b ((dst0 + 8 : Nat) : Int) (List.replicate 8 0) := by
        have hw := bytesIn_window hZ16 8 8 (by simp)
        have htake : ((List.replicate 16 (0 : UInt8)).drop 8).take 8 = List.replicate 8 0 := by rfl
        rw [htake] at hw
        have hoff : (dst0 : Int) + ((8 : Nat) : Int) = ((dst0 + 8 : Nat) : Int) := by omega
        rwa [hoff] at hw
      have hW_wc : Mem.rangePerm m b ((dst0 + 16 : Nat) : Int)
          (((dst0 + 16 : Nat) : Int) + wildCopyLen 8 (dst0 + 16) dstEnd) .Cur .Writable = true :=
        rangePerm_sub hW_m2 (by omega) (by omega)
      csp_steps
      csp_call (LZ4_wildCopy8_overlap_ok S hS hC)
      refine ⟨⟨b, dst0 + 16, dst0 + 8, dstEnd, List.replicate 8 0⟩, ?_, ?_⟩
      · spec_open
        refine ⟨by step_val, by omega, by simp, hZ8_hi, hW_wc, hw_end, by omega, by omega⟩
      step_after ⟨rfl, -, hwc_bytes, hmod_wc⟩
      have hprev16 : BytesIn m' b dst0 (List.replicate 16 0) :=
        hmod_wc.bytesIn hwf hZ16 fun i h1 h2 ⟨_, hlo, _⟩ => by simp at h2; omega
      step_link hmod_wc
      have hZFull : BytesIn m b dst0 (List.replicate totalLen 0) := by
        have hwc_z : BytesIn m b ((dst0 + 16 : Nat) : Int)
            (List.replicate (wildCopyLen 8 (dst0 + 16) dstEnd) 0) := by
          rw [← copyMatchOut_replicate_zero (k := 8) (by omega)]
          exact hwc_bytes
        have happ := bytesIn_append hprev16 (by
          simp only [List.length_replicate]
          have : (dst0 : Int) + ((16 : Nat) : Int) = ((dst0 + 16 : Nat) : Int) := by omega
          rw [this]; exact hwc_z)
        have hrep : List.replicate 16 (0 : UInt8) ++ List.replicate (wildCopyLen 8 (dst0 + 16) dstEnd) 0 =
            List.replicate totalLen 0 := by
          apply List.ext_getElem
          · simp [htot_eq]; omega
          · intro k hk _
            by_cases hk16 : k < 16
            · rw [List.getElem_append_left (by simp; omega)]
              simp only [List.getElem_replicate]
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.getElem_replicate]
        rwa [hrep] at happ
      csp_steps
      step_ret_void
      exact ⟨rfl, rfl, hZFull, by step_frame⟩
    · have hgt : ¬(((dst0 + 16 : Nat) : Int) < (dstEnd : Int)) := of_decide_eq_false hgt_b
      have htot_eq : totalLen = 16 := by
        simp only [totalLen, baseWrittenLen, show ¬ (dst0 + 16 < dstEnd) by omega, ite_false]
      csp_steps
      step_ret_void
      refine ⟨rfl, rfl, ?_, by step_frame⟩
      change BytesIn m b dst0 (List.replicate totalLen 0)
      rw [htot_eq]
      exact hZ16

theorem LZ4_memcpy_using_offset_base_zero_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_memcpy_using_offset_base
      (memcpyUsingOffsetZeroSpec.full ge fdC_LZ4_memcpy_using_offset_base) :=
  (LZ4_memcpy_using_offset_base_zero_body S hS hC).ok

theorem LZ4_memcpy_using_offset_zero_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_memcpy_using_offset memcpyUsingOffsetZeroSpec := by
  rintro m₀ args ⟨b, dst0, dstEnd⟩
    ⟨rfl, hConsts0, hbInc, hbDec, hbRvl, hW0, hwEnd0, hdBound, hendBound⟩ hflat n
  dsimp only at hConsts0 hbInc hbDec hbRvl hW0 hwEnd0 hdBound hendBound
  let totalLen := baseWrittenLen dst0 dstEnd
  step_entry LZ4_memcpy_using_offset
  csp_steps
  refine step_void_zero ?_
  csp_steps
  -- `switch (0)` falls directly into `default:` -> `LZ4_memcpy_using_offset_base(dst, dst, dstEnd, 0); return;`
  apply wp_simple (hs := rfl) (hnv := fun _ _ h => by cases h)
    (hev := ev_loc hL (x := 100100273112) (by decide) rfl rfl rfl rfl rfl)
  apply wp_val_switch (z := (0 : Int)) rfl
  simp only [selectSwitch, selectSwitchCase, selectSwitchDefault]
  have hConsts_m : Lz4Consts m :=
    consts_of_loc (hL.mono (W' := rng b dst0 (dst0 + totalLen))
      (fun _ _ h => False.elim h)) hConsts0 hbInc hbDec hbRvl
  have hW_m : Mem.rangePerm m b dst0 (dst0 + totalLen) .Cur .Writable = true := by mem_fact
  have hw_end : Mem.weakValidPointer m b dstEnd = true := weakValid_of_permsGe hK hwEnd0
  csp_steps
  csp_call (LZ4_memcpy_using_offset_base_zero_ok S hS hC)
  refine ⟨⟨b, dst0, dstEnd⟩, ?_, ?_⟩
  · spec_open
    exact ⟨by step_val, hConsts_m, hbInc, hbDec, hbRvl, hW_m, hw_end, by omega, by omega⟩
  step_after ⟨rfl, -, hbase_bytes, hmod_base⟩
  step_link hmod_base
  csp_steps
  apply wp_ret_none_loc' hL rfl
  intro m' hu' hu''
  have hmodif := ret_modif hL hK hu' hu''
  have hlink' := ret_link hwf hu''
  mem_advance hlink' hwf m
  spec_open
  exact ⟨rfl, rfl, hbase_bytes, by step_frame⟩

theorem LZ4_memcpy_using_offset_zero_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_memcpy_using_offset
      (memcpyUsingOffsetZeroSpec.full ge fdC_LZ4_memcpy_using_offset) :=
  (LZ4_memcpy_using_offset_zero_body S hS hC).ok

end Lz4Proof
