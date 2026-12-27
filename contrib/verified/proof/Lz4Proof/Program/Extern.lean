import Lz4Proof.Program.Body
import SafeCompCert.LibcMemcpy
import SafeCompCert.LibcMemmove
import SafeCompCert.LibcMemset

/-!
# External libc functions used by `lib/lz4.c`: `memcpy`, `memmove`, and `memset`
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP
open SafeCompCert.LibcMemcpy (memcpySig MemcpySem)
open SafeCompCert.LibcMemmove (memmoveSig MemmoveSem)
open SafeCompCert.LibcMemset (memsetSig MemsetSem fillBytes fillByte)
open SafeCompCert.Compress.MemSpec (BytesIn byteMv)

set_option maxRecDepth 100000

/-- The external function `memcpy` of `lib/lz4.c`. -/
def fdC_memcpy : CFundefC :=
  .External (.EF_external "memcpy" memcpySig) [T13, T13, T8] T13 ccDefault

theorem fptr_memcpy : Genv.findFunctPtr ge.genvGenv memcpy_blk = some fdC_memcpy := by
  with_unfolding_all rfl

/-- The external function `memmove` of `lib/lz4.c`. -/
def fdC_memmove : CFundefC :=
  .External (.EF_external "memmove" memmoveSig) [T13, T13, T8] T13 ccDefault

theorem fptr_memmove : Genv.findFunctPtr ge.genvGenv memmove_blk = some fdC_memmove := by
  with_unfolding_all rfl

/-- The external function `memset` of `lib/lz4.c`. -/
def fdC_memset : CFundefC :=
  .External (.EF_external "memset" memsetSig) [T13, T17, T8] T13 ccDefault

theorem fptr_memset : Genv.findFunctPtr ge.genvGenv memset_blk = some fdC_memset := by
  with_unfolding_all rfl

macro_rules | `(tactic| csp_fact) => `(tactic| first
  | exact findFunct_ptr fptr_memcpy
  | exact findFunct_ptr fptr_memmove
  | exact findFunct_ptr fptr_memset)

/-- In the external specification `S`, `memcpy`, `memmove`, and `memset` have the standard C11
semantics of ProofCert (`LibcMemcpy.MemcpySem`, `LibcMemmove.MemmoveSem`, `LibcMemset.MemsetSem`). -/
structure Libc (S : ExtSpec) : Prop where
  memcpy : S.externalFunctionsSem "memcpy" memcpySig = MemcpySem
  memmove : S.externalFunctionsSem "memmove" memmoveSig = MemmoveSem
  memset : S.externalFunctionsSem "memset" memsetSig = MemsetSem

/-! ## `memcpy` -/

structure MemcpyArgs where
  db : Block
  d : Nat
  sb : Block
  s : Nat
  bytes : List UInt8

def memcpySpec : WP.Spec where
  X := MemcpyArgs
  Pre := fun m args x =>
    args = [.Vptr x.db (Ptrofs.repr x.d), .Vptr x.sb (Ptrofs.repr x.s),
      .Vlong (Wrd.repr 64 x.bytes.length)] ∧
    BytesIn m x.sb x.s x.bytes ∧
    Mem.rangePerm m x.db x.d (x.d + x.bytes.length) .Cur .Writable = true ∧
    Mem.weakValidPointer m x.db x.d = true ∧ Mem.weakValidPointer m x.sb x.s = true ∧
    (x.sb ≠ x.db ∨ x.s + x.bytes.length ≤ x.d ∨ x.d + x.bytes.length ≤ x.s) ∧
    x.d + x.bytes.length < 2 ^ 64 ∧ x.s + x.bytes.length < 2 ^ 64
  Post := fun x _ m t v m' => t = E0 ∧ v = .Vptr x.db (Ptrofs.repr x.d) ∧
    BytesIn m' x.db x.d x.bytes ∧
    Modif (rng x.db x.d (x.d + x.bytes.length)) m m'

theorem unsigned_ptr {z : Nat} (h : z < 2 ^ 64) : Ptrofs.unsigned (Ptrofs.repr z) = z :=
  LibMem.unsigned_reprP (by omega) (by
    have : Ptrofs.maxUnsigned = 2 ^ 64 - 1 := rfl
    omega)

theorem unsigned_len {z : Nat} (h : z < 2 ^ 64) : Wrd.unsigned (Wrd.repr 64 (z : Int)) = z :=
  LibMem.unsigned_repr (by omega) (by omega)

theorem storebytes_link {m m' : Mem} {b : Block} {o : Int} {bytes : List UInt8} (hpos : 1 ≤ b)
    (hs : Mem.storebytes m b o (bytes.map byteMv) = some m') :
    BytesIn m' b o bytes ∧ Modif (rng b o (o + bytes.length)) m m' := by
  refine ⟨?_, ?_, fun b' o' k q _ hq => by rw [Mem.perm_storebytes hs]; exact hq⟩
  · have := Mem.loadbytes_storebytes_same hpos hs
    simpa [BytesIn] using this
  · exact CompCert.storebytesUnchangedOn hpos hs fun i h1 h2 hP =>
      hP ⟨rfl, h1, by simpa using h2⟩

theorem memcpy_ok (S : ExtSpec) (hC : Libc S) :
    Transport.SpecOK S p fdC_memcpy (memcpySpec.full ge fdC_memcpy) := by
  refine Transport.callOK_external_iff.2 ⟨fun m args x hp => ?_, fun m args x t v m' hp hc => ?_⟩
  · obtain ⟨⟨rfl, hB, hW, hwd, hws, hno, hd, hs⟩, hflat⟩ := hp
    have hlen : x.bytes.length < 2 ^ 64 := by omega
    obtain ⟨m', hst⟩ := LibMem.storebytes_exists_of_rangePerm (m := m) (b := x.db) (o := x.d)
      (bytes := x.bytes.map byteMv) (by simpa using hW)
    refine ⟨E0, .Vptr x.db (Ptrofs.repr x.d), m', ?_⟩
    show S.externalFunctionsSem "memcpy" memcpySig _ _ _ _ _ _
    rw [hC.memcpy]
    refine .intro x.db _ x.sb _ _ m (x.bytes.map byteMv) m' ?_ ?_ ?_ ?_ ?_
    · rw [unsigned_ptr (by omega)]; exact hwd
    · rw [unsigned_ptr (by omega)]; exact hws
    · rw [unsigned_ptr (by omega), unsigned_ptr (by omega), unsigned_len hlen]
      rcases hno with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
    · rw [unsigned_ptr (by omega), unsigned_len hlen]
      exact hB
    · rw [unsigned_ptr (by omega)]
      exact hst
  · obtain ⟨⟨rfl, hB, hW, hwd, hws, hno, hd, hs⟩, hflat⟩ := hp
    have hlen : x.bytes.length < 2 ^ 64 := by omega
    have hc' := hc
    rw [show externalCall S (.EF_external "memcpy" memcpySig) =
      S.externalFunctionsSem "memcpy" memcpySig from rfl, hC.memcpy] at hc'
    cases hc' with
    | intro _ _ _ _ _ _ bytes _ _ _ _ hload hstore =>
      rw [unsigned_ptr (by omega), unsigned_len hlen] at hload
      rw [unsigned_ptr (by omega)] at hstore
      have hbytes : bytes = x.bytes.map byteMv := by
        have h := hB
        simp only [BytesIn] at h
        rw [h] at hload
        exact (Option.some.inj hload).symm
      subst hbytes
      have hpos := LibcStore.weakValid_pos hflat.1 hwd
      obtain ⟨h1, h2⟩ := storebytes_link hpos hstore
      exact ⟨rfl, rfl, h1, h2⟩

/-! ## `memmove` -/

def memmoveSpec : WP.Spec where
  X := MemcpyArgs
  Pre := fun m args x =>
    args = [.Vptr x.db (Ptrofs.repr x.d), .Vptr x.sb (Ptrofs.repr x.s),
      .Vlong (Wrd.repr 64 x.bytes.length)] ∧
    BytesIn m x.sb x.s x.bytes ∧
    Mem.rangePerm m x.db x.d (x.d + x.bytes.length) .Cur .Writable = true ∧
    Mem.weakValidPointer m x.db x.d = true ∧ Mem.weakValidPointer m x.sb x.s = true ∧
    x.d + x.bytes.length < 2 ^ 64 ∧ x.s + x.bytes.length < 2 ^ 64
  Post := fun x _ m t v m' => t = E0 ∧ v = .Vptr x.db (Ptrofs.repr x.d) ∧
    BytesIn m' x.db x.d x.bytes ∧
    Modif (rng x.db x.d (x.d + x.bytes.length)) m m'

theorem memmove_ok (S : ExtSpec) (hC : Libc S) :
    Transport.SpecOK S p fdC_memmove (memmoveSpec.full ge fdC_memmove) := by
  refine Transport.callOK_external_iff.2 ⟨fun m args x hp => ?_, fun m args x t v m' hp hc => ?_⟩
  · obtain ⟨⟨rfl, hB, hW, hwd, hws, hd, hs⟩, hflat⟩ := hp
    have hlen : x.bytes.length < 2 ^ 64 := by omega
    obtain ⟨m', hst⟩ := LibMem.storebytes_exists_of_rangePerm (m := m) (b := x.db) (o := x.d)
      (bytes := x.bytes.map byteMv) (by simpa using hW)
    refine ⟨E0, .Vptr x.db (Ptrofs.repr x.d), m', ?_⟩
    show S.externalFunctionsSem "memmove" memmoveSig _ _ _ _ _ _
    rw [hC.memmove]
    refine .intro x.db _ x.sb _ _ m (x.bytes.map byteMv) m' ?_ ?_ ?_ ?_
    · rw [unsigned_ptr (by omega)]; exact hwd
    · rw [unsigned_ptr (by omega)]; exact hws
    · rw [unsigned_ptr (by omega), unsigned_len hlen]
      exact hB
    · rw [unsigned_ptr (by omega)]
      exact hst
  · obtain ⟨⟨rfl, hB, hW, hwd, hws, hd, hs⟩, hflat⟩ := hp
    have hlen : x.bytes.length < 2 ^ 64 := by omega
    have hc' := hc
    rw [show externalCall S (.EF_external "memmove" memmoveSig) =
      S.externalFunctionsSem "memmove" memmoveSig from rfl, hC.memmove] at hc'
    cases hc' with
    | intro _ _ _ _ _ _ bytes _ _ _ hload hstore =>
      rw [unsigned_ptr (by omega), unsigned_len hlen] at hload
      rw [unsigned_ptr (by omega)] at hstore
      have hbytes : bytes = x.bytes.map byteMv := by
        have h := hB
        simp only [BytesIn] at h
        rw [h] at hload
        exact (Option.some.inj hload).symm
      subst hbytes
      have hpos := LibcStore.weakValid_pos hflat.1 hwd
      obtain ⟨h1, h2⟩ := storebytes_link hpos hstore
      exact ⟨rfl, rfl, h1, h2⟩

/-! ## `memset` -/

structure MemsetArgs where
  db : Block
  d : Nat
  byte : UInt8
  count : Nat

def memsetSpec : WP.Spec where
  X := MemsetArgs
  Pre := fun m args x =>
    args = [.Vptr x.db (Ptrofs.repr x.d), .Vint (Wrd.repr 32 x.byte.toNat),
      .Vlong (Wrd.repr 64 x.count)] ∧
    Mem.rangePerm m x.db x.d (x.d + x.count) .Cur .Writable = true ∧
    Mem.weakValidPointer m x.db x.d = true ∧ x.d + x.count < 2 ^ 64
  Post := fun x _ m t v m' => t = E0 ∧ v = .Vptr x.db (Ptrofs.repr x.d) ∧
    BytesIn m' x.db x.d (List.replicate x.count x.byte) ∧
    Modif (rng x.db x.d (x.d + x.count)) m m'

theorem fillBytes_eq (x : UInt8) {n : Nat} (h : n < 2 ^ 64) :
    fillBytes (Wrd.repr 32 x.toNat) (Wrd.repr 64 n) = (List.replicate n x).map byteMv := by
  have hx := x.toNat_lt
  simp only [fillBytes, unsigned_len h, Int.toNat_natCast, List.map_replicate, fillByte, byteMv]
  rw [LibMem.unsigned_repr (by omega) (by omega)]

theorem memset_ok (S : ExtSpec) (hC : Libc S) :
    Transport.SpecOK S p fdC_memset (memsetSpec.full ge fdC_memset) := by
  refine Transport.callOK_external_iff.2 ⟨fun m args x hp => ?_, fun m args x t v m' hp hc => ?_⟩
  · obtain ⟨⟨rfl, hW, hwd, hd⟩, hflat⟩ := hp
    have hlen : x.count < 2 ^ 64 := by omega
    obtain ⟨m', hst⟩ := LibMem.storebytes_exists_of_rangePerm (m := m) (b := x.db) (o := x.d)
      (bytes := (List.replicate x.count x.byte).map byteMv) (by simpa using hW)
    refine ⟨E0, .Vptr x.db (Ptrofs.repr x.d), m', ?_⟩
    show S.externalFunctionsSem "memset" memsetSig _ _ _ _ _ _
    rw [hC.memset]
    refine .intro x.db _ _ _ m m' ?_ ?_
    · rw [unsigned_ptr (by omega)]; exact hwd
    · rw [unsigned_ptr (by omega), fillBytes_eq x.byte hlen]
      exact hst
  · obtain ⟨⟨rfl, hW, hwd, hd⟩, hflat⟩ := hp
    have hlen : x.count < 2 ^ 64 := by omega
    have hc' := hc
    rw [show externalCall S (.EF_external "memset" memsetSig) =
      S.externalFunctionsSem "memset" memsetSig from rfl, hC.memset] at hc'
    cases hc' with
    | intro _ _ _ _ _ _ _ hstore =>
      rw [unsigned_ptr (by omega), fillBytes_eq x.byte hlen] at hstore
      have hpos := LibcStore.weakValid_pos hflat.1 hwd
      obtain ⟨h1, h2⟩ := storebytes_link hpos hstore
      refine ⟨rfl, rfl, by simpa using h1, by simpa using h2⟩

end Lz4Proof
