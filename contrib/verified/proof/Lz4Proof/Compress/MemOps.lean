import Lz4Proof.Compress.Scalar

/-!
# Verification of Memory Read/Write Primitives of the Compressor (`lib/lz4.c`)

Proves absence of undefined behavior, exact little-endian encoding/decoding, and strict memory
framing directly on `lib/lz4.c`:

- `LZ4_read32` (`read32Spec`): reads 4 bytes `[b0, b1, b2, b3]` into little-endian `U32`, `Pure`.
- `LZ4_read_ARCH` (`readArchSpec`): reads 8 bytes `[b0..b7]` into little-endian `U64`, `Pure`.
- `LZ4_write16` (`write16Spec`): writes 2 little-endian bytes of `value` with framing `rng b o (o + 2)`.
- `LZ4_write32` (`write32Spec`): writes 4 little-endian bytes of `value` with framing `rng b o (o + 4)`.
- `LZ4_writeLE16` (`write16Spec`): calls `LZ4_isLittleEndian` then `LZ4_write16`.
-/

namespace Lz4Proof.Compress

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Compress.Program.CompSrc WP
open SafeCompCert.Compress.MemSpec (byteMv)

set_option maxRecDepth 200000

/-! ## Little-endian byte conversions -/

/-- Little-endian 32-bit value of 4 bytes. -/
def le32 (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))

/-- Little-endian 64-bit value of 8 bytes. -/
def le64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : Nat :=
  le32 b0 b1 b2 b3 + 2 ^ 32 * le32 b4 b5 b6 b7

/-- Two little-endian bytes of a 16-bit unsigned value. -/
def u16Bytes (v : Nat) : List UInt8 :=
  [UInt8.ofNat v, UInt8.ofNat (v / 256)]

/-- Four little-endian bytes of a 32-bit unsigned value. -/
def u32Bytes (v : Wrd 32) : List UInt8 :=
  [UInt8.ofNat v.toNat, UInt8.ofNat (v.toNat / 256),
   UInt8.ofNat (v.toNat / 65536), UInt8.ofNat (v.toNat / 16777216)]

private theorem wrd8_repr_ofNat (n : Nat) :
    Wrd.repr 8 (UInt8.ofNat n).toNat = Wrd.repr 8 (n : Int) := by
  apply BitVec.eq_of_toNat_eq
  have h8 : (UInt8.ofNat n).toNat = n % 256 := by simp
  simp only [Wrd.repr, BitVec.toNat_ofInt, h8]
  omega

private theorem decodeVal_u32le (b0 b1 b2 b3 : UInt8) :
    decodeVal .Mint32 [byteMv b0, byteMv b1, byteMv b2, byteMv b3] =
      .Vint (Wrd.repr 32 (le32 b0 b1 b2 b3)) := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  simp only [byteMv, decodeVal, projBytes, decodeInt, Option.map_some, revIfBe,
    Archi.bigEndian, Bool.false_eq_true, ↓reduceIte, intOfBytes]
  rw [LibMem.unsigned_repr (w := 8) (z := b0.toNat) (by omega) (by omega),
      LibMem.unsigned_repr (w := 8) (z := b1.toNat) (by omega) (by omega),
      LibMem.unsigned_repr (w := 8) (z := b2.toNat) (by omega) (by omega),
      LibMem.unsigned_repr (w := 8) (z := b3.toNat) (by omega) (by omega)]
  unfold le32
  congr 2; omega

private theorem decodeVal_u64le (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    decodeVal .Mint64
      [byteMv b0, byteMv b1, byteMv b2, byteMv b3, byteMv b4, byteMv b5, byteMv b6, byteMv b7] =
      .Vlong (Wrd.repr 64 (le64 b0 b1 b2 b3 b4 b5 b6 b7)) := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  simp only [byteMv, decodeVal, projBytes, decodeInt, Option.map_some, revIfBe,
    Archi.bigEndian, Bool.false_eq_true, ↓reduceIte, intOfBytes]
  rw [LibMem.unsigned_repr (w := 8) (z := b0.toNat) (by omega) (by omega),
      LibMem.unsigned_repr (w := 8) (z := b1.toNat) (by omega) (by omega),
      LibMem.unsigned_repr (w := 8) (z := b2.toNat) (by omega) (by omega),
      LibMem.unsigned_repr (w := 8) (z := b3.toNat) (by omega) (by omega),
      LibMem.unsigned_repr (w := 8) (z := b4.toNat) (by omega) (by omega),
      LibMem.unsigned_repr (w := 8) (z := b5.toNat) (by omega) (by omega),
      LibMem.unsigned_repr (w := 8) (z := b6.toNat) (by omega) (by omega),
      LibMem.unsigned_repr (w := 8) (z := b7.toNat) (by omega) (by omega)]
  unfold le64 le32
  congr 2; omega

private theorem load32_of_bytesIn_zero {m : Mem} {b : Block} {b0 b1 b2 b3 : UInt8}
    (hB : BytesIn m b 0 [b0, b1, b2, b3]) :
    Mem.load .Mint32 m b 0 = some (.Vint (Wrd.repr 32 (le32 b0 b1 b2 b3))) := by
  have hl := LibMem.load_of_loadbytes (ch := .Mint32) (m := m) (b := b) (o := 0)
    (bytes := [byteMv b0, byteMv b1, byteMv b2, byteMv b3]) hB (zdivides_of (by decide) (by decide))
  rw [hl, decodeVal_u32le]

private theorem load64_of_bytesIn_zero {m : Mem} {b : Block} {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8}
    (hB : BytesIn m b 0 [b0, b1, b2, b3, b4, b5, b6, b7]) :
    Mem.load .Mint64 m b 0 = some (.Vlong (Wrd.repr 64 (le64 b0 b1 b2 b3 b4 b5 b6 b7))) := by
  have hl := LibMem.load_of_loadbytes (ch := .Mint64) (m := m) (b := b) (o := 0)
    (bytes := [byteMv b0, byteMv b1, byteMv b2, byteMv b3, byteMv b4, byteMv b5, byteMv b6, byteMv b7])
    hB (zdivides_of (by decide) (by decide))
  rw [hl, decodeVal_u64le]

/-- Extracting `BytesIn` of 2 little-endian bytes from a successful `.Mint16unsigned` load. -/
private theorem bytesIn_of_load16 {m : Mem} {b : Block} {o : Int} {v : Nat} (hv : v < 2 ^ 16)
    (hld : Mem.load .Mint16unsigned m b o = some (.Vint (Wrd.repr 32 v))) :
    BytesIn m b o (u16Bytes v) := by
  unfold Mem.load at hld
  split at hld
  · rename_i hva
    have hdec := Option.some.inj hld
    have hrp : Mem.rangePerm m b o (o + 2) .Cur .Readable = true := by
      unfold Mem.validAccess at hva
      have h1 := ((Bool.and_eq_true _ _).mp hva).1
      simpa [MemoryChunk.size] using h1
    have hlb : Mem.loadbytes m b o 2 = some (Mem.getN 2 o (PMap.get b m.memContents)) := by
      unfold Mem.loadbytes; simp only [hrp, ↓reduceIte]; rfl
    unfold BytesIn
    simp only [u16Bytes, List.length_cons, List.length_nil, Nat.reduceAdd, List.map_cons, List.map_nil]
    rw [show ((2 : Nat) : Int) = 2 from rfl, hlb]; congr 1
    have hget : Mem.getN 2 o (PMap.get b m.memContents) =
        [ZMap.get o (PMap.get b m.memContents), ZMap.get (o + 1) (PMap.get b m.memContents)] := by
      simp [Mem.getN]
    rw [show sizeChunkNat .Mint16unsigned = 2 from rfl] at hdec
    rw [hget] at hdec ⊢
    generalize ZMap.get o (PMap.get b m.memContents) = c0 at hdec ⊢
    generalize ZMap.get (o + 1) (PMap.get b m.memContents) = c1 at hdec ⊢
    cases c0 with
    | Undef => simp [decodeVal, projBytes] at hdec
    | Fragment _ _ _ => simp [decodeVal, projBytes] at hdec
    | Byte x0 =>
      cases c1 with
      | Undef => simp [decodeVal, projBytes] at hdec
      | Fragment _ _ _ => simp [decodeVal, projBytes] at hdec
      | Byte x1 =>
        simp only [decodeVal, projBytes, decodeInt, Option.map_some, revIfBe, Archi.bigEndian,
          Bool.false_eq_true, ↓reduceIte, intOfBytes, Int.zero_mul, Int.add_zero] at hdec
        have hval := Val.Vint.inj hdec
        have hx0 := x0.isLt; have hx1 := x1.isLt
        have hze : Wrd.zeroExt 16 (Wrd.repr 32 ((x0.toNat : Int) + (x1.toNat : Int) * 256)) =
            Wrd.repr 32 ((x0.toNat + 256 * x1.toNat : Nat) : Int) := by
          rw [show (x0.toNat : Int) + (x1.toNat : Int) * 256 = ((x0.toNat + 256 * x1.toNat : Nat) : Int) by omega]
          exact LibMem.zeroExt16_repr (by omega) (by omega)
        have hwu : Wrd.unsigned x0 = (x0.toNat : Int) := rfl
        have hwu1 : Wrd.unsigned x1 = (x1.toNat : Int) := rfl
        rw [hwu, hwu1, hze] at hval
        have hnat : x0.toNat + 256 * x1.toNat = v := by
          have h1 := congrArg BitVec.toNat hval
          have ha : (Wrd.repr 32 ((x0.toNat + 256 * x1.toNat : Nat) : Int)).toNat = x0.toNat + 256 * x1.toNat := by
            have := LibMem.unsigned_repr (w := 32) (z := ((x0.toNat + 256 * x1.toNat : Nat) : Int)) (by omega) (by omega)
            exact Int.ofNat.inj this
          have hb : (Wrd.repr 32 (v : Int)).toNat = v := by
            have := LibMem.unsigned_repr (w := 32) (z := (v : Int)) (by omega) (by omega)
            exact Int.ofNat.inj this
          omega
        simp only [byteMv, List.cons.injEq, and_true]
        constructor
        · congr 1; apply BitVec.eq_of_toNat_eq
          have : (UInt8.ofNat v).toNat = v % 256 := by simp
          rw [show (Wrd.repr 8 (UInt8.ofNat v).toNat).toNat = (UInt8.ofNat v).toNat by
            have := LibMem.unsigned_repr (w := 8) (z := (UInt8.ofNat v).toNat) (by omega) (by have := (UInt8.ofNat v).toNat_lt; omega)
            exact Int.ofNat.inj this]
          omega
        · congr 1; apply BitVec.eq_of_toNat_eq
          have : (UInt8.ofNat (v / 256)).toNat = (v / 256) % 256 := by simp
          rw [show (Wrd.repr 8 (UInt8.ofNat (v / 256)).toNat).toNat = (UInt8.ofNat (v / 256)).toNat by
            have := LibMem.unsigned_repr (w := 8) (z := (UInt8.ofNat (v / 256)).toNat) (by omega) (by have := (UInt8.ofNat (v / 256)).toNat_lt; omega)
            exact Int.ofNat.inj this]
          omega
  · cases hld

/-- Extracting `BytesIn` of 4 little-endian bytes from a successful `.Mint32` load. -/
private theorem bytesIn_of_load32 {m : Mem} {b : Block} {o : Int} {v : Wrd 32}
    (hld : Mem.load .Mint32 m b o = some (.Vint v)) :
    BytesIn m b o (u32Bytes v) := by
  unfold Mem.load at hld
  split at hld
  · rename_i hva
    have hdec := Option.some.inj hld
    have hrp : Mem.rangePerm m b o (o + 4) .Cur .Readable = true := by
      unfold Mem.validAccess at hva
      have h1 := ((Bool.and_eq_true _ _).mp hva).1
      simpa [MemoryChunk.size] using h1
    have hlb : Mem.loadbytes m b o 4 = some (Mem.getN 4 o (PMap.get b m.memContents)) := by
      unfold Mem.loadbytes; simp only [hrp, ↓reduceIte]; rfl
    unfold BytesIn
    simp only [u32Bytes, List.length_cons, List.length_nil, Nat.reduceAdd, List.map_cons, List.map_nil]
    rw [show ((4 : Nat) : Int) = 4 from rfl, hlb]; congr 1
    have hget : Mem.getN 4 o (PMap.get b m.memContents) =
        [ZMap.get o (PMap.get b m.memContents), ZMap.get (o + 1) (PMap.get b m.memContents),
         ZMap.get (o + 2) (PMap.get b m.memContents), ZMap.get (o + 3) (PMap.get b m.memContents)] := by
      simp [Mem.getN, Int.add_assoc]
    rw [show sizeChunkNat .Mint32 = 4 from rfl] at hdec
    rw [hget] at hdec ⊢
    generalize ZMap.get o (PMap.get b m.memContents) = c0 at hdec ⊢
    generalize ZMap.get (o + 1) (PMap.get b m.memContents) = c1 at hdec ⊢
    generalize ZMap.get (o + 2) (PMap.get b m.memContents) = c2 at hdec ⊢
    generalize ZMap.get (o + 3) (PMap.get b m.memContents) = c3 at hdec ⊢
    cases c0 with
    | Undef => simp [decodeVal, projBytes, Archi.ptr64] at hdec
    | Fragment _ _ _ => simp [decodeVal, projBytes, Archi.ptr64] at hdec
    | Byte x0 =>
      cases c1 with
      | Undef => simp [decodeVal, projBytes, Archi.ptr64] at hdec
      | Fragment _ _ _ => simp [decodeVal, projBytes, Archi.ptr64] at hdec
      | Byte x1 =>
        cases c2 with
        | Undef => simp [decodeVal, projBytes, Archi.ptr64] at hdec
        | Fragment _ _ _ => simp [decodeVal, projBytes, Archi.ptr64] at hdec
        | Byte x2 =>
          cases c3 with
          | Undef => simp [decodeVal, projBytes, Archi.ptr64] at hdec
          | Fragment _ _ _ => simp [decodeVal, projBytes, Archi.ptr64] at hdec
          | Byte x3 =>
            simp only [decodeVal, projBytes, decodeInt, Option.map_some, revIfBe, Archi.bigEndian,
              Bool.false_eq_true, ↓reduceIte, intOfBytes, Int.zero_mul, Int.add_zero] at hdec
            have hval := Val.Vint.inj hdec
            have hx0 := x0.isLt; have hx1 := x1.isLt; have hx2 := x2.isLt; have hx3 := x3.isLt
            have hwu0 : Wrd.unsigned x0 = (x0.toNat : Int) := rfl
            have hwu1 : Wrd.unsigned x1 = (x1.toNat : Int) := rfl
            have hwu2 : Wrd.unsigned x2 = (x2.toNat : Int) := rfl
            have hwu3 : Wrd.unsigned x3 = (x3.toNat : Int) := rfl
            rw [hwu0, hwu1, hwu2, hwu3] at hval
            have hnat : x0.toNat + 256 * (x1.toNat + 256 * (x2.toNat + 256 * x3.toNat)) = v.toNat := by
              have hsum : (x0.toNat : Int) + ((x1.toNat : Int) + ((x2.toNat : Int) + (x3.toNat : Int) * 256) * 256) * 256 =
                  ((x0.toNat + 256 * (x1.toNat + 256 * (x2.toNat + 256 * x3.toNat)) : Nat) : Int) := by omega
              rw [hsum] at hval
              have h1 := congrArg BitVec.toNat hval
              have ha : (Wrd.repr 32 ((x0.toNat + 256 * (x1.toNat + 256 * (x2.toNat + 256 * x3.toNat)) : Nat) : Int)).toNat =
                  x0.toNat + 256 * (x1.toNat + 256 * (x2.toNat + 256 * x3.toNat)) := by
                have := LibMem.unsigned_repr (w := 32)
                  (z := ((x0.toNat + 256 * (x1.toNat + 256 * (x2.toNat + 256 * x3.toNat)) : Nat) : Int))
                  (by omega) (by omega)
                exact Int.ofNat.inj this
              omega
            have hbyte_eq : ∀ (x : Wrd 8) (k : Nat), x.toNat = k % 256 →
                Memval.Byte x = byteMv (UInt8.ofNat k) := by
              intro x k hxk
              simp only [byteMv]; congr 1; apply BitVec.eq_of_toNat_eq
              have hk8 : (UInt8.ofNat k).toNat = k % 256 := by simp
              have hr : (Wrd.repr 8 (UInt8.ofNat k).toNat).toNat = (UInt8.ofNat k).toNat := by
                have := LibMem.unsigned_repr (w := 8) (z := (UInt8.ofNat k).toNat)
                  (by omega) (by have := (UInt8.ofNat k).toNat_lt; omega)
                exact Int.ofNat.inj this
              omega
            simp only [List.cons.injEq, and_true]
            refine ⟨hbyte_eq x0 v.toNat (by omega),
                    hbyte_eq x1 (v.toNat / 256) (by omega),
                    hbyte_eq x2 (v.toNat / 65536) (by omega),
                    hbyte_eq x3 (v.toNat / 16777216) (by omega)⟩
  · cases hld

/-! ## 1. `LZ4_read32` -/

structure Read32Args where
  b : Block
  o : Nat
  b0 : UInt8
  b1 : UInt8
  b2 : UInt8
  b3 : UInt8

def read32Spec : WP.Spec where
  X := Read32Args
  Pre := fun m args x =>
    args = [.Vptr x.b (Ptrofs.repr x.o)] ∧
    BytesIn m x.b x.o [x.b0, x.b1, x.b2, x.b3] ∧
    x.o + 4 < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vint (Wrd.repr 32 (le32 x.b0 x.b1 x.b2 x.b3)) ∧ Pure m m'

theorem LZ4_read32_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_read32 read32Spec := by
  rintro m₀ args ⟨b, o, b0, b1, b2, b3⟩ ⟨rfl, hB0, hoBound⟩ hflat n
  dsimp only at hB0 hoBound
  cstep_entry LZ4_read32
  have hB_m : BytesIn m b o [b0, b1, b2, b3] := by mem_fact
  have hW_val : Mem.rangePerm m (m₀.nextblock + 1) 0 4 .Cur .Writable = true := by mem_valid
  have hw_val : Mem.weakValidPointer m (m₀.nextblock + 1) 0 = true :=
    weakValid_of_rangePerm_le hW_val (by omega) (by omega) (by omega)
  have hw_src : Mem.weakValidPointer m b o = true :=
    weakValid_of_bytesIn hB_m (by omega)
      (by simp only [List.length_cons, List.length_nil]; omega) (by simp)
  have hb_ne : b ≠ m₀.nextblock + 1 := by
    have hlt : b < m₀.nextblock := (block_of_bytesIn hflat.1 hB0 (by simp)).2
    somega
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨m₀.nextblock + 1, 0, b, o, [b0, b1, b2, b3]⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by step_val, hB_m,
      by simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Int.ofNat_zero, Int.zero_add]; exact hW_val,
      hw_val, hw_src, Or.inl hb_ne,
      by simp only [List.length_cons, List.length_nil]; omega,
      by simp only [List.length_cons, List.length_nil]; omega⟩
  step_after ⟨rfl, -, hcopied, hmod⟩
  step_link hmod
  have hval := load32_of_bytesIn_zero hcopied
  step_remember 1 hval
  csp_steps
  step_ret
  exact ⟨rfl, rfl, by step_frame⟩

theorem LZ4_read32_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_read32 (read32Spec.full ge fdC_LZ4_read32) :=
  (LZ4_read32_body S hS hC).ok

/-! ## 2. `LZ4_read_ARCH` (64-bit) -/

structure ReadArchArgs where
  b : Block
  o : Nat
  b0 : UInt8
  b1 : UInt8
  b2 : UInt8
  b3 : UInt8
  b4 : UInt8
  b5 : UInt8
  b6 : UInt8
  b7 : UInt8

def readArchSpec : WP.Spec where
  X := ReadArchArgs
  Pre := fun m args x =>
    args = [.Vptr x.b (Ptrofs.repr x.o)] ∧
    BytesIn m x.b x.o [x.b0, x.b1, x.b2, x.b3, x.b4, x.b5, x.b6, x.b7] ∧
    x.o + 8 < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vlong (Wrd.repr 64 (le64 x.b0 x.b1 x.b2 x.b3 x.b4 x.b5 x.b6 x.b7)) ∧ Pure m m'

theorem LZ4_read_ARCH_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_read_ARCH readArchSpec := by
  rintro m₀ args ⟨b, o, b0, b1, b2, b3, b4, b5, b6, b7⟩ ⟨rfl, hB0, hoBound⟩ hflat n
  dsimp only at hB0 hoBound
  cstep_entry LZ4_read_ARCH
  have hB_m : BytesIn m b o [b0, b1, b2, b3, b4, b5, b6, b7] := by mem_fact
  have hW_val : Mem.rangePerm m (m₀.nextblock + 1) 0 8 .Cur .Writable = true := by mem_valid
  have hw_val : Mem.weakValidPointer m (m₀.nextblock + 1) 0 = true :=
    weakValid_of_rangePerm_le hW_val (by omega) (by omega) (by omega)
  have hw_src : Mem.weakValidPointer m b o = true :=
    weakValid_of_bytesIn hB_m (by omega)
      (by simp only [List.length_cons, List.length_nil]; omega) (by simp)
  have hb_ne : b ≠ m₀.nextblock + 1 := by
    have hlt : b < m₀.nextblock := (block_of_bytesIn hflat.1 hB0 (by simp)).2
    somega
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨m₀.nextblock + 1, 0, b, o, [b0, b1, b2, b3, b4, b5, b6, b7]⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by step_val, hB_m,
      by simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Int.ofNat_zero, Int.zero_add]; exact hW_val,
      hw_val, hw_src, Or.inl hb_ne,
      by simp only [List.length_cons, List.length_nil]; omega,
      by simp only [List.length_cons, List.length_nil]; omega⟩
  step_after ⟨rfl, -, hcopied, hmod⟩
  step_link hmod
  have hval := load64_of_bytesIn_zero hcopied
  step_remember 1 hval
  csp_steps
  step_ret
  exact ⟨rfl, rfl, by step_frame⟩

theorem LZ4_read_ARCH_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_read_ARCH (readArchSpec.full ge fdC_LZ4_read_ARCH) :=
  (LZ4_read_ARCH_body S hS hC).ok

/-! ## 3. `LZ4_write16` and `LZ4_writeLE16` -/

structure Write16Args where
  b : Block
  o : Nat
  val : Nat

def write16Spec : WP.Spec where
  X := Write16Args
  Pre := fun m args x =>
    args = [.Vptr x.b (Ptrofs.repr x.o), .Vint (Wrd.repr 32 x.val)] ∧
    x.val < 2 ^ 16 ∧
    Mem.rangePerm m x.b x.o (x.o + 2) .Cur .Writable = true ∧
    x.o + 2 < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
    BytesIn m' x.b x.o (u16Bytes x.val) ∧
    Modif (rng x.b x.o (x.o + 2)) m m'

theorem LZ4_write16_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_write16 write16Spec := by
  rintro m₀ args ⟨b, o, val⟩ ⟨rfl, hval, hW0, hoBound⟩ hflat n
  dsimp only at hval hW0 hoBound
  cstep_entry LZ4_write16
  have hW_m : Mem.rangePerm m b o (o + 2) .Cur .Writable = true := by mem_fact
  have hw_dst : Mem.weakValidPointer m b o = true :=
    weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega)
  have hld_val : Mem.load .Mint16unsigned m (m₀.nextblock + 1) 0 = some (.Vint (Wrd.repr 32 val)) := by
    obtain ⟨ch, hch, hld⟩ := (hL.frame.blk 1 (by decide)).2 _ rfl
    have hch' : ch = .Mint16unsigned := Option.some.inj (hch.symm.trans rfl)
    subst hch'
    have hze : Wrd.zeroExt 16 (Wrd.repr 32 val) = Wrd.repr 32 val :=
      LibMem.zeroExt16_repr (by omega) (by omega)
    simpa [Val.loadResult, hze] using hld
  have hB_val : BytesIn m (m₀.nextblock + 1) 0 (u16Bytes val) := bytesIn_of_load16 hval hld_val
  have hw_val : Mem.weakValidPointer m (m₀.nextblock + 1) 0 = true :=
    weakValid_of_bytesIn hB_val (by omega) (by simp [u16Bytes]) (by simp [u16Bytes])
  have hb_ne : m₀.nextblock + 1 ≠ b := by
    have hlt : b < m₀.nextblock := (block_of_rangePerm hflat.1 hW0 (by omega)).2
    somega
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨b, o, m₀.nextblock + 1, 0, u16Bytes val⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by step_val, hB_val, by simpa [u16Bytes] using hW_m, hw_dst, hw_val, Or.inl hb_ne,
      by simp [u16Bytes]; omega, by simp [u16Bytes]⟩
  step_after ⟨rfl, -, hwritten, hmod⟩
  step_link hmod
  csp_steps
  step_ret_void
  refine ⟨rfl, rfl, ?_, by step_frame⟩
  mem_fact

theorem LZ4_write16_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_write16 (write16Spec.full ge fdC_LZ4_write16) :=
  (LZ4_write16_body S hS hC).ok

theorem LZ4_writeLE16_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_writeLE16 write16Spec := by
  rintro m₀ args ⟨b, o, val⟩ ⟨rfl, hval, hW0, hoBound⟩ hflat n
  dsimp only at hval hW0 hoBound
  cstep_entry LZ4_writeLE16
  csp_steps
  csp_call (LZ4_isLittleEndian_ok S hS)
  refine ⟨(), rfl, ?_⟩
  step_after ⟨rfl, rfl, hpure⟩
  step_link hpure
  csp_steps
  have hW_m : Mem.rangePerm m b o (o + 2) .Cur .Writable = true := by mem_fact
  csp_call (LZ4_write16_ok S hS hC)
  refine ⟨⟨b, o, val⟩, ?_, ?_⟩
  · spec_open
    have hze : Wrd.zeroExt 16 (Wrd.repr 32 val) = Wrd.repr 32 val :=
      LibMem.zeroExt16_repr (by omega) (by omega)
    exact ⟨by simp only [hze], hval, hW_m, hoBound⟩
  step_after ⟨rfl, rfl, hwritten, hmod⟩
  step_link hmod
  csp_steps
  step_ret_void
  refine ⟨rfl, rfl, ?_, by step_frame⟩
  mem_fact

theorem LZ4_writeLE16_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_writeLE16 (write16Spec.full ge fdC_LZ4_writeLE16) :=
  (LZ4_writeLE16_body S hS hC).ok

/-! ## 4. `LZ4_write32` -/

structure Write32Args where
  b : Block
  o : Nat
  val : Wrd 32

def write32Spec : WP.Spec where
  X := Write32Args
  Pre := fun m args x =>
    args = [.Vptr x.b (Ptrofs.repr x.o), .Vint x.val] ∧
    Mem.rangePerm m x.b x.o (x.o + 4) .Cur .Writable = true ∧
    x.o + 4 < 2 ^ 64
  Post := fun x _ m t v m' =>
    t = E0 ∧ v = .Vundef ∧
    BytesIn m' x.b x.o (u32Bytes x.val) ∧
    Modif (rng x.b x.o (x.o + 4)) m m'

theorem LZ4_write32_body (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    BodyOK S hS fdC_LZ4_write32 write32Spec := by
  rintro m₀ args ⟨b, o, val⟩ ⟨rfl, hW0, hoBound⟩ hflat n
  dsimp only at hW0 hoBound
  cstep_entry LZ4_write32
  have hW_m : Mem.rangePerm m b o (o + 4) .Cur .Writable = true := by mem_fact
  have hw_dst : Mem.weakValidPointer m b o = true :=
    weakValid_of_rangePerm_le hW_m (by omega) (by omega) (by omega)
  have hld_val : Mem.load .Mint32 m (m₀.nextblock + 1) 0 = some (.Vint val) := by
    obtain ⟨ch, hch, hld⟩ := (hL.frame.blk 1 (by decide)).2 _ rfl
    have hch' : ch = .Mint32 := Option.some.inj (hch.symm.trans rfl)
    subst hch'
    simpa [Val.loadResult] using hld
  have hB_val : BytesIn m (m₀.nextblock + 1) 0 (u32Bytes val) := bytesIn_of_load32 hld_val
  have hw_val : Mem.weakValidPointer m (m₀.nextblock + 1) 0 = true :=
    weakValid_of_bytesIn hB_val (by omega) (by simp [u32Bytes]) (by simp [u32Bytes])
  have hb_ne : m₀.nextblock + 1 ≠ b := by
    have hlt : b < m₀.nextblock := (block_of_rangePerm hflat.1 hW0 (by omega)).2
    somega
  csp_steps
  csp_call (memcpy_ok S hC)
  refine ⟨⟨b, o, m₀.nextblock + 1, 0, u32Bytes val⟩, ?_, ?_⟩
  · spec_open
    refine ⟨by step_val, hB_val, by simpa [u32Bytes] using hW_m, hw_dst, hw_val, Or.inl hb_ne,
      by simp [u32Bytes]; omega, by simp [u32Bytes]⟩
  step_after ⟨rfl, -, hwritten, hmod⟩
  step_link hmod
  csp_steps
  step_ret_void
  refine ⟨rfl, rfl, ?_, by step_frame⟩
  mem_fact

theorem LZ4_write32_ok (S : ExtSpec) (hS : LocalStore.ExtHides S) (hC : Libc S) :
    Transport.SpecOK S p fdC_LZ4_write32 (write32Spec.full ge fdC_LZ4_write32) :=
  (LZ4_write32_body S hS hC).ok

end Lz4Proof.Compress
