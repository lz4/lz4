import Lz4Proof.Program.Body

/-!
# Read-only constant globals of `lib/lz4.c`

`Lz4Consts m` states that the read-only lookup tables and constants of `lib/lz4.c`
(`inc32table`, `dec64table`, `rvl_error`) hold their initial values in memory `m`.
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP

/-- An array of `uint32_t` (`U32`) at block `b` and offset `o` holds values `xs`. -/
def U32sAt (m : Mem) (b : Block) (o : Nat) (xs : List Nat) : Prop :=
  ∀ i (h : i < xs.length),
    Mem.load .Mint32 m b (o + 4 * i) = some (.Vint (Wrd.repr 32 xs[i]))

/-- An array of `int32_t` (`int`) at block `b` and offset `o` holds values `xs`. -/
def I32sAt (m : Mem) (b : Block) (o : Nat) (xs : List Int) : Prop :=
  ∀ i (h : i < xs.length),
    Mem.load .Mint32 m b (o + 4 * i) = some (.Vint (Wrd.repr 32 xs[i]))

section Frame
variable {P Q : Mem.LocPred} {m m' : Mem}

@[mem_frame] theorem U32sAt.frame (h : Link P Q m m') (hwf : Mem.Wf m) {b : Block} {o : Nat}
    {xs : List Nat} (hA : U32sAt m b o xs)
    (h1 : ∀ i, (o : Int) ≤ i → i < o + 4 * xs.length → P b i) : U32sAt m' b o xs :=
  fun i hi => h.load hwf (hA i hi) fun k a c =>
    h1 k (by omega) (by simp only [MemoryChunk.size] at c; omega)

@[mem_frame] theorem I32sAt.frame (h : Link P Q m m') (hwf : Mem.Wf m) {b : Block} {o : Nat}
    {xs : List Int} (hA : I32sAt m b o xs)
    (h1 : ∀ i, (o : Int) ≤ i → i < o + 4 * xs.length → P b i) : I32sAt m' b o xs :=
  fun i hi => h.load hwf (hA i hi) fun k a c =>
    h1 k (by omega) (by simp only [MemoryChunk.size] at c; omega)

@[mem_valid] theorem U32sAt.block (hwf : Mem.Wf m) {b : Block} {o : Nat} {xs : List Nat}
    (hA : U32sAt m b o xs) : 0 < xs.length → 1 ≤ b ∧ b < m.nextblock := fun h =>
  block_of_load hwf (hA 0 h)

@[mem_valid] theorem I32sAt.block (hwf : Mem.Wf m) {b : Block} {o : Nat} {xs : List Int}
    (hA : I32sAt m b o xs) : 0 < xs.length → 1 ≤ b ∧ b < m.nextblock := fun h =>
  block_of_load hwf (hA 0 h)

end Frame

/-- `inc32table[8]` from `lib/lz4.c`: `{0, 1, 2, 1, 0, 4, 4, 4}`. -/
def inc32Table : List Nat := [0, 1, 2, 1, 0, 4, 4, 4]

/-- `dec64table[8]` from `lib/lz4.c`: `{0, 0, 0, -1, -4, 1, 2, 3}`. -/
def dec64Table : List Int := [0, 0, 0, -1, -4, 1, 2, 3]

/-- Sentinel `(size_t)(-1)` stored in global `rvl_error`. -/
abbrev rvlErrorConst : Nat := 18446744073709551615

/-- The read-only global tables and constants of `lib/lz4.c` are intact in memory `m`. -/
structure Lz4Consts (m : Mem) : Prop where
  inc32 : U32sAt m inc32table_blk 0 inc32Table
  dec64 : I32sAt m dec64table_blk 0 dec64Table
  rvlErr : Mem.load .Mint64 m rvl_error_blk 0 = some (.Vlong (Wrd.repr 64 rvlErrorConst))

attribute [step_fp_simp] inc32table_blk dec64table_blk rvl_error_blk

@[mem_frame] theorem Lz4Consts.frame {P Q : Mem.LocPred} {m m' : Mem}
    (h : Link P Q m m') (hwf : Mem.Wf m) (hC : Lz4Consts m)
    (h1 : ∀ i, (0 : Int) ≤ i → i < 32 → P inc32table_blk i)
    (h2 : ∀ i, (0 : Int) ≤ i → i < 32 → P dec64table_blk i)
    (h3 : ∀ i, (0 : Int) ≤ i → i < 8 → P rvl_error_blk i) : Lz4Consts m' :=
  ⟨U32sAt.frame h hwf hC.inc32 (fun i a c => h1 i a (by simpa [inc32Table] using c)),
   I32sAt.frame h hwf hC.dec64 (fun i a c => h2 i a (by simpa [dec64Table] using c)),
   h.load hwf hC.rvlErr (fun i a c => h3 i a (by simp only [MemoryChunk.size] at c; omega))⟩

@[mem_valid] theorem Lz4Consts.blocks {m : Mem} (hwf : Mem.Wf m) (hC : Lz4Consts m) :
    inc32table_blk < m.nextblock ∧ dec64table_blk < m.nextblock ∧ rvl_error_blk < m.nextblock :=
  ⟨(hC.inc32.block hwf (by decide)).2,
   (hC.dec64.block hwf (by decide)).2,
   (block_of_load hwf hC.rvlErr).2⟩

end Lz4Proof
