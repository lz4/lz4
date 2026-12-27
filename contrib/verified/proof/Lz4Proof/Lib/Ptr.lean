import SafeCompCert.CsemDirect.WP
import Lz4Proof.Lib.Long
import Lz4Proof.Lib.Attr
import Lz4Proof.Lib.Bytes

/-!
# Addresses and loads

The address of a cell is a block and an offset of the type `Ptrofs` (a 64-bit word). The
proofs use the offset as a mathematical integer: the lemmas of this file give the integer of
the offset expressions that the evaluation of C expressions makes.
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect WP

theorem maxUnsigned_eq : Ptrofs.maxUnsigned = 18446744073709551615 := by decide

/-- The offset `p + x` as an integer, if it is in the range of offsets. -/
theorem unsigned_add_repr (p : Ptrofs) {x : Int} (h0 : 0 ≤ x)
    (h1 : Ptrofs.unsigned p + x ≤ Ptrofs.maxUnsigned) :
    Ptrofs.unsigned (Ptrofs.add p (Ptrofs.repr x)) = Ptrofs.unsigned p + x := by
  have hp : 0 ≤ Ptrofs.unsigned p := by
    simp only [Ptrofs.unsigned, Wrd.unsigned]; omega
  have hmax := maxUnsigned_eq
  conv => lhs; rw [← ptrofs_repr_unsigned p, ptrofs_add_repr]
  exact ptrofs_unsigned_repr ⟨by omega, by omega⟩

attribute [step_ofs_simp] castIntLong_s castIntLong_u sub_repr add_repr mul_repr ofInt64_repr
  ofInts_repr ptrofs_mul_repr ptrofs_add_add_repr ptrofs_add_repr unsigned_add_repr Int.one_mul
  Int.mul_one WP.ptrofs_unsigned_repr Int.add_zero Int.zero_add

/-- The chunk of a pointer is the chunk of a 64-bit integer. -/
@[step_ofs_simp] theorem mptr_eq : MemoryChunk.Mptr = MemoryChunk.Mint64 := rfl

/-- A byte as a 64-bit value. -/
@[step_ofs_simp] theorem castIntLong_u_byte (x : UInt8) :
    castIntLong .Unsigned (Wrd.repr 32 (x.toNat : Int)) = Wrd.repr 64 (x.toNat : Int) :=
  castIntLong_u ⟨by omega, by have := x.toNat_lt; omega⟩

/-- The C value of a pointer to the offset `o` of the block `b`. The block 0 is not a block of
a memory: it is the null pointer. -/
def ptrVal (b : Block) (o : Nat) : Val :=
  if b = 0 then Val.Vnullptr else .Vptr b (Ptrofs.repr o)

theorem ptrVal_pos {b : Block} (h : 1 ≤ b) (o : Nat) : ptrVal b o = .Vptr b (Ptrofs.repr o) := by
  have : b ≠ 0 := by bomega
  simp [ptrVal, this]

@[step_ofs_simp] theorem ptrofs_zero_eq : Ptrofs.zero = Ptrofs.repr 0 := rfl

/-- The null pointer is the 64-bit integer 0. -/
@[step_ofs_simp] theorem vnullptr_eq : Val.Vnullptr = .Vlong (Wrd.repr 64 0) := rfl

@[step_ofs_simp] theorem ptrVal_null (o : Nat) : ptrVal 0 o = .Vlong (Wrd.repr 64 0) := rfl

@[step_ofs_simp] theorem loadResult_long (x : Wrd 64) :
    Val.loadResult .Mint64 (.Vlong x) = .Vlong x := rfl

@[step_ofs_simp] theorem loadResult_ptrVal (b : Block) (o : Nat) :
    Val.loadResult .Mint64 (ptrVal b o) = ptrVal b o := by
  unfold ptrVal
  split <;> rfl

@[step_ofs_simp] theorem loadResult_long_ptr (b : Block) (o : Ptrofs) :
    Val.loadResult .Mint64 (.Vptr b o) = .Vptr b o := rfl

/-- The cast of a byte to the type `uint8_t`. -/
@[step_ofs_simp] theorem zeroExt_byte (x : UInt8) :
    Wrd.zeroExt 8 (Wrd.repr 32 (x.toNat : Int)) = Wrd.repr 32 (x.toNat : Int) := by
  have hx := x.toNat_lt
  rw [zeroExt_repr (by decide) (by decide)]
  congr 1
  simp only [Int.reduceToNat, Int.reducePow]
  omega

/-- A load of a `bool` cell gives the Boolean value that the program stored. -/
@[step_ofs_simp] theorem loadResult_bool (b : Bool) :
    Val.loadResult .Mbool (Val.ofBool b) = Val.ofBool b := by
  cases b <;> rfl

/-- A byte that was stored in a cell of the type `uint8_t`. -/
@[step_ofs_simp] theorem loadResult_byte (x : UInt8) :
    Val.loadResult .Mint8unsigned (.Vint (Wrd.repr 32 (x.toNat : Int))) =
      .Vint (Wrd.repr 32 (x.toNat : Int)) := by
  show Val.Vint (Wrd.zeroExt 8 (Wrd.repr 32 (x.toNat : Int))) = _
  rw [zeroExt_byte]

/-- A number from 0 to 255 that was stored in a cell of the type `uint8_t`. -/
@[step_ofs_simp] theorem loadResult_byte_range {n : Int} (h : 0 ≤ n ∧ n < 256) :
    Val.loadResult .Mint8unsigned (.Vint (Wrd.repr 32 n)) = .Vint (Wrd.repr 32 n) := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, n = (k : Int) := ⟨n.toNat, by omega⟩
  have e : (UInt8.ofNat k).toNat = k := by
    simp only [UInt8.toNat_ofNat']
    omega
  have := loadResult_byte (UInt8.ofNat k)
  rw [e] at this
  exact this

/-- The value of `true` after the conversion to the type `bool`. The instance of the test is
the instance that the symbolic execution gives (its number 0 is `0 : I32`, not `Wrd.repr 32 0`):
`simp` compares the instances without the definition of `Wrd.repr`. -/
@[step_ofs_simp] theorem vint_bool_true :
    Val.Vint (@ite I32 (((Wrd.repr 32 1 : I32) == Wrd.repr 32 0) = true)
      (instDecidableEqBool ((Wrd.repr 32 1 : I32) == (0 : I32)) true) (Wrd.repr 32 0)
      (Wrd.repr 32 1)) = Val.ofBool true := rfl

/-- The value of `false` after the conversion to the type `bool`. -/
@[step_ofs_simp] theorem vint_bool_false :
    Val.Vint (@ite I32 (((Wrd.repr 32 0 : I32) == Wrd.repr 32 0) = true)
      (instDecidableEqBool ((Wrd.repr 32 0 : I32) == (0 : I32)) true) (Wrd.repr 32 0)
      (Wrd.repr 32 1)) = Val.ofBool false := rfl

/-- The unsigned comparisons, as the two basic comparisons. -/
@[step_ofs_simp] theorem cmpu_eq (x y : Wrd w) : Wrd.cmpu .Ceq x y = Wrd.eq x y := rfl
@[step_ofs_simp] theorem cmpu_ne (x y : Wrd w) : Wrd.cmpu .Cne x y = !Wrd.eq x y := rfl
@[step_ofs_simp] theorem cmpu_lt (x y : Wrd w) : Wrd.cmpu .Clt x y = Wrd.ltu x y := rfl
@[step_ofs_simp] theorem cmpu_le (x y : Wrd w) : Wrd.cmpu .Cle x y = !Wrd.ltu y x := rfl
@[step_ofs_simp] theorem cmpu_gt (x y : Wrd w) : Wrd.cmpu .Cgt x y = Wrd.ltu y x := rfl
@[step_ofs_simp] theorem cmpu_ge (x y : Wrd w) : Wrd.cmpu .Cge x y = !Wrd.ltu x y := rfl

/-- The integer of a literal of natural numbers. -/
@[step_ofs_simp] theorem natCast_ofNat' (n : Nat) :
    ((no_index (OfNat.ofNat n) : Nat) : Int) = OfNat.ofNat n := rfl

@[step_ofs_simp] theorem nat_sub_self' (a : Nat) : a - a = 0 := Nat.sub_self a

@[step_ofs_simp] theorem int_add_sub_cancel_left (a b : Int) : a + b - a = b := by omega

attribute [step_ofs_simp] length_data_toList

end Lz4Proof
