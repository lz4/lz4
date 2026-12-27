import SafeCompCert.CsemDirect.WP
import SafeCompCert.Compress.MemSpec
import Lz4Proof.Lib.Ptr
import Lz4Proof.Lib.Link
import Lz4Proof.Lib.Bytes

/-!
# Loads

Lemmas that give the value of a load from a fact about the memory.
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect WP
open SafeCompCert.Compress.MemSpec (BytesIn)

/-- A load at an address is a load at the block and the integer offset of the address. -/
theorem loadv_of_load {chunk : MemoryChunk} {m : Mem} {b : Block} {P : Ptrofs} {v : Val}
    (h : Mem.load chunk m b (Ptrofs.unsigned P) = some v) :
    Mem.loadv chunk m (.Vptr b P) = some v := h

/-- A byte of a range of bytes. -/
theorem bytesIn_load_at {m : Mem} {b : Block} {o : Int} {bs : List UInt8} (hB : BytesIn m b o bs)
    {x : Int} (h0 : o ≤ x) (h1 : x < o + bs.length) :
    Mem.load .Mint8unsigned m b x =
      some (.Vint (Wrd.repr 32 ((bs.getD (x - o).toNat 0).toNat : Int))) := by
  have hi : (x - o).toNat < bs.length := by omega
  have := bytesIn_load hB hi
  rw [show o + ((x - o).toNat : Int) = x by omega] at this
  rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- A part of a range of bytes. -/
theorem bytesIn_window {m : Mem} {b : Block} {o : Int} {bs : List UInt8} (hB : BytesIn m b o bs)
    (k n : Nat) (h : k + n ≤ bs.length) : BytesIn m b (o + k) ((bs.drop k).take n) := by
  have := LibMem.loadbytes_window (N := bs.length) (k := k) (n := n) hB h
  simp only [BytesIn, List.length_take, List.length_drop]
  rw [show min n (bs.length - k) = n by omega, this, List.map_take, List.map_drop]

/-- The bytes of a part of a `ByteArray`. -/
theorem bytesIn_extract {m : Mem} {b : Block} {o : Int} {data : ByteArray}
    (hB : BytesIn m b o data.data.toList) (i j : Nat) (h1 : i ≤ j) (h2 : j ≤ data.size) :
    BytesIn m b (o + i) (data.extract i j).data.toList := by
  rw [extract_toList]
  exact bytesIn_window hB i (j - i) (by rw [length_data_toList]; omega)

/-- The condition `zdivides` of an access (the alignment), as arithmetic. -/
theorem zdivides_of {a n : Int} (ha : 0 < a) (h : n % a = 0) : zdivides a n = true := by
  have hne : a ≠ 0 := by omega
  simp [zdivides, zmod, hne, Int.fmod_eq_emod_of_nonneg n (Int.le_of_lt ha), h]

variable {ge : CGenv} {f : Function} {e : CEnv} {m₀ m : Mem} {W : Mem.LocPred}
  {vs : List (Option Val)}

/-- An access to a local of the function that is in the memory (a structure, an array, or a
local with an address): the cells of the local can be read and written. -/
theorem validAccess_local (hL : Loc ge f e m₀ W m vs) {j : Nat} (hj : j < vs.length)
    {chunk : MemoryChunk} {o : Int} (h0 : 0 ≤ o)
    (h1 : ∀ hj' : j < (decls f).length,
      o + chunk.size ≤ sizeof ge.genvCenv ((decls f)[j]'hj').2)
    (hal : 0 < chunk.align ∧ o % chunk.align = 0) (p : Permission) :
    Mem.validAccess m chunk (m₀.nextblock + j) o p = true := by
  have hj' : j < (decls f).length := by rw [← hL.frame.len]; exact hj
  exact hL.validAccess_local hj' h0 (h1 hj') (zdivides_of hal.1 hal.2) p

/-- The cells of a local of the function that is in the memory (a structure or an array) can be
written. -/
theorem rangePerm_local (hL : Loc ge f e m₀ W m vs) {j : Nat} (hj : j < vs.length) {hi : Int}
    (h1 : ∀ hj' : j < (decls f).length, hi ≤ sizeof ge.genvCenv ((decls f)[j]'hj').2)
    (p : Permission) : Mem.rangePerm m (m₀.nextblock + j) 0 hi .Cur p = true := by
  have hj' : j < (decls f).length := by rw [← hL.frame.len]; exact hj
  exact (rangePerm_iff m _ .Cur p 0 hi).2 fun x hx1 hx2 =>
    perm_of_freeable ((hL.lblock hj').perm x hx1 (by have := h1 hj'; omega))

end Lz4Proof
