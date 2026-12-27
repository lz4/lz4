
/-!
# `ByteArray` and lists of bytes

The memory predicates use lists of bytes. The Lean decoder uses `ByteArray`. The
list of a `ByteArray` is `bytes.data.toList`.
-/

namespace Lz4Proof

theorem toList_loop (bytes : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bytes i r = r.reverse ++ bytes.data.toList.drop i := by
  fun_induction ByteArray.toList.loop bytes i r with
  | case1 i r h ih =>
    rw [ih]
    have hi : i < bytes.data.toList.length := by simpa using h
    rw [List.drop_eq_getElem_cons hi]
    simp [ByteArray.get!, getElem!_pos, h]
  | case2 i r h =>
    have : bytes.data.toList.length ≤ i := by simpa using h
    simp [List.drop_eq_nil_of_le this]

/-- The list of a `ByteArray`. -/
theorem toList_eq (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  unfold ByteArray.toList
  rw [toList_loop]
  simp

theorem size_eq (bytes : ByteArray) : bytes.size = bytes.data.toList.length := rfl

/-- The length of the list of a `ByteArray` is its size. -/
theorem length_data_toList (bytes : ByteArray) : bytes.data.toList.length = bytes.size := rfl

/-- The byte number `i`, or nothing after the last byte. -/
theorem getElem?_eq (bytes : ByteArray) (i : Nat) : bytes[i]? = bytes.data.toList[i]? := by
  by_cases h : i < bytes.size
  · have h' : i < bytes.data.toList.length := by rw [← size_eq]; exact h
    rw [getElem?_pos bytes i h, List.getElem?_eq_getElem h']
    rfl
  · have h' : bytes.data.toList.length ≤ i := by rw [← size_eq]; omega
    rw [getElem?_neg bytes i h, List.getElem?_eq_none h']

theorem extract_size (data : ByteArray) (i j : Nat) (h : j ≤ data.size) :
    (data.extract i j).size = j - i := by
  simp [ByteArray.size_extract]; omega

theorem extract_toList (data : ByteArray) (i j : Nat) :
    (data.extract i j).data.toList = (data.data.toList.drop i).take (j - i) := by
  simp [ByteArray.data_extract]

/-- The byte number `i` of `data` (0 after the last byte). -/
@[reducible] def byteAt (data : ByteArray) (i : Nat) : UInt8 := data.data.toList.getD i 0

theorem getElem!_eq_byteAt (data : ByteArray) (i : Nat) : data[i]! = byteAt data i := by
  rw [byteAt, List.getD_eq_getElem?_getD, ← getElem?_eq, getElem!_def]
  cases data[i]? <;> rfl

theorem extract_byteAt (data : ByteArray) (i : Nat) :
    byteAt (data.extract i (i + 1)) 0 = byteAt data i := by
  simp [byteAt, List.getD_eq_getElem?_getD]

theorem append_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  simp [ByteArray.data_append]

theorem push_toList (a : ByteArray) (x : UInt8) :
    (a.push x).data.toList = a.data.toList ++ [x] := by
  simp [ByteArray.data_push]

theorem append_size (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  simp [ByteArray.size_append]

theorem push_size (a : ByteArray) (x : UInt8) : (a.push x).size = a.size + 1 := by
  simp [ByteArray.size_push]

theorem push_eq_append (a : ByteArray) (x : UInt8) : a.push x = a ++ ByteArray.mk #[x] := by
  apply ByteArray.ext
  simp [ByteArray.data_push, ByteArray.data_append]

end Lz4Proof
