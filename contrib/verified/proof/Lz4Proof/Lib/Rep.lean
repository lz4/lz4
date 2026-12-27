import Lz4Proof.Lib.Mem
import Lz4Proof.Lib.Bytes
import Lz4Proof.Lib.Heap

/-!
# Structures of the C program in the memory

Each predicate of this file tells that an object of a C type is in the memory at a block and
an offset, and gives the Lean value that the object represents. Each predicate has a frame
lemma (attribute `mem_frame`) and a lemma for its block (attribute `mem_valid`).
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect WP
open SafeCompCert.Compress.MemSpec (BytesIn)

/-- A structure `reference_bytes` (`data`, `size`) at the block `b` and the offset `o`. Its bytes
are `bs`: they are at the block `db` and the offset `d`. -/
structure BytesAt (m : Mem) (b : Block) (o : Nat) (db : Block) (d : Nat) (bs : ByteArray) :
    Prop where
  data : Mem.load .Mint64 m b o = some (.Vptr db (Ptrofs.repr d))
  size : Mem.load .Mint64 m b (o + 8) = some (.Vlong (Wrd.repr 64 bs.size))
  bytes : BytesIn m db d bs.data.toList
  /-- The block of the bytes is a block of the memory (also if there are no bytes). -/
  valid : 1 ≤ db ∧ db < m.nextblock
  bound : o + 16 < 2 ^ 64 ∧ d + bs.size < 2 ^ 64

variable {P Q : Mem.LocPred} {m m' : Mem}

@[mem_frame] theorem BytesAt.frame (h : Link P Q m m') (hwf : Mem.Wf m) {b : Block} {o : Nat}
    {db : Block} {d : Nat} {bs : ByteArray} (hB : BytesAt m b o db d bs)
    (h1 : ∀ i, (o : Int) ≤ i → i < o + 16 → P b i)
    (h2 : ∀ i, (d : Int) ≤ i → i < d + bs.size → P db i) : BytesAt m' b o db d bs :=
  ⟨h.load hwf hB.data fun i a c => h1 i a (by simp only [MemoryChunk.size] at c; omega),
    h.load hwf hB.size fun i a c => h1 i (by omega) (by simp only [MemoryChunk.size] at c; omega),
    h.bytesIn hwf hB.bytes fun i a c => h2 i a c,
    ⟨hB.valid.1, Nat.lt_of_lt_of_le hB.valid.2 h.unch.nextblock⟩, hB.bound⟩

@[mem_valid] theorem BytesAt.block (hwf : Mem.Wf m) {b : Block} {o : Nat} {db : Block} {d : Nat}
    {bs : ByteArray} (hB : BytesAt m b o db d bs) : 1 ≤ b ∧ b < m.nextblock :=
  block_of_load hwf hB.data

@[mem_valid] theorem BytesAt.data_block (_hwf : Mem.Wf m) {b : Block} {o : Nat} {db : Block}
    {d : Nat} {bs : ByteArray} (hB : BytesAt m b o db d bs) : 1 ≤ db ∧ db < m.nextblock :=
  hB.valid

/-- A structure `reference_buffer` (`bytes`, `size`, `capacity`) at the block `b` and the offset
`o`. Its bytes are `bs`. They are at the start of the block `hb`, which `malloc` made for `cap`
bytes. If the buffer has no memory, `hb` is 0 (the null pointer) and `cap` is 0. -/
structure BufferAt (m : Mem) (b : Block) (o : Nat) (hb : Block) (cap : Nat) (bs : ByteArray) :
    Prop where
  bytes : Mem.load .Mint64 m b o = some (ptrVal hb 0)
  size : Mem.load .Mint64 m b (o + 8) = some (.Vlong (Wrd.repr 64 bs.size))
  capacity : Mem.load .Mint64 m b (o + 16) = some (.Vlong (Wrd.repr 64 cap))
  content : BytesIn m hb 0 bs.data.toList
  heap : 1 ≤ hb → HeapBlock m hb cap
  w0 : Mem.validAccess m .Mint64 b o .Writable = true
  w8 : Mem.validAccess m .Mint64 b (o + 8) .Writable = true
  w16 : Mem.validAccess m .Mint64 b (o + 16) .Writable = true
  bound : o + 24 < 2 ^ 64 ∧ bs.size ≤ cap ∧ cap < 2 ^ 64 ∧ (hb = 0 → cap = 0)
  valid : hb < m.nextblock ∧ hb ≠ b

/-- The locations that a function changes when it adds bytes to the buffer at the block `b` and
the offset `o`, with the bytes in the block `hb`: the structure and the block of the bytes. -/
@[reducible, step_fp_simp] def bufferFp (b : Block) (o : Nat) (hb : Block) : Mem.LocPred :=
  fun b' o' => rng b o (o + 24) b' o' ∨ b' = hb

@[mem_frame] theorem BufferAt.frame (h : Link P Q m m') (hwf : Mem.Wf m) {b : Block} {o : Nat}
    {hb : Block} {cap : Nat} {bs : ByteArray} (hB : BufferAt m b o hb cap bs)
    (h1 : ∀ i, (o : Int) ≤ i → i < o + 24 → P b i)
    (h2 : ∀ i, (o : Int) ≤ i → i < o + 24 → Q b i)
    (h3 : ∀ i, (-8 : Int) ≤ i → i < bs.size → 1 ≤ hb → P hb i)
    (h4 : ∀ i, (-8 : Int) ≤ i → i < cap → 1 ≤ hb → Q hb i) : BufferAt m' b o hb cap bs := by
  have ⟨hbo, hsz, hcap, hnull⟩ := hB.bound
  refine ⟨h.load hwf hB.bytes fun i a c => h1 i a (by simp only [MemoryChunk.size] at c; omega),
    h.load hwf hB.size fun i a c => h1 i (by omega) (by simp only [MemoryChunk.size] at c; omega),
    h.load hwf hB.capacity fun i a c =>
      h1 i (by omega) (by simp only [MemoryChunk.size] at c; omega),
    ?_, fun hpos => HeapBlock.frame h hwf (hB.heap hpos) (fun i a c => h3 i a (by omega) hpos)
      (fun i a c => h4 i a c hpos),
    h.validAccess hwf hB.w0 fun i a c => h2 i a (by simp only [MemoryChunk.size] at c; omega),
    h.validAccess hwf hB.w8 fun i a c =>
      h2 i (by omega) (by simp only [MemoryChunk.size] at c; omega),
    h.validAccess hwf hB.w16 fun i a c =>
      h2 i (by omega) (by simp only [MemoryChunk.size] at c; omega),
    hB.bound, ⟨Nat.lt_of_lt_of_le hB.valid.1 h.next_le, hB.valid.2⟩⟩
  rcases Nat.eq_zero_or_pos hb with h0 | hpos
  · have hz : bs.data.toList = [] := by
      have := hnull h0
      have hl : bs.data.toList.length = 0 := by rw [length_data_toList]; omega
      exact List.eq_nil_of_length_eq_zero hl
    rw [hz]
    exact bytesIn_nil _ _ _
  · exact h.bytesIn hwf hB.content fun i a c =>
      h3 i (by omega) (by rw [length_data_toList] at c; omega) hpos

/-- The empty buffer that has no memory. -/
theorem BufferAt.empty {b : Block} {o : Nat}
    (h0 : Mem.load .Mint64 m b o = some (.Vlong (Wrd.repr 64 0)))
    (h8 : Mem.load .Mint64 m b (o + 8) = some (.Vlong (Wrd.repr 64 0)))
    (h16 : Mem.load .Mint64 m b (o + 16) = some (.Vlong (Wrd.repr 64 0)))
    (w0 : Mem.validAccess m .Mint64 b o .Writable = true)
    (w8 : Mem.validAccess m .Mint64 b (o + 8) .Writable = true)
    (w16 : Mem.validAccess m .Mint64 b (o + 16) .Writable = true)
    (hbo : o + 24 < 2 ^ 64) (hnb : 1 ≤ m.nextblock) (hb : 1 ≤ b) :
    BufferAt m b o 0 0 ByteArray.empty :=
  ⟨h0, h8, h16, bytesIn_nil _ _ _, fun h => absurd h (by decide), w0, w8, w16,
    ⟨hbo, Nat.le_refl _, by decide, fun _ => rfl⟩, ⟨by bomega, by bomega⟩⟩

/-- A buffer after the program added the bytes `src` at its end. -/
theorem BufferAt.append {b : Block} {o : Nat} {hb : Block} {cap : Nat} {bs src : ByteArray}
    (h0 : Mem.load .Mint64 m b o = some (.Vptr hb (Ptrofs.repr 0)))
    (h8 : Mem.load .Mint64 m b (o + 8) =
      some (.Vlong (Wrd.repr 64 ((bs.size + src.size : Nat) : Int))))
    (h16 : Mem.load .Mint64 m b (o + 16) = some (.Vlong (Wrd.repr 64 cap)))
    (hc1 : BytesIn m hb 0 bs.data.toList) (hc2 : BytesIn m hb bs.size src.data.toList)
    (hH : HeapBlock m hb cap)
    (w0 : Mem.validAccess m .Mint64 b o .Writable = true)
    (w8 : Mem.validAccess m .Mint64 b (o + 8) .Writable = true)
    (w16 : Mem.validAccess m .Mint64 b (o + 16) .Writable = true)
    (hbo : o + 24 < 2 ^ 64) (hle : bs.size + src.size ≤ cap)
    (hv : 1 ≤ hb ∧ hb < m.nextblock ∧ hb ≠ b) : BufferAt m b o hb cap (bs ++ src) := by
  refine ⟨by rw [ptrVal_pos hv.1]; exact h0, by rw [append_size]; exact h8, h16, ?_, fun _ => hH,
    w0, w8, w16, ⟨hbo, by rw [append_size]; exact hle, hH.size, fun h => by bomega⟩,
    ⟨hv.2.1, hv.2.2⟩⟩
  rw [append_toList]
  refine bytesIn_append hc1 ?_
  rw [length_data_toList]
  simpa using hc2

/-- A buffer after the program added the byte `x` at its end. -/
theorem BufferAt.push {b : Block} {o : Nat} {hb : Block} {cap : Nat} {bs : ByteArray} {x : UInt8}
    (h0 : Mem.load .Mint64 m b o = some (.Vptr hb (Ptrofs.repr 0)))
    (h8 : Mem.load .Mint64 m b (o + 8) = some (.Vlong (Wrd.repr 64 ((bs.size + 1 : Nat) : Int))))
    (h16 : Mem.load .Mint64 m b (o + 16) = some (.Vlong (Wrd.repr 64 cap)))
    (hc1 : BytesIn m hb 0 bs.data.toList) (hc2 : BytesIn m hb bs.size [x])
    (hH : HeapBlock m hb cap)
    (w0 : Mem.validAccess m .Mint64 b o .Writable = true)
    (w8 : Mem.validAccess m .Mint64 b (o + 8) .Writable = true)
    (w16 : Mem.validAccess m .Mint64 b (o + 16) .Writable = true)
    (hbo : o + 24 < 2 ^ 64) (hle : bs.size + 1 ≤ cap)
    (hv : 1 ≤ hb ∧ hb < m.nextblock ∧ hb ≠ b) : BufferAt m b o hb cap (bs.push x) := by
  rw [push_eq_append]
  exact BufferAt.append (src := ByteArray.mk #[x]) h0 h8 h16 hc1 hc2 hH w0 w8 w16 hbo hle hv

@[mem_valid] theorem BufferAt.block (hwf : Mem.Wf m) {b : Block} {o : Nat} {hb : Block}
    {cap : Nat} {bs : ByteArray} (hB : BufferAt m b o hb cap bs) : 1 ≤ b ∧ b < m.nextblock :=
  block_of_load hwf hB.bytes

@[mem_valid] theorem BufferAt.heap_block (_hwf : Mem.Wf m) {b : Block} {o : Nat} {hb : Block}
    {cap : Nat} {bs : ByteArray} (hB : BufferAt m b o hb cap bs) :
    hb < m.nextblock ∧ hb ≠ b ∧ (hb = 0 → cap = 0) :=
  ⟨hB.valid.1, hB.valid.2, hB.bound.2.2.2⟩

/-- A structure `reference_sequence_array` (`items`, `size`) at the block `b` and the offset `o`: an
array of `n` sequences (24 bytes for each sequence) in the block `hb` of `malloc`. If the array
has no memory, `hb` is 0 (the null pointer). -/
structure SeqArrayAt (m : Mem) (b : Block) (o : Nat) (hb : Block) (n : Nat) : Prop where
  items : Mem.load .Mint64 m b o = some (ptrVal hb 0)
  size : Mem.load .Mint64 m b (o + 8) = some (.Vlong (Wrd.repr 64 n))
  heap : 1 ≤ hb → HeapBlock m hb (24 * n)
  w0 : Mem.validAccess m .Mint64 b o .Writable = true
  w8 : Mem.validAccess m .Mint64 b (o + 8) .Writable = true
  bound : o + 16 < 2 ^ 64 ∧ 24 * n < 2 ^ 64 ∧ (hb = 0 → n = 0)
  valid : hb < m.nextblock ∧ hb ≠ b

/-- The locations of an array in the memory: the structure (`size` bytes at the block `b` and
the offset `o`) and the block `hb` of the items. -/
@[reducible, step_fp_simp] def arrayFp (b : Block) (o : Nat) (size : Nat) (hb : Block) :
    Mem.LocPred :=
  fun b' o' => rng b o (o + size) b' o' ∨ b' = hb

@[mem_frame] theorem SeqArrayAt.frame (h : Link P Q m m') (hwf : Mem.Wf m) {b : Block} {o : Nat}
    {hb : Block} {n : Nat} (hA : SeqArrayAt m b o hb n)
    (h1 : ∀ i, (o : Int) ≤ i → i < o + 16 → P b i)
    (h2 : ∀ i, (o : Int) ≤ i → i < o + 16 → Q b i)
    (h3 : ∀ i, (-8 : Int) ≤ i → i < 0 → 1 ≤ hb → P hb i)
    (h4 : ∀ i, (-8 : Int) ≤ i → i < (24 * n : Nat) → 1 ≤ hb → Q hb i) :
    SeqArrayAt m' b o hb n :=
  ⟨h.load hwf hA.items fun i a c => h1 i a (by simp only [MemoryChunk.size] at c; omega),
    h.load hwf hA.size fun i a c => h1 i (by omega) (by simp only [MemoryChunk.size] at c; omega),
    fun hpos => HeapBlock.frame h hwf (hA.heap hpos) (fun i a c => h3 i a c hpos)
      (fun i a c => h4 i a c hpos),
    h.validAccess hwf hA.w0 fun i a c => h2 i a (by simp only [MemoryChunk.size] at c; omega),
    h.validAccess hwf hA.w8 fun i a c =>
      h2 i (by omega) (by simp only [MemoryChunk.size] at c; omega),
    hA.bound, ⟨Nat.lt_of_lt_of_le hA.valid.1 h.next_le, hA.valid.2⟩⟩

@[mem_valid] theorem SeqArrayAt.block (hwf : Mem.Wf m) {b : Block} {o : Nat} {hb : Block}
    {n : Nat} (hA : SeqArrayAt m b o hb n) : 1 ≤ b ∧ b < m.nextblock :=
  block_of_load hwf hA.items

@[mem_valid] theorem SeqArrayAt.heap_block (_hwf : Mem.Wf m) {b : Block} {o : Nat} {hb : Block}
    {n : Nat} (hA : SeqArrayAt m b o hb n) : hb < m.nextblock ∧ hb ≠ b ∧ (hb = 0 → n = 0) :=
  ⟨hA.valid.1, hA.valid.2, hA.bound.2.2⟩

/-- The empty array of sequences that has no memory. -/
theorem SeqArrayAt.empty {b : Block} {o : Nat}
    (h0 : Mem.load .Mint64 m b o = some (.Vlong (Wrd.repr 64 0)))
    (h8 : Mem.load .Mint64 m b (o + 8) = some (.Vlong (Wrd.repr 64 0)))
    (w0 : Mem.validAccess m .Mint64 b o .Writable = true)
    (w8 : Mem.validAccess m .Mint64 b (o + 8) .Writable = true)
    (hbo : o + 16 < 2 ^ 64) (hnb : 1 ≤ m.nextblock) (hb : 1 ≤ b) : SeqArrayAt m b o 0 0 :=
  ⟨h0, h8, fun h => absurd h (by decide), w0, w8, ⟨hbo, by decide, fun _ => rfl⟩,
    ⟨by bomega, by bomega⟩⟩

/-! ## Blocks of a frame -/

/-- The values of the fields of a structure `reference_block`: the type, the pointer to the content
(block `cb`, offset `co`; the block 0 is the null pointer), the size of the content, the byte
and `Block_Size` of an `RLE_Block`. -/
structure BlockDesc where
  ty : Nat
  cb : Block
  co : Nat
  len : Nat
  byte : UInt8
  bsize : Nat

/-- A structure `reference_block` at the block `b` and the offset `o` has the fields `x`. -/
structure BlockFields (m : Mem) (b : Block) (o : Nat) (x : BlockDesc) : Prop where
  type : Mem.load .Mint32 m b o = some (.Vint (Wrd.repr 32 x.ty))
  data : Mem.load .Mint64 m b (o + 8) = some (ptrVal x.cb x.co)
  size : Mem.load .Mint64 m b (o + 16) = some (.Vlong (Wrd.repr 64 x.len))
  byte : Mem.load .Mint8unsigned m b (o + 24) = some (.Vint (Wrd.repr 32 x.byte.toNat))
  bsize : Mem.load .Mint64 m b (o + 32) = some (.Vlong (Wrd.repr 64 x.bsize))

@[mem_frame] theorem BlockFields.frame (h : Link P Q m m') (hwf : Mem.Wf m) {b : Block} {o : Nat}
    {x : BlockDesc} (hF : BlockFields m b o x)
    (h1 : ∀ i, (o : Int) ≤ i → i < o + 40 → P b i) : BlockFields m' b o x :=
  ⟨h.load hwf hF.type fun i a c => h1 i a (by simp only [MemoryChunk.size] at c; omega),
    h.load hwf hF.data fun i a c => h1 i (by omega) (by simp only [MemoryChunk.size] at c; omega),
    h.load hwf hF.size fun i a c => h1 i (by omega) (by simp only [MemoryChunk.size] at c; omega),
    h.load hwf hF.byte fun i a c => h1 i (by omega) (by simp only [MemoryChunk.size] at c; omega),
    h.load hwf hF.bsize fun i a c =>
      h1 i (by omega) (by simp only [MemoryChunk.size] at c; omega)⟩

@[mem_valid] theorem BlockFields.block (hwf : Mem.Wf m) {b : Block} {o : Nat} {x : BlockDesc}
    (hF : BlockFields m b o x) : 1 ≤ b ∧ b < m.nextblock :=
  block_of_load hwf hF.type

/-- The structures `reference_block` for the list `xs` are at the start of the block `b` (40 bytes
for each structure). -/
structure BlocksIn (m : Mem) (b : Block) (xs : List BlockDesc) : Prop where
  get : ∀ i (h : i < xs.length), BlockFields m b (40 * i) xs[i]

theorem BlocksIn.nil (m : Mem) (b : Block) : BlocksIn m b [] := ⟨fun _ h => absurd h (by simp)⟩

theorem BlocksIn.snoc {b : Block} {xs : List BlockDesc} {x : BlockDesc} (h : BlocksIn m b xs)
    (hx : BlockFields m b (40 * xs.length) x) : BlocksIn m b (xs ++ [x]) := by
  refine ⟨fun i hi => ?_⟩
  by_cases hlt : i < xs.length
  · rw [List.getElem_append_left hlt]
    exact h.get i hlt
  · have : i = xs.length := by simp at hi; omega
    subst this
    simpa using hx

theorem BlocksIn.take_succ {b : Block} {xs : List BlockDesc} {i : Nat} (hi : i < xs.length)
    (h : BlocksIn m b (xs.take i)) (hx : BlockFields m b (40 * i) xs[i]) :
    BlocksIn m b (xs.take (i + 1)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  refine BlocksIn.snoc h ?_
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  exact hx

@[mem_frame] theorem BlocksIn.frame (h : Link P Q m m') (hwf : Mem.Wf m) {b : Block}
    {xs : List BlockDesc} (hB : BlocksIn m b xs)
    (h1 : ∀ i, (0 : Int) ≤ i → i < (40 * xs.length : Nat) → P b i) : BlocksIn m' b xs :=
  ⟨fun i hi => BlockFields.frame h hwf (hB.get i hi) fun k a c => h1 k (by omega) (by omega)⟩

/-- A structure `reference_block_array` (`items`, `size`, `capacity`) at the block `b` and the
offset `o`: the blocks `xs` are in the block `hb` of `malloc`, which has room for `cap` blocks. If
the array has no memory, `hb` is 0 (the null pointer) and `cap` is 0. -/
structure BlockArrayAt (m : Mem) (b : Block) (o : Nat) (hb : Block) (cap : Nat)
    (xs : List BlockDesc) : Prop where
  items : Mem.load .Mint64 m b o = some (ptrVal hb 0)
  size : Mem.load .Mint64 m b (o + 8) = some (.Vlong (Wrd.repr 64 xs.length))
  capacity : Mem.load .Mint64 m b (o + 16) = some (.Vlong (Wrd.repr 64 cap))
  elems : BlocksIn m hb xs
  heap : 1 ≤ hb → HeapBlock m hb (40 * cap)
  w0 : Mem.validAccess m .Mint64 b o .Writable = true
  w8 : Mem.validAccess m .Mint64 b (o + 8) .Writable = true
  w16 : Mem.validAccess m .Mint64 b (o + 16) .Writable = true
  bound : o + 24 < 2 ^ 64 ∧ xs.length ≤ cap ∧ 40 * cap < 2 ^ 64 ∧ (hb = 0 → cap = 0)
  valid : hb < m.nextblock ∧ hb ≠ b

@[mem_frame] theorem BlockArrayAt.frame (h : Link P Q m m') (hwf : Mem.Wf m) {b : Block}
    {o : Nat} {hb : Block} {cap : Nat} {xs : List BlockDesc} (hA : BlockArrayAt m b o hb cap xs)
    (h1 : ∀ i, (o : Int) ≤ i → i < o + 24 → P b i)
    (h2 : ∀ i, (o : Int) ≤ i → i < o + 24 → Q b i)
    (h3 : ∀ i, (-8 : Int) ≤ i → i < (40 * xs.length : Nat) → 1 ≤ hb → P hb i)
    (h4 : ∀ i, (-8 : Int) ≤ i → i < (40 * cap : Nat) → 1 ≤ hb → Q hb i) :
    BlockArrayAt m' b o hb cap xs := by
  have ⟨hbo, hsz, hcap, hnull⟩ := hA.bound
  refine ⟨h.load hwf hA.items fun i a c => h1 i a (by simp only [MemoryChunk.size] at c; omega),
    h.load hwf hA.size fun i a c => h1 i (by omega) (by simp only [MemoryChunk.size] at c; omega),
    h.load hwf hA.capacity fun i a c =>
      h1 i (by omega) (by simp only [MemoryChunk.size] at c; omega),
    ?_, fun hpos => HeapBlock.frame h hwf (hA.heap hpos) (fun i a c => h3 i a (by omega) hpos)
      (fun i a c => h4 i a c hpos),
    h.validAccess hwf hA.w0 fun i a c => h2 i a (by simp only [MemoryChunk.size] at c; omega),
    h.validAccess hwf hA.w8 fun i a c =>
      h2 i (by omega) (by simp only [MemoryChunk.size] at c; omega),
    h.validAccess hwf hA.w16 fun i a c =>
      h2 i (by omega) (by simp only [MemoryChunk.size] at c; omega),
    hA.bound, ⟨Nat.lt_of_lt_of_le hA.valid.1 h.next_le, hA.valid.2⟩⟩
  rcases Nat.eq_zero_or_pos hb with h0 | hpos
  · have hz : xs = [] := by
      have := hnull h0
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [hz]
    exact BlocksIn.nil _ _
  · exact BlocksIn.frame h hwf hA.elems fun i a c => h3 i (by omega) c hpos

@[mem_valid] theorem BlockArrayAt.block (hwf : Mem.Wf m) {b : Block} {o : Nat} {hb : Block}
    {cap : Nat} {xs : List BlockDesc} (hA : BlockArrayAt m b o hb cap xs) :
    1 ≤ b ∧ b < m.nextblock :=
  block_of_load hwf hA.items

@[mem_valid] theorem BlockArrayAt.heap_block (_hwf : Mem.Wf m) {b : Block} {o : Nat} {hb : Block}
    {cap : Nat} {xs : List BlockDesc} (hA : BlockArrayAt m b o hb cap xs) :
    hb < m.nextblock ∧ hb ≠ b ∧ (hb = 0 → cap = 0) :=
  ⟨hA.valid.1, hA.valid.2, hA.bound.2.2.2⟩

/-- The empty array of blocks that has no memory. -/
theorem BlockArrayAt.empty {b : Block} {o : Nat}
    (h0 : Mem.load .Mint64 m b o = some (.Vlong (Wrd.repr 64 0)))
    (h8 : Mem.load .Mint64 m b (o + 8) = some (.Vlong (Wrd.repr 64 0)))
    (h16 : Mem.load .Mint64 m b (o + 16) = some (.Vlong (Wrd.repr 64 0)))
    (w0 : Mem.validAccess m .Mint64 b o .Writable = true)
    (w8 : Mem.validAccess m .Mint64 b (o + 8) .Writable = true)
    (w16 : Mem.validAccess m .Mint64 b (o + 16) .Writable = true)
    (hbo : o + 24 < 2 ^ 64) (hnb : 1 ≤ m.nextblock) (hb : 1 ≤ b) : BlockArrayAt m b o 0 0 [] :=
  ⟨h0, h8, h16, BlocksIn.nil _ _, fun h => absurd h (by decide), w0, w8, w16,
    ⟨hbo, Nat.le_refl _, by decide, fun _ => rfl⟩, ⟨by bomega, by bomega⟩⟩

end Lz4Proof
