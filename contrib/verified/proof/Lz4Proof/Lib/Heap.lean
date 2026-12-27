import SafeCompCert.LibcMallocMay
import SafeCompCert.CsemDirect.Exec.Libc
import Lz4Proof.Lib.Link
import Lz4Proof.Lib.Mem
import Lz4Proof.Lib.Result

/-!
# Blocks of `malloc`

The reference decoder gets memory with `malloc` and releases it with `free`. `malloc` can
fail: then it gives the null pointer, and the trace of the program has one event
(`LibcMallocMay.oomEvent`).
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect WP
open SafeCompCert.LibcMallocMay (oomEvent MallocMaySem MayFail mallocSig)

/-- The block `b` is a block that `malloc` made for `n` bytes: `free` can release it. The bytes
are at the offsets 0 to `n - 1`; the size is at the offset -8. -/
structure HeapBlock (m : Mem) (b : Block) (n : Nat) : Prop where
  header : Mem.load .Mint64 m b (-8) = some (.Vlong (Wrd.repr 64 n))
  perm : Mem.rangePerm m b (-8) n .Cur .Freeable = true
  size : n < 2 ^ 64

variable {P Q : Mem.LocPred} {m m' : Mem}

@[mem_frame] theorem HeapBlock.frame (h : Link P Q m m') (hwf : Mem.Wf m) {b : Block} {n : Nat}
    (hH : HeapBlock m b n) (h1 : ∀ i, (-8 : Int) ≤ i → i < 0 → P b i)
    (h2 : ∀ i, (-8 : Int) ≤ i → i < n → Q b i) : HeapBlock m' b n :=
  ⟨h.load hwf hH.header fun i a c => h1 i a (by simp only [MemoryChunk.size] at c; omega),
    h.rangePerm hwf hH.perm h2, hH.size⟩

@[mem_valid] theorem HeapBlock.block (hwf : Mem.Wf m) {b : Block} {n : Nat}
    (hH : HeapBlock m b n) : 1 ≤ b ∧ b < m.nextblock :=
  block_of_load hwf hH.header

/-- The bytes of a block of `malloc` can be written. -/
theorem HeapBlock.writable {b : Block} {n : Nat} (hH : HeapBlock m b n) {lo hi : Int}
    (h0 : -8 ≤ lo) (h1 : hi ≤ n) : Mem.rangePerm m b lo hi .Cur .Writable = true :=
  (rangePerm_iff m b .Cur .Writable lo hi).2 fun o a c =>
    perm_of_freeable ((rangePerm_iff m b .Cur .Freeable (-8) n).1 hH.perm o (by omega) (by omega))

/-- A cell of a block of `malloc` can be written. -/
theorem HeapBlock.validAccess {b : Block} {n : Nat} (hH : HeapBlock m b n) {chunk : MemoryChunk}
    {o : Int} (h0 : 0 ≤ o) (h1 : o + chunk.size ≤ n)
    (hal : 0 < chunk.align ∧ o % chunk.align = 0) :
    Mem.validAccess m chunk b o .Writable = true := by
  simp only [Mem.validAccess, Bool.and_eq_true]
  exact ⟨hH.writable (by omega) h1, zdivides_of hal.1 hal.2⟩

/-- A cell in a range that has a permission. -/
theorem validAccess_of_rangePerm {b : Block} {lo hi : Int} {p : Permission}
    (h : Mem.rangePerm m b lo hi .Cur p = true) {chunk : MemoryChunk} {o : Int}
    (h0 : lo ≤ o) (h1 : o + chunk.size ≤ hi) (hal : 0 < chunk.align ∧ o % chunk.align = 0) :
    Mem.validAccess m chunk b o p = true := by
  simp only [Mem.validAccess, Bool.and_eq_true]
  refine ⟨(rangePerm_iff m b .Cur p o (o + chunk.size)).2 fun x a c => ?_, zdivides_of hal.1 hal.2⟩
  exact (rangePerm_iff m b .Cur p lo hi).1 h x (by omega) (by omega)

@[mem_valid] theorem block_of_rangePerm (hwf : Mem.Wf m) {b : Block} {lo hi : Int}
    {p : Permission} (h : Mem.rangePerm m b lo hi .Cur p = true) :
    lo < hi → 1 ≤ b ∧ b < m.nextblock := fun hlt =>
  block_of_perm hwf ((rangePerm_iff m b .Cur p lo hi).1 h lo (Int.le_refl _) hlt)

/-! ## Pointers to blocks of `malloc` -/

/-- A cast of a pointer to a pointer type does not change the pointer. -/
theorem semCast_ptrVal (b : Block) (o : Nat) (t1 t2 : CType) (a1 a2 : Attr) (m : Mem) :
    semCast (ptrVal b o) (.Tpointer t1 a1) (.Tpointer t2 a2) m = some (ptrVal b o) := by
  unfold ptrVal
  split <;> rfl

/-- The pointer to the start of a block of `malloc` can be compared with the null pointer. -/
theorem HeapBlock.weakValid {b : Block} {n : Nat} (hH : HeapBlock m b n) :
    Mem.weakValidPointer m b 0 = true := by
  simp only [Mem.weakValidPointer, Mem.validPointer, Bool.or_eq_true]
  exact Or.inr (perm_nonempty' ((rangePerm_iff m b .Cur .Freeable (-8) n).1 hH.perm (0 - 1)
    (by omega) (by omega)))

/-- `p != NULL` for a pointer `p` to the start of a block of `malloc`: 1. -/
theorem cmp_ne_null {ce : CompositeEnv} {b : Block} {o : Ptrofs} {n : Nat} {t1 t2 : CType}
    {a1 a2 : Attr} (hH : HeapBlock m b n) (ho : Ptrofs.unsigned o = 0) :
    semBinaryOperation ce .One (.Vptr b o) (.Tpointer t1 a1) (.Vlong (Wrd.repr 64 0))
      (.Tpointer t2 a2) m = some (Val.ofBool true) := by
  have hw := hH.weakValid
  rw [← ho] at hw
  simp only [Mem.weakValidPointer] at hw
  simp only [semBinaryOperation, semCmp, classifyCmp, typeconv, cmpPtr, Archi.ptr64, ite_true,
    Val.cmpluBool, Bool.not_true, Bool.false_eq_true, ite_false, hw, Bool.and_true]
  rfl

/-- `p == NULL` for a pointer `p` to the start of a block of `malloc`: 0. -/
theorem cmp_eq_null_heap {ce : CompositeEnv} {b : Block} {o : Ptrofs} {n : Nat} {t1 t2 : CType}
    {a1 a2 : Attr} (hH : HeapBlock m b n) (ho : Ptrofs.unsigned o = 0) :
    semBinaryOperation ce .Oeq (.Vptr b o) (.Tpointer t1 a1) (.Vlong (Wrd.repr 64 0))
      (.Tpointer t2 a2) m = some (Val.ofBool false) := by
  have hw := hH.weakValid
  rw [← ho] at hw
  exact cmp_eq_null rfl hw

/-! ## Bytes that the program writes -/

theorem encodeVal_byte (x : UInt8) :
    encodeVal .Mint8unsigned (.Vint (Wrd.repr 32 (x.toNat : Int))) = [byteMv x] := by
  have hx := x.toNat_lt
  simp only [encodeVal, encodeInt, bytesOfInt, injBytes, revIfBe, Archi.bigEndian, byteMv,
    List.map, Bool.false_eq_true, ↓reduceIte]
  rw [LibMem.unsigned_repr (by omega) (by omega)]

/-- The byte that a store wrote. -/
theorem bytesIn_store_byte {b : Block} {o : Int} {x : UInt8} (hb : 1 ≤ b)
    (hs : Mem.store .Mint8unsigned m b o (.Vint (Wrd.repr 32 (x.toNat : Int))) = some m') :
    BytesIn m' b o [x] := by
  have h1 := Mem.store_to_storebytes hs
  rw [encodeVal_byte] at h1
  exact Mem.loadbytes_storebytes_same hb h1

theorem bytesIn_append {b : Block} {o : Int} {l₁ l₂ : List UInt8} (h₁ : BytesIn m b o l₁)
    (h₂ : BytesIn m b (o + l₁.length) l₂) : BytesIn m b o (l₁ ++ l₂) := by
  have := LibMem.loadbytes_concat h₁ h₂
  simp only [BytesIn, List.length_append, List.map_append]
  exact this

/-- One more byte of a list is in the memory. -/
theorem bytesIn_take_succ {b : Block} {o : Int} {l : List UInt8} {i : Nat} (hi : i < l.length)
    (h₁ : BytesIn m b o (l.take i)) (h₂ : BytesIn m b (o + i) [l.getD i 0]) :
    BytesIn m b o (l.take (i + 1)) := by
  have e : l.take (i + 1) = l.take i ++ [l.getD i 0] := by
    rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  rw [e]
  refine bytesIn_append h₁ ?_
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  exact h₂

/-- One more equal byte is in the memory. -/
theorem bytesIn_replicate_succ {b : Block} {o : Int} {x : UInt8} {i : Nat}
    (h₁ : BytesIn m b o (List.replicate i x)) (h₂ : BytesIn m b (o + i) [x]) :
    BytesIn m b o (List.replicate (i + 1) x) := by
  rw [List.replicate_succ']
  refine bytesIn_append h₁ ?_
  rw [List.length_replicate]
  exact h₂

/-! ## `malloc` -/

/-- The result of a `malloc` that did not fail: a new block for `n` bytes; the other blocks
are not changed. -/
theorem malloc_facts {ge : Senv} {n : Nat} (hn : n < 2 ^ 64) (hwf : Mem.Wf m) {t : Trace}
    {v : Val} (h : ExtcallMallocSem ge [.Vlong (Wrd.repr 64 n)] m t v m') :
    t = E0 ∧ v = .Vptr m.nextblock Ptrofs.zero ∧ HeapBlock m' m.nextblock n ∧ Pure m m' ∧
      m.nextblock < m'.nextblock := by
  generalize hva : [Val.Vlong (Wrd.repr 64 (n : Int))] = va at h
  cases h with
  | extcall_malloc_sem_intro sz _ ma b _ ha hs =>
    have hsz : sz = Ptrofs.repr n := by
      have h1 := (List.cons.inj hva).1
      rw [Exec.vptrofs_eq] at h1
      exact (Val.Vlong.inj h1).symm
    subst hsz
    have hma : ma = (Mem.alloc m (-MemoryChunk.Mptr.size) (Ptrofs.unsigned (Ptrofs.repr n))).1 :=
      congrArg Prod.fst ha.symm
    have hb : b = m.nextblock := congrArg Prod.snd ha.symm
    subst hma hb
    have hun : Ptrofs.unsigned (Ptrofs.repr (n : Int)) = n :=
      ptrofs_unsigned_repr ⟨Int.natCast_nonneg n, by exact_mod_cast hn⟩
    rw [hun] at hs
    have hnb := hwf.nextblockPos
    have hu : Mem.UnchangedOn (fun b' _ => b' ≠ m.nextblock) m m' :=
      Mem.unchangedOn_trans (Mem.alloc_unchangedOn _ m _ _)
        (LocalStore.store_unchanged (P := fun b' => b' ≠ m.nextblock) hs (by simp))
    have hne : ∀ b', Mem.validBlock m b' = true → b' ≠ m.nextblock := fun b' hv => by
      have : b' < m.nextblock := by simpa [Mem.validBlock] using hv
      bomega
    refine ⟨rfl, rfl, ⟨?_, ?_, hn⟩, ⟨Mem.unchangedOn_mono hu fun b' _ _ hv => hne b' hv, ?_⟩, ?_⟩
    · have := Mem.load_store_same hnb hs
      rw [Exec.vptrofs_eq] at this
      exact this
    · refine (rangePerm_iff _ _ _ _ _ _).2 fun o h1 h2 => ?_
      rw [Mem.perm_store hs]
      exact LibMem.perm_alloc_fresh hnb h1 h2
    · intro b' o k p _ hp
      have hv := LibMem.validBlock_of_perm hwf hp
      rw [← hu.perm b' o k p (hne b' hv) hv]
      exact hp
    · rw [Mem.nextblock_store hs]
      exact Nat.lt_succ_self _

/-- `malloc` has a result for each size. -/
theorem malloc_exists (ge : Senv) (n : Nat) (hwf : Mem.Wf m) :
    ∃ v m', ExtcallMallocSem ge [.Vlong (Wrd.repr 64 n)] m E0 v m' := by
  have hnb := hwf.nextblockPos
  have hva : Mem.validAccess (Mem.alloc m (-MemoryChunk.Mptr.size)
      (Ptrofs.unsigned (Ptrofs.repr n))).1 MemoryChunk.Mptr m.nextblock (-MemoryChunk.Mptr.size)
      .Writable = true := by
    simp only [Mem.validAccess, Bool.and_eq_true]
    refine ⟨(rangePerm_iff _ _ _ _ _ _).2 fun o h1 h2 => ?_, by decide⟩
    refine LibMem.perm_alloc_fresh hnb h1 ?_
    have h0 : (0 : Int) ≤ Ptrofs.unsigned (Ptrofs.repr n) := by
      simp only [Ptrofs.unsigned, Wrd.unsigned]; omega
    have : MemoryChunk.Mptr.size = 8 := by decide
    omega
  obtain ⟨m', hs⟩ := LibMem.store_exists_of_validAccess hva (Val.Vptrofs (Ptrofs.repr n))
  have := ExtcallMallocSem.extcall_malloc_sem_intro (ge := ge) (Ptrofs.repr n) m _ _ m' rfl hs
  rw [Exec.vptrofs_eq] at this
  exact ⟨_, m', this⟩

/-! ## `free` -/

theorem nullptr_ne_ptr (b : Block) (o : Ptrofs) : Val.Vnullptr ≠ .Vptr b o := by
  rw [show Val.Vnullptr = Val.Vlong 0 from rfl]
  intro h
  cases h

/-- `free` of a block of `malloc`: the other blocks are not changed. -/
theorem free_facts {ge : Senv} (hwf : Mem.Wf m) {va : List Val} {t : Trace} {v : Val}
    (h : ExtcallFreeSem ge va m t v m') (b : Block) (hva : va = [.Vptr b Ptrofs.zero]) :
    t = E0 ∧ Link (fun x _ => x ≠ b) (fun x _ => x ≠ b) m m' := by
  cases h with
  | extcall_free_sem_ptr b' lo sz _ _ hl hf =>
    have hb : b' = b := by
      injection hva with h1 _
      injection h1
    rw [hb] at hf
    have hu := LocalStore.free_unchanged (P := fun x => x ≠ b) hf (by simp)
    refine ⟨rfl, hu, fun x o k p hx hp => ?_⟩
    rw [← hu.perm x o k p hx (LibMem.validBlock_of_perm hwf hp)]
    exact hp
  | extcall_free_sem_null =>
    injection hva with h1 _
    exact absurd h1 (nullptr_ne_ptr _ _)

/-- `free` can release a block of `malloc`. -/
theorem free_exists (ge : Senv) {b : Block} {n : Nat} (hH : HeapBlock m b n) :
    ∃ v m', ExtcallFreeSem ge [.Vptr b Ptrofs.zero] m E0 v m' := by
  have hun : Ptrofs.unsigned (Ptrofs.repr (n : Int)) = n :=
    ptrofs_unsigned_repr ⟨Int.natCast_nonneg n, by exact_mod_cast hH.size⟩
  have hz : Ptrofs.unsigned Ptrofs.zero = 0 := rfl
  have hsize : MemoryChunk.Mptr.size = 8 := by decide
  have hfree : ∃ m', Mem.free m b (Ptrofs.unsigned Ptrofs.zero - MemoryChunk.Mptr.size)
      (Ptrofs.unsigned Ptrofs.zero + Ptrofs.unsigned (Ptrofs.repr n)) = some m' := by
    unfold Mem.free
    rw [hz, hun, hsize, show (0 : Int) - 8 = -8 by decide, Int.zero_add, hH.perm]
    exact ⟨_, rfl⟩
  obtain ⟨m', hf⟩ := hfree
  refine ⟨_, m', .extcall_free_sem_ptr b Ptrofs.zero (Ptrofs.repr n) m m' ?_ hf⟩
  rw [hz, hsize, show (0 : Int) - 8 = -8 by decide, Exec.vptrofs_eq]
  exact hH.header

/-- `free(NULL)` does nothing. -/
theorem free_null_facts {ge : Senv} {va : List Val} {t : Trace} {v : Val}
    (h : ExtcallFreeSem ge va m t v m') (hva : va = [Val.Vnullptr]) : t = E0 ∧ m' = m := by
  cases h with
  | extcall_free_sem_ptr b' lo sz _ _ hl hf =>
    injection hva with h1 _
    exact absurd h1.symm (nullptr_ne_ptr _ _)
  | extcall_free_sem_null => exact ⟨rfl, rfl⟩

/-! ## Lack of memory -/

/-- The trace of a call `malloc(n)` that failed. -/
def oomTrace (n : Nat) : Trace := [oomEvent "malloc" [Wrd.repr 64 n]]

/-- The C value of `REFERENCE_OUT_OF_MEMORY`. -/
abbrev oomVal : Val := .Vint (Wrd.repr 32 38)

/-- The function did not get memory: its result is `REFERENCE_OUT_OF_MEMORY`. Its trace is empty, or
is the event of the call of `malloc` that failed. -/
def Oom (t : Trace) (v : Val) : Prop := v = oomVal ∧ (t = E0 ∨ ∃ n, t = oomTrace n)

/-- The outcome of a C function that gets memory and has no other cause of failure: the
function gave `REFERENCE_OK` and `ok` is true, or the function did not get memory and `fail` is
true. -/
@[reducible] def OkOrOom (t : Trace) (v : Val) (ok fail : Prop) : Prop :=
  (t = E0 ∧ v = okVal ∧ ok) ∨ (Oom t v ∧ fail)

/-- The outcome of a C function that gets memory and does the Lean computation `r`: the
function gave the result of `r` (`Res`), or the function did not get memory. `fail` is true
after an error and after a lack of memory. -/
@[reducible] def ResM {α : Type} (r : Except Lz4Error α) (t : Trace) (v : Val) (ok : α → Prop)
    (fail : Prop) : Prop :=
  (t = E0 ∧ Res r v ok fail) ∨ (Oom t v ∧ fail)

end Lz4Proof
