import SafeCompCert.CsemDirect.WP
import SafeCompCert.Compress.MemSpec
import Lz4Proof.Lib.Attr

/-!
# Links between memories

The C program goes from one memory to the next memory with each store and each call. A `Link`
tells which locations keep their contents and which locations keep their permissions. The
frame lemmas of this file move a fact about a memory along a link.
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect WP
open SafeCompCert.Compress.MemSpec (BytesIn)

/-- The locations `lo ≤ o < hi` of the block `b`. -/
@[reducible, step_fp_simp] def rng (b : Block) (lo hi : Int) : Mem.LocPred :=
  fun b' o' => b' = b ∧ lo ≤ o' ∧ o' < hi

/-- All the locations. -/
@[reducible, step_fp_simp] def allLocs : Mem.LocPred := fun _ _ => True

/-- `step_triv`: closes a goal that is `True`, `¬ False`, a hypothesis, or a conjunction of two
such goals. The tactic `trivial` is not used in this folder: its `contradiction` step unfolds
integer comparisons with large constants (`↑n < 256`) until the recursion limit. -/
macro "step_triv" : tactic => `(tactic| first
  | exact True.intro
  | exact not_false
  | assumption
  | (refine ⟨?_, ?_⟩ <;> first | exact True.intro | exact not_false | assumption))

/-- From the memory `m` to the memory `m'`: the locations of `P` keep their contents, and the
locations of `Q` keep their permissions. -/
structure Link (P Q : Mem.LocPred) (m m' : Mem) : Prop where
  unch : Mem.UnchangedOn P m m'
  perm : PermsGe Q m m'

/-- The memory of the caller did not change (a function with no effect on the memory). -/
abbrev Pure (m m' : Mem) : Prop := Link allLocs allLocs m m'

/-- The memory of the caller changed only at the locations of `fp`, and no permission was
removed. -/
abbrev Modif (fp : Mem.LocPred) (m m' : Mem) : Prop := Link (fun b o => ¬ fp b o) allLocs m m'

variable {P Q : Mem.LocPred} {m m' : Mem}

theorem Link.refl (P Q : Mem.LocPred) (m : Mem) : Link P Q m m :=
  ⟨Mem.unchangedOn_refl _ _, PermsGe.refl _ _⟩

theorem Link.mono {P' Q' : Mem.LocPred} (h : Link P Q m m') (hP : ∀ b o, P' b o → P b o)
    (hQ : ∀ b o, Q' b o → Q b o) : Link P' Q' m m' :=
  ⟨Mem.unchangedOn_mono h.unch fun b o hb _ => hP b o hb, h.perm.mono hQ⟩

/-- `Link.mono` for the contents: only the blocks of the first memory are important. -/
theorem Link.mono_valid {P' : Mem.LocPred} (h : Link P Q m m')
    (hP : ∀ b o, P' b o → b < m.nextblock → P b o) : Link P' Q m m' :=
  ⟨Mem.unchangedOn_mono h.unch fun b o hb hv =>
    hP b o hb (by simpa [Mem.validBlock] using hv), h.perm⟩

theorem Link.next_le (h : Link P Q m m') : m.nextblock ≤ m'.nextblock := h.unch.nextblock

/-! ## Frame lemmas -/

@[mem_frame] theorem lt_next_frame (h : Link P Q m m') (_hwf : Mem.Wf m) {b : Block}
    (hb : b < m.nextblock) : b < m'.nextblock :=
  Nat.lt_of_lt_of_le hb h.next_le

@[mem_frame] theorem le_next_frame (h : Link P Q m m') (_hwf : Mem.Wf m) {n : Nat}
    (hb : n ≤ m.nextblock) : n ≤ m'.nextblock :=
  Nat.le_trans hb h.next_le

@[mem_frame] theorem block_frame (h : Link P Q m m') (_hwf : Mem.Wf m) {b : Block}
    (hb : 1 ≤ b ∧ b < m.nextblock) : 1 ≤ b ∧ b < m'.nextblock :=
  ⟨hb.1, Nat.lt_of_lt_of_le hb.2 h.next_le⟩

/-- A block that has a permission is valid. -/
theorem lt_of_perm' (hwf : Mem.Wf m) {b : Block} {o : Int} {k : PermKind} {p : Permission}
    (hp : Mem.perm m b o k p = true) : b < m.nextblock := by
  have := LibMem.validBlock_of_perm hwf hp
  simpa [Mem.validBlock] using this

/-- A block that has a permission is a block of the memory. -/
theorem block_of_perm (hwf : Mem.Wf m) {b : Block} {o : Int} {k : PermKind} {p : Permission}
    (hp : Mem.perm m b o k p = true) : 1 ≤ b ∧ b < m.nextblock :=
  ⟨hwf.block_pos_of_perm hp, lt_of_perm' hwf hp⟩

@[mem_valid] theorem block_of_load (hwf : Mem.Wf m) {chunk : MemoryChunk} {b : Block} {o : Int}
    {v : Val} (hl : Mem.load chunk m b o = some v) : 1 ≤ b ∧ b < m.nextblock :=
  block_of_perm hwf (LibMem.perm_of_load hl (Int.le_refl o)
    (by cases chunk <;> simp [MemoryChunk.size] <;> omega))

@[mem_valid] theorem block_of_validAccess (hwf : Mem.Wf m) {chunk : MemoryChunk} {b : Block}
    {o : Int} {p : Permission} (h : Mem.validAccess m chunk b o p = true) :
    1 ≤ b ∧ b < m.nextblock := by
  simp only [Mem.validAccess, Bool.and_eq_true] at h
  exact block_of_perm hwf ((rangePerm_iff m b .Cur p o (o + chunk.size)).1 h.1 o (Int.le_refl _)
    (by cases chunk <;> simp [MemoryChunk.size] <;> omega))

@[mem_valid] theorem block_of_bytesIn (hwf : Mem.Wf m) {b : Block} {o : Int} {bs : List UInt8}
    (hB : BytesIn m b o bs) : 0 < bs.length → 1 ≤ b ∧ b < m.nextblock := fun h =>
  block_of_perm hwf (LibMem.perm_of_loadbytes hB (x := o) (Int.le_refl _) (by omega))

@[mem_frame] theorem Link.load (h : Link P Q m m') (hwf : Mem.Wf m) {chunk : MemoryChunk}
    {b : Block} {o : Int} {v : Val} (hl : Mem.load chunk m b o = some v)
    (hP : ∀ i, o ≤ i → i < o + chunk.size → P b i) : Mem.load chunk m' b o = some v :=
  Mem.load_unchangedOn h.unch (valid_of_load hwf hl) hP hl

@[mem_frame] theorem Link.validAccess (h : Link P Q m m') (_hwf : Mem.Wf m)
    {chunk : MemoryChunk} {b : Block} {o : Int} {p : Permission}
    (hva : Mem.validAccess m chunk b o p = true)
    (hQ : ∀ i, o ≤ i → i < o + chunk.size → Q b i) : Mem.validAccess m' chunk b o p = true :=
  validAccess_pk h.perm hQ hva

@[mem_frame] theorem Link.rangePerm (h : Link P Q m m') (_hwf : Mem.Wf m) {b : Block}
    {lo hi : Int} {k : PermKind} {p : Permission} (hr : Mem.rangePerm m b lo hi k p = true)
    (hQ : ∀ i, lo ≤ i → i < hi → Q b i) : Mem.rangePerm m' b lo hi k p = true :=
  (rangePerm_iff m' b k p lo hi).2 fun x h1 h2 =>
    h.perm b x k p (hQ x h1 h2) ((rangePerm_iff m b k p lo hi).1 hr x h1 h2)

/-- No bytes are in each memory. -/
theorem bytesIn_nil (m : Mem) (b : Block) (o : Int) : BytesIn m b o [] := by
  simp [BytesIn, Mem.loadbytes, Mem.rangePerm, Mem.getN]

@[mem_frame] theorem Link.bytesIn (h : Link P Q m m') (hwf : Mem.Wf m) {b : Block} {o : Int}
    {bs : List UInt8} (hB : BytesIn m b o bs) (hP : ∀ i, o ≤ i → i < o + bs.length → P b i) :
    BytesIn m' b o bs := by
  cases bs with
  | nil => exact bytesIn_nil m' b o
  | cons x xs =>
    have hp := LibMem.perm_of_loadbytes hB (x := o) (Int.le_refl _)
      (by simp only [List.length_cons]; omega)
    exact Mem.loadbytes_unchangedOn h.unch (LibMem.validBlock_of_perm hwf hp) hP hB

/-! ## The links of the steps of a function body -/

/-- A store changes only the locations of the stored value. -/
theorem link_store {chunk : MemoryChunk} {b : Block} {o : Int} {v : Val} (hpos : 1 ≤ b)
    (hs : Mem.store chunk m b o v = some m') :
    Link (fun b' o' => ¬ rng b o (o + chunk.size) b' o') allLocs m m' :=
  ⟨CompCert.storeUnchangedOn hpos hs (fun i h1 h2 hP => hP ⟨rfl, h1, h2⟩),
    fun b' o' k p _ hp => by rw [Mem.perm_store hs]; exact hp⟩

/-- A store changes only its block. -/
theorem link_store_block {chunk : MemoryChunk} {b : Block} {o : Int} {v : Val}
    (hs : Mem.store chunk m b o v = some m') : Link (fun b' _ => b' ≠ b) allLocs m m' :=
  ⟨LocalStore.store_unchanged (P := fun b' => b' ≠ b) hs (by simp),
    fun b' o' k p _ hp => by rw [Mem.perm_store hs]; exact hp⟩

/-- The value that a store put in the memory. -/
theorem load_of_store {chunk : MemoryChunk} {b : Block} {o : Int} {v : Val} (hpos : 1 ≤ b)
    (hs : Mem.store chunk m b o v = some m') :
    Mem.load chunk m' b o = some (Val.loadResult chunk v) :=
  Mem.load_store_same hpos hs

variable {ge : CGenv} {f : Function} {e : CEnv} {m₀ : Mem} {W : Mem.LocPred}
  {vs : List (Option Val)}

/-- From the memory at the entry of the function to the current memory: the locations that
the function did not change keep their contents. -/
theorem loc_entry_link {K : Mem.LocPred} (hL : Loc ge f e m₀ W m vs) (hK : PermsGe K m₀ m) :
    Link (fun b o => b < m₀.nextblock ∧ ¬ W b o) K m₀ m :=
  ⟨hL.fr, hK⟩

/-- The local state after a step that changed no location. -/
theorem loc_pure (hL : Loc ge f e m₀ W m vs) (h : Link allLocs Q m m') :
    Loc ge f e m₀ W m' vs :=
  loc_unchanged hL h.unch (fun _ _ => trivial)

/-- The local state after a call that changed the locations of `fp` and kept the permissions
of `Q`. The locals of the caller that have a known value are not in `fp`, and the locals of the
caller are in `Q`. -/
theorem loc_link (h : Loc ge f e m₀ W m vs) {fp : Mem.LocPred}
    (hl : Link (fun b o => ¬ fp b o) Q m m')
    (hQ : ∀ i, i < vs.length → ∀ o, Q (m₀.nextblock + i) o)
    (hfp : ∀ i, i < vs.length → ∀ o, fp (m₀.nextblock + i) o → vs[i]? = some none) :
    Loc ge f e m₀ (fun b o => W b o ∨ fp b o) m' vs := by
  have hlen := h.frame.len
  refine ⟨⟨h.frame.len, fun i hi => ?_⟩,
    Mem.unchangedOn_trans
      (Mem.unchangedOn_mono h.fr fun _ _ hP _ => ⟨hP.1, fun hw => hP.2 (.inl hw)⟩)
      (Mem.unchangedOn_mono hl.unch fun _ _ hP _ hf => hP.2 (.inr hf)),
    h.wf₀, Nat.le_trans h.next hl.unch.nextblock, h.ent⟩
  obtain ⟨hbk, hld⟩ := h.frame.blk i hi
  have hv : Mem.validBlock m (m₀.nextblock + i) = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; exact h.local_lt hi
  refine ⟨⟨hbk.pos, fun o h1 h2 =>
    hl.perm _ _ _ _ (hQ i (by rw [hlen]; exact hi) o) (hbk.perm o h1 h2)⟩, fun w hw => ?_⟩
  obtain ⟨chunk, hc, hl'⟩ := hld w hw
  refine ⟨chunk, hc, load_unchanged hl.unch hv (fun o _ _ hf => ?_) hl'⟩
  rw [hfp i (by rw [hlen]; exact hi) o hf] at hw
  cases hw

/-- The local state after a store in a block that the function got after its entry (a block of
`malloc`). -/
theorem loc_store_new (hL : Loc ge f e m₀ W m vs) {chunk : MemoryChunk} {b : Block} {o : Int}
    {v : Val} (hs : Mem.store chunk m b o v = some m')
    (hb : m₀.nextblock + (decls f).length ≤ b) : Loc ge f e m₀ W m' vs :=
  ⟨frame_unchanged_next hL.frame (LocalStore.store_unchanged (P := fun b' => b' ≠ b) hs (by simp))
      hL.next (fun i hi _ => by bomega),
    frw_store hL.fr hs (by bomega), hL.wf₀, by rw [Mem.nextblock_store hs]; exact hL.next, hL.ent⟩

/-- The local state after a store in a block that is not a block of a local: a block of the
caller, or a block that the function got after its entry. -/
theorem loc_store_any (hL : Loc ge f e m₀ W m vs) {chunk : MemoryChunk} {b : Block} {o : Int}
    {v : Val} (hs : Mem.store chunk m b o v = some m') (hpos : 1 ≤ b)
    (hb : b < m₀.nextblock ∨ m₀.nextblock + (decls f).length ≤ b) :
    Loc ge f e m₀ (fun b' o' => W b' o' ∨ (b' = b ∧ o ≤ o' ∧ o' < o + chunk.size)) m' vs := by
  rcases hb with hb | hb
  · exact loc_store_caller hL hs hpos hb
  · exact (loc_store_new hL hs hb).mono fun _ _ h => Or.inl h

/-- The set of the locations of the caller that the function can change: only the blocks of the
entry memory are important (a block from 1 to `m₀.nextblock - 1`). -/
theorem frw_valid {W' : Mem.LocPred} (hwf₀ : Mem.Wf m₀) (hwf : Mem.Wf m) (h : FrW m₀ W m)
    (hW : ∀ b o, 1 ≤ b → b < m₀.nextblock → W b o → W' b o) : FrW m₀ W' m := by
  have h' : Mem.UnchangedOn (fun b o => b < m₀.nextblock ∧ ¬ W b o) m₀ m := h
  refine ⟨h'.nextblock, fun b o k p hP hv => ?_, fun b o hP hv hr => ?_⟩
  · by_cases hb : 1 ≤ b
    · exact h'.perm b o k p ⟨hP.1, fun hw => hP.2 (hW b o hb hP.1 hw)⟩ hv
    · -- The block 0 has no permission in a memory.
      have e1 : Mem.perm m₀ b o k p = false := by
        cases hp : Mem.perm m₀ b o k p
        · rfl
        · exact absurd (hwf₀.block_pos_of_perm hp) hb
      have e2 : Mem.perm m b o k p = false := by
        cases hp : Mem.perm m b o k p
        · rfl
        · exact absurd (hwf.block_pos_of_perm hp) hb
      rw [e1, e2]
  · have hb : 1 ≤ b := hwf₀.block_pos_of_perm hr
    exact h'.contents b o ⟨hP.1, fun hw => hP.2 (hW b o hb hP.1 hw)⟩ hv hr

/-- `Loc.mono`, where only the blocks of the entry memory are important. -/
theorem loc_mono_valid (h : Loc ge f e m₀ W m vs) (hwf : Mem.Wf m) {W' : Mem.LocPred}
    (hW : ∀ b o, 1 ≤ b → b < m₀.nextblock → W b o → W' b o) : Loc ge f e m₀ W' m vs :=
  ⟨h.frame, frw_valid h.wf₀ hwf h.fr hW, h.wf₀, h.next, h.ent⟩

/-- The local state after a step that changed the locations of `N`, when the locations of `N`
that are in a block of the entry memory are in the set `W` of the locations that the function
can change. The set `W` does not grow. -/
theorem loc_absorb {N : Mem.LocPred} (h : Loc ge f e m₀ (fun b o => W b o ∨ N b o) m vs)
    (hwf : Mem.Wf m) (hN : ∀ b o, 1 ≤ b → b < m₀.nextblock → N b o → W b o) :
    Loc ge f e m₀ W m vs :=
  loc_mono_valid h hwf fun b o hpos hv hw => hw.elim id (hN b o hpos hv)

/-- The local state without the value of the local `j`. -/
theorem loc_forget (h : Loc ge f e m₀ W m vs) (j : Nat) :
    Loc ge f e m₀ W m (vs.set j none) := by
  refine ⟨⟨by simp [h.frame.len], fun i hi => ⟨(h.frame.blk i hi).1, fun v hv => ?_⟩⟩, h.fr,
    h.wf₀, h.next, h.ent⟩
  by_cases hij : i = j
  · subst hij
    rw [List.getElem?_set_self (by rw [h.frame.len]; exact hi)] at hv
    cases hv
  · rw [List.getElem?_set_ne (Ne.symm hij)] at hv
    exact (h.frame.blk i hi).2 v hv

/-- The local state with the value of the local `j`, from a fact about the memory (after a
callee wrote the local through its address). -/
theorem loc_remember (h : Loc ge f e m₀ W m vs) {j : Nat} {chunk : MemoryChunk} {v : Val}
    (hj : j < (decls f).length) (hc : declChunk ge.genvCenv (decls f)[j].2 = some chunk)
    (hl : Mem.load chunk m (m₀.nextblock + j) 0 = some v) :
    Loc ge f e m₀ W m (vs.set j (some v)) := by
  refine ⟨⟨by simp [h.frame.len], fun i hi => ⟨(h.frame.blk i hi).1, fun w hw => ?_⟩⟩, h.fr,
    h.wf₀, h.next, h.ent⟩
  by_cases hij : i = j
  · subst hij
    rw [List.getElem?_set_self (by rw [h.frame.len]; exact hi)] at hw
    cases hw
    exact ⟨chunk, hc, hl⟩
  · rw [List.getElem?_set_ne (Ne.symm hij)] at hw
    exact (h.frame.blk i hi).2 w hw

/-- A block of the entry memory is not a block that `malloc` made after the entry: `h` is the
block `hb` of the entry, or a new block. -/
theorem ne_of_new {x hb h : Block} {n : Nat} (hx : x ≠ hb) (hlt : x < n) (hnew : h = hb ∨ n ≤ h) :
    x ≠ h := by
  rcases hnew with rfl | h2
  · exact hx
  · intro e
    subst e
    exact absurd hlt (Nat.not_lt.mpr h2)

/-- `ne_of_new` for a block `x` that is different from the block `hb` only on a condition. -/
theorem or_ne_of_new {x hb h : Block} {n : Nat} {P : Prop} (hx : x ≠ hb ∨ P) (hlt : x < n)
    (hnew : h = hb ∨ n ≤ h) : x ≠ h ∨ P := by
  rcases hx with hx | hp
  · exact Or.inl (ne_of_new hx hlt hnew)
  · exact Or.inr hp

/-- A block that is the block `hb` of the entry or a new block, with a smaller bound for the
new blocks. -/
theorem new_weaken {h hb : Block} {n k : Nat} (hnew : h = hb ∨ k ≤ h) (hk : n ≤ k) :
    h = hb ∨ n ≤ h :=
  hnew.elim Or.inl fun h' => Or.inr (Nat.le_trans hk h')

/-- A block `h1` that is the block `h0` or a new block, where `h0` is the block `hb` of the
entry or a new block: `h1` is the block of the entry or a new block. -/
theorem new_trans {h1 h0 hb : Block} {n n' k : Nat} (h : h1 = h0 ∨ k ≤ h1)
    (h' : h0 = hb ∨ n' ≤ h0) (hk : n ≤ k) (hn : n ≤ n') : h1 = hb ∨ n ≤ h1 := by
  rcases h with rfl | h2
  · rcases h' with e | e
    · exact Or.inl e
    · exact Or.inr (Nat.le_trans hn e)
  · exact Or.inr (Nat.le_trans hk h2)

/-- A mark in the context: the set of the locations that the function can change is fixed
(`step_fp`). -/
def FpFixed : Prop := True

/-- The list `vs'` of the values of the locals has the values of the list `vs`, or no value
(`none`), for each local. -/
def Weaker (vs' vs : List (Option Val)) : Prop :=
  vs'.length = vs.length ∧ ∀ (i : Nat) (v : Val), vs'[i]? = some (some v) → vs[i]? = some (some v)

theorem weaker_nil : Weaker [] [] := ⟨rfl, fun _ _ h => h⟩

theorem weaker_none {vs' vs : List (Option Val)} {x : Option Val} (h : Weaker vs' vs) :
    Weaker (Option.none :: vs') (x :: vs) := by
  refine ⟨by simp only [List.length_cons, h.1], fun i v hv => ?_⟩
  cases i with
  | zero => simp at hv
  | succ i =>
    simp only [List.getElem?_cons_succ] at hv ⊢
    exact h.2 i v hv

theorem weaker_some {vs' vs : List (Option Val)} {x : Val} (h : Weaker vs' vs) :
    Weaker (Option.some x :: vs') (Option.some x :: vs) := by
  refine ⟨by simp only [List.length_cons, h.1], fun i v hv => ?_⟩
  cases i with
  | zero => exact hv
  | succ i =>
    simp only [List.getElem?_cons_succ] at hv ⊢
    exact h.2 i v hv

theorem weaker_some' {vs' vs : List (Option Val)} {x y : Val} (hxy : x = y)
    (h : Weaker vs' vs) : Weaker (Option.some x :: vs') (Option.some y :: vs) := by
  subst hxy
  exact weaker_some h

/-- The local state with fewer known values of the locals. -/
theorem Loc.weaker (h : Loc ge f e m₀ W m vs) {vs' : List (Option Val)} (hw : Weaker vs' vs) :
    Loc ge f e m₀ W m vs' := by
  refine ⟨⟨by rw [hw.1, h.frame.len], fun i hi => ⟨(h.frame.blk i hi).1, fun v hv => ?_⟩⟩,
    h.fr, h.wf₀, h.next, h.ent⟩
  exact (h.frame.blk i hi).2 v (hw.2 i v hv)

/-- The value of the local `j` of the local state, as a fact about the memory. -/
theorem loc_cell_load (h : Loc ge f e m₀ W m vs) {j : Nat} {chunk : MemoryChunk} {v : Val}
    (hj : j < (decls f).length) (hc : declChunk ge.genvCenv (decls f)[j].2 = some chunk)
    (hv : vs[j]? = some (some v)) : Mem.load chunk m (m₀.nextblock + j) 0 = some v :=
  frame_load h.frame hj hc hv

/-- The permissions of the memory of the caller after a step that removes no permission. -/
theorem pk_link {K : Mem.LocPred} (hK : PermsGe K m₀ m) (h : Link P allLocs m m') :
    PermsGe K m₀ m' :=
  fun b o k p hk hp => h.perm b o k p trivial (hK b o k p hk hp)

/-- The permissions of the memory of the caller after a step that keeps the permissions of
`Q`. -/
theorem pk_link' {K : Mem.LocPred} (hK : PermsGe K m₀ m) (h : Link P Q m m') :
    PermsGe (fun b o => K b o ∧ Q b o) m₀ m' :=
  fun b o k p hk hp => h.perm b o k p hk.2 (hK b o k p hk.1 hp)

/-- The permissions of the memory of the caller, for a different set of locations: only the
blocks of the entry memory have permissions in the entry memory. -/
theorem pk_valid {K K' : Mem.LocPred} (hwf : Mem.Wf m₀) (hK : PermsGe K' m₀ m)
    (h : ∀ b o, K b o → 1 ≤ b → b < m₀.nextblock → K' b o) : PermsGe K m₀ m :=
  fun b o k p hk hp =>
    hK b o k p (h b o hk (block_of_perm hwf hp).1 (block_of_perm hwf hp).2) hp

/-- `Link.mono` for the permissions: only the blocks of the first memory are important. -/
theorem Link.mono_perm_valid {Q' : Mem.LocPred} (h : Link P Q m m') (hwf : Mem.Wf m)
    (hQ : ∀ b o, Q' b o → 1 ≤ b → b < m.nextblock → Q b o) : Link P Q' m m' :=
  ⟨h.unch, pk_valid hwf h.perm hQ⟩

/-! ## The return of a function -/

variable {c : Ctx} {Qp : Trace → Val → Mem → Prop} {n : Nat} {t : Trace} {k : Cont}

/-- The blocks that the return of the function `f` does not release: the blocks of the caller
and the blocks that the function got after its entry (the blocks of `malloc`). -/
@[reducible, step_fp_simp] def keptBlocks (f : Function) (m₀ : Mem) : Mem.LocPred :=
  fun b _ => b < m₀.nextblock ∨ m₀.nextblock + (decls f).length ≤ b

/-- The release of the locals at the return of a function changes only the blocks of the
locals. -/
theorem frame_free_kept {args : List Val} {m₂ : Mem} (hent : Entry ge f m₀ args e m₂)
    (h : FrameAt ge f m m₀.nextblock vs) :
    ∃ m'', Mem.freeList m (blocksOfEnv ge e) = some m'' ∧
      Mem.UnchangedOn (fun b _ => b < m₀.nextblock) m m'' ∧
      Mem.UnchangedOn (keptBlocks f m₀) m m'' := by
  obtain ⟨m'', hfree, hun⟩ := frame_free hent h
  refine ⟨m'', hfree, hun, LocalStore.freeList_unchanged hfree fun x hx => ?_⟩
  obtain ⟨id, ty, hg, -, -⟩ := mem_blocksOfEnv hx
  obtain ⟨i, hi, -, hb, -⟩ := hent.env_inv id _ _ hg
  have hi' : i < (decls f).length := hi
  rw [hb]
  bomega

/-- **`return v`** from the body: as `wp_ret_loc` of ProofCert, and the blocks that the
function got after its entry are not changed. -/
theorem wp_ret_loc' {v v2 : Val} {ty : CType} (hL : Loc c.ge f e m₀ W m vs)
    (hk : callCont k = .Kstop) (hc : semCast v ty f.fnReturn m = some v2)
    (hw : ∀ m', Mem.UnchangedOn (fun b o => ¬ W b o) m₀ m' →
      Mem.UnchangedOn (keptBlocks f m₀) m m' → Qp t v2 m') :
    Wp c Qp n t (.ExprState f (.Eval v ty) (.Kreturn k) e m) := by
  obtain ⟨args, m₂, hent⟩ := hL.ent
  obtain ⟨m', hfree, hun, hun'⟩ := frame_free_kept hent hL.frame
  apply wp_det (det_val_return hc hfree)
  rw [hk]
  exact wp_kret (hw m' (frw_close hL.fr hun) hun')

/-- **End of a `void` body**: as `wp_skip_ret_loc` of ProofCert, and the blocks that the
function got after its entry are not changed. -/
theorem wp_skip_ret_loc' (hL : Loc c.ge f e m₀ W m vs)
    (hw : ∀ m', Mem.UnchangedOn (fun b o => ¬ W b o) m₀ m' →
      Mem.UnchangedOn (keptBlocks f m₀) m m' → Qp t .Vundef m') :
    Wp c Qp n t (.State f .Sskip .Kstop e m) := by
  obtain ⟨args, m₂, hent⟩ := hL.ent
  obtain ⟨m', hfree, hun, hun'⟩ := frame_free_kept hent hL.frame
  apply wp_det (det_skip_call rfl hfree)
  exact wp_kret (hw m' (frw_close hL.fr hun) hun')

/-- **`return;`** from a `void` body (any continuation `k` with `callCont k = .Kstop`). -/
theorem wp_ret_none_loc' {k : Cont} (hL : Loc c.ge f e m₀ W m vs) (hk : callCont k = .Kstop)
    (hw : ∀ m', Mem.UnchangedOn (fun b o => ¬ W b o) m₀ m' →
      Mem.UnchangedOn (keptBlocks f m₀) m m' → Qp t .Vundef m') :
    Wp c Qp n t (.State f (.Sreturn none) k e m) := by
  obtain ⟨args, m₂, hent⟩ := hL.ent
  obtain ⟨m', hfree, hun, hun'⟩ := frame_free_kept hent hL.frame
  apply wp_det (det_return_none hfree)
  rw [hk]
  exact wp_kret (hw m' (frw_close hL.fr hun) hun')

/-- At the return of a function: from the memory at the entry to the memory after the
return. -/
theorem ret_modif {K : Mem.LocPred} (hL : Loc ge f e m₀ W m vs) (hK : PermsGe K m₀ m)
    (hu : Mem.UnchangedOn (fun b o => ¬ W b o) m₀ m')
    (hu' : Mem.UnchangedOn (keptBlocks f m₀) m m') : Link (fun b o => ¬ W b o) K m₀ m' := by
  refine ⟨hu, fun b o k p hk hp => ?_⟩
  have hb : b < m₀.nextblock := lt_of_perm' hL.wf₀ hp
  have hv : Mem.validBlock m b = true := by
    simp only [Mem.validBlock, decide_eq_true_eq]; have := hL.next; bomega
  rw [← hu'.perm b o k p (.inl hb) hv]
  exact hK b o k p hk hp

/-- At the return of a function: from the last memory of the body to the memory after the
return (the blocks of the locals are released). -/
theorem ret_link (hwf : Mem.Wf m) (hu' : Mem.UnchangedOn (keptBlocks f m₀) m m') :
    Link (keptBlocks f m₀) (keptBlocks f m₀) m m' := by
  refine ⟨hu', fun b o k p hb hp => ?_⟩
  rw [← hu'.perm b o k p hb (LibMem.validBlock_of_perm hwf hp)]
  exact hp

/-! ## The well-formed memory of a state -/

/-- The memory of a statement state is well formed. -/
theorem wp_wf_state {s : Statement}
    (h : Mem.Wf m → Wp c Qp n t (.State f s k e m)) : Wp c Qp n t (.State f s k e m) :=
  fun hE hI => h (by obtain ⟨_, hF, _⟩ := hI; exact hF.wf) hE hI

/-- The memory of an expression state is well formed. -/
theorem wp_wf_expr {a : Expr}
    (h : Mem.Wf m → Wp c Qp n t (.ExprState f a k e m)) : Wp c Qp n t (.ExprState f a k e m) :=
  fun hE hI => h (by obtain ⟨_, hF, _⟩ := hI; exact hF.wf) hE hI

end Lz4Proof
