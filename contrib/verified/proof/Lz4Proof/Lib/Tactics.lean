import SafeCompCert.CsemDirect.WP
import Lz4Proof.Lib.Long
import Lz4Proof.Lib.Ptr
import Lz4Proof.Lib.ToNat
import Lz4Proof.Lib.Match
import Lz4Proof.Lib.Mem
import Lz4Proof.Lib.MemTac
import Lz4Proof.Lib.Loop
import Lz4Proof.Lib.Rep
import Lz4Proof.Lib.Result
import Lz4Proof.Lib.Heap
import Lz4Proof.Lib.Run

/-!
# Tactics for the proofs of the function bodies

The tactics of this file are steps of the symbolic execution of a C function, on top of the
`csp_*` tactics of ProofCert. They keep these names in the context:

- `m₀`: the memory at the entry of the function, and `hwf₀ : Mem.Wf m₀`;
- `m`: the current memory, and `hwf : Mem.Wf m`;
- `hL : Loc ge f e m₀ W m vs`: the local state (`W`: the locations of the caller that the
  function changed; `vs`: the values of the locals);
- `hK : PermsGe allLocs m₀ m`: the function removed no permission of its caller.

A fact about `m₀` stays in the context to the end of the proof. A fact about the current
memory goes to the next memory with each step if a frame lemma applies (`mem_advance`), else
the step removes it.
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect WP
open Lean Meta Elab Tactic

theorem loadResult_int64_long (x : Wrd 64) : Val.loadResult .Mint64 (.Vlong x) = .Vlong x := rfl

/-- Evaluates the cells of a list (`List.set` of a literal list, `entryVals`, ...). -/
partial def reduceListSpine (e : Lean.Expr) : MetaM Lean.Expr := do
  let e' ← whnfD e
  match e'.getAppFnArgs with
  | (``List.cons, #[α, a, as]) =>
      return mkAppN e'.getAppFn #[α, ← whnfD a, ← reduceListSpine as]
  | (``List.nil, _) => return e'
  | _ => return e

/-- `loc_list at h`: in the hypothesis `h : Loc ge f e m₀ W m vs`, the list `vs` of the values
of the locals becomes a literal list. -/
elab "loc_list" " at " h:ident : tactic => withMainContext do
  let fvar ← getFVarId h
  let ty ← instantiateMVars (← fvar.getType)
  unless ty.isAppOfArity ``SafeCompCert.CsemDirect.WP.Loc 7 do
    throwError "loc_list: the hypothesis is not a `Loc` fact"
  let args := ty.getAppArgs
  let vs ← reduceListSpine args[6]!
  let ty' := mkAppN ty.getAppFn (args.set! 6 vs)
  let goal ← (← getMainGoal).replaceLocalDeclDefEq fvar ty'
  replaceMainGoal [goal]

/-- The number of a closed term of natural numbers (after evaluation). -/
partial def natValue? (e : Lean.Expr) : MetaM (Option Nat) := do
  let e ← whnfD e
  if let some n := e.rawNatLit? then return some n
  if let some n := e.nat? then return some n
  match_expr e with
  | Nat.zero => return some 0
  | Nat.succ k =>
    let some n ← natValue? k | return none
    return some (n + 1)
  | _ => return none

/-- `idx_norm at h`: in `h`, each position `idx f x` of a local in the declarations of the
function becomes a number. -/
elab "idx_norm" " at " h:ident : tactic => withMainContext do
  let fvar ← getFVarId h
  let ty ← instantiateMVars (← fvar.getType)
  let ty' ← Meta.transform ty (pre := fun t => do
    if t.isAppOfArity ``SafeCompCert.CsemDirect.WP.idx 2 && !t.hasLooseBVars && !t.hasFVar then
      if let some n ← natValue? t then return .done (mkNatLit n)
    return .continue)
  let goal ← (← getMainGoal).replaceLocalDeclDefEq fvar ty'
  replaceMainGoal [goal]

/-- A range condition (as `csp_range`): `omega` without the hypotheses that have cases, also
with the bounds of the bytes of the goal. -/
macro "step_range" : tactic => `(tactic| first
  | decide
  | nomega
  | (constructor <;> nomega)
  | (byte_bounds; nomega)
  | (byte_bounds; constructor <;> nomega)
  | (apply ur_natCast; byte_bounds; div_bounds; nomega)
  | (simp only [Int.reduceToNat, Nat.reduceSub, Nat.reducePow, Int.reducePow]
     constructor <;> nomega)
  | fail "step_range")

/-- The value of an error is not `REFERENCE_OK`. -/
@[step_ofs_simp] theorem errCode_eq_zero (e : Lz4Error) :
    Wrd.eq (Wrd.repr 32 ((errorCode e : Nat) : Int)) (Wrd.repr 32 0) = false := by
  have ⟨h0, h1⟩ := errorCode_bounds e
  rw [eq_repr_s (by decide) ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
  simp only [decide_eq_false_iff_not]
  omega

@[step_ofs_simp] theorem cmp_eq' {w : Nat} (x y : Wrd w) : Wrd.cmp .Ceq x y = Wrd.eq x y := rfl
@[step_ofs_simp] theorem cmp_ne' {w : Nat} (x y : Wrd w) : Wrd.cmp .Cne x y = !Wrd.eq x y := rfl

/-- The integers of C values and of offsets in normal form: the simp sets `csp_int_simp` and
`step_ofs_simp`, with the range conditions from the context. -/
macro "step_norm" : tactic => `(tactic|
  try simp (disch := step_range) only [step_ofs_simp, csp_int_simp, Int.reduceToNat,
    Nat.reducePow, Int.reducePow, Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceNeg,
    Int.reduceMod, Int.reduceDiv, Int.reduceTDiv, Int.reduceTMod, Nat.reduceSub])

/-- `step_norm` in a hypothesis. -/
macro "step_norm" " at " h:ident : tactic => `(tactic|
  try simp (disch := step_range) only [step_ofs_simp, csp_int_simp, Int.reduceToNat,
    Nat.reducePow, Int.reducePow, Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceNeg,
    Int.reduceMod, Int.reduceDiv, Int.reduceTDiv, Int.reduceTMod, Nat.reduceSub] at $h:ident)

/-- `mem_norm at h`: a fact about the memory in normal form (offsets and values as mathematical
integers, natural numbers where possible). -/
macro "mem_norm" " at " h:ident : tactic => `(tactic| (
  try dsimp only [loadResult_int64_long, loadResult_int32, loadResult_ptr, loadResult_int64_ptr,
    MemoryChunk.size] at $h:ident
  step_norm at $h:ident
  to_nat at $h:ident))

/-- `loc_norm at h`: the local state `h : Loc ..` in normal form (a literal list of values,
values `Wrd.repr w x` of mathematical integers). -/
macro "loc_norm" " at " h:ident : tactic => `(tactic| (
  loc_list at $h:ident
  mem_norm at $h:ident))

/-- Offsets: the integer of an offset expression, then linear arithmetic. -/
macro "step_ofs" : tactic => `(tactic| (
  step_norm
  try nomega))

/-! ## Facts about the memory -/

/-- `mem_fact`: proves a fact about a memory from a fact of the context: a fact about the same
memory (equal up to arithmetic), or a fact about an earlier memory and a link between the two
memories (a hypothesis `Link`, or the local state `Loc` of the function body). -/
macro "mem_fact" : tactic => `(tactic| first
  | mem_fact0
  | (step_norm; mem_fact0))

/-- A load in the current memory. -/
macro "mem_load" : tactic => `(tactic| (
  apply loadv_of_load
  step_norm
  first
  | mem_fact
  | (apply bytesIn_load_at
     · mem_fact
     · step_ofs
     · step_ofs)))

macro_rules | `(tactic| csp_fact) => `(tactic| mem_load)

/-- The type of a local of the function: `(decls f)[j].2` becomes the type. -/
elab "decl_types" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let target' ← Meta.transform target (pre := fun t => do
    if t.isAppOfArity ``Prod.snd 3 then
      let p ← whnfD t.appArg!
      if p.isAppOfArity ``Prod.mk 4 then return .done p.appArg!
    return .continue)
  replaceMainGoal [← goal.replaceTargetDefEq target']

set_option hygiene false in
/-- The cell of an access can be written (or read): from a fact of the context, because the
cell is in a local of the function, in a range of the memory that can be written, or in a block
of `malloc`. -/
macro "mem_valid" : tactic => `(tactic| (
  step_norm
  first
  | mem_fact
  | (apply rangePerm_local hL
     · (simp only [List.length_cons, List.length_nil]; nomega)
     · (intro _; decl_types; simp only [step_ofs_simp]; nomega))
  | (apply validAccess_local hL
     · (simp only [List.length_cons, List.length_nil]; nomega)
     · nomega
     · (intro _; decl_types; simp only [step_ofs_simp, MemoryChunk.size]; nomega)
     · (simp only [MemoryChunk.align]; nomega))
  | (refine validAccess_of_rangePerm (by mem_fact) ?_ ?_ ?_
     · nomega
     · (simp only [MemoryChunk.size]; nomega)
     · (simp only [MemoryChunk.align]; nomega))
  | (refine HeapBlock.validAccess (by mem_fact) ?_ ?_ ?_
     · nomega
     · (simp only [MemoryChunk.size]; nomega)
     · (simp only [MemoryChunk.align]; nomega))))

set_option hygiene false in
/-- A block of the entry memory is a block of the current memory (`1 ≤ b ∧ b < m.nextblock`). -/
macro "mem_block" : tactic => `(tactic| first
  | assumption
  | (have hnext := hL.next; somega)
  | (have hnext := hmodif.unch.nextblock; somega))

/-- `spec_open`: the goal is the precondition or the postcondition of a specification
(`sp.Pre m args x`); the tactic shows its definition. -/
elab "spec_open" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  let isField := target.isAppOf ``WP.Spec.Pre || target.isAppOf ``WP.Spec.Post
  unless isField && target.getAppNumArgs ≥ 1 do
    throwError "spec_open: the goal is not a field of a specification"
  let .const spec _ := (target.getArg! 0).getAppFn
    | throwError "spec_open: the specification is not a constant"
  evalTactic (← `(tactic| dsimp only [$(mkIdent spec):ident]))

/-! ## The steps of a function body -/

set_option hygiene false in
/-- The end of a step: the facts go to the new memory `m'` along the link, the old memory goes
out of the context, and the new state gets the names `m`, `hL`, `hK`, `hwf`. -/
macro "step_finish " link:ident : tactic => `(tactic| (
  mem_advance $link hwf m
  mem_rename hL' hL
  mem_rename hK' hK
  loc_norm at hL
  first | refine wp_wf_state fun hwf => ?_ | refine wp_wf_expr fun hwf => ?_))

set_option hygiene false in
/-- An assignment to a local. -/
macro "step_set" : tactic => `(tactic| (
  csp_set'
  intro m' hL' hs'
  have hlink' := link_store_block hs'
  have hK' := pk_link hK hlink'
  idx_norm at hlink'
  step_finish hlink'))

set_option hygiene false in
/-- `x++` or `x--` for a local. -/
macro "step_incr" : tactic => `(tactic| (
  csp_incr'
  intro m' hL' hs'
  have hlink' := link_store_block hs'
  have hK' := pk_link hK hlink'
  idx_norm at hlink'
  step_finish hlink'))

set_option hygiene false in
/-- `x op= r` for a local. -/
macro "step_assignop" : tactic => `(tactic| (
  csp_assignop'
  intro m' hL' hs'
  have hlink' := link_store_block hs'
  have hK' := pk_link hK hlink'
  idx_norm at hlink'
  step_finish hlink'))

/-- After a store of a byte (`hs' : Mem.store .Mint8unsigned m b o (.Vint (Wrd.repr 32 ↑x.toNat))
= some m'`): `hstb : BytesIn m' b o [x]`. For other stores, the tactic does nothing. -/
elab "store_byte_fact" : tactic => withMainContext do
  let some d := (← getLCtx).findFromUserName? `hs' | return
  let ty ← instantiateMVars d.type
  let some (_, lhs, _) := ty.eq? | return
  unless lhs.isAppOfArity ``CompCert.Mem.store 5 do return
  unless (lhs.getArg! 0).isConstOf ``CompCert.MemoryChunk.Mint8unsigned do return
  let v := lhs.getArg! 4
  unless v.isAppOfArity ``CompCert.Val.Vint 1 do return
  let w := v.appArg!
  unless w.isAppOfArity ``CompCert.Wrd.repr 2 do return
  let z := w.appArg!
  unless z.isAppOfArity ``Nat.cast 3 do return
  unless z.appArg!.isAppOfArity ``UInt8.toNat 1 do return
  evalTactic (← `(tactic| have $(mkIdent `hstb) :=
    bytesIn_store_byte (by somega) $(mkIdent `hs')))

set_option hygiene false in
/-- `step_forget j`: the value of the local number `j` becomes the fact `hcell` about the
memory, and the local state has no value for this local. Use it before a call that gets the
address of the local, if the local has a value. -/
macro "step_forget " j:num : tactic => `(tactic| (
  have hcell := loc_cell_load hL (j := $j) (by decide) (by rfl) (by rfl)
  replace hL := loc_forget hL $j
  loc_list at hL
  mem_norm at hcell))

set_option hygiene false in
/-- `step_remember j h`: `h` is the value of the local number `j` in the memory (a fact
`Mem.load chunk m (m₀.nextblock + j) 0 = some v`, after a callee wrote the local through its
address). The local state gets this value for the local. -/
macro "step_remember " j:num h:ident : tactic => `(tactic| (
  replace hL := loc_remember hL (j := $j) (by decide) (by rfl)
    (by first | exact $h | exact_mod_cast $h)
  loc_list at hL))

/-- `fp_new h`: `h : b = x` tells that a location is in the block `x` of a buffer, and the
context tells that `x` is a block `y` or a new block (`x = y ∨ n ≤ x`). The goal is a set of
locations of the entry memory. The tactic examines the two cases: the location is in the block
`y` (as `fp_in`), or it is not a location of the entry memory. -/
syntax "fp_new " ident : tactic

syntax "fp_in_struct " ident : tactic

macro_rules | `(tactic| fp_in_struct $h:ident) => `(tactic| first
  | exact $h
  | exact ($h).1
  | (refine ⟨($h).1, ?_, ?_⟩ <;> nomega)
  | (refine Or.inl ?_; fp_in_struct $h)
  | (refine Or.inr ?_; fp_in_struct $h))

/-- `fp_in h`: the goal is that a location is in a set of locations (a disjunction of ranges
and of blocks), and `h` tells that the location is in a range (`b = blk ∧ lo ≤ o ∧ o < hi`) or
in a block (`b = blk`). The tactic finds the part of the disjunction for the block of `h`. If
there is no such part, the last part of the disjunction is a condition on the number of the
block (`m₀.nextblock ≤ b`, the set of `step_fp`), or the block of `h` is not a block of the
entry memory (the context has `hv : b < m₀.nextblock`). -/
macro "fp_in " h:ident : tactic => `(tactic| first
  | fp_in_struct $h
  | fp_new $h
  | (refine Or.inr ?_; have hblk := ($h).1; nomega)
  | (refine Or.inr ?_; nomega)
  | (exfalso; block_ne $h)
  | (exfalso; have hblk := ($h).1; nomega)
  | (exfalso; nomega)
  | (exfalso; somega1 $h))

elab_rules : tactic | `(tactic| fp_new $h:ident) => do
  let x ← eqBlock h
  let some hn ← findNewFact x | throwError "fp_new: no fact about a new block"
  let hn ← Term.exprToSyntax hn
  evalTactic (← `(tactic| (
    rcases (show _ ∨ _ from $hn) with hnew_eq | hnew_le
    · (rw [hnew_eq] at $h:ident
       fp_in $h)
    · (exfalso; nomega))))

syntax "fp_absorb1" : tactic

set_option hygiene false in
macro_rules | `(tactic| fp_absorb1) => `(tactic| first
  | (have hor : _ ∨ _ := h
     clear hor
     rcases h with h | h <;> fp_absorb1)
  | fp_in h
  | somega)

set_option hygiene false in
/-- The locations that a step changed are in the set of the locations that the function can
change (`step_fp`). -/
macro "fp_absorb" : tactic => `(tactic| (
  intro b o hpos hv h
  simp only [step_fp_simp, MemoryChunk.size, false_or, or_false] at h ⊢
  fp_absorb1))

set_option hygiene false in
/-- After a step that changed locations of the memory: if the set of the locations that the
function can change is fixed (`step_fp`), the locations of the step go into this set. -/
macro "step_absorb" : tactic => `(tactic|
  try (have hfp' := hfp
       clear hfp'
       replace hL := loc_absorb hL hwf (by fp_absorb)))

set_option hygiene false in
/-- `step_fp W`: `W` is the set of the locations of the memory of the caller that the function
can change (the set of the frame condition of the postcondition). The steps that change only
locations of `W` keep this set in the local state; without `step_fp`, each store adds its range
to the set, and the conditions about the set become large. The tactic also adds the facts about
the entry memory `m₀` as facts about the current memory `m` (after `step_fp`, a fact about `m₀`
for a location of `W` gives no fact about `m`). Use it immediately after `step_entry`.

The set of the local state is `W` and all the blocks that are not blocks of the entry memory
(the locals of the function and the blocks of `malloc`): the steps that change these blocks
also keep the set. -/
macro "step_fp " W:term : tactic => `(tactic| (
  have hlink₀ := loc_entry_link hL hK
  mem_import hlink₀ hwf₀
  clear hlink₀
  have hfp : FpFixed := True.intro
  replace hL := Loc.mono hL (W' := fun b' o' => $W b' o' ∨ m₀.nextblock ≤ b')
    (fun _ _ h => h.elim)))

set_option hygiene false in
/-- A store through a pointer (`*p = v`, `p->field = v`, `a[i] = v`). The new fact `hst` gives
the value of the cell. After a store of a byte, the new fact `hstb` gives the byte as a list of
one byte. -/
macro "step_store" : tactic => `(tactic| (
  csp_store
  all_goals (try mem_valid)
  intro m' hs'
  idx_norm at hs'
  mem_norm at hs'
  have hlink' := link_store (by somega) hs'
  have hst := load_of_store (by somega) hs'
  have hK' := pk_link hK hlink'
  have hL' := by first
    | exact loc_store_caller hL hs' (by somega) (by somega)
    | exact Loc.store_mem' hL hs' (by rfl)
    | exact loc_store_any hL hs' (by somega) (by somega)
  mem_norm at hlink'
  mem_norm at hst
  store_byte_fact
  step_finish hlink'
  step_absorb))

/-- The goal is `Weaker vs' vs`, for two literal lists. A value of the first list can be
different from the value of the second list, if the two are equal by arithmetic (`step_val`,
which is later in this file). -/
syntax "weaker" : tactic

set_option hygiene false in
/-- The local state with fewer known values of the locals: the values of the goal are the
values of `hL`, or `none` (for the condition of a join or the invariant of a loop). -/
macro "loc_keep" : tactic => `(tactic| first
  | exact Loc.weaker hL (by weaker)
  | exact Loc.weaker (loc_mono_valid hL hwf (by fp_absorb)) (by weaker)
  | (simp (disch := assumption) only [ptrVal_pos]
     exact Loc.weaker hL (by weaker)))

set_option hygiene false in
/-- The local state with a larger set of changed locations (for the invariant of a loop). -/
macro "loc_weaken" : tactic => `(tactic| (
  try simp (disch := assumption) only [ptrVal_pos]
  exact hL.mono (fun b o h => by
    first
    | exact h.elim
    | exact h
    | (simp only [step_fp_simp, false_or, or_false] at h ⊢
       first | done | exact h | fp_absorb1 | somega))))

set_option hygiene false in
/-- The permissions that the function kept, for a different set of locations (for the invariant
of a loop). -/
macro "pk_weaken" : tactic => `(tactic| (
  refine pk_valid hwf₀ hK (fun b o h hpos hv => ?_)
  try simp only [step_fp_simp, true_and, and_true, ne_eq] at h ⊢
  first | done | exact h | somega | (refine ⟨?_, ?_⟩ <;> first | exact h | somega)))

set_option hygiene false in
/-- `ptr_pos h`: `h : 1 ≤ b`. In the local state, the pointer `ptrVal b o` becomes a pointer to
a block. -/
macro "ptr_pos " h:term : tactic => `(tactic| simp only [ptrVal_pos $h] at hL)

syntax "fp_cases" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| fp_cases) => `(tactic| first
    | (exfalso; somega)
    | (cases i with
       | zero => first | rfl | (exfalso; somega)
       | succ i => fp_cases))

syntax "fp_local1" : tactic

set_option hygiene false in
/-- One part of the set of the locations that a callee changed (`hfp`), for the local number
`i` of the caller. The part is in a block that is not the block of a local, or it is in the
block of one local: this local has no known value. -/
macro_rules | `(tactic| fp_local1) => `(tactic| first
  | (have hor : _ ∨ _ := hfp
     clear hor
     rcases hfp with hfp | hfp <;> fp_local1)
  | (exfalso; block_ne hfp)
  | (exfalso; nomega)
  | (have hi' := Nat.add_left_cancel hfp.1
     subst hi'
     rfl)
  | (have hi' := Nat.add_left_cancel hfp
     subst hi'
     rfl)
  | (exfalso; somega1 hfp))

set_option hygiene false in
/-- The locations that a callee changed are not in a local of the caller that has a known
value. -/
macro "fp_locals" : tactic => `(tactic| (
  intro i hi o hfp
  simp only [step_fp_simp, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
    at hi hfp
  first | fp_local1 | fp_cases))

set_option hygiene false in
/-- A callee kept the permissions of the locals of the caller. -/
macro "q_locals" : tactic => `(tactic| (
  intro i hi o
  first
  | step_triv
  | (simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hi
     try dsimp only
     somega)))

set_option hygiene false in
/-- After a call: `h : Link P Q m m'` is the link from the memory before the call to the memory
`m'` after the call (`Pure m m'`, `Modif fp m m'`, or `Link (fun b o => ¬ fp b o) Q m m'`). -/
macro "step_link " h:ident : tactic => `(tactic| (
  try dsimp only at $h:ident
  have hK' := by first
    | exact pk_link hK $h
    | exact pk_link' hK $h
  have hL' := by first
    | exact loc_pure hL $h
    | exact loc_link hL $h (by q_locals) (by fp_locals)
  step_finish $h
  step_absorb))

set_option hygiene false in
/-- `return e;`: the memory `m` is then the memory after the return, and
`hmodif : Link (fun b o => ¬ W b o) K m₀ m` tells that the function changed only the locations
of `W` and kept the permissions of `K`. The goal is the postcondition. -/
macro "step_ret" : tactic => `(tactic| (
  try apply wp_det det_return_some
  first
  | apply wp_ret_loc' hL (by first | rfl | assumption)
      (by first | rfl | exact semCast_ofBool_ret _ _ _ _ rfl rfl)
  | (csp_simple
     apply wp_ret_loc' hL (by first | rfl | assumption)
       (by first | rfl | exact semCast_ofBool_ret _ _ _ _ rfl rfl))
  csp_norm
  intro m' hu' hu''
  have hmodif := ret_modif hL hK hu' hu''
  have hlink' := ret_link hwf hu''
  mem_advance hlink' hwf m
  try spec_open))

set_option hygiene false in
/-- The end of the body of a `void` function: as `step_ret`. -/
macro "step_ret_void" : tactic => `(tactic| (
  apply wp_skip_ret_loc' hL
  intro m' hu' hu''
  have hmodif := ret_modif hL hK hu' hu''
  have hlink' := ret_link hwf hu''
  mem_advance hlink' hwf m
  try spec_open))

/-- The set of the locations that a function changed is in the set of its postcondition. -/
syntax "frame_p1" : tactic

set_option hygiene false in
macro_rules | `(tactic| frame_p1) => `(tactic| first
  | exact h hW
  | (have hor : _ ∨ _ := hW
     clear hor
     rcases hW with hW | hW <;> frame_p1)
  | exact h (by fp_in hW)
  | (exfalso; nomega)
  | (exfalso; somega1 hW)
  | (exfalso; somega))

set_option hygiene false in
macro "frame_p" : tactic => `(tactic| (
  intro b o h hv hW
  try simp only [step_fp_simp, false_or, or_false] at h hW
  first | done | frame_p1))

/-- The permissions that a function kept include the permissions of its postcondition. -/
macro "frame_q" : tactic => `(tactic| (
  intro b o hq
  try simp only [step_fp_simp, true_and, and_true, ne_eq] at hq ⊢
  first | done | step_triv | exact hq | somega))

/-- `frame_q` for a function that released or replaced a block of `malloc`: only the blocks of
the entry memory are important. -/
macro "frame_qv" : tactic => `(tactic| (
  intro b o hq hpos hv
  try simp only [step_fp_simp, true_and, and_true, ne_eq] at hq ⊢
  first
  | done | exact hq | somega
  | (refine ⟨?_, ?_⟩ <;> first | exact hq | somega)))

set_option hygiene false in
/-- The frame condition of a postcondition (`Pure m₀ m`, `Modif fp m₀ m`, or a `Link`), after
`step_ret`. -/
macro "step_frame" : tactic => `(tactic| first
  | exact hmodif
  | exact hmodif.mono (fun _ _ _ h => h) (fun _ _ h => h)
  | (refine Link.mono_valid hmodif ?_
     frame_p)
  | (refine Link.mono (Link.mono_valid hmodif ?hp) (fun _ _ h => h) ?hq
     case hq => frame_q
     case hp => frame_p)
  | (refine Link.mono_perm_valid (Link.mono_valid hmodif ?hp) hwf₀ ?hq
     case hq => frame_qv
     case hp => frame_p))

/-- An equation between two Boolean values: the comparison that the C program made and the
comparison of the Lean decoder. -/
macro "step_bool" : tactic => `(tactic| (
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne]
  somega))

/-- `omega`, after the projections of structures in the goal are computed. -/
macro "step_omega" : tactic => `(tactic| ((try dsimp only); somega))

/-- A postcondition `t = E0 ∧ facts ∧ frame`, after `step_ret`: the goal is then the facts. -/
macro "step_post" : tactic => `(tactic| (
  refine ⟨rfl, ?_, by step_frame⟩
  try dsimp only))

set_option hygiene false in
/-- After a call (`csp_call` and the precondition): `step_after pat` puts the postcondition of
the callee in the context, with the pattern `pat` (as `rcases`). The memory after the call is
`m'`. -/
elab "step_after " pat:rcasesPat : tactic => do
  evalTactic (← `(tactic| intro t' v' m' hpost' hprot'))
  evalTactic (← `(tactic| clear hprot'))
  withMainContext do
    let some d := (← getLCtx).findFromUserName? `hpost' | throwError "step_after: no postcondition"
    let ty := (← instantiateMVars d.type).cleanupAnnotations
    if ty.isAppOf ``WP.Spec.Post && ty.getAppNumArgs ≥ 1 then
      if let .const spec _ := (ty.getArg! 0).getAppFn then
        evalTactic (← `(tactic| dsimp only [$(mkIdent spec):ident] at hpost'))
  evalTactic (← `(tactic| rcases hpost' with $pat:rcasesPat))

/-- `step_res h hr with (e | a)`: `h : Res R v ok fail` is the outcome of a callee that does the
Lean computation `R`. The tactic makes one goal for an error `e` of `R` (`hr : R = .error e`,
`h : v = errVal e ∧ fail`) and one goal for a result `a` (`hr : R = .ok a`,
`h : v = okVal ∧ ok a`). -/
elab "step_res " h:ident hr:ident " with " pat:rcasesPat : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let ty := (← instantiateMVars d.type).cleanupAnnotations
  unless ty.isAppOf ``Lz4Proof.Res && ty.getAppNumArgs ≥ 2 do
    throwError "step_res: the hypothesis is not an outcome `Res`"
  let R ← Term.exprToSyntax (ty.getArg! 1)
  let r := mkIdent `r'
  evalTactic (← `(tactic| generalize $hr:ident : $R = $r at $h:ident))
  evalTactic (← `(tactic| rcases $r:ident with $pat:rcasesPat <;> dsimp only [Res] at $h:ident))

/-- The condition of a branch: `intro` and the comparison as a fact about integers. -/
macro "step_intro " h:ident : tactic => `(tactic| (
  intro $h:ident
  step_norm at $h:ident
  try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt, Int.not_le,
    Bool.not_eq_true', Bool.not_eq_false', ne_eq, Decidable.not_not] at $h:ident))

/-- The test of an `if`: evaluates the test and makes one goal for each branch that is
possible, with the condition `h` of the branch in the context. -/
macro "step_if " h:ident : tactic => `(tactic| (
  csp_simple
  csp_int
  csp_steps
  all_goals (step_intro $h)
  try any_goals (first
    | exact False.elim $h
    | exact False.elim ($h trivial)
    | exact absurd $h (by decide)
    | (exfalso; nomega))))

/-- The test of an `if` that is a value (after `step_and`): as `step_if`. -/
macro "step_test " h:ident : tactic => `(tactic| (
  csp_int
  csp_steps
  all_goals (step_intro $h)
  try any_goals (first
    | exact False.elim $h
    | exact False.elim ($h trivial)
    | exact absurd $h (by decide)
    | (exfalso; nomega))))

/-- `state_split h`: the C state of the goal has `if c then .. else ..` (the two results of a
test). The tactic makes one goal for each case, with the condition `h : c` or `h : ¬ c`. An
`if` of the postcondition (the Lean computation) does not change. -/
elab "state_split " h:ident : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let st := target.appArg!
  let some ite := st.find? fun t => t.isAppOfArity ``ite 5
    | throwError "state_split: the state has no `if`"
  let c ← Term.exprToSyntax (ite.getArg! 1)
  evalTactic (← `(tactic| by_cases $h:ident : $c))
  match ← getGoals with
  | g1 :: g2 :: rest =>
    setGoals [g1]
    evalTactic (← `(tactic| rw [ite_eq_left_of_eq_true _ _ (eq_true $h)]))
    let r1 ← getGoals
    setGoals [g2]
    evalTactic (← `(tactic| rw [ite_eq_right_of_eq_false _ _ (eq_false $h)]))
    let r2 ← getGoals
    setGoals (r1 ++ r2 ++ rest)
  | _ => throwError "state_split: no goals"

/-- `test ? a : b`: evaluates the test and makes one goal for each branch, with the condition
`h` of the branch in the context. -/
macro "step_cond " h:ident : tactic => `(tactic| (
  apply wp_condition_at rfl
  case hr => csp_eval
  case hb => exact boolVal_ofBool _ _ _ _
  step_norm
  state_split $h <;>
    (step_norm at $h:ident
     try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt, Int.not_le,
       Bool.not_eq_true', Bool.not_eq_false', ne_eq, Decidable.not_not] at $h:ident) <;>
    csp_paren))

/-- `a && b`: evaluates `a`, and makes one goal for each value of `a`, with the condition `h`
in the context. In the first goal (`a` is true), the value of `b` is the value of the
expression: the goal is at the use of this value (frequently the test of an `if`: `step_test`).
In the second goal, the value of the expression is 0 (`csp_steps`). -/
macro "step_and " h:ident : tactic => `(tactic| (
  apply wp_seqand_at rfl
  case hr => csp_eval
  case hb => exact boolVal_ofBool _ _ _ _
  step_norm
  state_split $h <;>
    (step_norm at $h:ident
     try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt, Int.not_le,
       Bool.not_eq_true', Bool.not_eq_false', ne_eq, Decidable.not_not] at $h:ident)
  all_goals (try csp_paren)))

/-- `a || b`: evaluates `a`, and makes one goal for each value of `a`, with the condition `h`
in the context. In the first goal (`a` is true), the value of the expression is 1
(`csp_steps`). In the second goal, the value of `b` is the value of the expression: the goal is
at the use of this value (frequently the test of an `if`: `step_test`). -/
macro "step_or " h:ident : tactic => `(tactic| (
  apply wp_seqor_at rfl
  case hr => csp_eval
  case hb => exact boolVal_ofBool _ _ _ _
  step_norm
  state_split $h <;>
    (step_norm at $h:ident
     try simp only [decide_eq_true_eq, decide_eq_false_iff_not, Int.not_lt, Int.not_le,
       Bool.not_eq_true', Bool.not_eq_false', ne_eq, Decidable.not_not] at $h:ident)
  all_goals (try csp_paren)))

/-- An equation between two values of the C program: the integers in normal form, then
equality up to arithmetic. -/
macro "step_val" : tactic => `(tactic| (
  step_norm
  first
  | done
  | (to_nat
     first
     | done
     | (step_norm
        first
        | done
        | (to_nat
           first | done | rfl | arith_rfl)))))

/-- The condition of a shift: the shift amount is less than 64. -/
macro "step_shift" : tactic => `(tactic| (
  apply ltu_iwordsize_of
  csp_int
  first | nomega | (simp only [Wrd.unsigned]; nomega)))

/-- `sizeof(type)`: the size of the type as a 64-bit value. -/
theorem ev_sizeof {ge : CGenv} {e : CEnv} {m : Mem} {ty1 ty : CType} {n : Int}
    (h : sizeof ge.genvCenv ty1 = n) :
    Cstrategy.EvalSimpleRvalue ge e m (.Esizeof ty1 ty) (.Vlong (Wrd.repr 64 n)) := by
  rw [← h, ← SafeCompCert.CsemDirect.Exec.vptrofs_eq]
  exact .esr_sizeof _ _

/-- Shifts of 64-bit values, the operator `!`, and `sizeof`. -/
macro_rules | `(tactic| csp_fact) => `(tactic| first
  | exact ev_sizeof (by simp only [step_ofs_simp] <;> rfl)
  | exact semCast_ofBool_ret _ _ _ _ rfl rfl
  | exact semNotbool_ofBool _ _ _ _
  | exact semNotbool_bool _ _ _
  | exact semShl_ll _ _ _ _ _ _ _ _ (by step_shift)
  | exact semShr_ll_u _ _ _ _ _ _ _ (by step_shift)
  | exact semShr_li_u _ _ _ _ _ _ (by decide))

set_option hygiene false in
/-- A call in `REFERENCE_TRY`, after `step_res hres hr with (e | ..)`: the case of an error of the
callee. The function returns the error. -/
macro "step_try_error " hres:ident hr:ident hmod:ident : tactic => `(tactic| (
  obtain ⟨rfl, -⟩ := $hres
  step_run $hr
  step_link $hmod
  step_set
  csp_steps
  step_if hc_try
  csp_steps
  step_ret
  exact ⟨rfl, ⟨rfl, trivial⟩, by step_frame⟩))

set_option hygiene false in
/-- A call in `REFERENCE_TRY`, after `step_res hres hr with (.. | r)` and `obtain .. := hres`: the
case of a result of the callee. The function continues after the `REFERENCE_TRY`. -/
macro "step_try_ok " hr:ident hmod:ident : tactic => `(tactic| (
  step_run $hr
  step_link $hmod
  step_set
  csp_steps
  step_if hc_try
  csp_steps))

set_option hygiene false in
/-- A call in `REFERENCE_TRY`, after `step_res hres hr with (e | ..)`: the case of an error of the
callee. `t` is the equation for the step of the Lean computation (as `step_run t`): the run is
the error. The function returns the error. -/
macro "step_try_fail " hres:ident hmod:ident t:term : tactic => `(tactic| (
  obtain ⟨rfl, -⟩ := $hres
  step_run $t
  step_link $hmod
  step_set
  csp_steps
  step_if hc_try
  csp_steps
  step_ret
  exact ⟨rfl, ⟨rfl, trivial⟩, by step_frame⟩))

set_option hygiene false in
/-- A call in `REFERENCE_TRY`, after `step_res hres hr with (.. | r)` and `obtain .. := hres`: the
case of a result of the callee, without a change of the Lean computation of the goal. The
function continues after the `REFERENCE_TRY`. -/
macro "step_try_pass " hmod:ident : tactic => `(tactic| (
  step_link $hmod
  step_set
  csp_steps
  step_if hc_try
  csp_steps))

macro_rules | `(tactic| weaker) => `(tactic| (
  repeat (first
    | exact weaker_nil
    | apply weaker_some
    | apply weaker_none
    | refine weaker_some' (by first | rfl | step_val) ?_)
  -- An error (not only a goal that stays): `first` of `loc_keep` then tries its next step.
  first | done | fail "weaker: the values of the two lists are different"))

end Lz4Proof
