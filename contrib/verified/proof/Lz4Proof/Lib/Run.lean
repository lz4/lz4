import Lean
import Lz4Proof.Lib.SOmega

/-!
# Runs of computations with a state and an error

The Lean decoder uses the monads `Parser` and `BitReader`, which are
`StateT σ (Except ε)`. A C function that does such a computation calls the C functions of the
steps of the computation. The lemmas of this file give the run of a computation after one step
with a known outcome (`run_bind_ok`, `run_bind_error`): the proof of the C function rewrites the
run of the Lean computation in the postcondition after each call.
-/

namespace Lz4Proof

variable {σ ε α β : Type}

theorem run_bind_ok {a : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β} {s s' : σ}
    {x : α} (h : a.run s = .ok (x, s')) : (a >>= f).run s = (f x).run s' := by
  rw [StateT.run_bind, h]
  rfl

theorem run_bind_error {a : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β} {s : σ}
    {e : ε} (h : a.run s = .error e) : (a >>= f).run s = .error e := by
  rw [StateT.run_bind, h]
  rfl

theorem run_pure (x : α) (s : σ) : (pure x : StateT σ (Except ε) α).run s = .ok (x, s) := rfl

theorem run_throw (e : ε) (s : σ) :
    (throw e : StateT σ (Except ε) α).run s = .error e := rfl

theorem run_pure_bind (x : α) (f : α → StateT σ (Except ε) β) (s : σ) :
    (pure x >>= f).run s = (f x).run s := by
  rw [pure_bind]

theorem run_throw_bind (e : ε) (f : α → StateT σ (Except ε) β) (s : σ) :
    ((throw e : StateT σ (Except ε) α) >>= f).run s = .error e :=
  run_bind_error (run_throw e s)

theorem run_get (s : σ) : (get : StateT σ (Except ε) σ).run s = .ok (s, s) := rfl

theorem run_map_ok {a : StateT σ (Except ε) α} {f : α → β} {s s' : σ} {x : α}
    (h : a.run s = .ok (x, s')) : (f <$> a).run s = .ok (f x, s') := by
  rw [StateT.run_map, h]
  rfl

theorem run_map_error {a : StateT σ (Except ε) α} {f : α → β} {s : σ} {e : ε}
    (h : a.run s = .error e) : (f <$> a).run s = .error e := by
  rw [StateT.run_map, h]
  rfl

/-- A computation in the monad `Except` after a first step that gave a value. -/
theorem except_bind_ok {a : Except ε α} {f : α → Except ε β} {x : α} (h : a = .ok x) :
    (a >>= f) = f x := by
  rw [h]
  rfl

/-- A computation in the monad `Except` after a first step that gave an error. -/
theorem except_bind_error {a : Except ε α} {f : α → Except ε β} {e : ε} (h : a = .error e) :
    (a >>= f) = .error e := by
  rw [h]
  rfl

theorem except_ok_bind (x : α) (f : α → Except ε β) : (Except.ok x >>= f) = f x := rfl

theorem except_error_bind (e : ε) (f : α → Except ε β) :
    ((Except.error e : Except ε α) >>= f) = .error e := rfl

/-- A computation without a state (in the monad `Except`) that is a step of a computation with
a state: the step gave a value. -/
theorem run_lift_ok {x : Except ε α} {a : α} (h : x = .ok a) (s : σ) :
    (liftM x : StateT σ (Except ε) α).run s = .ok (a, s) := by
  subst h
  rfl

/-- A computation without a state that is a step of a computation with a state: the step gave
an error. -/
theorem run_lift_error {x : Except ε α} {e : ε} (h : x = .error e) (s : σ) :
    (liftM x : StateT σ (Except ε) α).run s = .error e := by
  subst h
  rfl

theorem run_liftM_ok_bind (a : α) (f : α → StateT σ (Except ε) β) (s : σ) :
    ((liftM (Except.ok a : Except ε α) : StateT σ (Except ε) α) >>= f).run s = (f a).run s :=
  rfl

theorem run_liftM_error_bind (e : ε) (f : α → StateT σ (Except ε) β) (s : σ) :
    ((liftM (Except.error e : Except ε α) : StateT σ (Except ε) α) >>= f).run s = .error e :=
  rfl

theorem run_liftM_ok (a : α) (s : σ) :
    (liftM (Except.ok a : Except ε α) : StateT σ (Except ε) α).run s = .ok (a, s) := rfl

theorem run_liftM_error (e : ε) (s : σ) :
    (liftM (Except.error e : Except ε α) : StateT σ (Except ε) α).run s = .error e := rfl

/-- The result of a computation with a state, without the state (`run'`), after a first step
that gave a value. -/
theorem run'_bind_ok {a : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β} {s s' : σ}
    {x : α} (h : a.run s = .ok (x, s')) : (a >>= f).run' s = (f x).run' s' := by
  show (fun (p : β × σ) => p.fst) <$> (a >>= f).run s = (fun (p : β × σ) => p.fst) <$> (f x).run s'
  rw [run_bind_ok h]

theorem run'_bind_error {a : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β} {s : σ}
    {e : ε} (h : a.run s = .error e) : (a >>= f).run' s = .error e := by
  show (fun (p : β × σ) => p.fst) <$> (a >>= f).run s = _
  rw [run_bind_error h]
  rfl

theorem run'_pure (x : α) (s : σ) : (pure x : StateT σ (Except ε) α).run' s = .ok x := rfl

/-- `step_run h`: `h` is the outcome of a step of a Lean computation (`a.run s = .ok (x, s')` or
`a.run s = .error e`). The tactic rewrites the run of the computation in the goal: the run
continues after the step, or it is the error. -/
macro "step_run " h:term : tactic => `(tactic| (
  first
  | rw [run_bind_ok $h]
  | rw [run_bind_error $h]
  | rw [run_map_ok $h]
  | rw [run_map_error $h]
  | rw [run'_bind_ok $h]
  | rw [run'_bind_error $h]
  | rw [except_bind_ok $h]
  | rw [except_bind_error $h]
  | rw [$h:term]
  try dsimp only))

/-- `step_run h at l`: as `step_run h`, in the hypothesis `l`. -/
macro "step_run " h:term " at " l:ident : tactic => `(tactic| (
  first
  | rw [run_bind_ok $h] at $l:ident
  | rw [run_bind_error $h] at $l:ident
  | rw [run_map_ok $h] at $l:ident
  | rw [run_map_error $h] at $l:ident
  | rw [$h:term] at $l:ident
  try dsimp only at $l:ident))

/-- `step_pure at l`: as `step_pure`, in the hypothesis `l`. -/
macro "step_pure" " at " l:ident : tactic => `(tactic| (
  simp only [run_pure_bind, run_throw_bind, run_pure, run_throw, except_ok_bind,
    except_error_bind, run_liftM_ok_bind, run_liftM_error_bind, run_liftM_ok, run_liftM_error,
    ↓reduceIte, ite_true, ite_false] at $l:ident))

/-- `step_pure`: rewrites the run of a Lean computation in the goal for the steps that have no
callee: `pure`, `throw`, and conditions that are `True` or `False`. -/
macro "step_pure" : tactic => `(tactic| (
  simp only [run_pure_bind, run_throw_bind, run_pure, run_throw, except_ok_bind,
    except_error_bind, run_liftM_ok_bind, run_liftM_error_bind, run_liftM_ok, run_liftM_error,
    ↓reduceIte, ite_true, ite_false]))

/-- `step_match`: the Lean computation of the goal has a `match` on a number or on a
constructor. The tactic keeps the case of the computation. -/
macro "step_match" : tactic => `(tactic| simp only [])

/-- A condition of the Lean decoder: `omega`, also for the Boolean comparisons `==` and
`!=` of natural numbers. -/
macro "step_cond_omega" : tactic => `(tactic| first
  | nomega
  | (simp only [beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_true,
       beq_eq_false_iff_ne, Bool.and_eq_true, Bool.or_eq_true]
     nomega))

/-- `step_branch c`: the Lean computation of the goal has `if c then .. else ..` (or
`unless c do ..`), and `omega` decides the condition `c` from the context. The tactic keeps
the branch of the computation. For a Boolean condition `a == b` of the computation, `c` is the
proposition `a = b`. -/
macro "step_branch " c:term : tactic => `(tactic| first
  | (have hbranch : $c := by step_cond_omega
     first
     | simp only [eq_true hbranch, ↓reduceIte]
     | simp only [beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, eq_true hbranch,
         not_true_eq_false, ↓reduceIte]
     clear hbranch)
  | (have hbranch : ¬ $c := by step_cond_omega
     first
     | simp only [eq_false hbranch, ↓reduceIte]
     | simp only [beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, eq_false hbranch,
         not_false_eq_true, ↓reduceIte]
     clear hbranch))

/-- `step_branch c at l`: as `step_branch c`, in the hypothesis `l`. -/
macro "step_branch " c:term " at " l:ident : tactic => `(tactic| first
  | (have hbranch : $c := by step_cond_omega
     first
     | simp only [eq_true hbranch, ↓reduceIte] at $l:ident
     | simp only [beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, eq_true hbranch,
         not_true_eq_false, ↓reduceIte] at $l:ident
     clear hbranch)
  | (have hbranch : ¬ $c := by step_cond_omega
     first
     | simp only [eq_false hbranch, ↓reduceIte] at $l:ident
     | simp only [beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, eq_false hbranch,
         not_false_eq_true, ↓reduceIte] at $l:ident
     clear hbranch))

end Lz4Proof
