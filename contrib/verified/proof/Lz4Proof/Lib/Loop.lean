import SafeCompCert.CsemDirect.WP

/-!
# Loops and joins

The loop rules of this file prove a loop with one invariant and one symbolic execution of an
iteration (`rintro N hN ih t m ⟨..⟩ j hj`). The iteration starts at the test of the loop. It
ends at the loop again (use the induction hypothesis: `exact ih _ _ ⟨..⟩ j hj`), or it goes out
of the loop (continue with the statements after the loop).

The join rules prove a statement that has branches (an `if`, an expression with `&&`, `||` or
`? :`) and the statements after it as two parts: each branch ends in the condition `J`, and the
statements after the branches start from `J`. Without a join, the proof of the statements after
the branches is necessary one time for each branch.
-/

namespace Lz4Proof

open CompCert SafeCompCert SafeCompCert.CsemDirect WP

variable {c : Ctx} {Q : Trace → Val → Mem → Prop} {f : Function} {e : CEnv}

/-- **`while (x) s`** with the invariant `I`. -/
theorem wp_while_inv (I : Trace → Mem → Prop) {x : Expr} {s : Statement} {k : Cont} {n : Nat}
    {t : Trace} {m : Mem} (h0 : I t m)
    (h : ∀ n', n' < n → (∀ t m, I t m → WpA c Q n' t (.State f (.Swhile x s) k e m)) →
      ∀ t m, I t m → WpA c Q n' t (.ExprState f x (.Kwhile1 x s k) e m)) :
    Wp c Q n t (.State f (.Swhile x s) k e m) :=
  (wpA_loop (c := c) (Q := Q) (N := n) (Inv := I)
    (mkS := fun m => .State f (.Swhile x s) k e m)
    (fun n' hn ih t m hI => wpA_det_later det_while (h n' hn ih t m hI)) t m h0).wp

/-- **`do s while (x)`** with the invariant `I` at the start of each iteration (before `s`). -/
theorem wp_dowhile_inv (I : Trace → Mem → Prop) {x : Expr} {s : Statement} {k : Cont} {n : Nat}
    {t : Trace} {m : Mem} (h0 : I t m)
    (h : ∀ n', n' < n → (∀ t m, I t m → WpA c Q n' t (.State f (.Sdowhile x s) k e m)) →
      ∀ t m, I t m → WpA c Q n' t (.State f s (.Kdowhile1 x s k) e m)) :
    Wp c Q n t (.State f (.Sdowhile x s) k e m) :=
  (wpA_loop (c := c) (Q := Q) (N := n) (Inv := I)
    (mkS := fun m => .State f (.Sdowhile x s) k e m)
    (fun n' hn ih t m hI => wpA_det_later det_dowhile (h n' hn ih t m hI)) t m h0).wp

/-- **`for (; x; a3) s`** with the invariant `I`. -/
theorem wp_for_inv (I : Trace → Mem → Prop) {x : Expr} {a3 s : Statement} {k : Cont} {n : Nat}
    {t : Trace} {m : Mem} (h0 : I t m)
    (h : ∀ n', n' < n → (∀ t m, I t m → WpA c Q n' t (.State f (.Sfor .Sskip x a3 s) k e m)) →
      ∀ t m, I t m → WpA c Q n' t (.ExprState f x (.Kfor2 x a3 s k) e m)) :
    Wp c Q n t (.State f (.Sfor .Sskip x a3 s) k e m) :=
  (wpA_loop (c := c) (Q := Q) (N := n) (Inv := I)
    (mkS := fun m => .State f (.Sfor .Sskip x a3 s) k e m)
    (fun n' hn ih t m hI => wpA_det_later det_for (h n' hn ih t m hI)) t m h0).wp

/-! ## Joins

In the first part of a join, the continuation `k'` of the statement is a variable: the symbolic
execution of a branch stops at the end of the statement, where `hjoin` closes the goal. -/

/-- A join after an `if` statement (the goal is at the test of the `if`). -/
theorem wp_join_if (J : Trace → Mem → Prop) {x : Expr} {s1 s2 : Statement} {k : Cont} {n : Nat}
    {t : Trace} {m : Mem} (hk0 : callCont k = .Kstop)
    (hs : ∀ k', callCont k' = .Kstop →
      (∀ t' m', J t' m' → WpA c Q n t' (.State f .Sskip k' e m')) →
      Wp c Q n t (.ExprState f x (.Kifthenelse s1 s2 k') e m))
    (hk : ∀ t' m', J t' m' → WpA c Q n t' (.State f .Sskip k e m')) :
    Wp c Q n t (.ExprState f x (.Kifthenelse s1 s2 k) e m) :=
  hs k hk0 hk

/-- A join after an expression statement (the goal is at the expression). -/
theorem wp_join_do (J : Trace → Mem → Prop) {x : Expr} {k : Cont} {n : Nat} {t : Trace}
    {m : Mem} (hk0 : callCont k = .Kstop)
    (hs : ∀ k', callCont k' = .Kstop →
      (∀ t' m', J t' m' → WpA c Q n t' (.State f .Sskip k' e m')) →
      Wp c Q n t (.ExprState f x (.Kdo k') e m))
    (hk : ∀ t' m', J t' m' → WpA c Q n t' (.State f .Sskip k e m')) :
    Wp c Q n t (.ExprState f x (.Kdo k) e m) :=
  hs k hk0 hk

/-- A join after a statement (the goal is at the start of the statement). -/
theorem wp_join_stmt (J : Trace → Mem → Prop) {s : Statement} {k : Cont} {n : Nat} {t : Trace}
    {m : Mem} (hk0 : callCont k = .Kstop)
    (hs : ∀ k', callCont k' = .Kstop →
      (∀ t' m', J t' m' → WpA c Q n t' (.State f .Sskip k' e m')) →
      Wp c Q n t (.State f s k' e m))
    (hk : ∀ t' m', J t' m' → WpA c Q n t' (.State f .Sskip k e m')) :
    Wp c Q n t (.State f s k e m) :=
  hs k hk0 hk

/-- A join after a `switch` statement (the goal is at the value of the `switch`). -/
theorem wp_join_switch (J : Trace → Mem → Prop) {x : Expr} {ls : LabeledStatements} {k : Cont}
    {n : Nat} {t : Trace} {m : Mem} (hk0 : callCont k = .Kstop)
    (hs : ∀ k', callCont k' = .Kstop →
      (∀ t' m', J t' m' → WpA c Q n t' (.State f .Sskip k' e m')) →
      Wp c Q n t (.ExprState f x (.Kswitch1 ls k') e m))
    (hk : ∀ t' m', J t' m' → WpA c Q n t' (.State f .Sskip k e m')) :
    Wp c Q n t (.ExprState f x (.Kswitch1 ls k) e m) :=
  hs k hk0 hk

/-- `step_join J`: a join with the condition `J : Trace → Mem → Prop`. The first goal is the
statement with the branches: `intro k' hk' hjoin`, and each branch ends with
`exact hjoin _ _ ⟨..⟩ _ (Nat.le_refl _)`. The second goal is the statements after the
branches: `rintro t m ⟨..⟩ j hj`. -/
macro "step_join " J:term : tactic => `(tactic| first
  | refine wp_join_if $J (by first | rfl | assumption) ?_ ?_
  | refine wp_join_do $J (by first | rfl | assumption) ?_ ?_
  | refine wp_join_switch $J (by first | rfl | assumption) ?_ ?_
  | refine wp_join_stmt $J (by first | rfl | assumption) ?_ ?_)

end Lz4Proof
