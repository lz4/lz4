import SafeCompCert.CsemDirect.WP

namespace Lz4Proof

open CompCert

inductive Lz4Error where
  | generic
  deriving DecidableEq

def errorCode : Lz4Error → Nat
  | .generic => 1

theorem errorCode_bounds (e : Lz4Error) : 0 < errorCode e ∧ errorCode e < 38 := by
  cases e; simp [errorCode]

abbrev okVal : Val := .Vint (Wrd.repr 32 0)
abbrev errVal (e : Lz4Error) : Val := .Vint (Wrd.repr 32 (errorCode e))

@[reducible] def Res {α : Type} (r : Except Lz4Error α) (v : Val) (ok : α → Prop)
    (err : Prop := True) : Prop :=
  match r with
  | .ok a => v = okVal ∧ ok a
  | .error e => v = errVal e ∧ err

@[reducible] def ResOk {α : Type} (r : Except Lz4Error α) (ok : α → Prop) : Prop :=
  match r with
  | .ok a => ok a
  | .error _ => False

end Lz4Proof
