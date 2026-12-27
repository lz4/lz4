import Lz4Proof.Compress.Program.View
import Lz4Proof.Lib.Tactics
import Lz4Proof.Lib.Loop

namespace Lz4Proof.Compress

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Compress.Program.CompSrc WP

def BodyOK (S : ExtSpec) (hS : LocalStore.ExtHides S) (fd : CFundefC) (sp : WP.Spec.{0}) : Prop :=
  ∀ m args x, sp.Pre m args x → Flat ge fd m args → ∀ n,
    Wp (ctx S hS) (sp.Post x args m) n E0 (.Callstate fd args .Kstop m)

theorem BodyOK.ok {S : ExtSpec} {hS : LocalStore.ExtHides S} {fd : CFundefC} {sp : WP.Spec.{0}}
    (h : BodyOK S hS fd sp) : Transport.SpecOK S p fd (sp.full ge fd) :=
  specOK_of_wp (c := ctx S hS) (fun _ => trivial) h

open Lean Elab Tactic in
elab "cstep_entry " f:ident : tactic => do
  let name := f.getId.toString
  let ident (pre : String) : Lean.Ident := mkIdent (Name.mkSimple (pre ++ name))
  let i (s : String) : Lean.Ident := mkIdent (Name.mkSimple s)
  evalTactic (← `(tactic| (
    unfold $(ident "fdC_"):ident
    have $(i "hwf₀") := (‹Flat _ _ _ _›).1
    have $(i "hnb") := ($(i "hwf₀")).nextblockPos
    refine wp_entry_locA (f := $(ident "fn_")) $(ident "entry_") rfl $(i "hwf₀")
      fun $(i "e") $(i "m") $(i "hL") hundef => ?_
    clear hundef
    have $(i "hK") := Loc.pk_entry $(i "hL")
    mem_blocks $(i "hwf₀")
    loc_norm at $(i "hL"):ident
    have $(i "hdecls") := ($(i "hL")).frame.len
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
      at $(i "hdecls"):ident
    have $(i "hnext") := ($(i "hL")).next
    rw [← $(i "hdecls")] at $(i "hnext"):ident
    refine wp_wf_state fun $(i "hwf") => ?_)))

end Lz4Proof.Compress
