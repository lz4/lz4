import Lean
import SafeCompCert.CsemDirect.WP
import SafeCompCert.VerifierWF

/-!
# The names of the parts of a C program, for the proofs

ProofCert gives a C program as one Lean term (the build makes it from the C files via
`csem-extract.sh`). A proof about a C function
uses facts about the parts of the program: the block of a function or of a global variable, the
size of a type, the offset of a field of a structure. This file has two commands that make these
facts as Lean declarations:

- `program_view NAMESPACE SOURCE` makes the declarations below in the namespace `NAMESPACE`.
  `NAMESPACE.p` is the program, and `SOURCE` is the namespace of the text of the program (the
  output of `csyntax2lean`).
- `program_strings NAMESPACE SOURCE` makes the symbols of the string literals of the program
  (for a program that has string literals), after `program_view`.

The declarations of `program_view`. For each function `f` of the program: the definition
`fdC_f`, the block `f_blk`, the symbol `symb_f`, the function pointer `fptr_f` and the entry
check `entry_f` (and the frame check `frame_f` if all the locals of `f` are scalars whose
address is not taken). For each global variable `g`: the block `g_blk` and the symbol `symb_g`.
For the program: the local-store check `check_p`, the ProofCert rules for C `wf_p`, and the
context `ctx` of the proofs. For each type `T` of the program that has a size: `sizeof_T`. For
each structure type `T`: the composite `co_T`, its lookup `get_co_T`, and the offset
`off_T_field` of each field.

A command computes the numbers (the blocks, the sizes, the offsets) from the program, writes
the declarations as Lean text, and gives the text to Lean. Lean proves each fact of the text:
an error of a command cannot make a theorem that is not true. The proofs of the facts are in
groups (`factsText`), and only the kernel of Lean does their computation (`kernel_rfl`): this
is for the time of the build. The module that uses a command
imports the module that registers the simp set `step_ofs_simp`.

`set_option trace.ProgramView true in program_view ...` shows the text.
-/

namespace ProgramView

/-- The proof of an equation `a = b` is `Eq.refl a`, and the proof of a conjunction has the
proofs of its two parts. The function does not compare `a` with `b`. -/
partial def reflProof (type : Lean.Expr) : Lean.MetaM Lean.Expr := do
  if let some (left, right) := type.and? then
    return Lean.mkApp4 (Lean.mkConst ``And.intro) left right (← reflProof left)
      (← reflProof right)
  else if let some (α, lhs, _) := type.eq? then
    return Lean.mkApp2 (Lean.mkConst ``Eq.refl [← Lean.Meta.getLevel α]) α lhs
  else
    throwError "kernel_rfl: the goal is not an equation, or a conjunction of equations"

/-- `kernel_rfl` closes a goal `a = b` with the proof `Eq.refl a` (and a conjunction of such
goals with the proofs of its parts). The tactic does not compare `a` with `b`: the kernel of
Lean compares them when it checks the theorem. For a fact about a program (the block of a
symbol, the size of a type), the two sides are equal by computation on the large term of the
program: the kernel does this computation, and the elaborator does not do it a second time. A
goal that is not true is an error of the kernel: the tactic cannot make a theorem that is not
true. -/
elab "kernel_rfl" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (← reflProof (← Lean.instantiateMVars (← goal.getType)))
  Lean.Elab.Tactic.replaceMainGoal []

section Text

open CompCert SafeCompCert SafeCompCert.CsemDirect

/-- A function, a global variable or an external function of the program. -/
structure Global where
  /-- The name in the C program. -/
  name : String
  ident : Ident
  block : Block

/-- The name of an identifier of the program. -/
def nameOf (names : List (Ident × String)) (ident : Ident) : String :=
  ((names.find? (·.1 == ident)).map (·.2)).getD "?"

def globalOf (ge : CGenv) (names : List (Ident × String)) (ident : Ident) : Global :=
  { name := nameOf names ident, ident, block := (Genv.findSymbol ge.genvGenv ident).getD 0 }

/-- The global definitions of a program. -/
structure Globals where
  funs : List (Global × Function)
  /-- The global variables that are not string literals. -/
  variables : List Global
  /-- The string literals, in the sequence of their blocks. -/
  literals : List Global
  /-- The external functions that the program can call. -/
  exts : List Global

def isLiteral (g : Global) : Bool :=
  (g.name.splitOn "stringlit").length > 1

def Globals.of (ge : CGenv) (names : List (Ident × String))
    (defs : List (Ident × Globdef CFundefC CType)) : Globals :=
  let funs := defs.filterMap fun d =>
    match d.2 with
    | .Gfun (.Internal f) => some (globalOf ge names d.1, f)
    | _ => none
  let vars := defs.filterMap fun d =>
    match d.2 with
    | .Gvar _ => some (globalOf ge names d.1)
    | _ => none
  let exts := defs.filterMap fun d =>
    match d.2 with
    | .Gfun (.External ..) =>
        let g := globalOf ge names d.1
        if g.name.startsWith "__" then none else some g
    | _ => none
  let literals := ((vars.filter isLiteral).toArray.qsort fun a b => a.block < b.block).toList
  { funs
    variables := vars.filter fun g => !isLiteral g
    literals := literals.map fun g => { g with name := g.name.replace "__" "_" }
    exts }

def viewHead (ns src : String) : String :=
  s!"namespace {ns}\n\nopen CompCert SafeCompCert SafeCompCert.CsemDirect {src}\n\n" ++
    "set_option maxRecDepth 100000\n\nabbrev ge : CGenv := globalenvC p\n"

def viewChecks : String :=
"
theorem findFunct_ptr {b : Block} {fd : CFundefC} (h : Genv.findFunctPtr ge.genvGenv b = some fd) :
    Genv.findFunct ge.genvGenv (.Vptr b Ptrofs.zero) = some fd := by
  simp only [Genv.findFunct]; exact h

theorem check_p : LocalStore.checkProgram p = true := by decide +kernel
theorem genvOk_p : LocalStore.GenvOk ge := LocalStore.genvOk_of_check check_p
theorem wf_p : VerifierWF.Wf firstUnused p := by decide +kernel

open WP in
macro_rules | `(tactic| csp_fact) => `(tactic| first"

def viewCtx : String :=
"
/-- The context of the proofs (the program has no recursive function: no callee hypothesis). -/
@[reducible] def ctx (S : ExtSpec) (hS : LocalStore.ExtHides S) : WP.Ctx :=
  { S := S, p := p, hS := hS, hge := genvOk_p, E := fun _ => True, E_mono := fun _ h => h }


/-- The global environment of the context is the global environment of the program. -/
@[step_ofs_simp] theorem ctx_ge (S : ExtSpec) (hS : LocalStore.ExtHides S) : (ctx S hS).ge = ge :=
  rfl
"

def viewStructures : String :=
"
/-! ## Structures

For each structure type `T` of the program: the composite `co_T`, its lookup `get_co_T`, and
the offset `off_T_field` of each field. -/
"

def factRules : String :=
  "\nopen WP in\nmacro_rules | `(tactic| csp_fact) => `(tactic| first"

/-- Puts `)` at the end of the last line. -/
def close (lines : Array String) : Array String :=
  lines.modify (lines.size - 1) (· ++ ")")

/-- The first word of a text that is not a text of declarations: the command stops. -/
def errorMark : String := "ERROR: "

/-- A fact about the program that is true by computation: the text before its theorem (a
comment, an attribute), its name and its statement. -/
structure Fact where
  head : String := ""
  name : String
  statement : String

/-- The number of the facts of one group. -/
def groupSize : Nat := 32

/-- The theorems of the facts. The kernel computes the global environment of the program again
for each theorem that it checks, and this is the larger part of the time of a fact. Thus one
theorem (`base_0`, `base_1`, ...) has the statements of all the facts of a group: the kernel
computes the global environment one time for the group. Each fact is then a part of the
theorem of its group. -/
def factsText (base : String) (facts : Array Fact) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut g := 0
  while g * groupSize < facts.size do
    let group := facts.extract (g * groupSize) (min facts.size ((g + 1) * groupSize))
    let all := " ∧\n    ".intercalate (group.toList.map fun fact => s!"({fact.statement})")
    out := out.push s!"theorem {base}_{g} :\n    {all} := by\n  kernel_rfl"
    let mut i := 0
    for fact in group do
      let part := String.join (List.replicate i ".2") ++ (if i + 1 < group.size then ".1" else "")
      out := out.push s!"{fact.head}theorem {fact.name} : {fact.statement} := {base}_{g}{part}"
      i := i + 1
    g := g + 1
  return out

/-- The text of the declarations of `program_view`. `types` has the types of the program
with their names (`T0`, `T1`, ...). -/
def viewText (ns src : String) (p : CsyntaxProgram) (names : List (Ident × String))
    (defs : List (Ident × Globdef CFundefC CType)) (composites : List CompositeDefinition)
    (types : List (String × CType)) : String := Id.run do
  let ge := globalenvC p
  let globals := Globals.of ge names defs
  let all := globals.funs.map (·.1) ++ globals.variables ++ globals.exts
  -- The definitions: the functions, the blocks and the structures.
  let mut out : Array String := #[viewHead ns src]
  for (g, _) in globals.funs do
    out := out.push s!"def fdC_{g.name} : CFundefC := .Internal fn_{g.name}"
  out := out.push ""
  for g in all do
    out := out.push s!"abbrev {g.name}_blk : Block := {g.block}"
  -- The facts: the symbols and the pointers of the functions, the entry checks, the sizes of
  -- the types, and the offsets of the fields of the structures.
  let mut facts : Array Fact := #[]
  for g in all do
    facts := facts.push
      { name := s!"symb_{g.name}"
        statement := s!"Genv.findSymbol ge.genvGenv {g.ident} = some {g.name}_blk" }
  let some (main, _) := globals.funs.find? (·.1.name == "main")
    | return errorMark ++ "the program has no function `main`"
  facts := facts.push { name := "main_id", statement := s!"p.progMain = {main.ident}" }
  for (g, _) in globals.funs do
    facts := facts.push
      { name := s!"fptr_{g.name}"
        statement := s!"Genv.findFunctPtr ge.genvGenv {g.name}_blk = some fdC_{g.name}" }
  for (g, f) in globals.funs do
    if !WP.entryCheck ge.genvCenv f then
      return errorMark ++ s!"the entry check of the function `{g.name}` is false"
    facts := facts.push
      { name := s!"entry_{g.name}"
        statement := s!"WP.entryCheck ge.genvCenv fn_{g.name} = true" }
    if WP.frameCheck ge.genvCenv f then
      facts := facts.push
        { name := s!"frame_{g.name}"
          statement := s!"WP.frameCheck ge.genvCenv fn_{g.name} = true" }
  for (t, type) in types do
    let size : Fact :=
      { head := "@[step_ofs_simp] "
        name := s!"sizeof_{t}"
        statement := s!"sizeof ge.genvCenv {t} = {sizeof ge.genvCenv type}" }
    match type with
    | .Tfunction .. | .Tvoid => pure ()
    | .Tstruct ident _ =>
        let doc := s!"/-- The size of the structure `{nameOf names ident}`. -/\n"
        facts := facts.push { size with head := doc ++ size.head }
    | _ => facts := facts.push size
  out := out.push viewStructures
  let mut rules : Array String := #[]
  for composite in composites do
    let .Composite ident .Struct members attr := composite | continue
    if attr != noattr then
      continue
    let t := nameOf names ident
    let some co := ge.genvCenv.get ident
      | return errorMark ++ s!"the program has no structure `{t}`"
    let mut fields : Array (Ident × Int) := #[]
    for member in members do
      let .Member_plain field _ := member | continue
      let .OK (offset, .Full) := fieldOffset ge.genvCenv field co.coMembers
        | return errorMark ++ s!"no offset for the field `{nameOf names field}` of `{t}`"
      fields := fields.push (field, offset)
    let list := ", ".intercalate <|
      fields.toList.map fun (field, offset) => s!"`{nameOf names field}` at {offset}"
    out := out.push s!"/-- The structure `{t}`: {list}. -/"
    out := out.push s!"def co_{t} : Composite := (ge.genvCenv.get {ident}).getD default"
    facts := facts.push
      { name := s!"get_co_{t}", statement := s!"ge.genvCenv.get {ident} = some co_{t}" }
    rules := rules.push s!"get_co_{t}"
    for (field, offset) in fields do
      let fact := s!"off_{t}_{nameOf names field}"
      facts := facts.push
        { name := fact
          statement :=
            s!"fieldOffset ge.genvCenv {field} co_{t}.coMembers = .OK ({offset}, .Full)" }
      rules := rules.push fact
  out := out.push "\n/-! ## The facts -/\n"
  out := out ++ factsText "view_facts" facts
  -- The checks of the program, the rules of `csp_fact`, and the context of the proofs.
  out := out.push viewChecks
  for g in all do
    out := out.push s!"  | exact symb_{g.name}"
  for (g, _) in globals.funs do
    if g.name != "main" then
      out := out.push s!"  | exact findFunct_ptr fptr_{g.name}"
  out := (close out).push ""
  out := out.push viewCtx
  out := out.push factRules
  for rule in rules do
    out := out.push s!"  | exact {rule}"
  out := (close out).push s!"\nend {ns}\n"
  return "\n".intercalate out.toList

/-- The text of the declarations of `program_strings`. -/
def stringsText (ns : String) (p : CsyntaxProgram) (names : List (Ident × String))
    (defs : List (Ident × Globdef CFundefC CType)) : String :=
  let ge := globalenvC p
  let literals := (Globals.of ge names defs).literals
  if literals.isEmpty then
    errorMark ++ "the program has no string literal"
  else
    s!"namespace {ns}\n\nopen CompCert SafeCompCert SafeCompCert.CsemDirect\n\n" ++
      "set_option maxRecDepth 100000\n\n" ++
      "\n".intercalate (factsText "string_facts" <| literals.toArray.map fun g =>
        { name := s!"symb{g.name}"
          statement := s!"Genv.findSymbol ge.genvGenv {g.ident} = some {g.block}" }).toList ++
      "\n" ++ factRules ++ "\n" ++
      "\n".intercalate (literals.map fun g => s!"  | exact symb{g.name}") ++
      s!")\n\nend {ns}\n"

end Text

open Lean Elab Command Meta

initialize registerTraceClass `ProgramView

private unsafe def evalTextUnsafe (e : Expr) : MetaM String :=
  evalExpr String (mkConst ``String) e

/-- The value of a closed term of the type `String`. -/
@[implemented_by evalTextUnsafe]
private opaque evalText (e : Expr) : MetaM String

/-- The syntax without positions: Lean then gives the position of the command that made the
text for an error of a declaration of the text. -/
private partial def withoutPositions : Syntax → Syntax
  | .node _ kind args => .node .none kind (args.map withoutPositions)
  | .atom _ val => .atom .none val
  | .ident _ rawVal val preresolved => .ident .none rawVal val preresolved
  | .missing => .missing

/-- Gives the commands of a text to Lean. -/
private def elabText (text : String) : CommandElabM Unit := do
  trace[ProgramView] "{text}"
  if text.startsWith errorMark then
    throwError "{text.drop errorMark.length}"
  let input := Parser.mkInputContext text "<program view>"
  let mut state : Parser.ModuleParserState := {}
  repeat
    let scope := (← get).scopes.head!
    let context : Parser.ParserModuleContext :=
      { env := ← getEnv
        options := scope.opts
        currNamespace := scope.currNamespace
        openDecls := scope.openDecls }
    let (command, next, messages) := Parser.parseCommand input context state {}
    state := next
    if messages.hasErrors then
      let errors ← messages.toList.mapM fun message => message.toString
      throwError "the text of the declarations has a syntax error:\n{"\n".intercalate errors}"
    if Parser.isTerminalCommand command then
      break
    elabCommand (withoutPositions command)

/-- The term for the types of the program with their names: `T0`, `T1`, ... of the namespace
`src`. -/
private def typeList (src : Name) : MetaM Expr := do
  let env ← getEnv
  let mut pairs : Array Expr := #[]
  let mut i := 0
  while env.contains (.str src s!"T{i}") do
    pairs := pairs.push (← mkAppM ``Prod.mk #[mkStrLit s!"T{i}", mkConst (.str src s!"T{i}")])
    i := i + 1
  mkListLit (← mkAppM ``Prod #[mkConst ``String, mkConst ``CompCert.CType]) pairs.toList

/-- `program_view NAMESPACE SOURCE` makes the names of the parts of the program `NAMESPACE.p`
in the namespace `NAMESPACE`: see the start of this file. `SOURCE` is the namespace of the
text of the program. -/
elab "program_view " ns:ident src:ident : command => do
  let text ← liftTermElabM do
    let program := #[mkConst (ns.getId ++ `p), mkConst (src.getId ++ `names),
      mkConst (src.getId ++ `defs), mkConst (src.getId ++ `types)]
    let names := #[mkStrLit ns.getId.toString, mkStrLit src.getId.toString]
    evalText (← mkAppM ``viewText (names ++ program ++ #[← typeList src.getId]))
  elabText text

/-- `program_strings NAMESPACE SOURCE` makes the symbols of the string literals of the program
`NAMESPACE.p` (`symb_stringlit_1`, ...) in the namespace `NAMESPACE`, after `program_view`. -/
elab "program_strings " ns:ident src:ident : command => do
  let text ← liftTermElabM do
    let program := #[mkConst (ns.getId ++ `p), mkConst (src.getId ++ `names),
      mkConst (src.getId ++ `defs)]
    evalText (← mkAppM ``stringsText (#[mkStrLit ns.getId.toString] ++ program))
  elabText text

end ProgramView
