import Lz4Proof.Program.Lz4Src
import SafeCompCert.Testing.ResOK

namespace Lz4Proof

open CompCert SafeCompCert
open SafeCompCert.Testing.FinalNonVacuity (isOK getOK)
open Lz4Proof.Program.Lz4Src (types defs pub mainId)

set_option maxRecDepth 100000

theorem mk_ok : isOK (makeProgram types defs pub mainId) = true := by decide +kernel
def p : CsyntaxProgram := getOK _ mk_ok

end Lz4Proof
