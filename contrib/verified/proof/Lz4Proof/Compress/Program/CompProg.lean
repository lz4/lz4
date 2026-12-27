import Lz4Proof.Compress.Program.CompSrc
import SafeCompCert.Testing.ResOK

namespace Lz4Proof.Compress

open CompCert SafeCompCert
open SafeCompCert.Testing.FinalNonVacuity (isOK getOK)
open Lz4Proof.Compress.Program.CompSrc (types defs pub mainId)

set_option maxRecDepth 100000

theorem mk_ok : isOK (makeProgram types defs pub mainId) = true := by decide +kernel
def p : CsyntaxProgram := getOK _ mk_ok

end Lz4Proof.Compress
