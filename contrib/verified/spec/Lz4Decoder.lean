/-
# CLI executable for the verified LZ4 Block Format specification

Usage:
  Lz4Decoder <input.lz4b> <output.bin> [--target <N>] [--max-out <N>] [--dict <dict.bin>] [--loose]
  Lz4Decoder --check <input.lz4b> [--target <N>] [--max-out <N>] [--dict <dict.bin>] [--loose]

Exit codes:
  0  block decoded / validated successfully
  1  block rejected (error printed to stderr)
  2  invalid CLI arguments or I/O failure
-/

import Lz4

open Lz4

private def usage : String :=
  "Usage:\n" ++
  "  Lz4Decoder <input.lz4b> <output.bin> [--target <N>] [--max-out <N>] [--dict <dict.bin>] [--loose]\n" ++
  "  Lz4Decoder --check <input.lz4b> [--target <N>] [--max-out <N>] [--dict <dict.bin>] [--loose]\n" ++
  "\n" ++
  "Options:\n" ++
  "  --check          validate block without writing decoded output\n" ++
  "  --target <N>     partial decode up to N output bytes (min with --max-out if given)\n" ++
  "  --max-out <N>    maximum allowed decoded output size in bytes\n" ++
  "  --dict <file>    prefix/dictionary bytes preceding the block\n" ++
  "  --loose          use loosestConfig (permissive reference upper bound)\n" ++
  "  -h, --help       print this help and exit\n"

private structure CliArgs where
  inputPath : System.FilePath
  outputPath : Option System.FilePath := none
  target : Option Nat := none
  maxOut : Option Nat := none
  dictPath : Option System.FilePath := none
  loose : Bool := false
  showHelp : Bool := false

private def parseArgs (args : List String) : Except String CliArgs := do
  let mut pos : Array String := #[]
  let mut target : Option Nat := none
  let mut maxOut : Option Nat := none
  let mut dictPath : Option System.FilePath := none
  let mut loose : Bool := false
  let mut checkOnly : Bool := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "-h" :: _ | "--help" :: _ =>
      return { inputPath := ⟨""⟩, showHelp := true }
    | "--target" :: nStr :: tl =>
      match nStr.toNat? with
      | some n => target := some n
      | none => throw s!"invalid --target value: {nStr}"
      rest := tl
    | "--target" :: [] =>
      throw "missing value for --target"
    | "--max-out" :: nStr :: tl =>
      match nStr.toNat? with
      | some n => maxOut := some n
      | none => throw s!"invalid --max-out value: {nStr}"
      rest := tl
    | "--max-out" :: [] =>
      throw "missing value for --max-out"
    | "--dict" :: p :: tl =>
      dictPath := some ⟨p⟩
      rest := tl
    | "--dict" :: [] =>
      throw "missing value for --dict"
    | "--loose" :: tl =>
      loose := true
      rest := tl
    | "--check" :: tl =>
      checkOnly := true
      rest := tl
    | flag :: tl =>
      if flag.startsWith "-" then
        throw s!"unknown option: {flag}"
      else
        pos := pos.push flag
        rest := tl
    | [] => break
  if checkOnly then
    if pos.size != 1 then
      throw "expected exactly 1 positional argument with --check: <input>"
    pure { inputPath := ⟨pos[0]!⟩, outputPath := none, target, maxOut, dictPath, loose }
  else
    if pos.size != 2 then
      throw "expected 2 positional arguments: <input> <output> (or use --check <input>)"
    pure { inputPath := ⟨pos[0]!⟩, outputPath := some ⟨pos[1]!⟩, target, maxOut, dictPath, loose }

def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error msg =>
    IO.eprintln s!"Lz4Decoder: {msg}"
    IO.eprint usage
    return 2
  | .ok cli =>
    if cli.showHelp then
      IO.print usage
      return 0
    try
      let input ← IO.FS.readBinFile cli.inputPath
      let dict ← match cli.dictPath with
        | some p => IO.FS.readBinFile p
        | none => pure ByteArray.empty
      let cfg := if cli.loose then loosestConfig else strictestConfig
      let res := match cli.target with
        | some t =>
          let effTarget := match cli.maxOut with
            | some cap => min t cap
            | none => t
          decodeBlockPartial cfg dict effTarget input
        | none =>
          decodeBlock cfg dict cli.maxOut input
      match res with
      | .ok out =>
        match cli.outputPath with
        | some outPath => IO.FS.writeBinFile outPath (ByteArray.mk out)
        | none => pure ()
        return 0
      | .error e =>
        IO.eprintln s!"Lz4Decoder: decode error: {e}"
        return 1
    catch e =>
      IO.eprintln s!"Lz4Decoder: I/O error: {e}"
      return 2
