import Lz4Proof.Decompress64k.Entry

/-!
# Shared state, specification, and invariants for `LZ4_decompress_generic` (`noDict` / `withSmallPrefix`)

Sets up the ProofCert verification infrastructure for `LZ4_decompress_generic` instantiated with:
- `partialDecoding ∈ {decode_full_block (0), partial_decode (1)}`
- `dict = noDict (0)`
- `lowPrefix = dst - prefixBytes.length` (where `prefixBytes` has arbitrary length `≥ 0`,
  including `[]` for `LZ4_decompress_safe` / `LZ4_decompress_safe_partial`)
- `dictStart = NULL`, `dictSize = 0`
- `incompleteInput = complete_input (0)`, `srcEndPtr = NULL`

Covers **all** inputs (valid and malicious: negative sizes, zero output capacity, truncated blocks,
`offset == 0`, out-of-bounds `offset > pos`, overflow lengths, output buffer overflow, etc.) with:
1. Total absence of UB in CompCert C (`SpecOK`),
2. Exact memory framing (`Modif` restricted to `[dst, dst + max(0, outputSize))`),
3. Exact soundness (`ret ≥ 0 → ∃ out, out.length = ret ∧ DecodesSpec x out ∧ BytesIn m' bDst dst out`).
-/

namespace Lz4Proof
namespace DecompressNoDict

open CompCert SafeCompCert SafeCompCert.CsemDirect Lz4Proof.Program.Lz4Src WP
open Lz4Proof.Decompress64k (dropSeq headSeq bodyTail bodyStep sSafeWhile sSafeLoopBody eOne
  unlabel sSafeMatchStart lblSafeDecode lblSafeMatchCopy lblSafeMatchCopyBody
  lblOutputError lblDstTooSmall lblIncomplete)

/-! ## Statement spine extraction from `fn_LZ4_decompress_fastloop_noDict` -/

/-- The `if (likely(ip < fastIend) && likely(pos < fastOendPos)) do { ... } while (...)`
    inside `fn_LZ4_decompress_fastloop_noDict` (step 7). -/
abbrev sFastNoDictIf : Statement := headSeq 7 fn_LZ4_decompress_fastloop_noDict.fnBody

/-- The entry guard expression `likely(ip < fastIend) && likely(pos < fastOendPos)`. -/
def eFastNoDictIfCond : Expr :=
  match sFastNoDictIf with
  | .Sifthenelse e _ _ => e
  | _ => eOne

/-- The `do { ... } while (likely((ip < fastIend) & (pos < fastOendPos)))` statement. -/
def sFastNoDictDoWhile : Statement :=
  match sFastNoDictIf with
  | .Sifthenelse _ s _ => s
  | s => s

/-- The `do ... while` condition `likely((ip < fastIend) & (pos < fastOendPos))`. -/
def eFastNoDictLoopCond : Expr :=
  match sFastNoDictDoWhile with
  | .Sdowhile e _ => e
  | _ => eOne

/-- The body of the `noDict` fast-loop `do ... while`. -/
def sFastNoDictLoopBody : Statement :=
  match sFastNoDictDoWhile with
  | .Sdowhile _ body => body
  | s => s

theorem sFastNoDictIf_eq : sFastNoDictIf = .Sifthenelse eFastNoDictIfCond sFastNoDictDoWhile .Sskip := rfl

theorem sFastNoDictDoWhile_eq :
    sFastNoDictDoWhile = .Sdowhile eFastNoDictLoopCond sFastNoDictLoopBody := rfl

/-! ## Specifications for `noDict` / `withSmallPrefix` decompression -/

/-- Arguments for `LZ4_decompress_generic` in `noDict` / `withSmallPrefix` mode.
    `prefixBytes` may have any length `0 ≤ prefixBytes.length ≤ dstOff`
    (`prefixBytes = []` corresponds to `LZ4_decompress_safe` / `LZ4_decompress_safe_partial`). -/
structure DecompressNoDictArgs where
  bSrc : Block
  srcOff : Nat
  srcSize : Int
  srcBytes : List UInt8
  bDst : Block
  dstOff : Nat
  outputSize : Int
  prefixBytes : List UInt8
  partialDecode : Bool := false

/-- C `int` encoding of `partialDecoding` (`0` = `decode_full_block`, `1` = `partial_decode`). -/
def partialInt (x : DecompressNoDictArgs) : Int :=
  if x.partialDecode then 1 else 0

/-- Effective writable output capacity (`0` when `outputSize ≤ 0`). -/
def outCap (x : DecompressNoDictArgs) : Nat :=
  if 0 < x.outputSize then x.outputSize.toNat else 0

/-- Offset of `lowPrefix = dst - prefixBytes.length` inside `x.bDst`. -/
def lowPrefixOff (x : DecompressNoDictArgs) : Nat :=
  x.dstOff - x.prefixBytes.length

/-- Functional block-decoding specification parameterized by `partialDecode`. -/
def DecodesSpec (x : DecompressNoDictArgs) (out : List UInt8) : Prop :=
  if x.partialDecode then
    Lz4DecodesPartialBlock x.prefixBytes x.srcBytes (outCap x) out
  else
    Lz4DecodesBlock x.prefixBytes x.srcBytes out

/-- Output footprint: `[dstOff, dstOff + outCap x)`. -/
def outFootprint (x : DecompressNoDictArgs) : Mem.LocPred :=
  rng x.bDst x.dstOff (x.dstOff + outCap x)

/-- Shared precondition on memory and arguments for `noDict` / `withSmallPrefix` decompression
    on ALL inputs (valid and malicious). -/
def DecompressNoDictValid (m : Mem) (x : DecompressNoDictArgs) : Prop :=
  Lz4Consts m ∧
  x.bDst ≠ inc32table_blk ∧ x.bDst ≠ dec64table_blk ∧ x.bDst ≠ rvl_error_blk ∧
  -2 ^ 31 ≤ x.srcSize ∧ x.srcSize < 2 ^ 31 ∧
  -2 ^ 31 ≤ x.outputSize ∧ x.outputSize < 2 ^ 31 ∧
  x.prefixBytes.length ≤ x.dstOff ∧
  BytesIn m x.bDst (lowPrefixOff x) x.prefixBytes ∧
  (0 < x.srcSize →
    x.srcBytes.length = x.srcSize.toNat ∧
    BytesIn m x.bSrc x.srcOff x.srcBytes ∧
    x.srcOff + x.srcBytes.length < 2 ^ 64) ∧
  (0 < x.outputSize →
    Mem.rangePerm m x.bDst x.dstOff (x.dstOff + x.outputSize.toNat) .Cur .Writable = true ∧
    x.dstOff + x.outputSize.toNat < 2 ^ 64) ∧
  Mem.weakValidPointer m x.bSrc x.srcOff = true ∧
  Mem.weakValidPointer m x.bDst x.dstOff = true ∧
  Mem.weakValidPointer m x.bDst (lowPrefixOff x) = true ∧
  (0 < x.srcSize → 0 < x.outputSize →
    x.bSrc ≠ x.bDst ∨
    x.srcOff + x.srcBytes.length ≤ x.dstOff ∨
    x.dstOff + x.outputSize.toNat ≤ x.srcOff) ∧
  x.srcOff < 2 ^ 64 ∧
  x.dstOff < 2 ^ 64

/-- Postcondition for `noDict` / `withSmallPrefix` decompression:
    - No UB, silent trace `E0`,
    - Returns a 32-bit signed `int` `ret`:
      - If `ret ≥ 0`: `ret ≤ outCap x`, there exists `out` of length `ret.toNat` such that
        `DecodesSpec x out` and `BytesIn m' x.bDst x.dstOff out`,
      - If `ret < 0`: error return (`-1` or `-2`),
    - Memory outside `[dstOff, dstOff + outCap x)` is untouched (`Modif`). -/
def DecompressNoDictPost (x : DecompressNoDictArgs) (m m' : Mem) (t : Trace) (v : Val) : Prop :=
  t = E0 ∧
  (∃ ret : Int,
    -2 ^ 31 ≤ ret ∧ ret < 2 ^ 31 ∧
    v = .Vint (Wrd.repr 32 ret) ∧
    (0 ≤ ret →
      ret ≤ (outCap x : Int) ∧
      ∃ out : List UInt8,
        out.length = ret.toNat ∧
        DecodesSpec x out ∧
        BytesIn m' x.bDst x.dstOff out)) ∧
  Modif (outFootprint x) m m'

/-- Specification for `LZ4_decompress_generic` in `noDict`, complete-input mode
    (both `decode_full_block` and `partial_decode`, arbitrary contiguous prefix). -/
def decompressGenericNoDictSpec : WP.Spec where
  X := DecompressNoDictArgs
  Pre := fun m args x =>
    args = [
      .Vptr x.bSrc (Ptrofs.repr x.srcOff),
      .Vptr x.bDst (Ptrofs.repr x.dstOff),
      .Vint (Wrd.repr 32 x.srcSize),
      .Vint (Wrd.repr 32 x.outputSize),
      .Vint (Wrd.repr 32 (partialInt x)),                -- partialDecoding (0 or 1)
      .Vint (Wrd.repr 32 0),                             -- dict = noDict
      .Vptr x.bDst (Ptrofs.repr (lowPrefixOff x)),       -- lowPrefix = dst - prefixSize
      .Vlong (Wrd.repr 64 0),                            -- dictStart = NULL
      .Vlong (Wrd.repr 64 0),                            -- dictSize = 0
      .Vint (Wrd.repr 32 0),                             -- incompleteInput = complete_input
      .Vlong (Wrd.repr 64 0)                             -- srcEndPtr = NULL
    ] ∧
    DecompressNoDictValid m x
  Post := fun x _ m t v m' => DecompressNoDictPost x m m' t v

/-- Top-level public API specification for `LZ4_decompress_safe` (`prefixBytes = []`, full block). -/
def decompressSafeSpec : WP.Spec where
  X := DecompressNoDictArgs
  Pre := fun m args x =>
    x.partialDecode = false ∧
    x.prefixBytes = [] ∧
    args = [
      .Vptr x.bSrc (Ptrofs.repr x.srcOff),
      .Vptr x.bDst (Ptrofs.repr x.dstOff),
      .Vint (Wrd.repr 32 x.srcSize),
      .Vint (Wrd.repr 32 x.outputSize)
    ] ∧
    DecompressNoDictValid m x
  Post := fun x _ m t v m' => DecompressNoDictPost x m m' t v

/-- Arguments for `LZ4_decompress_safe_partial` and `LZ4_decompress_safe_partial_withSmallPrefix`. -/
structure DecompressPartialNoDictArgs where
  bSrc : Block
  srcOff : Nat
  srcSize : Int
  srcBytes : List UInt8
  bDst : Block
  dstOff : Nat
  targetOutputSize : Int
  dstCapacity : Int
  prefixBytes : List UInt8

/-- Reduction of partial-noDict arguments to `DecompressNoDictArgs` with
    `outputSize = min targetOutputSize dstCapacity` and `partialDecode = true`. -/
def DecompressPartialNoDictArgs.toGeneric (y : DecompressPartialNoDictArgs) : DecompressNoDictArgs where
  bSrc := y.bSrc
  srcOff := y.srcOff
  srcSize := y.srcSize
  srcBytes := y.srcBytes
  bDst := y.bDst
  dstOff := y.dstOff
  outputSize := min y.targetOutputSize y.dstCapacity
  prefixBytes := y.prefixBytes
  partialDecode := true

/-- Top-level public API specification for `LZ4_decompress_safe_partial` (`prefixBytes = []`). -/
def decompressSafePartialSpec : WP.Spec where
  X := DecompressPartialNoDictArgs
  Pre := fun m args y =>
    y.prefixBytes = [] ∧
    args = [
      .Vptr y.bSrc (Ptrofs.repr y.srcOff),
      .Vptr y.bDst (Ptrofs.repr y.dstOff),
      .Vint (Wrd.repr 32 y.srcSize),
      .Vint (Wrd.repr 32 y.targetOutputSize),
      .Vint (Wrd.repr 32 y.dstCapacity)
    ] ∧
    -2 ^ 31 ≤ y.targetOutputSize ∧ y.targetOutputSize < 2 ^ 31 ∧
    -2 ^ 31 ≤ y.dstCapacity ∧ y.dstCapacity < 2 ^ 31 ∧
    DecompressNoDictValid m y.toGeneric
  Post := fun y _ m t v m' => DecompressNoDictPost y.toGeneric m m' t v

/-- Top-level specification for `LZ4_decompress_safe_withSmallPrefix`. -/
def decompressSafeWithSmallPrefixSpec : WP.Spec where
  X := DecompressNoDictArgs
  Pre := fun m args x =>
    x.partialDecode = false ∧
    args = [
      .Vptr x.bSrc (Ptrofs.repr x.srcOff),
      .Vptr x.bDst (Ptrofs.repr x.dstOff),
      .Vint (Wrd.repr 32 x.srcSize),
      .Vint (Wrd.repr 32 x.outputSize),
      .Vlong (Wrd.repr 64 x.prefixBytes.length)
    ] ∧
    DecompressNoDictValid m x
  Post := fun x _ m t v m' => DecompressNoDictPost x m m' t v

/-- Top-level specification for `LZ4_decompress_safe_partial_withSmallPrefix`. -/
def decompressSafePartialWithSmallPrefixSpec : WP.Spec where
  X := DecompressPartialNoDictArgs
  Pre := fun m args y =>
    args = [
      .Vptr y.bSrc (Ptrofs.repr y.srcOff),
      .Vptr y.bDst (Ptrofs.repr y.dstOff),
      .Vint (Wrd.repr 32 y.srcSize),
      .Vint (Wrd.repr 32 y.targetOutputSize),
      .Vint (Wrd.repr 32 y.dstCapacity),
      .Vlong (Wrd.repr 64 y.prefixBytes.length)
    ] ∧
    -2 ^ 31 ≤ y.targetOutputSize ∧ y.targetOutputSize < 2 ^ 31 ∧
    -2 ^ 31 ≤ y.dstCapacity ∧ y.dstCapacity < 2 ^ 31 ∧
    DecompressNoDictValid m y.toGeneric
  Post := fun y _ m t v m' => DecompressNoDictPost y.toGeneric m m' t v

/-! ## Compact 36-slot local frame builder for `fn_LZ4_decompress_generic` (`noDict`) -/

/-- Local variable values tracked across `LZ4_decompress_generic` in `noDict` mode.
    Note: `match` (slot 21) stays `some (.Vlong (Wrd.repr 64 0))` (initialized to `NULL`)
    since `dict = noDict` never forms `op - offset` before validating `offset ≤ op - lowPrefix`. -/
def frameNoDict (x : DecompressNoDictArgs)
    (ip iend op oend : Option Nat)
    (shortiend shortoend iendRvlLit iendRvlMatch : Option Nat)
    (offset ml : Option Nat)
    (fastOend : Option Nat)
    (fastIend : Option Nat := none) : List (Option Val) :=
  [ some (.Vptr x.bSrc (Ptrofs.repr x.srcOff))                                    -- [0]  src
  , some (.Vptr x.bDst (Ptrofs.repr x.dstOff))                                    -- [1]  dst
  , some (.Vint (Wrd.repr 32 x.srcSize))                                          -- [2]  srcSize
  , some (.Vint (Wrd.repr 32 x.outputSize))                                       -- [3]  outputSize
  , some (.Vint (Wrd.repr 32 (partialInt x)))                                     -- [4]  partialDecoding
  , some (.Vint (Wrd.repr 32 0))                                                  -- [5]  dict (noDict)
  , some (.Vptr x.bDst (Ptrofs.repr (lowPrefixOff x)))                            -- [6]  lowPrefix
  , some (.Vlong (Wrd.repr 64 0))                                                 -- [7]  dictStart (NULL)
  , some (.Vlong (Wrd.repr 64 0))                                                 -- [8]  dictSize
  , some (.Vint (Wrd.repr 32 0))                                                  -- [9]  incompleteInput
  , some (.Vlong (Wrd.repr 64 0))                                                 -- [10] srcEndPtr (NULL)
  , ip.map fun v => .Vptr x.bSrc (Ptrofs.repr v)                                  -- [11] ip
  , iend.map fun v => .Vptr x.bSrc (Ptrofs.repr v)                                -- [12] iend
  , op.map fun v => .Vptr x.bDst (Ptrofs.repr v)                                  -- [13] op
  , oend.map fun v => .Vptr x.bDst (Ptrofs.repr v)                                -- [14] oend
  , some (.Vlong (Wrd.repr 64 0))                                                 -- [15] dictEnd (NULL)
  , some (.Vint (Wrd.repr 32 1))                                                  -- [16] checkOffset (1)
  , shortiend.map fun v => .Vptr x.bSrc (Ptrofs.repr v)                           -- [17] shortiend
  , shortoend.map fun v => .Vptr x.bDst (Ptrofs.repr v)                           -- [18] shortoend
  , iendRvlLit.map fun v => .Vptr x.bSrc (Ptrofs.repr v)                          -- [19] iendRvlLit
  , iendRvlMatch.map fun v => .Vptr x.bSrc (Ptrofs.repr v)                        -- [20] iendRvlMatch
  , some (.Vlong (Wrd.repr 64 0))                                                 -- [21] match (NULL)
  , offset.map fun v => .Vlong (Wrd.repr 64 v)                                    -- [22] offset
  , ml.map fun v => .Vlong (Wrd.repr 64 v)                                        -- [23] ml
  , none                                                                          -- [24] seqIp
  , none                                                                          -- [25] seqOp
  , fastIend.map fun v => .Vptr x.bSrc (Ptrofs.repr v)                            -- [26] fastIend
  , fastOend.map fun v => .Vptr x.bDst (Ptrofs.repr v)                            -- [27] fastOend
  , none, none, none, none, none, none, none, none                                -- [28..35]
  ]

theorem frameNoDict_length (x : DecompressNoDictArgs)
    (ip iend op oend si so rl rm off ml fo fi : Option Nat) :
    (frameNoDict x ip iend op oend si so rl rm off ml fo fi).length = 36 := rfl

/-! ## Loop & label invariants for `LZ4_decompress_generic` (`noDict`) -/

/-- Minimal invariant needed to safely jump to `_output_error` or `_dst_too_small`. -/
def ErrInv (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    ∃ vs : List (Option Val),
      Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m vs ∧
      vs[9]? = some (some (.Vint (Wrd.repr 32 0))) ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 36 ≤ m.nextblock

/-- Common memory/history state maintained at sequence boundaries `(ipRel, out)` when
    `0 < x.srcSize` and `0 < x.outputSize`. -/
def SeqMemInv (x : DecompressNoDictArgs) (m₀ m : Mem) (ipRel : Nat) (out : List UInt8) : Prop :=
  ipRel ≤ x.srcBytes.length ∧
  out.length ≤ outCap x ∧
  Lz4Steps x.prefixBytes x.srcBytes 0 [] ipRel out ∧
  BytesIn m x.bDst (lowPrefixOff x) (x.prefixBytes ++ out) ∧
  BytesIn m x.bSrc x.srcOff x.srcBytes ∧
  Mem.rangePerm m x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true ∧
  Lz4Consts m ∧
  PermsGe (fun _ _ => True) m₀ m ∧
  Mem.Wf m ∧
  m₀.nextblock + 36 ≤ m.nextblock

/-- Invariant upon entering `safe_decode:` (before initializing `shortiend`/`shortoend`/etc.). -/
def SafeEntryInv (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    0 < x.srcSize ∧ 0 < x.outputSize ∧
    ∃ ipRel out,
      SeqMemInv x m₀ m ipRel out ∧
      ipRel < x.srcBytes.length ∧
      Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m
        (frameNoDict x
          (some (x.srcOff + ipRel))
          (some (x.srcOff + x.srcBytes.length))
          (some (x.dstOff + out.length))
          (some (x.dstOff + outCap x))
          none none none none none none none)

/-- Clamped safe-loop limit offsets. -/
structure SafeLimits (x : DecompressNoDictArgs) (ip0 op0 : Nat) where
  si : Nat
  so : Nat
  rl : Nat
  rm : Nat
  hsi_lo : x.srcOff ≤ si
  hsi_hi : si ≤ x.srcOff + x.srcBytes.length
  hsi_safe : ∀ ip, ip0 ≤ ip → ip < si → ip + 16 < x.srcOff + x.srcBytes.length ∧ so + 32 = x.dstOff + outCap x
  hso_lo : x.dstOff ≤ so
  hso_hi : so ≤ x.dstOff + outCap x
  hrl_lo : x.srcOff ≤ rl
  hrl_hi : rl ≤ x.srcOff + x.srcBytes.length
  hrl_eq : rl ≤ x.srcOff + x.srcBytes.length - 15 ∨ rl = ip0
  hrm_lo : x.srcOff ≤ rm
  hrm_hi : rm ≤ x.srcOff + x.srcBytes.length
  hrm_eq : rm ≤ x.srcOff + x.srcBytes.length - 6 ∨ rm = ip0

/-- Loop invariant at the head of the `safe_decode` `while (1)` loop. -/
def SafeLoopInv (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    0 < x.srcSize ∧ 0 < x.outputSize ∧
    ∃ (ipRel : Nat) (out : List UInt8) (ip0 op0 : Nat) (lim : SafeLimits x ip0 op0),
      SeqMemInv x m₀ m ipRel out ∧
      ipRel < x.srcBytes.length ∧
      ip0 ≤ x.srcOff + ipRel ∧
      Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m
        (frameNoDict x
          (some (x.srcOff + ipRel))
          (some (x.srcOff + x.srcBytes.length))
          (some (x.dstOff + out.length))
          (some (x.dstOff + outCap x))
          (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
          none none none)

/-- Postcondition after `break` out of the `safe_decode` `while (1)` loop. -/
def SafeBreakInv (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    0 < x.srcSize ∧ 0 < x.outputSize ∧
    ∃ out : List UInt8,
      out.length ≤ outCap x ∧
      DecodesSpec x out ∧
      BytesIn m x.bDst x.dstOff out ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 36 ≤ m.nextblock ∧
      ∃ vs : List (Option Val),
        Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m vs ∧
        vs[1]? = some (some (.Vptr x.bDst (Ptrofs.repr x.dstOff))) ∧
        vs[13]? = some (some (.Vptr x.bDst (Ptrofs.repr (x.dstOff + out.length))))

/-- Invariant at `safe_match_copy_body:` (literals already copied, `offset` and `ml` decoded;
    note that `offset` may still exceed `(prefixBytes ++ mid ++ lits).length`, in which case
    `LZ4_decompress_copyMatchSafe` detects it and returns `LZ4_dec_offsetError = -1`). -/
def SafeMatchBodyInv (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    0 < x.srcSize ∧ 0 < x.outputSize ∧
    ∃ (ipBefore ipAfter : Nat) (mid lits : List UInt8) (offset ml : Nat)
      (ip0 op0 : Nat) (lim : SafeLimits x ip0 op0),
      ipAfter < x.srcBytes.length ∧
      (mid ++ lits).length ≤ outCap x ∧
      4 ≤ ml ∧
      ml + 12 < 2 ^ 64 ∧
      offset < 65536 ∧
      Lz4Steps x.prefixBytes x.srcBytes 0 [] ipBefore mid ∧
      (offset ≤ (x.prefixBytes ++ mid ++ lits).length →
        Lz4SeqStep x.prefixBytes x.srcBytes ipBefore mid ipAfter
          (mid ++ lits ++ applyMatch (x.prefixBytes ++ mid ++ lits) offset ml)) ∧
      BytesIn m x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid ++ lits) ∧
      BytesIn m x.bSrc x.srcOff x.srcBytes ∧
      Mem.rangePerm m x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true ∧
      Lz4Consts m ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 36 ≤ m.nextblock ∧
      ip0 ≤ x.srcOff + ipAfter ∧
      Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m
        (frameNoDict x
          (some (x.srcOff + ipAfter))
          (some (x.srcOff + x.srcBytes.length))
          (some (x.dstOff + (mid ++ lits).length))
          (some (x.dstOff + outCap x))
          (some lim.si) (some lim.so) (some lim.rl) (some lim.rm)
          (some offset)
          (some ml)
          none)

/-- Invariant at `safe_match_copy:` (jumped to from `LZ4_decompress_fastloop_noDict`,
    where `offset ≤ (prefixBytes ++ mid ++ lits).length` has already been checked). -/
def SafeMatchCopyInv (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem) : Trace → Mem → Prop :=
  fun t m =>
    t = E0 ∧
    0 < x.srcSize ∧ 0 < x.outputSize ∧
    23 ≤ x.srcBytes.length ∧ 64 ≤ outCap x ∧
    ∃ (ipBefore ipAfter : Nat) (mid lits : List UInt8) (offset ml : Nat) (fo : Nat),
      ipAfter < x.srcBytes.length ∧
      (mid ++ lits).length ≤ outCap x ∧
      4 ≤ ml ∧
      ml + 12 < 2 ^ 64 ∧
      offset < 65536 ∧
      offset ≤ (x.prefixBytes ++ mid ++ lits).length ∧
      Lz4Steps x.prefixBytes x.srcBytes 0 [] ipBefore mid ∧
      Lz4SeqStep x.prefixBytes x.srcBytes ipBefore mid ipAfter
        (mid ++ lits ++ applyMatch (x.prefixBytes ++ mid ++ lits) offset ml) ∧
      BytesIn m x.bDst (lowPrefixOff x) (x.prefixBytes ++ mid ++ lits) ∧
      BytesIn m x.bSrc x.srcOff x.srcBytes ∧
      Mem.rangePerm m x.bDst x.dstOff (x.dstOff + outCap x) .Cur .Writable = true ∧
      Lz4Consts m ∧
      PermsGe (fun _ _ => True) m₀ m ∧
      Mem.Wf m ∧
      m₀.nextblock + 36 ≤ m.nextblock ∧
      Loc ge fn_LZ4_decompress_generic e m₀ (outFootprint x) m
        (frameNoDict x
          (some (x.srcOff + ipAfter))
          (some (x.srcOff + x.srcBytes.length))
          (some (x.dstOff + (mid ++ lits).length))
          (some (x.dstOff + outCap x))
          none none none none
          (some offset)
          (some ml)
          (some fo)
          (some (x.srcOff + x.srcBytes.length - 23)))

/-- The label invariant map `G : Label → Trace → Mem → Prop` for `LZ4_decompress_generic` (`noDict`). -/
def labelInv (x : DecompressNoDictArgs) (e : CEnv) (m₀ : Mem) : Label → Trace → Mem → Prop :=
  fun lbl =>
    if lbl = lblSafeDecode then SafeEntryInv x e m₀
    else if lbl = lblSafeMatchCopy then SafeMatchCopyInv x e m₀
    else if lbl = lblSafeMatchCopyBody then SafeMatchBodyInv x e m₀
    else if lbl = lblOutputError then ErrInv x e m₀
    else if lbl = lblDstTooSmall then ErrInv x e m₀
    else fun _ _ => False

end DecompressNoDict
end Lz4Proof
