import LanternReference.GetSeed
import LanternModels.X86_64.lantern_get_seedImage
import LanternModels.X86_64.lantern_get_randao_mixImage
import LanternModels.X86_64.lantern_sha256_shortImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.CryptoCall
import LanternProofs.X86_64.lantern_get_randao_mix.Equal
import LanternProofs.X86_64.lantern_sha256_short.Equal
import Proofs.X86_64.ScalarControl
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_get_seed` (`fork` object, 89 bytes, presets `mainnet` and `minimal`,
all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`), composing with
`lantern_get_randao_mix` at `+0x33` and `Lantern.X86_64.lantern_sha256_short.equal` at `+0x45`.
-/
namespace Lantern.Proofs.X86_64.lantern_get_seed

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_seed
open Lantern.Reference
open Lantern.Reference.GetRandaoMix (epochsPerHistoricalVector randaoMixesOffset beaconStateMinBytes)
open Lantern.Reference.GetSeed
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.CryptoCall

abbrev spec := Lantern.Reference.GetSeed.spec
abbrev argsList := Lantern.Reference.GetSeed.argsList

private abbrev shaShortSpec := Lantern.Reference.Sha256Short.spec
private abbrev mixBytes (p : Preset) : ByteArray :=
  Lantern.X86_64.lantern_get_randao_mix.presetBytes p
private abbrev mixInstrAt (p : Preset) :=
  Lantern.X86_64.lantern_get_randao_mix.instrAt p
private abbrev shaShortBytes := Lantern.Proofs.X86_64.lantern_sha256_short.linkedBytes
private abbrev shaShortInstrAt := Lantern.Proofs.X86_64.lantern_sha256_short.instrAt

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if u64At m a.epoch + seedLookaheadOffset a.preset < 2 ^ 64 then
    29 + Lantern.X86_64.lantern_sha256_short.stepBound m ⟨0, 44, a.out⟩
  else 8

private theorem shaImage_size : Crypto.X86_64.image.size = 1200 := by decide +kernel

attribute [local irreducible] Crypto.X86_64.image

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 89 := by
  cases p <;> decide

private theorem mixBytes_size (p : Preset) :
    (mixBytes p).size = match p with | .mainnet => 43 | .minimal => 40 := by
  cases p <;> decide

private theorem shaShortLinkedBytes_size (disp : Val) : (shaShortBytes disp).size = 66 := by
  dsimp only [Lantern.Proofs.X86_64.lantern_sha256_short.linkedBytes, ByteArray.size]; simp

def dispMix : Val := 72#64
def dispSha : Val := 118#64
def dispCrypto : Val := 24#64

private abbrev i00 : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 72#64), 4⟩
private abbrev i04 : Instr := ⟨.mov .q (.reg .rax false) (.mem { base := some .rsi }), 3⟩
private def i07 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .r8 false) (.imm (BitVec.ofNat 64 (seedLookaheadOffset p))), 7⟩
private abbrev i0e : Instr := ⟨.bin .add .q (.reg .r8 false) (.reg .rax false), 3⟩
private abbrev i11 : Instr := ⟨.jcc .b 0x3c#64, 2⟩
private abbrev i13 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 0x30#64 }) (.reg .r8 false), 5⟩
private abbrev i18 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 0x38#64 }) (.reg .rcx false), 5⟩
private abbrev i1d : Instr := ⟨.mov .d (.reg .r9 false) (.mem { base := some .rdx }), 3⟩
private abbrev i20 : Instr := ⟨.mov .d (.mem { base := some .rsp }) (.reg .r9 false), 4⟩
private abbrev i24 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 4#64 }) (.reg .rax false), 5⟩
private abbrev i29 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 0x30#64 }, 5⟩
private abbrev i2e : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 0xc#64 }, 5⟩
private def i33 (d1 : Val) : Instr := ⟨.call (.rel d1), 5⟩
private abbrev i38 : Instr := ⟨.mov .q (.reg .rdi false) (.reg .rsp false), 3⟩
private abbrev i3b : Instr := ⟨.mov .d (.reg .rsi false) (.imm 44#64), 5⟩
private abbrev i40 : Instr := ⟨.mov .q (.reg .rdx false) (.mem { base := some .rsp, disp := 0x38#64 }), 5⟩
private def i45 (d2 : Val) : Instr := ⟨.call (.rel d2), 5⟩
private abbrev i4a : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 72#64), 4⟩
private abbrev i4e : Instr := ⟨.ret, 1⟩
private abbrev i4f : Instr := ⟨.mov .d (.reg .rax false) (.imm 4#64), 5⟩
private abbrev i54 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 72#64), 4⟩
private abbrev i58 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) (d1 d2 : Val) : Nat → Option Instr
  | 0x00 => some i00
  | 0x04 => some i04
  | 0x07 => some (i07 p)
  | 0x0e => some i0e
  | 0x11 => some i11
  | 0x13 => some i13
  | 0x18 => some i18
  | 0x1d => some i1d
  | 0x20 => some i20
  | 0x24 => some i24
  | 0x29 => some i29
  | 0x2e => some i2e
  | 0x33 => some (i33 d1)
  | 0x38 => some i38
  | 0x3b => some i3b
  | 0x40 => some i40
  | 0x45 => some (i45 d2)
  | 0x4a => some i4a
  | 0x4e => some i4e
  | 0x4f => some i4f
  | 0x54 => some i54
  | 0x58 => some i58
  | _    => none

def linkedBytes (p : Preset) (d1 d2 : Val) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 89) fun k : Fin 89 =>
    if k.val = 52 then UInt8.ofNat d1.toNat
    else if k.val = 53 then UInt8.ofNat (d1.toNat >>> 8)
    else if k.val = 54 then UInt8.ofNat (d1.toNat >>> 16)
    else if k.val = 55 then UInt8.ofNat (d1.toNat >>> 24)
    else if k.val = 70 then UInt8.ofNat d2.toNat
    else if k.val = 71 then UInt8.ofNat (d2.toNat >>> 8)
    else if k.val = 72 then UInt8.ofNat (d2.toNat >>> 16)
    else if k.val = 73 then UInt8.ofNat (d2.toNat >>> 24)
    else (presetBytes p)[k.val]!)

private theorem linkedBytes_size (p : Preset) (d1 d2 : Val) :
    (linkedBytes p d1 d2).size = 89 :=
  Array.size_ofFn

def combinedFetch (base : Val) (p : Preset) (s : Cpu) : Option Instr :=
  let c1Base := base + 128#64
  let c2Base := base + 192#64
  let c3Base := base + 272#64
  match fetchWithSha (fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto) c2Base) c3Base s with
  | some i => some i
  | none =>
    match fetchAt (mixBytes p) (mixInstrAt p) c1Base s with
    | some i => some i
    | none => fetchAt (linkedBytes p dispMix dispSha) (instrAt p dispMix dispSha) base s

/-- Data accesses extending `Lantern.Models.X86_64.dataAccesses` with 16-byte `movdqu`
loads (`vload`) and stores (`vstore`) so `lantern_get_randao_mix` SSE2 memory accesses are tracked. -/
def fnDataAccesses (i : Instr) (s : Cpu) : Option (List DataAccess) :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vload _ _ ea => some [⟨false, ea.addr s nr, 16⟩]
  | .vstore _ ea _ => some [⟨true, ea.addr s nr, 16⟩]
  | _ => dataAccesses i s

def fnAccessOf (i : Instr) (s : Cpu) : List DataAccess :=
  (fnDataAccesses i s).getD []

def fnAccessList (obs : List (Cpu × Instr)) : List DataAccess :=
  obs.flatMap fun x => fnAccessOf x.2 x.1

def fnDataBytes (e : Env) (write : Bool) (obs : List (Cpu × Instr)) : List Lantern.Reference.Address :=
  (((fnAccessList obs).filter (·.write == write)).flatMap DataAccess.addresses).filter
    fun p => !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) && !(decide (code e p))

def fnProject (e : Env) (f : Cpu) (trace : List (Val × Instr)) : Lantern.Contract.Run :=
  let obs := observe e.cpu (trace.map Prod.snd)
  { status := (f.regs.get .rax).toNat
    after := f.mem.read
    reads := fnDataBytes e false obs
    writes := fnDataBytes e true obs
    calls := calls e obs
    effects := []
    stack := stackUse e obs
    steps := trace.length }

def fnExec (e : Env) (f : Cpu) (run : Lantern.Contract.Run) : Prop :=
  ∃ trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧ run = fnProject e f trace

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  e.textSize = 192 + 80 + 1200 ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  e.base.toNat + 1472 ≤ 2 ^ 64 ∧
  let c1Base := e.base + 128#64
  let c2Base := e.base + 192#64
  let c3Base := e.base + 272#64
  canonical c1Base = true ∧
  canonical c2Base = true ∧
  canonical c3Base = true ∧
  (∀ q, (Crypto.X86_64.imageRegion c3Base).Contains q → canonical q = true) ∧
  e.calleeName c1Base = "lantern_get_randao_mix" ∧
  e.calleeName c2Base = "lantern_sha256_short" ∧
  e.calleeName c3Base = "crypto_sha256" ∧
  e.fetch = combinedFetch e.base p ∧
  e.loaded = (fun mem =>
    bytesLoaded (linkedBytes p dispMix dispSha) e.base mem ∧
    bytesLoaded (mixBytes p) c1Base mem ∧
    bytesLoaded (shaShortBytes dispCrypto) c2Base mem ∧
    Crypto.X86_64.ImageLoaded c3Base mem)

def fixEnv (e : Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with
    admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset
    exec := fnExec }

/-! ## Callee `lantern_get_randao_mix` Instructions -/

private def mixOff2 : Preset → Nat | .mainnet => 10 | .minimal => 7
private def mixOff3 : Preset → Nat | .mainnet => 14 | .minimal => 11
private def mixTailOff : Preset → Nat | .mainnet => 22 | .minimal => 19

private abbrev mix_i0 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩
private abbrev mix_i1 (p : Preset) : Instr :=
  ⟨.bin .and .q (.reg .rcx) (.imm (BitVec.ofNat 64 (epochsPerHistoricalVector p - 1))),
    match p with | .mainnet => 7 | .minimal => 4⟩
private abbrev mix_i2 : Instr := ⟨.shift .shl .q (.reg .rcx) (.imm8 5#8), 4⟩
private abbrev mix_i3 (p : Preset) : Instr :=
  ⟨.lea .q .rax { base := some .rdi, index := some .rcx, scale := .s1, disp := BitVec.ofNat 64 (randaoMixesOffset p) }, 8⟩
private abbrev mix_i4 : Instr := ⟨.vload .dqu .x0 { base := some .rax }, 4⟩
private abbrev mix_i5 : Instr := ⟨.vload .dqu .x1 { base := some .rax, disp := 0x10#64 }, 5⟩
private abbrev mix_i6 : Instr := ⟨.vstore .dqu { base := some .rdx } .x0, 4⟩
private abbrev mix_i7 : Instr := ⟨.vstore .dqu { base := some .rdx, disp := 0x10#64 } .x1, 5⟩
private abbrev mix_i8 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev mix_i9 : Instr := ⟨.ret, 1⟩

private theorem mixInstrAt_spec (p : Preset) (off : Nat) :
    mixInstrAt p off =
      if off = 0 then some mix_i0
      else if off = 3 then some (mix_i1 p)
      else if off = mixOff2 p then some mix_i2
      else if off = mixOff3 p then some (mix_i3 p)
      else if off = mixTailOff p then some mix_i4
      else if off = mixTailOff p + 4 then some mix_i5
      else if off = mixTailOff p + 9 then some mix_i6
      else if off = mixTailOff p + 13 then some mix_i7
      else if off = mixTailOff p + 18 then some mix_i8
      else if off = mixTailOff p + 20 then some mix_i9
      else none := by
  cases p <;> rfl

/-! ## Image Fetch, Trace Closing & Projection Helpers -/

private theorem run_append {fetch : Cpu → Option Instr} {a b c : Cpu}
    {tr1 tr2 : List (Val × Instr)}
    (h1 : Run fetch a tr1 b) (h2 : Run fetch b tr2 c) :
    Run fetch a (tr1 ++ tr2) c :=
  match h1 with
  | .nil _ => h2
  | .step hlive hf hrest => .step hlive hf (run_append hrest h2)

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem instrAt_lt {p : Preset} {d1 d2 : Val} {n : Nat} {i : Instr}
    (h : instrAt p d1 d2 n = some i) : n < (linkedBytes p d1 d2).size := by
  by_cases hlt : n < 89
  · rw [linkedBytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

private theorem mixInstrAt_lt {p : Preset} {n : Nat} {i : Instr}
    (h : mixInstrAt p n = some i) : n < (mixBytes p).size := by
  by_cases hlt : n < (mixBytes p).size
  · exact hlt
  · exfalso
    rw [mixBytes_size] at hlt
    rw [mixInstrAt_spec] at h
    cases p <;> simp only [mixOff2, mixOff3, mixTailOff] at h hlt
    · have : n ≠ 0 ∧ n ≠ 3 ∧ n ≠ 10 ∧ n ≠ 14 ∧ n ≠ 22 ∧ n ≠ 26 ∧ n ≠ 31 ∧ n ≠ 35 ∧ n ≠ 40 ∧ n ≠ 42 := by omega
      simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1,
        this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2] at h
    · have : n ≠ 0 ∧ n ≠ 3 ∧ n ≠ 7 ∧ n ≠ 11 ∧ n ≠ 19 ∧ n ≠ 23 ∧ n ≠ 28 ∧ n ≠ 32 ∧ n ≠ 37 ∧ n ≠ 39 := by omega
      simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1,
        this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2] at h

private theorem shaShortInstrAt_lt {d : Val} {n : Nat} {i : Instr}
    (h : shaShortInstrAt d n = some i) : n < 66 := by
  by_cases hlt : n < 66
  · exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [shaShortInstrAt, Lantern.Proofs.X86_64.lantern_sha256_short.instrAt] at h

private theorem fetchAt_sha_agree (base : Val) (p : Preset) (s : Cpu) (i : Instr)
    (hf : fetchWithSha (fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto)
      (base + 192#64)) (base + 272#64) s = some i) :
    combinedFetch base p s = some i := by
  simp [combinedFetch, hf]

private theorem fetchAt_mix_agree (base : Val) (p : Preset)
    (hfit : base.toNat + 1472 ≤ 2 ^ 64)
    (s : Cpu) (i : Instr)
    (hf : fetchAt (mixBytes p) (mixInstrAt p) (base + 128#64) s = some i) :
    combinedFetch base p s = some i := by
  have hmem1 : (s.rip - (base + 128#64)).toNat < (mixBytes p).size := by
    unfold fetchAt at hf; dsimp only at hf
    cases hi : mixInstrAt p (s.rip - (base + 128#64)).toNat with
    | none => rw [hi] at hf; cases hf
    | some _ => exact mixInstrAt_lt hi
  have hlt43 : (s.rip - (base + 128#64)).toNat < 43 := by
    cases p <;> simp only [mixBytes_size] at hmem1 <;> omega
  have hnone2 : fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto) (base + 192#64) s = none := by
    unfold fetchAt; dsimp only
    cases hi : shaShortInstrAt dispCrypto (s.rip - (base + 192#64)).toNat with
    | none => rfl
    | some _ =>
      have hlt66 := shaShortInstrAt_lt hi
      have hb : base.toNat < 2 ^ 64 := base.isLt
      have hs : s.rip.toNat < 2 ^ 64 := s.rip.isLt
      have h128 : (base + 128#64).toNat = base.toNat + 128 := by
        rw [BitVec.toNat_add, show (128#64 : Val).toNat = 128 from rfl, Nat.mod_eq_of_lt (by omega)]
      have h192 : (base + 192#64).toNat = base.toNat + 192 := by
        rw [BitVec.toNat_add, show (192#64 : Val).toNat = 192 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_sub, h128] at hlt43
      rw [BitVec.toNat_sub, h192] at hlt66
      exfalso
      by_cases hle1 : base.toNat + 128 ≤ s.rip.toNat <;>
        by_cases hle2 : base.toNat + 192 ≤ s.rip.toNat
      · rw [show 2 ^ 64 - (base.toNat + 128) + s.rip.toNat = 2 ^ 64 + (s.rip.toNat - (base.toNat + 128)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hlt43
        rw [show 2 ^ 64 - (base.toNat + 192) + s.rip.toNat = 2 ^ 64 + (s.rip.toNat - (base.toNat + 192)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hlt66
        omega
      · omega
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hlt43; omega
  have hnone3 : Crypto.X86_64.fetch (base + 272#64) s = none := by
    cases hfc : Crypto.X86_64.fetch (base + 272#64) s with
    | none => rfl
    | some _ =>
      exfalso
      obtain ⟨off, hpc, hoff⟩ := Crypto.X86_64.fetched_extent hfc
      have hcode : Crypto.X86_64.codeEnd < Crypto.X86_64.image.size := by decide +kernel
      have hsz : Crypto.X86_64.image.size = 1200 := shaImage_size
      have hoff_lt : off < 1200 := by omega
      have hadd : (base + 272#64 + BitVec.ofNat 64 off).toNat = base.toNat + 272 + off := by
        rw [BitVec.toNat_add, BitVec.toNat_add, show (272#64 : Val).toNat = 272 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      rw [hpc] at hlt43
      have hsub : (base + 272#64 + BitVec.ofNat 64 off - (base + 128#64)).toNat = 144 + off := by
        rw [BitVec.toNat_sub, hadd,
          show (base + 128#64).toNat = base.toNat + 128 from by
            rw [BitVec.toNat_add, show (128#64 : Val).toNat = 128 from rfl, Nat.mod_eq_of_lt (by omega)]]
        have hb : base.toNat < 2 ^ 64 := base.isLt
        rw [show 2 ^ 64 - (base.toNat + 128) + (base.toNat + 272 + off) = 2 ^ 64 + (144 + off) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
  simp [combinedFetch, fetchWithSha, hnone2, hnone3, hf]

private theorem fetchAt_caller_agree (base : Val) (p : Preset)
    (hfit : base.toNat + 1472 ≤ 2 ^ 64)
    (s : Cpu) (i : Instr)
    (hf : fetchAt (linkedBytes p dispMix dispSha) (instrAt p dispMix dispSha) base s = some i) :
    combinedFetch base p s = some i := by
  have hmem0 : (s.rip - base).toNat < 89 := by
    unfold fetchAt at hf; dsimp only at hf
    cases hi : instrAt p dispMix dispSha (s.rip - base).toNat with
    | none => rw [hi] at hf; cases hf
    | some _ =>
      have hlt := instrAt_lt hi
      rw [linkedBytes_size] at hlt
      exact hlt
  have hnone1 : fetchAt (mixBytes p) (mixInstrAt p) (base + 128#64) s = none := by
    unfold fetchAt; dsimp only
    cases hi : mixInstrAt p (s.rip - (base + 128#64)).toNat with
    | none => rfl
    | some _ =>
      have h1 := mixInstrAt_lt hi
      have hlt43 : (s.rip - (base + 128#64)).toNat < 43 := by
        cases p <;> simp only [mixBytes_size] at h1 <;> omega
      have hs : s.rip.toNat < 2 ^ 64 := s.rip.isLt
      have h128 : (base + 128#64).toNat = base.toNat + 128 := by
        rw [BitVec.toNat_add, show (128#64 : Val).toNat = 128 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_sub] at hmem0
      rw [BitVec.toNat_sub, h128] at hlt43
      exfalso
      by_cases hle0 : base.toNat ≤ s.rip.toNat <;> by_cases hle1 : base.toNat + 128 ≤ s.rip.toNat
      · rw [show 2 ^ 64 - base.toNat + s.rip.toNat = 2 ^ 64 + (s.rip.toNat - base.toNat) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmem0
        rw [show 2 ^ 64 - (base.toNat + 128) + s.rip.toNat = 2 ^ 64 + (s.rip.toNat - (base.toNat + 128)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hlt43
        omega
      · rw [show 2 ^ 64 - base.toNat + s.rip.toNat = 2 ^ 64 + (s.rip.toNat - base.toNat) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmem0
        rw [Nat.mod_eq_of_lt (by omega)] at hlt43
        omega
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmem0; omega
  have hnone2 : fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto) (base + 192#64) s = none := by
    unfold fetchAt; dsimp only
    cases hi : shaShortInstrAt dispCrypto (s.rip - (base + 192#64)).toNat with
    | none => rfl
    | some _ =>
      have hlt66 := shaShortInstrAt_lt hi
      have hs : s.rip.toNat < 2 ^ 64 := s.rip.isLt
      have h192 : (base + 192#64).toNat = base.toNat + 192 := by
        rw [BitVec.toNat_add, show (192#64 : Val).toNat = 192 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_sub] at hmem0
      rw [BitVec.toNat_sub, h192] at hlt66
      exfalso
      by_cases hle0 : base.toNat ≤ s.rip.toNat <;> by_cases hle2 : base.toNat + 192 ≤ s.rip.toNat
      · rw [show 2 ^ 64 - base.toNat + s.rip.toNat = 2 ^ 64 + (s.rip.toNat - base.toNat) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmem0
        rw [show 2 ^ 64 - (base.toNat + 192) + s.rip.toNat = 2 ^ 64 + (s.rip.toNat - (base.toNat + 192)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hlt66
        omega
      · rw [show 2 ^ 64 - base.toNat + s.rip.toNat = 2 ^ 64 + (s.rip.toNat - base.toNat) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmem0
        rw [Nat.mod_eq_of_lt (by omega)] at hlt66
        omega
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmem0; omega
  have hnone3 : Crypto.X86_64.fetch (base + 272#64) s = none := by
    cases hfc : Crypto.X86_64.fetch (base + 272#64) s with
    | none => rfl
    | some _ =>
      exfalso
      obtain ⟨off, hpc, hoff⟩ := Crypto.X86_64.fetched_extent hfc
      have hcode : Crypto.X86_64.codeEnd < Crypto.X86_64.image.size := by decide +kernel
      have hsz : Crypto.X86_64.image.size = 1200 := shaImage_size
      have hoff_lt : off < 1200 := by omega
      have hadd : (base + 272#64 + BitVec.ofNat 64 off).toNat = base.toNat + 272 + off := by
        rw [BitVec.toNat_add, BitVec.toNat_add, show (272#64 : Val).toNat = 272 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      rw [hpc] at hmem0
      have hsub : (base + 272#64 + BitVec.ofNat 64 off - base).toNat = 272 + off := by
        rw [BitVec.add_assoc, BitVec.add_comm base _, BitVec.add_sub_cancel, BitVec.toNat_add,
          show (272#64 : Val).toNat = 272 from rfl, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  simp [combinedFetch, fetchWithSha, hnone1, hnone2, hnone3, hf]

private theorem closes_append_of_closed {tr1 tr2 : List (Val × Instr)} :
    ∀ {d1 d2 : Nat},
      closes d1 tr1 = true →
      closes d2 tr2 = true →
      closes (d1 + d2 + 1) (tr1 ++ tr2) = true := by
  induction tr1 with
  | nil => intro d1 d2 h1 _; simp [closes] at h1
  | cons p rest ih =>
    intro d1 d2 h1 h2
    rcases p with ⟨pc, ins⟩
    by_cases hret : isReturn ins = true
    · cases d1 with
      | zero =>
        simp only [closes, hret, ↓reduceIte, List.isEmpty_iff] at h1
        subst h1
        simpa [closes, hret] using h2
      | succ d1' =>
        simp only [closes, hret, ↓reduceIte] at h1
        simp only [List.cons_append, closes, hret, ↓reduceIte]
        simpa [Nat.succ_add, Nat.add_assoc] using ih h1 h2
    · have hretf : isReturn ins = false := Bool.eq_false_iff.mpr hret
      by_cases hcall : isCall ins = true
      · simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcall] at h1
        simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hcall]
        have hsub : (d1 + d2).succ + 1 = (d1 + 1) + d2 + 1 := by omega
        rw [hsub]; exact ih h1 h2
      · have hcallf : isCall ins = false := Bool.eq_false_iff.mpr hcall
        simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcallf] at h1
        simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hcallf]
        exact ih h1 h2

private theorem closes_call_append {pc : Val} {ins : Instr} {tr1 tr2 : List (Val × Instr)}
    (hcall : isCall ins = true) (hnr : isReturn ins = false)
    (h1 : closes 0 tr1 = true) (h2 : closes 0 tr2 = true) :
    closes 0 ((pc, ins) :: (tr1 ++ tr2)) = true := by
  simp only [closes, hnr, Bool.false_eq_true, ↓reduceIte, hcall]
  simpa using closes_append_of_closed (d1 := 0) (d2 := 0) h1 h2

private theorem closes_prefix_noncall_nonret {d : Nat} {p : Val × Instr} {tr : List (Val × Instr)}
    (hnc : isCall p.2 = false) (hnr : isReturn p.2 = false) :
    closes d (p :: tr) = closes d tr := by
  simp [closes, hnr, hnc]

private theorem scalarLeaf_not_vec {i : Instr} (hs : Crypto.X86_64.ScalarLeaf i) :
    fnDataAccesses i = dataAccesses i := by
  rcases i with ⟨op, len⟩
  obtain ⟨form, hform⟩ := hs
  change op = form.op at hform
  subst op
  funext s
  cases form <;> rfl

private theorem shaShortInstr_not_vec {d : Val} {off : Nat} {i : Instr}
    (h : shaShortInstrAt d off = some i) :
    fnDataAccesses i = dataAccesses i := by
  funext s
  unfold shaShortInstrAt Lantern.Proofs.X86_64.lantern_sha256_short.instrAt at h
  repeat (split at h <;> try (cases h; rfl))
  cases h

private theorem run_sha_fnDataAccesses_eq {d3 : Val} {c2Base c3Base : Val}
    {s f : Cpu} {tr : List (Val × Instr)}
    (hrun : Run (fetchWithSha (fetchAt (shaShortBytes d3) (shaShortInstrAt d3) c2Base) c3Base) s tr f) :
    ∀ p ∈ observe s (tr.map Prod.snd), fnAccessOf p.2 p.1 = accessOf p.2 p.1 := by
  induction hrun with
  | nil => intro p hp; simp [observe] at hp
  | @step s0 i rest f0 _ hfetch _ ih =>
    intro p hp
    simp only [observe, List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · have hnv : fnDataAccesses i = dataAccesses i := by
        unfold fetchWithSha at hfetch
        cases h1 : fetchAt (shaShortBytes d3) (shaShortInstrAt d3) c2Base s0 with
        | some j =>
          rw [h1] at hfetch
          change some j = some i at hfetch
          cases hfetch
          unfold fetchAt at h1; dsimp only at h1
          cases h2 : shaShortInstrAt d3 (s0.rip - c2Base).toNat with
          | none => rw [h2] at h1; cases h1
          | some k =>
            rw [h2] at h1
            dsimp only at h1
            split at h1
            · cases h1; exact shaShortInstr_not_vec h2
            · cases h1
        | none =>
          simp only [h1] at hfetch
          exact scalarLeaf_not_vec (Crypto.X86_64.fetched_scalar hfetch)
      simp [fnAccessOf, accessOf, hnv]
    · exact ih p hp

private theorem fnDataBytes_append (e : Env) (b : Bool) (l1 l2 : List (Cpu × Instr)) :
    fnDataBytes e b (l1 ++ l2) = fnDataBytes e b l1 ++ fnDataBytes e b l2 := by
  unfold fnDataBytes fnAccessList
  simp only [List.flatMap_append, List.filter_append]

private theorem fnDataBytes_eq_filter_contract {e eSha : Env} {d3 c2Base c3Base : Val}
    {s0 f : Cpu} {tr : List (Val × Instr)}
    (hrun : Run (fetchWithSha (fetchAt (shaShortBytes d3) (shaShortInstrAt d3) c2Base) c3Base) s0 tr f)
    (hstk : ∀ q, stack eSha q → stack e q)
    (hcode : ∀ q, code eSha q → code e q)
    (write : Bool) :
    fnDataBytes e write (observe s0 (tr.map Prod.snd)) =
      (Contract.dataBytes eSha write (observe s0 (tr.map Prod.snd))).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
  have hacc := run_sha_fnDataAccesses_eq hrun
  have hlist : fnAccessList (observe s0 (tr.map Prod.snd)) =
      accessList (observe s0 (tr.map Prod.snd)) := by
    unfold fnAccessList accessList
    exact congrArg List.flatten (List.map_congr_left hacc)
  unfold fnDataBytes Contract.dataBytes
  rw [hlist, List.filter_filter]
  congr 1
  funext p
  by_cases hse : stack e p <;> by_cases hce : code e p <;>
    by_cases hss : stack eSha p <;> by_cases hcs : code eSha p <;>
    simp_all

/-! ## Address, Memory & Stack Helpers -/

private theorem addr_sub_eq (a : Val) (k : Nat) (hk : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have ha := a.isLt
  have hk64 : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  have h1 : 2 ^ 64 - k + a.toNat = 2 ^ 64 + (a.toNat - k) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem bv_add_off (base : Val) (off len next : Nat) (hsum : off + len = next) :
    base + BitVec.ofNat 64 off + BitVec.ofNat 64 len = base + BitVec.ofNat 64 next := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hsum]

private theorem bytesLoaded_preserved {bytes : ByteArray} {base : Val} {m1 m2 : Mem}
    (hpres : ∀ p, (p - base).toNat < bytes.size → m2.read p = m1.read p)
    (hload : bytesLoaded bytes base m1) : bytesLoaded bytes base m2 := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hdelta : ((base + BitVec.ofNat 64 k.val) - base).toNat < bytes.size := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hload.1; omega)]
    exact k.isLt
  exact (hpres _ hdelta).trans (hload.2 k).2

private theorem imageLoaded_preserved {shaBase : Val} {m1 m2 : Mem}
    (hv : shaBase.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64)
    (hload : Crypto.X86_64.ImageLoaded shaBase m1)
    (hpres : ∀ p, (Crypto.X86_64.imageRegion shaBase).Contains p → m2.read p = m1.read p) :
    Crypto.X86_64.ImageLoaded shaBase m2 := by
  intro i hi
  have hin := Crypto.ARM64.Imported.caller_region_contains_offset (Crypto.X86_64.imageRegion shaBase) hv i hi
  exact (hpres _ hin).trans (hload i hi)

private theorem readSize_q_congr {m1 m2 : Mem} {a : Val} (hfit : Fits a.toNat 8)
    (h : ∀ j < 8, m1.read (a + BitVec.ofNat 64 j) = m2.read (a + BitVec.ofNat 64 j)) :
    m1.readSize .q a = m2.readSize .q a := by
  apply BitVec.eq_of_toNat_eq
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  have hr1 := readSize_q_u64At m1 m1.read a.toNat (fun _ => rfl) hfit
  have hr2 := readSize_q_u64At m2 m2.read a.toNat (fun _ => rfl) hfit
  have h1' : m1.readSize .q a = m1.readSize .q (addr a.toNat) := by rw [ha]
  have h2' : m2.readSize .q a = m2.readSize .q (addr a.toNat) := by rw [ha]
  rw [h1', h2', hr1, hr2]
  have hread (off k : Nat) (hk : off + k ≤ 8)
      (hstep : ∀ j < k, m1.read (addr (a.toNat + off + j)) = m2.read (addr (a.toNat + off + j))) :
      readLE m1.read (a.toNat + off) k = readLE m2.read (a.toNat + off) k := by
    induction k generalizing off with
    | zero => rfl
    | succ k ih =>
      unfold readLE
      have hb : byteAt m1.read (a.toNat + off) = byteAt m2.read (a.toNat + off) := by
        unfold byteAt
        exact congrArg UInt8.ofBitVec (by simpa using hstep 0 (by omega))
      have htail : readLE m1.read (a.toNat + off + 1) k = readLE m2.read (a.toNat + off + 1) k := by
        apply ih (off + 1) (by omega)
        intro j hj
        rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1 j, ← Nat.add_assoc]
        exact hstep (j + 1) (by omega)
      rw [hb, htail]
  apply hread 0 8 (by omega)
  intro j hj
  rw [Nat.add_zero]
  have hj_addr : addr (a.toNat + j) = a + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    unfold Fits at hfit
    rw [addr, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hj_addr]
  exact h j hj

private theorem writeN_read_at_of_within {mem : Mem} {a v : Val} {n : Nat} {p : Val}
    (hfit : Fits a.toNat n) (hp : ¬Within a.toNat n p) :
    (mem.writeN a v n).read p = mem.read p := by
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  rw [← ha]
  exact writeN_read_outside_within mem v n a.toNat hfit p hp

private theorem readLE_congr (m1 m2 : Lantern.Reference.Memory) (a w : Nat)
    (h : ∀ j < w, byteAt m1 (a + j) = byteAt m2 (a + j)) :
    readLE m1 a w = readLE m2 a w := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih =>
    unfold readLE
    have h0 := h 0 (Nat.zero_lt_succ w)
    rw [Nat.add_zero] at h0
    have htl := ih (a + 1) (fun j hj => by
      rw [show a + 1 + j = a + (j + 1) by omega]
      exact h (j + 1) (by omega))
    rw [h0, htl]

private theorem readSize_q_writeSize_q (mem : Mem) (a v : Val) (hfit : Fits a.toNat 8) :
    (mem.writeSize .q a v).readSize .q a = v := by
  apply BitVec.eq_of_toNat_eq
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  have h1 := readSize_q_u64At (mem.writeN (addr a.toNat) v 8)
    (mem.writeN (addr a.toNat) v 8).read a.toNat (fun _ => rfl) hfit
  have h2 := readLE_writeN mem a.toNat 8 v (by unfold Fits at hfit; omega) (by decide)
  have h3 : (mem.writeSize .q a v).readSize .q a =
      (mem.writeN (addr a.toNat) v 8).readSize .q (addr a.toNat) := by
    simp only [Mem.writeSize, Size.bytes, ha]
  rw [h3, h1]
  unfold u64At at h2 ⊢
  rw [h2, show (256 : Nat) ^ 8 = 2 ^ 64 by decide, Nat.mod_eq_of_lt v.isLt]

private theorem trunc_d_idemp (v : Val) :
    Value.trunc .d (Value.trunc .d v) = Value.trunc .d v := by
  ext i hi; simp [Value.trunc]

private theorem readN_four_byte (mem : Mem) (a : Nat) (hfit : Fits a 4) (j : Nat) (hj : j < 4) :
    ((mem.readN (addr a) 4) >>> (8 * j)).setWidth 8 = mem.read (addr (a + j)) := by
  have h1 := readN_toNat_eq_readLE mem mem.read a 4 (fun _ => rfl) (by unfold Fits at hfit; omega) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h1]
  have hpow : 2 ^ 8 = 256 := by decide
  have hbyte : ∀ (w b i : Nat), i < w → (readLE mem.read b w >>> (8 * i)) % 256 =
      (mem.read (addr (b + i))).toNat := by
    intro w
    induction w with
    | zero => intro b i hi; omega
    | succ w ih =>
      intro b i hi
      cases i with
      | zero =>
        simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero, readLE]
        have hba : (byteAt mem.read b).toNat = (mem.read (addr b)).toNat := rfl
        rw [show (byteAt mem.read b).toNat + 256 * readLE mem.read (b + 1) w =
          (mem.read (addr b)).toNat + 256 * readLE mem.read (b + 1) w from rfl,
          Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem.read (addr b)).isLt]
      | succ i =>
        rw [readLE, show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add]
        have hsh8 : ((byteAt mem.read b).toNat + 256 * readLE mem.read (b + 1) w) >>> 8 =
            readLE mem.read (b + 1) w := by
          rw [Nat.shiftRight_eq_div_pow, hpow]
          have hba : (byteAt mem.read b).toNat < 256 := (byteAt mem.read b).toBitVec.isLt
          omega
        rw [hsh8, ih (b + 1) i (by omega), show b + 1 + i = b + (i + 1) by omega]
  simpa [show (2 ^ 8 : Nat) = 256 by decide] using hbyte 4 a j hj

private theorem readN_eight_byte (mem : Mem) (a : Nat) (hfit : Fits a 8) (j : Nat) (hj : j < 8) :
    ((mem.readN (addr a) 8) >>> (8 * j)).setWidth 8 = mem.read (addr (a + j)) := by
  have h1 := readN_toNat_eq_readLE mem mem.read a 8 (fun _ => rfl) (by unfold Fits at hfit; omega) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h1]
  have hpow : 2 ^ 8 = 256 := by decide
  have hbyte : ∀ (w b i : Nat), i < w → (readLE mem.read b w >>> (8 * i)) % 256 =
      (mem.read (addr (b + i))).toNat := by
    intro w
    induction w with
    | zero => intro b i hi; omega
    | succ w ih =>
      intro b i hi
      cases i with
      | zero =>
        simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero, readLE]
        rw [show (byteAt mem.read b).toNat + 256 * readLE mem.read (b + 1) w =
          (mem.read (addr b)).toNat + 256 * readLE mem.read (b + 1) w from rfl,
          Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem.read (addr b)).isLt]
      | succ i =>
        rw [readLE, show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add]
        have hsh8 : ((byteAt mem.read b).toNat + 256 * readLE mem.read (b + 1) w) >>> 8 =
            readLE mem.read (b + 1) w := by
          rw [Nat.shiftRight_eq_div_pow, hpow]
          have hba : (byteAt mem.read b).toNat < 256 := (byteAt mem.read b).toBitVec.isLt
          omega
        rw [hsh8, ih (b + 1) i (by omega), show b + 1 + i = b + (i + 1) by omega]
  simpa [show (2 ^ 8 : Nat) = 256 by decide] using hbyte 8 a j hj

/-! ## Step Lemmas for Caller Instructions -/

private theorem step_i00 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i00 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 72#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hres : Flags.subResult .q (s.getReg .q .rsp) 72#64 = s.regs.get .rsp - 72#64 := by
    simp [Flags.subResult, getReg_q]
  have heq : X86.step i00 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) 72#64 s.flags)).setReg .q .rsp
        (s.regs.get .rsp - 72#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hres]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.sub, Flags.fromResult]
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i04 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i04 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.mem.readSize .q (s.regs.get .rsi) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i04 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i07 (p : Preset) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step (i07 p) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .r8 = BitVec.ofNat 64 (seedLookaheadOffset p) ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q (BitVec.ofNat 64 (seedLookaheadOffset p)) =
      BitVec.ofNat 64 (seedLookaheadOffset p) := trunc_q _
  have heq : X86.step (i07 p) s =
      (s.setReg .q .r8 (BitVec.ofNat 64 (seedLookaheadOffset p))).setRip (s.rip + 7#64) := by
    simp [i07, X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i0e (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0e s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ (s.regs.get .r8).toNat + (s.regs.get .rax).toNat) ∧
    s'.regs.get .r8 = s.regs.get .r8 + s.regs.get .rax ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hres : Flags.addResult .q (s.getReg .q .r8) (s.getReg .q .rax) =
      s.regs.get .r8 + s.regs.get .rax := by
    simp [Flags.addResult, getReg_q]
  have heq : X86.step i0e s =
      ((s.setFlags (Flags.add .q (s.getReg .q .r8) (s.getReg .q .rax) s.flags)).setReg .q .r8
        (s.regs.get .r8 + s.regs.get .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hres]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.add, Flags.fromResult]
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.add, Flags.addCF, uval_q, getReg_q]
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i11 (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 2#64 + 0x3c#64) = true) :
    let s' := X86.step i11 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf then s.rip + 2#64 + 0x3c#64 else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = true
  · have heq : X86.step i11 s = s.setRip (s.rip + 2#64 + 0x3c#64) := by
      simp [X86.step, hstop, Cc.eval, hcf, Cpu.setRipChecked, hcanon]; rfl
    rw [heq]; exact ⟨hlive, rfl, by simp [hcf], rfl, rfl⟩
  · have hcff : s.flags.cf = false := Bool.eq_false_iff.mpr hcf
    have heq : X86.step i11 s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Cc.eval, hcff]
    rw [heq]; exact ⟨hlive, rfl, by simp [hcff], rfl, rfl⟩

private theorem step_i13 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i13 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp + 0x30#64) (s.regs.get .r8) 8 ∧
    s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i13 s =
      (s.writeMem .q (s.regs.get .rsp + 0x30#64) (s.regs.get .r8)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, getReg_q, Ea.addr, Ea.offset]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i18 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i18 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp + 0x38#64) (s.regs.get .rcx) 8 ∧
    s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i18 s =
      (s.writeMem .q (s.regs.get .rsp + 0x38#64) (s.regs.get .rcx)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, getReg_q, Ea.addr, Ea.offset]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i1d (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i1d s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .r9 = Value.trunc .d (s.mem.readSize .d (s.regs.get .rdx)) ∧
    (∀ g, g ≠ .r9 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i1d s =
      (s.setReg .d .r9 (s.mem.readSize .d (s.regs.get .rdx))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs]; rfl
  · intro g hg; rw [Cpu.setRip_regs]; simp [Cpu.setReg, regs_set_ne _ _ _ hg.symm]

private theorem step_i20 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i20 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp) (Value.trunc .d (s.regs.get .r9)) 4 ∧
    s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i20 s =
      (s.writeMem .d (s.regs.get .rsp) (Value.trunc .d (s.regs.get .r9))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Ea.addr, Ea.offset]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i24 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i24 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp + 4#64) (s.regs.get .rax) 8 ∧
    s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i24 s =
      (s.writeMem .q (s.regs.get .rsp + 4#64) (s.regs.get .rax)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, getReg_q, Ea.addr, Ea.offset]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i29 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i29 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = s.regs.get .rsp + 0x30#64 ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i29 s =
      (s.setReg .q .rsi (s.regs.get .rsp + 0x30#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i2e (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i2e s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = s.regs.get .rsp + 0xc#64 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i2e s =
      (s.setReg .q .rdx (s.regs.get .rsp + 0xc#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_call (disp : Val) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.rip + 5#64 + disp) = true) :
    let s' := X86.step ⟨.call (.rel disp), 5⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + disp ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.call (.rel disp), 5⟩ s =
      (((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + disp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.push, hcan, Cpu.setRip,
      Cpu.writeMem, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i38 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i38 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdi = s.regs.get .rsp ∧
    (∀ g, g ≠ .rdi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i38 s =
      (s.setReg .q .rdi (s.regs.get .rsp)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i3b (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i3b s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = 44#64 ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .d 44#64 = 44#64 := rfl
  have heq : X86.step i3b s =
      (s.setReg .d .rsi 44#64).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs]; simp [Cpu.setReg, Value.writeView, htr]
  · intro g hg; rw [Cpu.setRip_regs]; simp [Cpu.setReg, regs_set_ne _ _ _ hg.symm]

private theorem step_i40 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i40 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = s.mem.readSize .q (s.regs.get .rsp + 0x38#64) ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i40 s =
      (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsp + 0x38#64))).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_add_rsp_72 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i4a s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 72#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hres : Flags.addResult .q (s.getReg .q .rsp) 72#64 = s.regs.get .rsp + 72#64 := by
    simp [Flags.addResult, getReg_q]
  have heq : X86.step i4a s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 72#64 s.flags)).setReg .q .rsp
        (s.regs.get .rsp + 72#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hres]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.add, Flags.fromResult]
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i4f (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i4f s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = 4#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .d 4#64 = 4#64 := rfl
  have heq : X86.step i4f s =
      (s.setReg .d .rax 4#64).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs]; simp [Cpu.setReg, Value.writeView, htr]
  · intro g hg; rw [Cpu.setRip_regs]; simp [Cpu.setReg, regs_set_ne _ _ _ hg.symm]

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i4e s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) ∧
    s'.flags.df = s.flags.df := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i4e s =
      ((s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip
        (s.mem.readSize .q (s.regs.get .rsp))) := by
    simp [X86.step, hstop, hcanon, Cpu.readMem, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, ?_, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

/-! ## Callee `lantern_get_randao_mix` Execution -/

private theorem step_vload_dqu {s : Cpu} {len : Nat} (d : XmmReg) (ea : Ea)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.vload .dqu d ea, len⟩ s =
      { s with xmm := s.xmm.set d (s.readMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len))),
               rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, Cpu.setXmm, Cpu.setRip, Op.lockIllegal, Op.anyLocked,
    Op.lockable, VMovKind.aligned]

private theorem step_vstore_dqu {s : Cpu} {len : Nat} (ea : Ea) (r : XmmReg)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.vstore .dqu ea r, len⟩ s =
      { (s.writeMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.getXmm r)) with
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable,
    VMovKind.aligned]

private theorem randao_fits (p : Preset) :
    randaoMixesOffset p + 32 * epochsPerHistoricalVector p ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem mod_eq_and_mask (p : Preset) (x : Nat) (hx : x < 2 ^ 64) :
    ((BitVec.ofNat 64 x) &&& BitVec.ofNat 64 (epochsPerHistoricalVector p - 1)).toNat =
      x % epochsPerHistoricalVector p := by
  cases p
  · simp only [epochsPerHistoricalVector, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    rw [show (65536 - 1) % 2 ^ 64 = 2 ^ 16 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  · simp only [epochsPerHistoricalVector, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    rw [show (64 - 1) % 2 ^ 64 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem xmm_lo64 (a b : BitVec 64) :
    ((a.setWidth 128 <<< 64 ||| b.setWidth 128).setWidth 64) = b := by
  ext i hi; simp

private theorem xmm_hi64 (a b : BitVec 64) :
    (((a.setWidth 128 <<< 64 ||| b.setWidth 128) >>> 64).setWidth 64) = a := by
  ext i hi
  simp [show 64 + i < 128 by omega, show ¬(64 + i < 64) by omega, hi]

private theorem step_mix_i1_mainnet (s : Cpu) (h : Live s) :
    let i := mix_i1 .mainnet
    let v := Value.trunc .q (s.getReg .q .rcx false &&& BitVec.ofNat 64 (epochsPerHistoricalVector .mainnet - 1))
    X86.step i s =
      { s with
        regs := s.regs.set .rcx v
        flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + 7#64 } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, h]
  dsimp only [mix_i1]
  simp [X86.step, hstop, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setFlags, Cpu.setReg,
    Cpu.undefBit, Value.writeView, Cpu.getReg]
  rfl

private theorem step_mix_i1_minimal (s : Cpu) (h : Live s) :
    let i := mix_i1 .minimal
    let v := Value.trunc .q (s.getReg .q .rcx false &&& BitVec.ofNat 64 (epochsPerHistoricalVector .minimal - 1))
    X86.step i s =
      { s with
        regs := s.regs.set .rcx v
        flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + 4#64 } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, h]
  dsimp only [mix_i1]
  simp [X86.step, hstop, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setFlags, Cpu.setReg,
    Cpu.undefBit, Value.writeView, Cpu.getReg]
  rfl

private theorem mix_rip2 (p : Preset) (c1Base : Val) :
    (c1Base + 3#64) + BitVec.ofNat 64 (match p with | .mainnet => 7 | .minimal => 4) =
      c1Base + BitVec.ofNat 64 (mixOff2 p) := by
  cases p <;> simp [mixOff2, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem step_mix_call (p : Preset) (c1Base : Val) (s0 : Cpu)
    (stateAddr epAddr outAddr retTarget : Val) (stateNat epNat outNat : Nat)
    (hState : stateAddr = addr stateNat) (hEp : epAddr = addr epNat) (hOut : outAddr = addr outNat)
    (hStateFit : Fits stateNat (beaconStateMinBytes p))
    (hEpFit : Fits epNat 8)
    (hOutFit : Fits outNat 32)
    (hLive0 : s0.ms = none)
    (hRip0 : s0.rip = c1Base)
    (hLoad0 : bytesLoaded (mixBytes p) c1Base s0.mem)
    (hRdi : s0.regs.get .rdi = stateAddr)
    (hRsi : s0.regs.get .rsi = epAddr)
    (hRdx : s0.regs.get .rdx = outAddr)
    (hRspFit : Fits (s0.regs.get .rsp).toNat 8)
    (hRetAddr : s0.mem.readSize .q (s0.regs.get .rsp) = retTarget)
    (hRetCanon : canonical retTarget = true)
    (hRetApart : ∀ k < 8, ¬Within outNat 32 (s0.regs.get .rsp + BitVec.ofNat 64 k))
    (hOutNotCode : ∀ q, Within outNat 32 q → ¬((q - c1Base).toNat < (mixBytes p).size)) :
    ∃ fMix trMix,
      Run (fetchAt (mixBytes p) (mixInstrAt p) c1Base) s0 trMix fMix ∧
      closes 0 trMix = true ∧
      trMix.length = 10 ∧
      fMix.ms = none ∧
      fMix.rip = retTarget ∧
      fMix.regs.get .rsp = s0.regs.get .rsp + 8#64 ∧
      fMix.regs.get .rax = 0#64 ∧
      fMix.flags.df = s0.flags.df ∧
      (∀ g, g ≠ .rsp → g ≠ .rax → g ≠ .rcx → fMix.regs.get g = s0.regs.get g) ∧
      fMix.regs.get .rcx = BitVec.ofNat 64 (32 * (u64At s0.mem.read epNat % epochsPerHistoricalVector p)) ∧
      (∀ q, ¬Within outNat 32 q → fMix.mem.read q = s0.mem.read q) ∧
      (∀ j < 32, fMix.mem.read (addr (outNat + j)) =
        s0.mem.read (addr (stateNat + randaoMixesOffset p +
          32 * (u64At s0.mem.read epNat % epochsPerHistoricalVector p) + j))) ∧
      (∀ x ∈ observe s0 (trMix.map Prod.snd),
        x.1.regs.get .rsp = s0.regs.get .rsp ∧
        isCall x.2 = false ∧
        (∀ acc ∈ fnAccessOf x.2 x.1,
          if acc.write then
            ∀ q ∈ acc.addresses, Within outNat 32 q
          else
            ∀ q ∈ acc.addresses,
              Within epNat 8 q ∨
              Within (stateNat + randaoMixesOffset p +
                32 * (u64At s0.mem.read epNat % epochsPerHistoricalVector p)) 32 q ∨
              Within (s0.regs.get .rsp).toNat 8 q)) ∧
      (fnAccessList (observe s0 (trMix.map Prod.snd))).filter (·.write == false) =
        [⟨false, addr epNat, 8⟩,
         ⟨false, addr (stateNat + randaoMixesOffset p +
           32 * (u64At s0.mem.read epNat % epochsPerHistoricalVector p)), 16⟩,
         ⟨false, addr (stateNat + randaoMixesOffset p +
           32 * (u64At s0.mem.read epNat % epochsPerHistoricalVector p) + 16), 16⟩,
         ⟨false, s0.regs.get .rsp, 8⟩] ∧
      (fnAccessList (observe s0 (trMix.map Prod.snd))).filter (·.write == true) =
        [⟨true, addr outNat, 16⟩, ⟨true, addr (outNat + 16), 16⟩] := by
  have hfetch_at : ∀ (s : Cpu) (off : Nat) (i : Instr),
      bytesLoaded (mixBytes p) c1Base s.mem →
      s.rip = c1Base + BitVec.ofNat 64 off →
      mixInstrAt p off = some i →
      off + i.len ≤ (mixBytes p).size →
      off < 2 ^ 64 →
      fetchAt (mixBytes p) (mixInstrAt p) c1Base s = some i :=
    fun s off i hl hr hi hf ho => fetchAt_of_loaded (mixBytes p) (mixInstrAt p) c1Base s off i hl hr hi hf ho
  let epVal := u64At s0.mem.read epNat
  have hep_lt : epVal < 2 ^ 64 := Lantern.Reference.GetRandaoMix.u64At_lt s0.mem.read epNat
  let idx := epVal % epochsPerHistoricalVector p
  have hidx_lt : idx < epochsPerHistoricalVector p :=
    Nat.mod_lt _ (by cases p <;> decide)
  have hidx_lt64 : idx < 2 ^ 64 := by
    have : epochsPerHistoricalVector p ≤ 65536 := by cases p <;> decide
    omega
  let src := stateNat + randaoMixesOffset p + 32 * idx
  have hsrc_bound : src + 32 ≤ stateNat + beaconStateMinBytes p := by
    have hrf := randao_fits p
    have hmul : 32 * idx + 32 ≤ 32 * epochsPerHistoricalVector p := by
      have : idx + 1 ≤ epochsPerHistoricalVector p := hidx_lt
      omega
    dsimp only [src]; omega
  have hsrc_fit : Fits src 32 := by unfold Fits at hStateFit ⊢; omega
  have hsrc_fit0 : Fits src 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit1 : Fits (src + 8) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit2 : Fits (src + 16) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit3 : Fits (src + 24) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hOutFit0 : Fits outNat 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit1 : Fits (outNat + 8) 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit2 : Fits (outNat + 16) 8 := by unfold Fits at hOutFit ⊢; omega
  have hOutFit3 : Fits (outNat + 24) 8 := by unfold Fits at hOutFit ⊢; omega

  -- Step 0: mov (%rsi), %rcx
  have hf0 : fetchAt (mixBytes p) (mixInstrAt p) c1Base s0 = some mix_i0 :=
    hfetch_at s0 0 mix_i0 hLoad0 (by rw [hRip0, BitVec.add_zero])
      (by rw [mixInstrAt_spec]; simp) (by rw [mixBytes_size]; cases p <;> decide) (by omega)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step mix_i0 s0 := ⟨_, rfl⟩
  have hs1 : s1 = { s0 with
      regs := s0.regs.set .rcx (BitVec.ofNat 64 epVal)
      rip := c1Base + 3#64 } := by
    rw [hs1_raw]; dsimp only [mix_i0]
    rw [step_mov_reg_mem .q .rcx _ hLive0 rfl]
    have hEa : Ea.addr { base := some .rsi } s0 (s0.rip + 3#64) = addr epNat := by
      simp [Ea.addr, Ea.offset, hRsi, hEp]
    have hread : s0.mem.readSize .q (addr epNat) = BitVec.ofNat 64 epVal :=
      readSize_q_eq_ofNat_u64At s0.mem s0.mem.read epNat (fun _ => rfl) hEpFit
    have hRip1 : s0.rip + 3#64 = c1Base + 3#64 := by rw [hRip0]
    rw [hEa, hread, hRip1]; simp [Value.writeView]
  have hLive1 : Live s1 := by change s1.ms = none; rw [hs1]; exact hLive0
  have hLoad1 : bytesLoaded (mixBytes p) c1Base s1.mem := by rw [hs1]; exact hLoad0

  -- Step 1: and $(V - 1), %rcx
  have hf1 : fetchAt (mixBytes p) (mixInstrAt p) c1Base s1 = some (mix_i1 p) :=
    hfetch_at s1 3 (mix_i1 p) hLoad1 (by rw [hs1])
      (by rw [mixInstrAt_spec]; simp) (by rw [mixBytes_size]; cases p <;> decide) (by omega)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step (mix_i1 p) s1 := ⟨_, rfl⟩
  have hrcx1 : s1.getReg .q .rcx false = BitVec.ofNat 64 epVal := by
    rw [hs1]; exact (getReg_q _ .rcx).trans (regs_set_same s0.regs .rcx _)
  have hval : Value.trunc .q (BitVec.ofNat 64 epVal &&&
      BitVec.ofNat 64 (epochsPerHistoricalVector p - 1)) = BitVec.ofNat 64 idx := by
    rw [trunc_q]; apply BitVec.eq_of_toNat_eq
    rw [mod_eq_and_mask p _ hep_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt64]
  have hs1_rip : s1.rip = c1Base + 3#64 := by rw [hs1]
  have hs2 : s2 = { s1 with
      regs := s1.regs.set .rcx (BitVec.ofNat 64 idx)
      flags := Flags.logic .q (BitVec.ofNat 64 idx) (s1.oracle.bits s1.oracle.cursor) s1.flags
      oracle := { s1.oracle with cursor := s1.oracle.cursor + 1 }
      rip := c1Base + BitVec.ofNat 64 (mixOff2 p) } := by
    rw [hs2_raw]
    cases p
    · have hR := mix_rip2 .mainnet c1Base; rw [← hs1_rip] at hR
      simpa [hrcx1, hval, mixOff2, hR] using step_mix_i1_mainnet s1 hLive1
    · have hR := mix_rip2 .minimal c1Base; rw [← hs1_rip] at hR
      simpa [hrcx1, hval, mixOff2, hR] using step_mix_i1_minimal s1 hLive1
  have hLive2 : Live s2 := by change s2.ms = none; rw [hs2]; exact hLive1
  have hLoad2 : bytesLoaded (mixBytes p) c1Base s2.mem := by rw [hs2]; exact hLoad1

  -- Step 2: shl $5, %rcx
  have hf2 : fetchAt (mixBytes p) (mixInstrAt p) c1Base s2 = some mix_i2 :=
    hfetch_at s2 (mixOff2 p) mix_i2 hLoad2 (by rw [hs2])
      (by rw [mixInstrAt_spec]; cases p <;> simp [mixOff2])
      (by rw [mixBytes_size]; cases p <;> simp [mixOff2])
      (by cases p <;> simp [mixOff2])
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step mix_i2 s2 := ⟨_, rfl⟩
  have hmul32_lt : 32 * idx < 2 ^ 64 := by
    have : epochsPerHistoricalVector p ≤ 65536 := by cases p <;> decide
    omega
  have hs3_rcx : (BitVec.ofNat 64 idx <<< 5) = BitVec.ofNat 64 (32 * idx) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hidx_lt64, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by rw [show (2 ^ 5 : Nat) = 32 by decide]; omega),
      Nat.mod_eq_of_lt hmul32_lt, Nat.mul_comm]
  have hs3 : s3 = { s2 with
      regs := s2.regs.set .rcx (BitVec.ofNat 64 (32 * idx))
      flags := Flags.shiftFlags .shl .q (BitVec.ofNat 64 idx) (BitVec.ofNat 64 (32 * idx)) 5
        (s2.oracle.bits s2.oracle.cursor) (s2.oracle.bits (s2.oracle.cursor + 1))
        (s2.oracle.bits (s2.oracle.cursor + 2)) s2.flags
      oracle := { s2.oracle with cursor := s2.oracle.cursor + 3 }
      rip := c1Base + BitVec.ofNat 64 (mixOff3 p) } := by
    rw [hs3_raw]; dsimp only [mix_i2]
    rw [step_shift_reg_nonzero .shl .q .rcx 5#8 hLive2 (by decide)]
    have hsc : Flags.shiftCount .q 5#8 = 5 := by decide
    have hrcx2 : s2.getReg .q .rcx = BitVec.ofNat 64 idx := by
      rw [hs2]; exact (getReg_q _ .rcx).trans (regs_set_same s1.regs .rcx _)
    have hRip3 : s2.rip + 4#64 = c1Base + BitVec.ofNat 64 (mixOff3 p) := by
      rw [hs2]; cases p <;> simp [mixOff2, mixOff3, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [hsc, hrcx2, trunc_q, hs3_rcx, hRip3]; rfl
  have hLive3 : Live s3 := by change s3.ms = none; rw [hs3]; exact hLive2
  have hLoad3 : bytesLoaded (mixBytes p) c1Base s3.mem := by rw [hs3]; exact hLoad2

  -- Step 3: lea offset(%rdi, %rcx, 1), %rax
  have hf3 : fetchAt (mixBytes p) (mixInstrAt p) c1Base s3 = some (mix_i3 p) :=
    hfetch_at s3 (mixOff3 p) (mix_i3 p) hLoad3 (by rw [hs3])
      (by rw [mixInstrAt_spec]; cases p <;> simp [mixOff2, mixOff3])
      (by rw [mixBytes_size]; cases p <;> simp [mixOff3])
      (by cases p <;> simp [mixOff3])
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step (mix_i3 p) s3 := ⟨_, rfl⟩
  have hrdi3 : s3.regs.get .rdi = addr stateNat := by
    rw [hs3, Regs.get_set_ne _ _ _ _ (by decide), hs2, Regs.get_set_ne _ _ _ _ (by decide),
      hs1, Regs.get_set_ne _ _ _ _ (by decide), hRdi, hState]
  have hrcx3 : s3.regs.get .rcx = BitVec.ofNat 64 (32 * idx) := by
    rw [hs3]; exact regs_set_same s2.regs .rcx _
  have hs4 : s4 = { s3 with
      regs := s3.regs.set .rax (addr src)
      rip := c1Base + BitVec.ofNat 64 (mixTailOff p) } := by
    rw [hs4_raw]; dsimp only [mix_i3]
    rw [step_lea .q .rax _ hLive3 rfl]
    have hOff : X86.Ea.offset
        { base := some .rdi, index := some .rcx, scale := .s1,
          disp := BitVec.ofNat 64 (randaoMixesOffset p) } s3 (s3.rip + 8#64) = addr src := by
      simp only [Ea.offset, Scale.toVal, hrdi3, hrcx3, Bool.false_eq_true, ite_false]
      apply BitVec.eq_of_toNat_eq
      have h1 : stateNat < 2 ^ 64 := by unfold Fits at hStateFit; omega
      have h2 : randaoMixesOffset p < 2 ^ 64 := by
        have := randao_fits p; unfold Fits at hStateFit; omega
      have h4 : src < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
      have h3 : (BitVec.ofNat 64 (32 * idx) * (1 : Val)).toNat = 32 * idx := by
        rw [show (1 : Val) = 1#64 from rfl, BitVec.mul_one, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul32_lt]
      rw [BitVec.toNat_add, BitVec.toNat_add, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
        h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4, Nat.add_right_comm]
    have hRip4 : s3.rip + 8#64 = c1Base + BitVec.ofNat 64 (mixTailOff p) := by
      rw [hs3]; cases p <;> simp [mixOff3, mixTailOff, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hOff, hRip4]; simp [Value.writeView]
  have hLive4 : Live s4 := by change s4.ms = none; rw [hs4]; exact hLive3
  have hLoad4 : bytesLoaded (mixBytes p) c1Base s4.mem := by rw [hs4]; exact hLoad3

  -- Step 4 & 5: vload x0, x1
  let q0 := s0.mem.readSize .q (addr src)
  let q1 := s0.mem.readSize .q (addr (src + 8))
  let q2 := s0.mem.readSize .q (addr (src + 16))
  let q3 := s0.mem.readSize .q (addr (src + 24))
  let v0 : BitVec 128 := q1.setWidth 128 <<< 64 ||| q0.setWidth 128
  let v1 : BitVec 128 := q3.setWidth 128 <<< 64 ||| q2.setWidth 128
  have hrax4 : s4.regs.get .rax = addr src := by rw [hs4]; exact regs_set_same s3.regs .rax _
  have hs4_mem : s4.mem = s0.mem := by rw [hs4, hs3, hs2, hs1]
  have hf4 : fetchAt (mixBytes p) (mixInstrAt p) c1Base s4 = some mix_i4 :=
    hfetch_at s4 (mixTailOff p) mix_i4 hLoad4 (by rw [hs4])
      (by rw [mixInstrAt_spec]; cases p <;> simp [mixOff2, mixOff3, mixTailOff])
      (by rw [mixBytes_size]; cases p <;> simp [mixTailOff])
      (by cases p <;> simp [mixTailOff])
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step mix_i4 s4 := ⟨_, rfl⟩
  have hs5 : s5 = { s4 with
      xmm := s4.xmm.set .x0 v0
      rip := c1Base + BitVec.ofNat 64 (mixTailOff p + 4) } := by
    rw [hs5_raw]; dsimp only [mix_i4]
    rw [step_vload_dqu .x0 _ hLive4 rfl]
    have hEa : Ea.addr { base := some .rax } s4 (s4.rip + 4#64) = addr src := by
      simp [Ea.addr, Ea.offset, hrax4]
    have hadd8 : addr src + 8 = addr (src + 8) := addr_add_nat src 8 (by unfold Fits at hsrc_fit; omega)
    have hrm : s4.readMem128 (addr src) = v0 := by
      simp only [Cpu.readMem128, Cpu.readMem, hs4_mem, hadd8, q0, q1, v0]
    have hRip5 : s4.rip + 4#64 = c1Base + BitVec.ofNat 64 (mixTailOff p + 4) := by
      rw [hs4, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hrm, hRip5]
  have hLive5 : Live s5 := by change s5.ms = none; rw [hs5]; exact hLive4
  have hLoad5 : bytesLoaded (mixBytes p) c1Base s5.mem := by rw [hs5]; exact hLoad4

  have hf5 : fetchAt (mixBytes p) (mixInstrAt p) c1Base s5 = some mix_i5 :=
    hfetch_at s5 (mixTailOff p + 4) mix_i5 hLoad5 (by rw [hs5])
      (by rw [mixInstrAt_spec]; cases p <;> simp [mixOff2, mixOff3, mixTailOff])
      (by rw [mixBytes_size]; cases p <;> simp [mixTailOff])
      (by cases p <;> simp [mixTailOff])
  obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step mix_i5 s5 := ⟨_, rfl⟩
  have hrax5 : s5.regs.get .rax = addr src := by rw [hs5]; exact hrax4
  have hs5_mem : s5.mem = s0.mem := by rw [hs5, hs4_mem]
  have hs6 : s6 = { s5 with
      xmm := s5.xmm.set .x1 v1
      rip := c1Base + BitVec.ofNat 64 (mixTailOff p + 9) } := by
    rw [hs6_raw]; dsimp only [mix_i5]
    rw [step_vload_dqu .x1 _ hLive5 rfl]
    have hadd16 : addr src + 0x10#64 = addr (src + 16) :=
      addr_add_nat src 16 (by unfold Fits at hsrc_fit; omega)
    have hEa : Ea.addr { base := some .rax, disp := 0x10#64 } s5 (s5.rip + 5#64) = addr (src + 16) := by
      simp [Ea.addr, Ea.offset, hrax5, hadd16]
    have hadd24 : addr (src + 16) + 8 = addr (src + 24) :=
      addr_add_nat (src + 16) 8 (by unfold Fits at hsrc_fit; omega)
    have hrm : s5.readMem128 (addr (src + 16)) = v1 := by
      simp only [Cpu.readMem128, Cpu.readMem, hs5_mem, hadd24, q2, q3, v1]
    have hRip6 : s5.rip + 5#64 = c1Base + BitVec.ofNat 64 (mixTailOff p + 9) := by
      rw [hs5, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hrm, hRip6]
  have hLive6 : Live s6 := by change s6.ms = none; rw [hs6]; exact hLive5
  have hLoad6 : bytesLoaded (mixBytes p) c1Base s6.mem := by rw [hs6]; exact hLoad5

  -- Step 6 & 7: vstore [rdx], x0; vstore [rdx+16], x1
  have hrdx6 : s6.regs.get .rdx = addr outNat := by
    rw [hs6, hs5, hs4, Regs.get_set_ne _ _ _ _ (by decide),
      hs3, Regs.get_set_ne _ _ _ _ (by decide),
      hs2, Regs.get_set_ne _ _ _ _ (by decide),
      hs1, Regs.get_set_ne _ _ _ _ (by decide), hRdx, hOut]
  have hs6_x0 : s6.getXmm .x0 = v0 := by
    rw [hs6]; change (s5.xmm.set .x1 v1).get .x0 = v0
    rw [Xmms.get_set_ne s5.xmm .x1 .x0 v1 (by decide), hs5]
    exact Xmms.get_set_same s4.xmm .x0 v0
  have hs6_mem : s6.mem = s0.mem := by rw [hs6, hs5_mem]
  let mem1 := (s0.mem.writeSize .q (addr outNat) q0).writeSize .q (addr (outNat + 8)) q1
  have hf6 : fetchAt (mixBytes p) (mixInstrAt p) c1Base s6 = some mix_i6 :=
    hfetch_at s6 (mixTailOff p + 9) mix_i6 hLoad6 (by rw [hs6])
      (by rw [mixInstrAt_spec]; cases p <;> simp [mixOff2, mixOff3, mixTailOff])
      (by rw [mixBytes_size]; cases p <;> simp [mixTailOff])
      (by cases p <;> simp [mixTailOff])
  obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step mix_i6 s6 := ⟨_, rfl⟩
  have hs7 : s7 = { s6 with
      mem := mem1
      rip := c1Base + BitVec.ofNat 64 (mixTailOff p + 13) } := by
    rw [hs7_raw]; dsimp only [mix_i6]
    rw [step_vstore_dqu _ .x0 hLive6 rfl]
    have hEa : Ea.addr { base := some .rdx } s6 (s6.rip + 4#64) = addr outNat := by
      simp [Ea.addr, Ea.offset, hrdx6]
    have hadd8 : addr outNat + 8 = addr (outNat + 8) :=
      addr_add_nat outNat 8 (by unfold Fits at hOutFit; omega)
    have hRip7 : s6.rip + 4#64 = c1Base + BitVec.ofNat 64 (mixTailOff p + 13) := by
      rw [hs6, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hs6_x0, hRip7]
    simp only [Cpu.writeMem128, Cpu.writeMem, hs6_mem, hadd8, v0, xmm_lo64, xmm_hi64, mem1]
  have hLive7 : Live s7 := by change s7.ms = none; rw [hs7]; exact hLive6
  have hLoad7 : bytesLoaded (mixBytes p) c1Base s7.mem := by
    refine bytesLoaded_preserved (fun q hq => ?_) hLoad6
    rw [hs7, hs6_mem]
    have hnw1 : ¬Within (outNat + 8) 8 q := fun hw =>
      hOutNotCode q (by unfold Within at hw ⊢; omega) hq
    have hnw0 : ¬Within outNat 8 q := fun hw =>
      hOutNotCode q (by unfold Within at hw ⊢; omega) hq
    dsimp only [mem1, Mem.writeSize, Size.bytes]
    rw [writeN_read_outside_within _ q1 8 (outNat + 8) hOutFit1 q hnw1,
      writeN_read_outside_within _ q0 8 outNat hOutFit0 q hnw0]

  have hf7 : fetchAt (mixBytes p) (mixInstrAt p) c1Base s7 = some mix_i7 :=
    hfetch_at s7 (mixTailOff p + 13) mix_i7 hLoad7 (by rw [hs7])
      (by rw [mixInstrAt_spec]; cases p <;> simp [mixOff2, mixOff3, mixTailOff])
      (by rw [mixBytes_size]; cases p <;> simp [mixTailOff])
      (by cases p <;> simp [mixTailOff])
  obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step mix_i7 s7 := ⟨_, rfl⟩
  have hrdx7 : s7.regs.get .rdx = addr outNat := by rw [hs7]; exact hrdx6
  have hs7_x1 : s7.getXmm .x1 = v1 := by
    rw [hs7]; change s6.getXmm .x1 = v1
    rw [hs6]
    exact Xmms.get_set_same s5.xmm .x1 v1
  let mem2 := (mem1.writeSize .q (addr (outNat + 16)) q2).writeSize .q (addr (outNat + 24)) q3
  have hs8 : s8 = { s7 with
      mem := mem2
      rip := c1Base + BitVec.ofNat 64 (mixTailOff p + 18) } := by
    rw [hs8_raw]; dsimp only [mix_i7]
    rw [step_vstore_dqu _ .x1 hLive7 rfl]
    have hadd16 : addr outNat + 0x10#64 = addr (outNat + 16) :=
      addr_add_nat outNat 16 (by unfold Fits at hOutFit; omega)
    have hEa : Ea.addr { base := some .rdx, disp := 0x10#64 } s7 (s7.rip + 5#64) =
        addr (outNat + 16) := by
      simp [Ea.addr, Ea.offset, hrdx7, hadd16]
    have hadd24 : addr (outNat + 16) + 8 = addr (outNat + 24) :=
      addr_add_nat (outNat + 16) 8 (by unfold Fits at hOutFit; omega)
    have hRip8 : s7.rip + 5#64 = c1Base + BitVec.ofNat 64 (mixTailOff p + 18) := by
      rw [hs7, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hs7_x1, hRip8]
    simp only [Cpu.writeMem128, Cpu.writeMem, show s7.mem = mem1 by rw [hs7],
      hadd24, v1, xmm_lo64, xmm_hi64, mem2]
  have hLive8 : Live s8 := by change s8.ms = none; rw [hs8]; exact hLive7
  have hLoad8 : bytesLoaded (mixBytes p) c1Base s8.mem := by
    refine bytesLoaded_preserved (fun q hq => ?_) hLoad7
    rw [hs8, show s7.mem = mem1 by rw [hs7]]
    have hnw3 : ¬Within (outNat + 24) 8 q := fun hw =>
      hOutNotCode q (by unfold Within at hw ⊢; omega) hq
    have hnw2 : ¬Within (outNat + 16) 8 q := fun hw =>
      hOutNotCode q (by unfold Within at hw ⊢; omega) hq
    dsimp only [mem2, Mem.writeSize, Size.bytes]
    rw [writeN_read_outside_within _ q3 8 (outNat + 24) hOutFit3 q hnw3,
      writeN_read_outside_within _ q2 8 (outNat + 16) hOutFit2 q hnw2]

  -- Step 8: xor %eax, %eax
  have hf8 : fetchAt (mixBytes p) (mixInstrAt p) c1Base s8 = some mix_i8 :=
    hfetch_at s8 (mixTailOff p + 18) mix_i8 hLoad8 (by rw [hs8])
      (by rw [mixInstrAt_spec]; cases p <;> simp [mixOff2, mixOff3, mixTailOff])
      (by rw [mixBytes_size]; cases p <;> simp [mixTailOff])
      (by cases p <;> simp [mixTailOff])
  obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step mix_i8 s8 := ⟨_, rfl⟩
  have hs9 : s9 = { s8 with
      regs := s8.regs.set .rax 0#64
      flags := Flags.logic .d 0#64 (s8.oracle.bits s8.oracle.cursor) s8.flags
      oracle := { s8.oracle with cursor := s8.oracle.cursor + 1 }
      rip := c1Base + BitVec.ofNat 64 (mixTailOff p + 20) } := by
    rw [hs9_raw]; dsimp only [mix_i8]
    rw [step_xor_reg_reg .d .rax .rax hLive8]
    have hRip9 : s8.rip + BitVec.ofNat 64 2 = c1Base + BitVec.ofNat 64 (mixTailOff p + 20) := by
      rw [hs8, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp [Cpu.getReg, Value.trunc, BitVec.xor_self, BitVec.zero_and, Value.writeView, hRip9]
  have hLive9 : Live s9 := by change s9.ms = none; rw [hs9]; exact hLive8
  have hLoad9 : bytesLoaded (mixBytes p) c1Base s9.mem := by rw [hs9]; exact hLoad8

  -- Step 9: ret
  have hs1_rsp : s1.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs1, Regs.get_set_ne _ _ _ _ (by decide)]
  have hs2_rsp : s2.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs2, Regs.get_set_ne _ _ _ _ (by decide), hs1_rsp]
  have hs3_rsp : s3.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs3, Regs.get_set_ne _ _ _ _ (by decide), hs2_rsp]
  have hs4_rsp : s4.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs4, Regs.get_set_ne _ _ _ _ (by decide)]; exact hs3_rsp
  have hs5_rsp : s5.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs5]; exact hs4_rsp
  have hs6_rsp : s6.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs6]; exact hs5_rsp
  have hs7_rsp : s7.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs7]; exact hs6_rsp
  have hs8_rsp : s8.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs8]; exact hs7_rsp
  have hs9_rsp : s9.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs9, Regs.get_set_ne _ _ _ _ (by decide), hs8_rsp]
  have hs9_mem : s9.mem = mem2 := by rw [hs9, hs8]
  have hmem2_pres : ∀ q, ¬Within outNat 32 q → mem2.read q = s0.mem.read q := fun q hnw => by
    have hnw0 : ¬Within outNat 8 q := fun h => hnw (by unfold Within at h ⊢; omega)
    have hnw1 : ¬Within (outNat + 8) 8 q := fun h => hnw (by unfold Within at h ⊢; omega)
    have hnw2 : ¬Within (outNat + 16) 8 q := fun h => hnw (by unfold Within at h ⊢; omega)
    have hnw3 : ¬Within (outNat + 24) 8 q := fun h => hnw (by unfold Within at h ⊢; omega)
    dsimp only [mem2, mem1, Mem.writeSize, Size.bytes]
    rw [writeN_read_outside_within _ q3 8 (outNat + 24) hOutFit3 q hnw3,
      writeN_read_outside_within _ q2 8 (outNat + 16) hOutFit2 q hnw2,
      writeN_read_outside_within _ q1 8 (outNat + 8) hOutFit1 q hnw1,
      writeN_read_outside_within _ q0 8 outNat hOutFit0 q hnw0]
  have hs9_ret : s9.mem.readSize .q (s9.regs.get .rsp) = retTarget := by
    rw [hs9_rsp, hs9_mem, ← hRetAddr]
    exact readSize_q_congr hRspFit fun k hk => hmem2_pres _ (hRetApart k hk)
  have hf9 : fetchAt (mixBytes p) (mixInstrAt p) c1Base s9 = some mix_i9 :=
    hfetch_at s9 (mixTailOff p + 20) mix_i9 hLoad9 (by rw [hs9])
      (by rw [mixInstrAt_spec]; cases p <;> simp [mixOff2, mixOff3, mixTailOff])
      (by rw [mixBytes_size]; cases p <;> simp [mixTailOff])
      (by cases p <;> simp [mixTailOff])
  obtain ⟨fMix, hfMix_raw⟩ : ∃ fMix, fMix = X86.step mix_i9 s9 := ⟨_, rfl⟩
  obtain ⟨hfm_live, hfm_mem, hfm_rip, hfm_rsp, hfm_regs, hfm_df⟩ :=
    step_ret s9 hLive9 (by rw [hs9_ret]; exact hRetCanon)
  rw [← hfMix_raw] at hfm_live hfm_mem hfm_rip hfm_rsp hfm_regs hfm_df
  have htr : Run (fetchAt (mixBytes p) (mixInstrAt p) c1Base) s0
      [(s0.rip, mix_i0), (s1.rip, mix_i1 p), (s2.rip, mix_i2), (s3.rip, mix_i3 p),
       (s4.rip, mix_i4), (s5.rip, mix_i5), (s6.rip, mix_i6), (s7.rip, mix_i7),
       (s8.rip, mix_i8), (s9.rip, mix_i9)] fMix := by
    exact .step hLive0 hf0 (by rw [← hs1_raw]; exact .step hLive1 hf1 (by rw [← hs2_raw]; exact .step hLive2 hf2 (by rw [← hs3_raw]; exact .step hLive3 hf3 (by rw [← hs4_raw]; exact .step hLive4 hf4 (by rw [← hs5_raw]; exact .step hLive5 hf5 (by rw [← hs6_raw]; exact .step hLive6 hf6 (by rw [← hs7_raw]; exact .step hLive7 hf7 (by rw [← hs8_raw]; exact .step hLive8 hf8 (by rw [← hs9_raw]; exact .step hLive9 hf9 (by rw [← hfMix_raw]; exact .nil _))))))))))
  have hcl : closes 0 [(s0.rip, mix_i0), (s1.rip, mix_i1 p), (s2.rip, mix_i2), (s3.rip, mix_i3 p),
      (s4.rip, mix_i4), (s5.rip, mix_i5), (s6.rip, mix_i6), (s7.rip, mix_i7),
      (s8.rip, mix_i8), (s9.rip, mix_i9)] = true := by
    cases p <;> rfl
  have hAcc0 : fnAccessOf mix_i0 s0 = [⟨false, addr epNat, 8⟩] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, hRsi, hEp]
  have hAcc1 : fnAccessOf (mix_i1 p) s1 = [] := by
    cases p <;> simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]
  have hAcc2 : fnAccessOf mix_i2 s2 = [] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]
  have hAcc3 : fnAccessOf (mix_i3 p) s3 = [] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses]
  have hAcc4 : fnAccessOf mix_i4 s4 = [⟨false, addr src, 16⟩] := by
    simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrax4]
  have hAcc5 : fnAccessOf mix_i5 s5 = [⟨false, addr (src + 16), 16⟩] := by
    have hadd16 : addr src + 0x10#64 = addr (src + 16) :=
      addr_add_nat src 16 (by unfold Fits at hsrc_fit; omega)
    simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrax5, hadd16]
  have hAcc6 : fnAccessOf mix_i6 s6 = [⟨true, addr outNat, 16⟩] := by
    simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrdx6]
  have hAcc7 : fnAccessOf mix_i7 s7 = [⟨true, addr (outNat + 16), 16⟩] := by
    have hadd16 : addr outNat + 0x10#64 = addr (outNat + 16) :=
      addr_add_nat outNat 16 (by unfold Fits at hOutFit; omega)
    simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrdx7, hadd16]
  have hAcc8 : fnAccessOf mix_i8 s8 = [] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]
  have hAcc9 : fnAccessOf mix_i9 s9 = [⟨false, s0.regs.get .rsp, 8⟩] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, hs9_rsp]
  refine ⟨fMix, _, htr, hcl, rfl, hfm_live, hfm_rip.trans hs9_ret,
    hfm_rsp.trans (congrArg (· + 8#64) hs9_rsp), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfm_regs .rax (by decide), hs9, Regs.get_set_same]
  · rw [hfm_df, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]; rfl
  · intro g hne_rsp hne_rax hne_rcx
    rw [hfm_regs g hne_rsp, hs9]; dsimp only
    rw [Regs.get_set_ne _ _ _ _ hne_rax.symm, hs8, hs7, hs6, hs5, hs4]; dsimp only
    rw [Regs.get_set_ne _ _ _ _ hne_rax.symm, hs3]; dsimp only
    rw [Regs.get_set_ne _ _ _ _ hne_rcx.symm, hs2]; dsimp only
    rw [Regs.get_set_ne _ _ _ _ hne_rcx.symm, hs1]; dsimp only
    exact Regs.get_set_ne _ _ _ _ hne_rcx.symm
  · rw [hfm_regs .rcx (by decide), hs9, Regs.get_set_ne _ _ _ _ (by decide),
      hs8, hs7, hs6, hs5, hs4, Regs.get_set_ne _ _ _ _ (by decide), hrcx3]
  · intro q hnw; rw [hfm_mem, hs9_mem]; exact hmem2_pres q hnw
  · intro j hj
    have hmem2_eq : ∀ b (hb : b < 4), ∀ k (hk : k < 8),
        mem2.read (addr (outNat + 8 * b + k)) =
          s0.mem.read (addr (src + 8 * b + k)) := by
      intro b hb k hk
      have hfitk : ∀ (m : Mem) (a : Nat) (v : Val), Fits a 8 →
          (m.writeSize .q (addr a) v).read (addr (a + k)) = ((v >>> (8 * k)).setWidth 8) := by
        intro m a v hfa
        simpa [Mem.writeSize, Size.bytes] using writeN_read_inside m v 8 a hfa k hk
      have hreadk : ∀ a : Nat, Fits a 8 →
          ((s0.mem.readSize .q (addr a) >>> (8 * k)).setWidth 8) = s0.mem.read (addr (a + k)) :=
        fun a hfa => readN_eight_byte s0.mem a hfa k hk
      have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases hb_cases with rfl | rfl | rfl | rfl
      · have hnw1 : ¬Within (outNat + 8) 8 (addr (outNat + 8 * 0 + k)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)]; omega
        have hnw2 : ¬Within (outNat + 16) 8 (addr (outNat + 8 * 0 + k)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)]; omega
        have hnw3 : ¬Within (outNat + 24) 8 (addr (outNat + 8 * 0 + k)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)]; omega
        dsimp only [mem2, mem1, Mem.writeSize, Size.bytes]
        rw [writeN_read_outside_within _ q3 8 (outNat + 24) hOutFit3 _ hnw3,
          writeN_read_outside_within _ q2 8 (outNat + 16) hOutFit2 _ hnw2,
          writeN_read_outside_within _ q1 8 (outNat + 8) hOutFit1 _ hnw1]
        simpa [Mem.writeSize, Size.bytes, q0, hreadk src hsrc_fit0] using hfitk s0.mem outNat q0 hOutFit0
      · have hnw2 : ¬Within (outNat + 16) 8 (addr (outNat + 8 * 1 + k)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)]; omega
        have hnw3 : ¬Within (outNat + 24) 8 (addr (outNat + 8 * 1 + k)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)]; omega
        dsimp only [mem2, mem1, Mem.writeSize, Size.bytes]
        rw [writeN_read_outside_within _ q3 8 (outNat + 24) hOutFit3 _ hnw3,
          writeN_read_outside_within _ q2 8 (outNat + 16) hOutFit2 _ hnw2]
        simpa [Mem.writeSize, Size.bytes, q1, hreadk (src + 8) hsrc_fit1] using
          hfitk (s0.mem.writeSize .q (addr outNat) q0) (outNat + 8) q1 hOutFit1
      · have hnw3 : ¬Within (outNat + 24) 8 (addr (outNat + 8 * 2 + k)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)]; omega
        dsimp only [mem2, Mem.writeSize, Size.bytes]
        rw [writeN_read_outside_within _ q3 8 (outNat + 24) hOutFit3 _ hnw3]
        simpa [Mem.writeSize, Size.bytes, q2, hreadk (src + 16) hsrc_fit2] using
          hfitk mem1 (outNat + 16) q2 hOutFit2
      · dsimp only [mem2, Mem.writeSize, Size.bytes]
        simpa [Mem.writeSize, Size.bytes, q3, hreadk (src + 24) hsrc_fit3] using
          hfitk (mem1.writeSize .q (addr (outNat + 16)) q2) (outNat + 24) q3 hOutFit3
    rw [hfm_mem, hs9_mem]
    have hdiv := hmem2_eq (j / 8) (by omega) (j % 8) (Nat.mod_lt _ (by decide))
    simpa [show outNat + 8 * (j / 8) + j % 8 = outNat + j by omega,
      show src + 8 * (j / 8) + j % 8 = src + j by omega] using hdiv
  · intro x hx
    simp only [observe, List.map_cons, List.map_nil, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
      ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨rfl, rfl, fun acc ha => ?_⟩
      rw [hAcc0] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; dsimp only; intro q hq; left
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      rw [addr_add_nat epNat j (by unfold Fits at hEpFit; omega)]
      have hlt : epNat + j < 2 ^ 64 := by unfold Fits at hEpFit; omega
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · refine ⟨hs1_rsp, rfl, fun acc ha => by rw [hAcc1] at ha; cases ha⟩
    · refine ⟨hs2_rsp, rfl, fun acc ha => by rw [hAcc2] at ha; cases ha⟩
    · refine ⟨hs3_rsp, rfl, fun acc ha => by rw [hAcc3] at ha; cases ha⟩
    · refine ⟨hs4_rsp, rfl, fun acc ha => ?_⟩
      rw [hAcc4] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; dsimp only; intro q hq; right; left
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      rw [addr_add_nat src j (by unfold Fits at hsrc_fit; omega)]
      have hlt : src + j < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      dsimp only [src, idx, epVal] at hsrc_bound ⊢; omega
    · refine ⟨hs5_rsp, rfl, fun acc ha => ?_⟩
      rw [hAcc5] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; dsimp only; intro q hq; right; left
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      rw [addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; omega)]
      have hlt : src + 16 + j < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      dsimp only [src, idx, epVal] at hsrc_bound ⊢; omega
    · refine ⟨hs6_rsp, rfl, fun acc ha => ?_⟩
      rw [hAcc6] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; dsimp only; intro q hq
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      rw [addr_add_nat outNat j (by unfold Fits at hOutFit; omega)]
      have hlt : outNat + j < 2 ^ 64 := by unfold Fits at hOutFit; omega
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · refine ⟨hs7_rsp, rfl, fun acc ha => ?_⟩
      rw [hAcc7] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; dsimp only; intro q hq
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      rw [addr_add_nat (outNat + 16) j (by unfold Fits at hOutFit; omega)]
      have hlt : outNat + 16 + j < 2 ^ 64 := by unfold Fits at hOutFit; omega
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    · refine ⟨hs8_rsp, rfl, fun acc ha => by rw [hAcc8] at ha; cases ha⟩
    · refine ⟨hs9_rsp, rfl, fun acc ha => ?_⟩
      rw [hAcc9] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; dsimp only; intro q hq; right; right
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      have hlt : (s0.regs.get .rsp).toNat + j < 2 ^ 64 := by unfold Fits at hRspFit; omega
      unfold Within
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hlt]
      omega
  · dsimp only [fnAccessList]
    simp only [observe, List.map_cons, List.map_nil, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
      ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [hAcc0, hAcc1, hAcc2, hAcc3, hAcc4, hAcc5, hAcc6, hAcc7, hAcc8, hAcc9]
    rfl
  · dsimp only [fnAccessList]
    simp only [observe, List.map_cons, List.map_nil, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
      ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [hAcc0, hAcc1, hAcc2, hAcc3, hAcc4, hAcc5, hAcc6, hAcc7, hAcc8, hAcc9]
    rfl

/-! ## `eval_fn`, `equal`, `publicTrace`, `nonVacuity` -/

private def mkShaEnv (e : Env) (sPre : Cpu) : Env :=
  { base := e.base + 192#64
    textSize := 80 + 1200
    fetch := fetchWithSha (fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto) (e.base + 192#64))
      (e.base + 272#64)
    loaded := fun mem =>
      bytesLoaded (shaShortBytes dispCrypto) (e.base + 192#64) mem ∧
      Crypto.X86_64.ImageLoaded (e.base + 272#64) mem
    valid := True
    calleeName := e.calleeName
    cpu := sPre
    authority := e.authority
    bound := 656
    entryOffset := 0 }

private theorem bv_stk_lt728_nat (rsp p : Val)
    (hlo : 728 ≤ rsp.toNat) (hp1 : rsp.toNat - 728 ≤ p.toNat) (hp2 : p.toNat < rsp.toNat + 8) :
    (p - (rsp + 8#64 - 736#64)).toNat < 736 := by
  have heq : rsp + 8#64 - 736#64 = rsp - 728#64 := by bv_omega
  have hsub : (rsp - 728#64).toNat = rsp.toNat - 728 := by
    have hr := rsp.isLt
    rw [BitVec.toNat_sub, show (728#64 : Val).toNat = 728 from rfl]
    rw [show 2 ^ 64 - 728 + rsp.toNat = 2 ^ 64 + (rsp.toNat - 728) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [heq, BitVec.toNat_sub, hsub]
  have hp_lt := p.isLt
  have hr := rsp.isLt
  rw [show 2 ^ 64 - (rsp.toNat - 728) + p.toNat = 2 ^ 64 + (p.toNat - (rsp.toNat - 728)) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem stk_sub_diff_80 (rsp x : Val)
    (_hfit : 736 ≤ rsp.toNat + 8 ∧ rsp.toNat + 8 ≤ 2 ^ 64)
    (hx : ((rsp - 80#64) + 8#64 - x).toNat ≤ 656) :
    (rsp + 8#64 - x).toNat = 80 + ((rsp - 80#64) + 8#64 - x).toNat := by
  have h80 : (rsp + 8#64 - x) = 80#64 + ((rsp - 80#64) + 8#64 - x) := by bv_omega
  rw [h80, BitVec.toNat_add, show (80#64 : Val).toNat = 80 from rfl,
    Nat.mod_eq_of_lt (by omega)]

private theorem trunc_d_byte (v : Val) (j : Nat) (hj : j < 4) :
    (((Value.trunc .d v) >>> (8 * j)).setWidth 8) = ((v >>> (8 * j)).setWidth 8) := by
  ext k hk
  simp [Value.trunc, show 8 * j + k < 32 by omega]

private theorem u64At_toNat_byte (m : Lantern.Reference.Memory) (ep : Nat) (j : Nat) (hj : j < 8) :
    (((BitVec.ofNat 64 (u64At m ep)) >>> (8 * j)).setWidth 8) =
      BitVec.ofNat 8 (byteAt m (ep + j)).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Lantern.Reference.GetRandaoMix.u64At_lt m ep),
    BitVec.toNat_ofNat]
  have hpow : 2 ^ 8 = 256 := by decide
  have hbyte : ∀ (w b i : Nat), i < w → (readLE m b w >>> (8 * i)) % 256 = (byteAt m (b + i)).toNat := by
    intro w
    induction w with
    | zero => intro b i hi; omega
    | succ w ih =>
      intro b i hi
      cases i with
      | zero =>
        simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero, readLE]
        have hba : (byteAt m b).toNat < 256 := (byteAt m b).toBitVec.isLt
        rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hba]
      | succ i =>
        rw [readLE, show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add]
        have hsh8 : ((byteAt m b).toNat + 256 * readLE m (b + 1) w) >>> 8 = readLE m (b + 1) w := by
          rw [Nat.shiftRight_eq_div_pow, hpow]
          have hba : (byteAt m b).toNat < 256 := (byteAt m b).toBitVec.isLt
          omega
        rw [hsh8, ih (b + 1) i (by omega), show b + 1 + i = b + (i + 1) by omega]
  unfold u64At
  have h256 : (2 ^ 8 : Nat) = 256 := by decide
  rw [hbyte 8 ep j hj, h256]
  exact (Nat.mod_eq_of_lt (UInt8.toNat_lt _)).symm

private def runFinalCpu (s : Cpu) : List Instr → Cpu
  | [] => s
  | i :: rest => runFinalCpu (X86.step i s) rest

private theorem observe_append (s : Cpu) (l1 l2 : List Instr) :
    observe s (l1 ++ l2) = observe s l1 ++ observe (runFinalCpu s l1) l2 := by
  induction l1 generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, observe, runFinalCpu]
    rw [ih (X86.step i s)]

private theorem runFinalCpu_append (s : Cpu) (l1 l2 : List Instr) :
    runFinalCpu s (l1 ++ l2) = runFinalCpu (runFinalCpu s l1) l2 := by
  induction l1 generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [List.cons_append, runFinalCpu]; exact ih (X86.step i s)

private theorem fetchWithSha_none_of_caller74 (base : Val)
    (hfit : base.toNat + 1472 ≤ 2 ^ 64) {s : Cpu} (hrip : s.rip = base + 74#64) :
    fetchWithSha (fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto)
      (base + 192#64)) (base + 272#64) s = none := by
  have hb := base.isLt
  have hmem0 : (s.rip - base).toNat = 74 := by
    rw [hrip, BitVec.add_comm, BitVec.add_sub_cancel]; rfl
  have hnone2 : fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto) (base + 192#64) s = none := by
    unfold fetchAt; dsimp only
    cases hi : shaShortInstrAt dispCrypto (s.rip - (base + 192#64)).toNat with
    | none => rfl
    | some _ =>
      have hlt66 := shaShortInstrAt_lt hi
      have hs : s.rip.toNat < 2 ^ 64 := s.rip.isLt
      have h192 : (base + 192#64).toNat = base.toNat + 192 := by
        rw [BitVec.toNat_add, show (192#64 : Val).toNat = 192 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_sub] at hmem0
      rw [BitVec.toNat_sub, h192] at hlt66
      exfalso
      by_cases hle0 : base.toNat ≤ s.rip.toNat <;> by_cases hle2 : base.toNat + 192 ≤ s.rip.toNat
      · rw [show 2 ^ 64 - base.toNat + s.rip.toNat = 2 ^ 64 + (s.rip.toNat - base.toNat) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmem0
        rw [show 2 ^ 64 - (base.toNat + 192) + s.rip.toNat = 2 ^ 64 + (s.rip.toNat - (base.toNat + 192)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hlt66
        omega
      · rw [show 2 ^ 64 - base.toNat + s.rip.toNat = 2 ^ 64 + (s.rip.toNat - base.toNat) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmem0
        rw [Nat.mod_eq_of_lt (by omega)] at hlt66; omega
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmem0; omega
  have hnone3 : Crypto.X86_64.fetch (base + 272#64) s = none := by
    cases hfc : Crypto.X86_64.fetch (base + 272#64) s with
    | none => rfl
    | some _ =>
      exfalso
      obtain ⟨off, hpc, hoff⟩ := Crypto.X86_64.fetched_extent hfc
      have hcode : Crypto.X86_64.codeEnd < Crypto.X86_64.image.size := by decide +kernel
      have hsz : Crypto.X86_64.image.size = 1200 := shaImage_size
      have hoff_lt : off < 1200 := by omega
      have hadd : (base + 272#64 + BitVec.ofNat 64 off).toNat = base.toNat + 272 + off := by
        rw [BitVec.toNat_add, BitVec.toNat_add, show (272#64 : Val).toNat = 272 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      rw [hpc] at hmem0
      have hsub : (base + 272#64 + BitVec.ofNat 64 off - base).toNat = 272 + off := by
        rw [BitVec.add_assoc, BitVec.add_comm base _, BitVec.add_sub_cancel, BitVec.toNat_add,
          show (272#64 : Val).toNat = 272 from rfl, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  simp [fetchWithSha, hnone2, hnone3]

private theorem Run.closes_live_of_rip_ne_74 (callerBase : Val)
    (hcb : callerBase.toNat + 1472 ≤ 2 ^ 64)
    {s f : Cpu} {tr : List (Val × Instr)} {d : Nat}
    (hrun : Run (fetchWithSha (fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto)
      (callerBase + 192#64)) (callerBase + 272#64)) s tr f)
    (hcl : closes d tr = true)
    (hret : f.rip = callerBase + 74#64) : f.ms = none := by
  induction hrun generalizing d with
  | nil _ => simp [closes] at hcl
  | @step s i rest out live fetched hrest ih =>
    by_cases hr : isReturn i = true
    · cases d with
      | zero =>
        simp only [closes, hr, ↓reduceIte, List.isEmpty_iff] at hcl
        subst hcl
        cases hrest
        have hi : i.op = .ret := by
          unfold isReturn at hr
          cases hop : i.op <;> simp [hop] at hr
          rfl
        have hstop : s.stopped = false := by simp [Cpu.stopped, live]
        by_cases hcan : canonical (s.readMem Size.q (s.regs.get GPR.rsp)) = true
        · simp [X86.step, hstop, hi, Op.lockIllegal, hcan, Cpu.setReg, live]
        · exfalso
          have hrip_stay : (X86.step i s).rip = s.rip := by
            simp [X86.step, hstop, hi, Op.lockIllegal, hcan, Cpu.halt, live]
          rw [hrip_stay] at hret
          have hnone := fetchWithSha_none_of_caller74 callerBase hcb hret
          rw [hnone] at fetched
          cases fetched
      | succ d' =>
        simp only [closes, hr, ↓reduceIte] at hcl
        exact ih hcl hret
    · by_cases hc : isCall i = true
      · simp only [closes, hr, Bool.false_eq_true, ↓reduceIte, hc] at hcl
        exact ih hcl hret
      · simp only [closes, hr, Bool.false_eq_true, ↓reduceIte, hc] at hcl
        exact ih hcl hret

private theorem runFinalCpu_of_run {fetch : Cpu → Option Instr} {s f : Cpu}
    {tr : List (Val × Instr)} (hrun : Run fetch s tr f) :
    runFinalCpu s (tr.map Prod.snd) = f := by
  induction hrun with
  | nil => rfl
  | step _ _ _ ih => simp only [List.map_cons, runFinalCpu]; exact ih

private theorem foldl_max_le {α : Type} (g : α → Nat) (l : List α) (init B : Nat)
    (hinit : init ≤ B) (hl : ∀ x ∈ l, g x ≤ B) :
    l.foldl (fun acc x => max acc (g x)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact max_le hinit (hl hd (List.mem_cons_self ..))
    · intro x hx; exact hl x (List.mem_cons_of_mem _ hx)

private theorem foldl_max_ge {α : Type} (g : α → Nat) (l : List α) (init : Nat) :
    ∀ x ∈ l, g x ≤ l.foldl (fun acc y => max acc (g y)) init := by
  induction l generalizing init with
  | nil => intro x hx; cases hx
  | cons hd tl ih =>
    intro x hx
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | htl
    · have hmono : ∀ (ys : List α) (a0 : Nat), a0 ≤ ys.foldl (fun acc y => max acc (g y)) a0 := by
        intro ys
        induction ys with
        | nil => intro a0; exact le_refl a0
        | cons _ _ ihy => intro a0; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ihy _)
      exact le_trans (le_max_right _ _) (hmono tl _)
    · exact ih _ x htl

private theorem fnDataBytes_filter_stack_range (e : Env) (write : Bool) (base : Val) (n : Nat)
    (hstk : ∀ j < n, stack e (base + BitVec.ofNat 64 j)) :
    (DataAccess.addresses ⟨write, base, n⟩).filter
      (fun p => !decide (stack e p) && !decide (code e p)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  simp [hstk j hj]

private theorem calls_append (e : Env) (l1 l2 : List (Cpu × Instr)) :
    calls e (l1 ++ l2) = calls e l1 ++ calls e l2 := by
  unfold calls
  simp only [List.filterMap_append]

private theorem shiftedEpoch_congr (m1 m2 : Lantern.Reference.Memory) (a : Args)
    (hEpFit : Fits a.epoch 8)
    (hpub : ∀ p, spec.readable m1 a p → m1 p = m2 p) :
    u64At m1 a.epoch = u64At m2 a.epoch := by
  unfold u64At
  suffices ∀ w off, off + w ≤ 8 → readLE m1 (a.epoch + off) w = readLE m2 (a.epoch + off) w by
    simpa using this 8 0 (by omega)
  intro w
  induction w with
  | zero => intro _ _; rfl
  | succ w ih =>
    intro off hw; unfold readLE
    have hb : byteAt m1 (a.epoch + off) = byteAt m2 (a.epoch + off) := by
      unfold byteAt; apply congrArg UInt8.ofBitVec
      exact hpub (addr (a.epoch + off)) (Or.inr (Or.inl (by
        unfold Within; unfold Fits at hEpFit
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)))
    have htl : readLE m1 (a.epoch + off + 1) w = readLE m2 (a.epoch + off + 1) w := by
      rw [Nat.add_assoc]; exact ih (off + 1) (by omega)
    rw [hb, htl]

private theorem seedMsgBytes_congr (m1 m2 : Lantern.Reference.Memory) (a : Args)
    (hStateFit : Fits a.state (beaconStateMinBytes a.preset))
    (hEpFit : Fits a.epoch 8)
    (hDomFit : Fits a.domain_type 4)
    (hpub : ∀ p, spec.readable m1 a p → m1 p = m2 p) :
    seedMsgBytes m1 a = seedMsgBytes m2 a := by
  have hep_eq := shiftedEpoch_congr m1 m2 a hEpFit hpub
  have hdom : domainTypeAt m1 a.domain_type = domainTypeAt m2 a.domain_type := by
    unfold domainTypeAt; apply Vector.ext; intro i hi
    simp only [Vector.getElem_ofFn]; unfold byteAt; apply congrArg UInt8.ofBitVec
    exact hpub (addr (a.domain_type + i)) (Or.inr (Or.inr (by
      unfold Within; unfold Fits at hDomFit
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)))
  have hmix : seedMixAt m1 a = seedMixAt m2 a := by
    unfold seedMixAt; apply Vector.ext; intro i hi
    simp only [Vector.getElem_ofFn]; rw [← hep_eq]; unfold byteAt; apply congrArg UInt8.ofBitVec
    have hidx : shiftedEpoch a.preset (u64At m1 a.epoch) % epochsPerHistoricalVector a.preset <
        epochsPerHistoricalVector a.preset :=
      Nat.mod_lt _ (by cases a.preset <;> decide)
    have hrand := randao_fits a.preset
    exact hpub _ (Or.inl (by
      unfold Within; unfold Fits at hStateFit
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  simp [seedMsgBytes, hdom, hep_eq, hmix]

private theorem byteAt_eq_of_mem_read {m : Mem} {a : Nat} {b : UInt8}
    (h : m.read (addr a) = BitVec.ofNat 8 b.toNat) :
    byteAt m.read a = b := by
  unfold byteAt
  rw [h]
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp

private theorem rsp_sub_toNat (rsp : Val) (k : Nat)
    (hlo : 728 ≤ rsp.toNat) (hk : k ≤ 728) :
    (rsp - BitVec.ofNat 64 k).toNat = rsp.toNat - k := by
  have hk64 : k < 2 ^ 64 := by omega
  have hr : rsp.toNat < 2 ^ 64 := rsp.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  rw [show 2 ^ 64 - k + rsp.toNat = 2 ^ 64 + (rsp.toNat - k) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem rsp_sub_add_within_fits (rsp : Val) (a b len : Nat)
    (hlo : 728 ≤ rsp.toNat) (hhi : rsp.toNat + 8 ≤ 2 ^ 64)
    (ha : a ≤ 728) (hb : b ≤ a) (hlen : len ≤ a - b) :
    Fits (rsp - BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat len := by
  unfold Fits
  have ha_sub : (rsp - BitVec.ofNat 64 a).toNat = rsp.toNat - a := rsp_sub_toNat rsp a hlo ha
  have hb64 : b < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, ha_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64,
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem rsp_sub_sub_fits (rsp : Val) (a b len : Nat)
    (hlo : 728 ≤ rsp.toNat) (hhi : rsp.toNat + 8 ≤ 2 ^ 64)
    (hab : a + b ≤ 728) (hlen : len ≤ a + b) :
    Fits (rsp - BitVec.ofNat 64 a - BitVec.ofNat 64 b).toNat len := by
  have heq : rsp - BitVec.ofNat 64 a - BitVec.ofNat 64 b = rsp - BitVec.ofNat 64 (a + b) := by
    rw [BitVec.sub_sub, BitVec.ofNat_add]
  rw [heq]
  unfold Fits
  rw [rsp_sub_toNat rsp (a + b) hlo hab]
  omega

private theorem within_rsp_sub_add_in_stack80 (rsp p : Val) (a b len : Nat)
    (hlo : 728 ≤ rsp.toNat) (ha : a ≤ 80) (hb : b + len ≤ a)
    (hw : Within (rsp - BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat len p) :
    rsp.toNat - 80 ≤ p.toNat ∧ p.toNat < rsp.toNat + 8 := by
  have hr : rsp.toNat < 2 ^ 64 := rsp.isLt
  have ha_sub : (rsp - BitVec.ofNat 64 a).toNat = rsp.toNat - a := rsp_sub_toNat rsp a hlo (by omega)
  have hb64 : b < 2 ^ 64 := by omega
  have h3 : (rsp - BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat = rsp.toNat - a + b := by
    rw [BitVec.toNat_add, ha_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt (by omega)]
  unfold Within at hw
  rw [h3] at hw
  omega

private theorem within_rsp_sub_in_stack80 (rsp p : Val) (a len : Nat)
    (hlo : 728 ≤ rsp.toNat) (ha : a ≤ 80) (hlen : len ≤ a)
    (hw : Within (rsp - BitVec.ofNat 64 a).toNat len p) :
    rsp.toNat - 80 ≤ p.toNat ∧ p.toNat < rsp.toNat + 8 := by
  have h0 : rsp - BitVec.ofNat 64 a = rsp - BitVec.ofNat 64 a + BitVec.ofNat 64 0 := by
    simp [BitVec.add_zero]
  rw [h0] at hw
  exact within_rsp_sub_add_in_stack80 rsp p a 0 len hlo ha (by omega) hw

private theorem rsp_sub_add_eq (rsp : Val) (a b : Nat) (hb : b ≤ a) :
    rsp - BitVec.ofNat 64 a + BitVec.ofNat 64 b = rsp - BitVec.ofNat 64 (a - b) := by
  have heq : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hb]
  rw [heq, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem rsp_sub_sub_eq (rsp : Val) (a b : Nat) :
    rsp - BitVec.ofNat 64 a - BitVec.ofNat 64 b = rsp - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.sub_sub, BitVec.ofNat_add]

private theorem stk_use_sub (rsp : Val) (k : Nat) (hk : k + 8 ≤ 736) :
    (rsp + 8#64 - (rsp - BitVec.ofNat 64 k)).toNat ≤ 736 := by
  have heq : rsp + 8#64 - (rsp - BitVec.ofNat 64 k) = BitVec.ofNat 64 (k + 8) := by bv_omega
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem stk_use_zero (rsp : Val) :
    (rsp + 8#64 - rsp).toNat ≤ 736 := by
  have heq : rsp + 8#64 - rsp = 8#64 := by bv_omega
  rw [heq]; decide

private theorem stk_use_sub_add (rsp : Val) (a b : Nat) (hb : b ≤ a) (ha : a - b + 8 ≤ 736) :
    (rsp + 8#64 - (rsp - BitVec.ofNat 64 a + BitVec.ofNat 64 b)).toNat ≤ 736 := by
  rw [rsp_sub_add_eq rsp a b hb]
  exact stk_use_sub rsp (a - b) ha

private theorem bv_sub_in_656_bounds (rsp p : Val)
    (hlo : 728 ≤ rsp.toNat)
    (hp : (p - (rsp - 80#64 + 8#64 - 656#64)).toNat < 656) :
    rsp.toNat - 728 ≤ p.toNat ∧ p.toNat < rsp.toNat - 72 := by
  have heq : rsp - 80#64 + 8#64 - 656#64 = rsp - 728#64 := by bv_omega
  rw [heq, BitVec.toNat_sub, rsp_sub_toNat rsp 728 hlo (by decide)] at hp
  have hp_lt := p.isLt
  have hr := rsp.isLt
  by_cases hle : rsp.toNat - 728 ≤ p.toNat
  · rw [show 2 ^ 64 - (rsp.toNat - 728) + p.toNat = 2 ^ 64 + (p.toNat - (rsp.toNat - 728)) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hp
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hp
    omega

private theorem within_rsp_sub_add_to_bounds (rsp p : Val) (a b len : Nat)
    (hlo : 728 ≤ rsp.toNat) (ha : a ≤ 728) (hb : b ≤ a) (_hlen : len ≤ a - b)
    (hw : Within (rsp - BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat len p) :
    (rsp.toNat - a + b ≤ p.toNat ∧ p.toNat < rsp.toNat - a + b + len) := by
  have hr := rsp.isLt
  have h1 : (rsp - BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat = rsp.toNat - a + b := by
    rw [BitVec.toNat_add, rsp_sub_toNat rsp a hlo ha, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold Within at hw
  rw [h1] at hw
  exact hw

private theorem within_rsp_sub_to_bounds (rsp p : Val) (a len : Nat)
    (hlo : 728 ≤ rsp.toNat) (ha : a ≤ 728) (hlen : len ≤ a)
    (hw : Within (rsp - BitVec.ofNat 64 a).toNat len p) :
    rsp.toNat - a ≤ p.toNat ∧ p.toNat < rsp.toNat - a + len := by
  have hw' : Within (rsp - BitVec.ofNat 64 a + BitVec.ofNat 64 0).toNat len p := by
    simpa only [BitVec.add_zero] using hw
  simpa using within_rsp_sub_add_to_bounds rsp p a 0 len hlo ha (by omega) (by omega) hw'

private theorem fits_rsp_sub (rsp : Val) (k len : Nat)
    (hlo : 728 ≤ rsp.toNat) (hk : k ≤ 728) (hlen : len ≤ k) :
    Fits (rsp - BitVec.ofNat 64 k).toNat len := by
  unfold Fits
  have hr := rsp.isLt
  rw [rsp_sub_toNat rsp k hlo hk]
  omega

private theorem within_rsp_sub_not_mem (rsp q : Val) (off len : Nat)
    (hlo : 728 ≤ rsp.toNat) (hoff : off ≤ 80) (hle : len ≤ off)
    (hq : ∀ k < 80, q ≠ rsp - 80#64 + BitVec.ofNat 64 k)
    (hw : Within (rsp - BitVec.ofNat 64 off).toNat len q) : False := by
  have hr := rsp.isLt
  have h1 : (rsp - BitVec.ofNat 64 off).toNat = rsp.toNat - off := rsp_sub_toNat rsp off hlo (by omega)
  unfold Within at hw
  rw [h1] at hw
  let k := q.toNat - (rsp.toNat - 80)
  have hk : k < 80 := by omega
  apply hq k hk
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, rsp_sub_toNat rsp 80 hlo (by decide), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem not_within_sub_add_point (rsp : Val) (a1 b1 len1 a2 : Nat)
    (hlo : 728 ≤ rsp.toNat) (ha1 : a1 ≤ 728) (hb1 : b1 + len1 ≤ a1) (ha2 : a2 ≤ 728)
    (hdisj : a2 ≤ a1 - b1 - len1 ∨ (8 ≤ a2 ∧ a1 - b1 ≤ a2 - 8))
    (p : Val) (hp1 : rsp.toNat - a2 ≤ p.toNat) (hp2 : p.toNat < rsp.toNat - a2 + 8) :
    ¬Within (rsp - BitVec.ofNat 64 a1 + BitVec.ofNat 64 b1).toNat len1 p := by
  intro hw
  have hbd := within_rsp_sub_add_to_bounds rsp p a1 b1 len1 hlo ha1 (by omega) (by omega) hw
  omega

private theorem not_within_sub_16_j (rsp : Val) (a1 b1 len1 j : Nat)
    (hlo : 728 ≤ rsp.toNat) (ha1 : a1 ≤ 728) (hb1 : b1 + len1 ≤ a1)
    (hdisj : 16 ≤ a1 - b1 - len1 ∨ a1 - b1 + 8 ≤ 16) (hj : j < 8) :
    ¬Within (rsp - BitVec.ofNat 64 a1 + BitVec.ofNat 64 b1).toNat len1 (rsp - 16#64 + BitVec.ofNat 64 j) := by
  have hr := rsp.isLt
  have h16 : (rsp - 16#64 + BitVec.ofNat 64 j).toNat = rsp.toNat - 16 + j := by
    rw [BitVec.toNat_add, rsp_sub_toNat rsp 16 hlo (by decide), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hd : 16 ≤ a1 - b1 - len1 ∨ (8 ≤ 16 ∧ a1 - b1 ≤ 16 - 8) := by omega
  exact not_within_sub_add_point rsp a1 b1 len1 16 hlo ha1 hb1 (by decide) hd _
    (by rw [h16]; omega) (by rw [h16]; omega)

private theorem not_within_sub80_add16_j (rsp : Val) (j : Nat) (hj : j < 8)
    (hlo : 728 ≤ rsp.toNat) :
    ¬Within (rsp - 80#64).toNat 8 (rsp - 16#64 + BitVec.ofNat 64 j) := by
  have h := not_within_sub_16_j rsp 80 0 8 j hlo (by decide) (by decide) (by decide) hj
  simpa only [BitVec.add_zero] using h

private theorem not_within_sub72_add16_j (rsp : Val) (j : Nat) (hj : j < 8)
    (hlo : 728 ≤ rsp.toNat) :
    ¬Within (rsp - 72#64).toNat 4 (rsp - 16#64 + BitVec.ofNat 64 j) := by
  have h := not_within_sub_16_j rsp 72 0 4 j hlo (by decide) (by decide) (by decide) hj
  simpa only [BitVec.add_zero] using h

private theorem not_within_sub60_sub16 (rsp : Val) (j : Nat) (hj : j < 8)
    (hlo : 728 ≤ rsp.toNat) :
    ¬Within (rsp - 60#64).toNat 32 (rsp - 16#64 + BitVec.ofNat 64 j) := by
  have h := not_within_sub_16_j rsp 60 0 32 j hlo (by decide) (by decide) (by decide) hj
  simpa only [BitVec.add_zero] using h

private theorem not_within_shifted24 (rsp p : Val) (a1 b1 len1 : Nat)
    (hlo : 728 ≤ rsp.toNat) (ha1 : a1 ≤ 728) (hb1 : b1 + len1 ≤ a1)
    (hdisj : 24 ≤ a1 - b1 - len1 ∨ a1 - b1 + 8 ≤ 24)
    (hp : Within (rsp - 24#64).toNat 8 p) :
    ¬Within (rsp - BitVec.ofNat 64 a1 + BitVec.ofNat 64 b1).toNat len1 p := by
  unfold Within at hp
  rw [rsp_sub_toNat rsp 24 hlo (by decide)] at hp
  have hd : 24 ≤ a1 - b1 - len1 ∨ (8 ≤ 24 ∧ a1 - b1 ≤ 24 - 8) := by omega
  exact not_within_sub_add_point rsp a1 b1 len1 24 hlo ha1 hb1 (by decide) hd p hp.1 hp.2

private theorem not_within_sub80_shifted24 (rsp p : Val) (hlo : 728 ≤ rsp.toNat)
    (hp : Within (rsp - 24#64).toNat 8 p) :
    ¬Within (rsp - 80#64).toNat 8 p := by
  have h := not_within_shifted24 rsp p 80 0 8 hlo (by decide) (by decide) (by decide) hp
  simpa only [BitVec.add_zero] using h

private theorem not_within_sub72_shifted24 (rsp p : Val) (hlo : 728 ≤ rsp.toNat)
    (hp : Within (rsp - 24#64).toNat 8 p) :
    ¬Within (rsp - 72#64).toNat 4 p := by
  have h := not_within_shifted24 rsp p 72 0 4 hlo (by decide) (by decide) (by decide) hp
  simpa only [BitVec.add_zero] using h

private theorem sha_stack_use_diff (rsp x : Val) (hStkFits : 736 ≤ rsp.toNat + 8 ∧ rsp.toNat + 8 ≤ 2 ^ 64)
    (hx : (rsp - 80#64 + 8#64 - x).toNat ≤ 656) :
    (rsp + 8#64 - x).toNat ≤ 736 := by
  have h := stk_sub_diff_80 rsp x hStkFits hx
  omega


private theorem acc_i00 (s : Cpu) : fnAccessOf i00 s = [] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]
private theorem acc_i04 (s : Cpu) : fnAccessOf i04 s = [⟨false, s.regs.get .rsi, 8⟩] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset]
private theorem acc_i07 (pr : Preset) (s : Cpu) : fnAccessOf (i07 pr) s = [] := by
  cases pr <;> simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, i07]
private theorem acc_i0e (s : Cpu) : fnAccessOf i0e s = [] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]
private theorem acc_i11 (s : Cpu) : fnAccessOf i11 s = [] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses]
private theorem acc_i13 (s : Cpu) : fnAccessOf i13 s = [⟨true, s.regs.get .rsp + 0x30#64, 8⟩] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset]
private theorem acc_i18 (s : Cpu) : fnAccessOf i18 s = [⟨true, s.regs.get .rsp + 0x38#64, 8⟩] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset]
private theorem acc_i1d (s : Cpu) : fnAccessOf i1d s = [⟨false, s.regs.get .rdx, 4⟩] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset]
private theorem acc_i20 (s : Cpu) : fnAccessOf i20 s = [⟨true, s.regs.get .rsp, 4⟩] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset]
private theorem acc_i24 (s : Cpu) : fnAccessOf i24 s = [⟨true, s.regs.get .rsp + 4#64, 8⟩] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset]
private theorem acc_i29 (s : Cpu) : fnAccessOf i29 s = [] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses]
private theorem acc_i2e (s : Cpu) : fnAccessOf i2e s = [] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses]
private theorem acc_i33 (d : Val) (s : Cpu) :
    fnAccessOf (i33 d) s = [⟨true, s.regs.get .rsp - 8#64, 8⟩] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses, i33]
private theorem acc_i38 (s : Cpu) : fnAccessOf i38 s = [] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]
private theorem acc_i3b (s : Cpu) : fnAccessOf i3b s = [] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]
private theorem acc_i40 (s : Cpu) : fnAccessOf i40 s = [⟨false, s.regs.get .rsp + 0x38#64, 8⟩] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset]
private theorem acc_i45 (d : Val) (s : Cpu) :
    fnAccessOf (i45 d) s = [⟨true, s.regs.get .rsp - 8#64, 8⟩] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses, i45]
private theorem acc_i4a (s : Cpu) : fnAccessOf i4a s = [] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]
private theorem acc_i4e (s : Cpu) : fnAccessOf i4e s = [⟨false, s.regs.get .rsp, 8⟩] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses]
private theorem acc_i4f (s : Cpu) : fnAccessOf i4f s = [] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]
private theorem acc_i54 (s : Cpu) : fnAccessOf i54 s = [] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]
private theorem acc_i58 (s : Cpu) : fnAccessOf i58 s = [⟨false, s.regs.get .rsp, 8⟩] := by
  simp [fnAccessOf, fnDataAccesses, dataAccesses]

private theorem callName_eq_none_of_isCall_false (e : Env) (s : Cpu) (i : Instr)
    (h : isCall i = false) : callName e s i = none := by
  unfold isCall at h
  split at h
  · simp at h
  · rename_i hne
    unfold callName
    split <;> first | exact False.elim (hne _ (by assumption)) | rfl

private theorem eval_ok_pre_sha (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : HasCalleePreset e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 736)
    (hNoOv : u64At m a.epoch + seedLookaheadOffset a.preset < 2 ^ 64) :
    ∃ (sPre : Cpu) (preMidTr : List (Val × Instr)),
      Run e.fetch e.cpu preMidTr sPre ∧
      (∀ trSha postTr : List (Val × Instr),
        closes 0 trSha = true → closes 0 postTr = true →
        closes 0 (preMidTr ++ trSha ++ postTr) = true) ∧
      runFinalCpu e.cpu (preMidTr.map Prod.snd) = sPre ∧
      calls e (observe e.cpu (preMidTr.map Prod.snd)) = ["lantern_get_randao_mix", "lantern_sha256_short"] ∧
      preMidTr.length = 27 ∧
      fnDataBytes e false (observe e.cpu (preMidTr.map Prod.snd)) =
        ((List.map (fun j => addr a.epoch + BitVec.ofNat 64 j) (List.range 8)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ++
        (List.map (fun j => addr a.domain_type + BitVec.ofNat 64 j) (List.range 4)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ++
        (List.map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + j))
          (List.range 16)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ++
        (List.map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + 16 + j))
          (List.range 16)).filter
          (fun p => !decide (stack e p) && !decide (code e p))) ∧
      fnDataBytes e true (observe e.cpu (preMidTr.map Prod.snd)) = [] ∧
      (∀ x ∈ observe e.cpu (preMidTr.map Prod.snd),
        (e.cpu.regs.get .rsp + 8#64 - x.1.regs.get .rsp).toNat ≤ 736) ∧
      sPre.ms = none ∧
      bytesLoaded (shaShortBytes dispCrypto) (e.base + 192#64) sPre.mem ∧
      Crypto.X86_64.ImageLoaded (e.base + 272#64) sPre.mem ∧
      sPre.rip = e.base + 192#64 ∧
      sPre.regs.get .rsp = e.cpu.regs.get .rsp - 80#64 ∧
      sPre.flags.df = false ∧
      sPre.mem.readSize .q (sPre.regs.get .rsp) = e.base + 74#64 ∧
      canonical (e.base + 74#64) = true ∧
      (∀ p, ¬stack e p → sPre.mem.read p = m p) ∧
      (∀ j < 8, sPre.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
        e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j)) ∧
      bytesAt sPre.mem.read (e.cpu.regs.get .rsp - 72#64).toNat 44 = seedMsgBytes m a ∧
      (∀ g ∈ sysvArgRegs,
        sPre.regs.get g =
          if g = .rdi then BitVec.ofNat 64 (e.cpu.regs.get .rsp - 72#64).toNat
          else if g = .rsi then 44#64
          else if g = .rdx then BitVec.ofNat 64 a.out
          else if g = .rcx then
            BitVec.ofNat 64 (32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset))
          else if g = .r8 then
            BitVec.ofNat 64 (u64At m a.epoch + seedLookaheadOffset a.preset)
          else BitVec.ofNat 64 (readLE m a.domain_type 4)) ∧
      (∀ g ∈ sysvCalleeSaved, sPre.regs.get g = e.cpu.regs.get g) := by
  rcases hent with ⟨hStateAlign, hStateFit, hEpAlign, hEpFit, hDomAlign, hDomFit,
    hOutAlign, hOutFit, hOutApartState, hOutApartEp, hOutApartDom, hOvSplit⟩
  rcases hfix with ⟨htextSize, hentryOff, hvalid, hbaseFit, hcan1, hcan2, hcan3,
    hcanShaReg, hname1, hname2, hname3, hfetchEq, hloadedEq⟩
  have hload0 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base e.cpu.mem ∧
      bytesLoaded (mixBytes a.preset) (e.base + 128#64) e.cpu.mem ∧
      bytesLoaded (shaShortBytes dispCrypto) (e.base + 192#64) e.cpu.mem ∧
      Crypto.X86_64.ImageLoaded (e.base + 272#64) e.cpu.mem := by
    have := hadm.loaded; rw [hloadedEq] at this; exact this
  rcases hload0 with ⟨hLoadCaller0, hLoadMix0, hLoadSha0, hLoadCrypto0⟩
  have hLive0 : e.cpu.ms = none := hadm.live
  have hRip0 : e.cpu.rip = e.base := by
    have := hadm.pc; rw [hentryOff] at this; simpa using this
  have hDf0 : e.cpu.flags.df = false := hadm.direction
  have hStkFits : 736 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧
      (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
    have := hadm.stackFits; rw [hbound] at this; exact this
  have hRspLo : 728 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  have hRspHi : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hStkFits.2
  have hRspFit : Fits (e.cpu.regs.get .rsp).toNat 8 := by unfold Fits; omega
  have hRetCan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true :=
    hadm.returnCanonical
  have hMem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hArgLen : (argsList a).length = 4 := rfl
  have hArgRdi : e.cpu.regs.get .rdi = BitVec.ofNat 64 a.state := by
    simpa [argsList, GetSeed.argsList, sysvArgRegs] using hadm.argValues 0 (by simp [argsList, GetSeed.argsList])
  have hArgRsi : e.cpu.regs.get .rsi = BitVec.ofNat 64 a.epoch := by
    simpa [argsList, GetSeed.argsList, sysvArgRegs] using hadm.argValues 1 (by simp [argsList, GetSeed.argsList])
  have hArgRdx : e.cpu.regs.get .rdx = BitVec.ofNat 64 a.domain_type := by
    simpa [argsList, GetSeed.argsList, sysvArgRegs] using hadm.argValues 2 (by simp [argsList, GetSeed.argsList])
  have hArgRcx : e.cpu.regs.get .rcx = BitVec.ofNat 64 a.out := by
    simpa [argsList, GetSeed.argsList, sysvArgRegs] using hadm.argValues 3 (by simp [argsList, GetSeed.argsList])
  have hFetchCaller : ∀ (s : Cpu) (off : Nat) (i : Instr),
      bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s.mem →
      s.rip = e.base + BitVec.ofNat 64 off →
      instrAt a.preset dispMix dispSha off = some i →
      off + i.len ≤ 89 →
      e.fetch s = some i := by
    intro s off i hl hr hi hlt
    rw [hfetchEq]
    apply fetchAt_caller_agree e.base a.preset hbaseFit
    exact fetchAt_of_loaded (linkedBytes a.preset dispMix dispSha) (instrAt a.preset dispMix dispSha)
      e.base s off i hl hr hi (by rw [linkedBytes_size]; exact hlt) (by omega)
  have hStack_in : ∀ p,
      (e.cpu.regs.get .rsp).toNat - 80 ≤ p.toNat →
      p.toNat < (e.cpu.regs.get .rsp).toNat + 8 →
      stack e p := by
    intro p hp_lo hp_hi
    show (p - (e.cpu.regs.get .rsp + 8#64 - BitVec.ofNat 64 e.bound)).toNat < e.bound
    rw [hbound]
    exact bv_stk_lt728_nat (e.cpu.regs.get .rsp) p hRspLo (by omega) hp_hi
  have hStack_rsp0 : ∀ j < 8, stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj
    have hr := (e.cpu.regs.get .rsp).isLt
    have hj_add : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    apply hStack_in <;> rw [hj_add] <;> omega
  have hCodeOfStk : ∀ p, stack e p → ¬((p - e.base).toNat < 89) := fun p hstk hp =>
    (hadm.stackApart p hstk).1 (by show (p - e.base).toNat < e.textSize; rw [htextSize]; omega)

  -- Common steps 0..4
  have hf0 : e.fetch e.cpu = some i00 :=
    hFetchCaller e.cpu 0 i00 hLoadCaller0 (by rw [hRip0]; simp) rfl (by decide)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i00 e.cpu := ⟨_, rfl⟩
  have ⟨hLive1, hMem1, hRip1, hDf1, hRsp1, hRegs1⟩ := step_i00 e.cpu hLive0
  rw [← hs1_raw] at hLive1 hMem1 hRip1 hDf1 hRsp1 hRegs1
  have hLoadCaller1 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s1.mem := by
    rw [hMem1]; exact hLoadCaller0
  have hf1 : e.fetch s1 = some i04 :=
    hFetchCaller s1 4 i04 hLoadCaller1 (by rw [hRip1, hRip0]) rfl (by decide)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i04 s1 := ⟨_, rfl⟩
  have ⟨hLive2, hMem2, hRip2, hDf2, hRax2, hRegs2⟩ := step_i04 s1 hLive1
  rw [← hs2_raw] at hLive2 hMem2 hRip2 hDf2 hRax2 hRegs2
  have hLoadCaller2 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s2.mem := by
    rw [hMem2]; exact hLoadCaller1
  have hf2 : e.fetch s2 = some (i07 a.preset) :=
    hFetchCaller s2 7 (i07 a.preset) hLoadCaller2 (by rw [hRip2, hRip1, hRip0, BitVec.add_assoc]; rfl)
      rfl (by cases a.preset <;> decide)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step (i07 a.preset) s2 := ⟨_, rfl⟩
  have ⟨hLive3, hMem3, hRip3, hDf3, hR8_3, hRegs3⟩ := step_i07 a.preset s2 hLive2
  rw [← hs3_raw] at hLive3 hMem3 hRip3 hDf3 hR8_3 hRegs3
  have hLoadCaller3 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s3.mem := by
    rw [hMem3]; exact hLoadCaller2
  have hf3 : e.fetch s3 = some i0e :=
    hFetchCaller s3 14 i0e hLoadCaller3 (by rw [hRip3, hRip2, hRip1, hRip0, BitVec.add_assoc, BitVec.add_assoc]; cases a.preset <;> rfl)
      rfl (by decide)
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i0e s3 := ⟨_, rfl⟩
  have ⟨hLive4, hMem4, hRip4, hDf4, hCf4, hR8_4, hRegs4⟩ := step_i0e s3 hLive3
  rw [← hs4_raw] at hLive4 hMem4 hRip4 hDf4 hCf4 hR8_4 hRegs4
  have hLoadCaller4 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s4.mem := by
    rw [hMem4]; exact hLoadCaller3

  have hRsi1 : s1.regs.get .rsi = addr a.epoch := by
    rw [hRegs1 _ (by decide), hArgRsi]
  have hRax3 : s3.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hRegs3 _ (by decide), hRax2, hMem1, hRsi1]
    apply BitVec.eq_of_toNat_eq
    rw [readSize_q_u64At e.cpu.mem m a.epoch hMem0 hEpFit, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Lantern.Reference.GetRandaoMix.u64At_lt m a.epoch)]
  have hR8_3_eq : s3.regs.get .r8 = BitVec.ofNat 64 (seedLookaheadOffset a.preset) := hR8_3
  have hSeedOff_lt : seedLookaheadOffset a.preset < 2 ^ 64 := by
    cases a.preset <;> decide
  have hCf4_eq : s4.flags.cf =
      decide (2 ^ 64 ≤ u64At m a.epoch + seedLookaheadOffset a.preset) := by
    rw [hCf4, hR8_3_eq, hRax3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hSeedOff_lt,
      Nat.mod_eq_of_lt (Lantern.Reference.GetRandaoMix.u64At_lt m a.epoch),
      Nat.add_comm]
  have hRip4_eq : s4.rip = e.base + 17#64 := by
    rw [hRip4, hRip3, hRip2, hRip1, hRip0, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; cases a.preset <;> rfl
  have hCanJcc : canonical (s4.rip + 2#64 + 0x3c#64) = true := by
    rw [hRip4_eq]
    have h79 : (e.base + 17#64 + 2#64 + 0x3c#64) = e.base + 79#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [h79]
    exact (hLoadCaller4.2 ⟨79, by rw [linkedBytes_size]; decide⟩).1

  have hf4 : e.fetch s4 = some i11 :=
    hFetchCaller s4 17 i11 hLoadCaller4 hRip4_eq rfl (by decide)
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i11 s4 := ⟨_, rfl⟩
  have ⟨hLive5, hMem5, hRip5, hDf5, hRegs5⟩ := step_i11 s4 hLive4 hCanJcc
  rw [← hs5_raw] at hLive5 hMem5 hRip5 hDf5 hRegs5
  have hLoadCaller5 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s5.mem := by
    rw [hMem5]; exact hLoadCaller4
  have hRsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp - 72#64 := by
    rw [hRegs5, hRegs4 _ (by decide), hRegs3 _ (by decide), hRegs2 _ (by decide), hRsp1]
  have hMem5_eq : s5.mem = e.cpu.mem := by
    rw [hMem5, hMem4, hMem3, hMem2, hMem1]
  have hDf5_eq : s5.flags.df = false := by
    rw [hDf5, hDf4, hDf3, hDf2, hDf1, hDf0]

  -- Helper for `calleeSaved` preservation across s0..s5
  have hSaved5 : ∀ g, g ∈ sysvCalleeSaved → s5.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r8 := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
    rw [hRegs5, hRegs4 g hne.2.2, hRegs3 g hne.2.2, hRegs2 g hne.2.1, hRegs1 g hne.1]

  have hNoOvV : u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64 := by
    rcases hOvSplit with h | h
    · exact h
    · omega
  have hCf4_false : s4.flags.cf = false := by
    rw [hCf4_eq]; exact decide_eq_false (by omega)
  have hRip5_eq : s5.rip = e.base + 19#64 := by
    rw [hRip5, hCf4_false]; simp [hRip4_eq, BitVec.add_assoc]
  have hR8_5 : s5.regs.get .r8 = BitVec.ofNat 64 (u64At m a.epoch + seedLookaheadOffset a.preset) := by
    rw [hRegs5, hR8_4, hR8_3_eq, hRax3, Nat.add_comm, ← BitVec.ofNat_add]
  have hRax5 : s5.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hRegs5, hRegs4 _ (by decide), hRax3]
  have hRdi5 : s5.regs.get .rdi = addr a.state := by
    rw [hRegs5, hRegs4 _ (by decide), hRegs3 _ (by decide), hRegs2 _ (by decide),
      hRegs1 _ (by decide), hArgRdi]
  have hRdx5 : s5.regs.get .rdx = addr a.domain_type := by
    rw [hRegs5, hRegs4 _ (by decide), hRegs3 _ (by decide), hRegs2 _ (by decide),
      hRegs1 _ (by decide), hArgRdx]
  have hRcx5 : s5.regs.get .rcx = addr a.out := by
    rw [hRegs5, hRegs4 _ (by decide), hRegs3 _ (by decide), hRegs2 _ (by decide),
      hRegs1 _ (by decide), hArgRcx]

  -- Step 5: i13 (`mov %r8, 0x30(%rsp)`)
  have hf5 : e.fetch s5 = some i13 :=
    hFetchCaller s5 19 i13 hLoadCaller5 hRip5_eq rfl (by decide)
  obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i13 s5 := ⟨_, rfl⟩
  have ⟨hLive6, hMem6, hRip6, hDf6, hRegs6⟩ := step_i13 s5 hLive5
  rw [← hs6_raw] at hLive6 hMem6 hRip6 hDf6 hRegs6
  have hRip6_eq : s6.rip = e.base + 24#64 := by
    rw [hRip6, hRip5_eq, BitVec.add_assoc]; rfl
  have hLoadCaller6 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s6.mem := by
    rw [hMem6]; apply bytesLoaded_preserved _ hLoadCaller5
    intro p hp
    rw [hRsp5]
    apply writeN_read_at_of_within (rsp_sub_add_within_fits _ 72 48 8 hRspLo hRspHi (by decide) (by decide) (by decide))
    intro hw; have hb := within_rsp_sub_add_in_stack80 _ p 72 48 8 hRspLo (by decide) (by decide) hw
    exact hCodeOfStk p (hStack_in p hb.1 hb.2) (by rw [linkedBytes_size] at hp; exact hp)

  -- Step 6: i18 (`mov %rcx, 0x38(%rsp)`)
  have hf6 : e.fetch s6 = some i18 :=
    hFetchCaller s6 24 i18 hLoadCaller6 hRip6_eq rfl (by decide)
  obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i18 s6 := ⟨_, rfl⟩
  have ⟨hLive7, hMem7, hRip7, hDf7, hRegs7⟩ := step_i18 s6 hLive6
  rw [← hs7_raw] at hLive7 hMem7 hRip7 hDf7 hRegs7
  have hRip7_eq : s7.rip = e.base + 29#64 := by
    rw [hRip7, hRip6_eq, BitVec.add_assoc]; rfl
  have hLoadCaller7 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s7.mem := by
    rw [hMem7]; apply bytesLoaded_preserved _ hLoadCaller6
    intro p hp
    rw [hRegs6, hRsp5]
    apply writeN_read_at_of_within (rsp_sub_add_within_fits _ 72 56 8 hRspLo hRspHi (by decide) (by decide) (by decide))
    intro hw; have hb := within_rsp_sub_add_in_stack80 _ p 72 56 8 hRspLo (by decide) (by decide) hw
    exact hCodeOfStk p (hStack_in p hb.1 hb.2) (by rw [linkedBytes_size] at hp; exact hp)

  -- Step 7: i1d (`mov (%rdx), %r9d`)
  have hf7 : e.fetch s7 = some i1d :=
    hFetchCaller s7 29 i1d hLoadCaller7 hRip7_eq rfl (by decide)
  obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i1d s7 := ⟨_, rfl⟩
  have ⟨hLive8, hMem8, hRip8, hDf8, hR9_8, hRegs8⟩ := step_i1d s7 hLive7
  rw [← hs8_raw] at hLive8 hMem8 hRip8 hDf8 hR9_8 hRegs8
  have hRip8_eq : s8.rip = e.base + 32#64 := by
    rw [hRip8, hRip7_eq, BitVec.add_assoc]; rfl
  have hLoadCaller8 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s8.mem := by
    rw [hMem8]; exact hLoadCaller7

  -- Step 8: i20 (`mov %r9d, (%rsp)`)
  have hf8 : e.fetch s8 = some i20 :=
    hFetchCaller s8 32 i20 hLoadCaller8 hRip8_eq rfl (by decide)
  obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i20 s8 := ⟨_, rfl⟩
  have ⟨hLive9, hMem9, hRip9, hDf9, hRegs9⟩ := step_i20 s8 hLive8
  rw [← hs9_raw] at hLive9 hMem9 hRip9 hDf9 hRegs9
  have hRip9_eq : s9.rip = e.base + 36#64 := by
    rw [hRip9, hRip8_eq, BitVec.add_assoc]; rfl
  have hLoadCaller9 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s9.mem := by
    rw [hMem9]; apply bytesLoaded_preserved _ hLoadCaller8
    intro p hp
    rw [hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]
    apply writeN_read_at_of_within (by simpa using rsp_sub_add_within_fits _ 72 0 4 hRspLo hRspHi (by decide) (by decide) (by decide))
    intro hw
    have hb := within_rsp_sub_add_in_stack80 _ p 72 0 4 hRspLo (by decide) (by decide) (by simpa using hw)
    exact hCodeOfStk p (hStack_in p hb.1 hb.2) (by rw [linkedBytes_size] at hp; exact hp)

  -- Step 9: i24 (`mov %rax, 4(%rsp)`)
  have hf9 : e.fetch s9 = some i24 :=
    hFetchCaller s9 36 i24 hLoadCaller9 hRip9_eq rfl (by decide)
  obtain ⟨s10, hs10_raw⟩ : ∃ s10, s10 = X86.step i24 s9 := ⟨_, rfl⟩
  have ⟨hLive10, hMem10, hRip10, hDf10, hRegs10⟩ := step_i24 s9 hLive9
  rw [← hs10_raw] at hLive10 hMem10 hRip10 hDf10 hRegs10
  have hRip10_eq : s10.rip = e.base + 41#64 := by
    rw [hRip10, hRip9_eq, BitVec.add_assoc]; rfl
  have hLoadCaller10 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s10.mem := by
    rw [hMem10]; apply bytesLoaded_preserved _ hLoadCaller9
    intro p hp
    rw [hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]
    apply writeN_read_at_of_within (rsp_sub_add_within_fits _ 72 4 8 hRspLo hRspHi (by decide) (by decide) (by decide))
    intro hw; have hb := within_rsp_sub_add_in_stack80 _ p 72 4 8 hRspLo (by decide) (by decide) hw
    exact hCodeOfStk p (hStack_in p hb.1 hb.2) (by rw [linkedBytes_size] at hp; exact hp)

  -- Step 10: i29 (`lea 0x30(%rsp), %rsi`)
  have hf10 : e.fetch s10 = some i29 :=
    hFetchCaller s10 41 i29 hLoadCaller10 hRip10_eq rfl (by decide)
  obtain ⟨s11, hs11_raw⟩ : ∃ s11, s11 = X86.step i29 s10 := ⟨_, rfl⟩
  have ⟨hLive11, hMem11, hRip11, hDf11, hRsi11, hRegs11⟩ := step_i29 s10 hLive10
  rw [← hs11_raw] at hLive11 hMem11 hRip11 hDf11 hRsi11 hRegs11
  have hRip11_eq : s11.rip = e.base + 46#64 := by
    rw [hRip11, hRip10_eq, BitVec.add_assoc]; rfl
  have hLoadCaller11 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s11.mem := by
    rw [hMem11]; exact hLoadCaller10

  -- Step 11: i2e (`lea 0xc(%rsp), %rdx`)
  have hf11 : e.fetch s11 = some i2e :=
    hFetchCaller s11 46 i2e hLoadCaller11 hRip11_eq rfl (by decide)
  obtain ⟨s12, hs12_raw⟩ : ∃ s12, s12 = X86.step i2e s11 := ⟨_, rfl⟩
  have ⟨hLive12, hMem12, hRip12, hDf12, hRdx12, hRegs12⟩ := step_i2e s11 hLive11
  rw [← hs12_raw] at hLive12 hMem12 hRip12 hDf12 hRdx12 hRegs12
  have hLoadCaller12 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s12.mem := by
    rw [hMem12]; exact hLoadCaller11

  -- Step 12: i33 (`call lantern_get_randao_mix`)
  have hRip12_eq : s12.rip = e.base + 51#64 := by
    rw [hRip12, hRip11_eq, BitVec.add_assoc]; rfl
  have hCallMixTarget : s12.rip + 5#64 + dispMix = e.base + 128#64 := by
    rw [hRip12_eq]; dsimp only [dispMix]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hf12 : e.fetch s12 = some (i33 dispMix) :=
    hFetchCaller s12 51 (i33 dispMix) hLoadCaller12 hRip12_eq rfl (by decide)
  obtain ⟨s13, hs13_raw⟩ : ∃ s13, s13 = X86.step (i33 dispMix) s12 := ⟨_, rfl⟩
  have ⟨hLive13, hMem13, hRip13, hDf13, hRsp13, hRegs13⟩ :=
    step_call dispMix s12 hLive12 (by rw [hCallMixTarget]; exact hcan1)
  have hs13_step : X86.step { op := .call (.rel dispMix), len := 5 } s12 = s13 := hs13_raw.symm
  rw [hs13_step] at hLive13 hMem13 hRip13 hDf13 hRsp13 hRegs13

  have hRsp12 : s12.regs.get .rsp = e.cpu.regs.get .rsp - 72#64 := by
    rw [hRegs12 _ (by decide), hRegs11 _ (by decide), hRegs10, hRegs9, hRegs8 _ (by decide),
      hRegs7, hRegs6, hRsp5]
  have hRsp13_eq : s13.regs.get .rsp = e.cpu.regs.get .rsp - 80#64 := by
    rw [hRsp13, hRsp12, rsp_sub_sub_eq]
  have hRip13_eq : s13.rip = e.base + 128#64 := by
    rw [hRip13, hCallMixTarget]

  -- Memory outside stack `[rsp-80, rsp-8)` preserved up to s13
  have hMem13_outside_stack : ∀ p, ¬stack e p → s13.mem.read p = m p := by
    intro p hns
    have hfit13 : Fits (s12.regs.get .rsp - 8#64).toNat 8 := by
      rw [hRsp12, rsp_sub_sub_eq]
      unfold Fits; rw [rsp_sub_toNat _ 80 hRspLo (by decide)]; omega
    have hfit10 : Fits (s9.regs.get .rsp + 4#64).toNat 8 := by
      rw [hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]
      exact rsp_sub_add_within_fits _ 72 4 8 hRspLo hRspHi (by decide) (by decide) (by decide)
    have hfit9 : Fits (s8.regs.get .rsp).toNat 4 := by
      rw [hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]
      simpa using rsp_sub_add_within_fits _ 72 0 4 hRspLo hRspHi (by decide) (by decide) (by decide)
    have hfit7 : Fits (s6.regs.get .rsp + 0x38#64).toNat 8 := by
      rw [hRegs6, hRsp5]
      exact rsp_sub_add_within_fits _ 72 56 8 hRspLo hRspHi (by decide) (by decide) (by decide)
    have hfit6 : Fits (s5.regs.get .rsp + 0x30#64).toNat 8 := by
      rw [hRsp5]
      exact rsp_sub_add_within_fits _ 72 48 8 hRspLo hRspHi (by decide) (by decide) (by decide)
    rw [hMem13, writeN_read_at_of_within hfit13 (fun hw => by
      rw [hRsp12, rsp_sub_sub_eq] at hw
      have hb := within_rsp_sub_in_stack80 _ p 80 8 hRspLo (by decide) (by decide) hw
      exact hns (hStack_in p hb.1 hb.2))]
    rw [hMem12, hMem11, hMem10, writeN_read_at_of_within hfit10 (fun hw => by
      rw [hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5] at hw
      have hb := within_rsp_sub_add_in_stack80 _ p 72 4 8 hRspLo (by decide) (by decide) hw
      exact hns (hStack_in p hb.1 hb.2))]
    rw [hMem9, writeN_read_at_of_within hfit9 (fun hw => by
      rw [hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5] at hw
      have hb := within_rsp_sub_add_in_stack80 _ p 72 0 4 hRspLo (by decide) (by decide) (by simpa using hw)
      exact hns (hStack_in p hb.1 hb.2))]
    rw [hMem8, hMem7, writeN_read_at_of_within hfit7 (fun hw => by
      rw [hRegs6, hRsp5] at hw
      have hb := within_rsp_sub_add_in_stack80 _ p 72 56 8 hRspLo (by decide) (by decide) hw
      exact hns (hStack_in p hb.1 hb.2))]
    rw [hMem6, writeN_read_at_of_within hfit6 (fun hw => by
      rw [hRsp5] at hw
      have hb := within_rsp_sub_add_in_stack80 _ p 72 48 8 hRspLo (by decide) (by decide) hw
      exact hns (hStack_in p hb.1 hb.2))]
    rw [hMem5_eq, hMem0]

  have hNotStk_mix : ∀ p, (p - (e.base + 128#64)).toNat < (mixBytes a.preset).size → ¬stack e p := by
    intro p hp hstk
    have hm_le : (mixBytes a.preset).size ≤ 43 := by cases a.preset <;> decide
    have hp43 : (p - (e.base + 128#64)).toNat < 43 := Nat.lt_of_lt_of_le hp hm_le
    have hcd : code e p := by
      show (p - e.base).toNat < e.textSize; rw [htextSize]
      have hb := e.base.isLt; have hp_lt := p.isLt
      have h128 : (e.base + 128#64).toNat = e.base.toNat + 128 := by
        rw [BitVec.toNat_add, show (128#64 : Val).toNat = 128 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_sub, h128] at hp43; rw [BitVec.toNat_sub]
      by_cases hle : e.base.toNat + 128 ≤ p.toNat
      · rw [show 2 ^ 64 - (e.base.toNat + 128) + p.toNat = 2 ^ 64 + (p.toNat - (e.base.toNat + 128)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hp43
        rw [show 2 ^ 64 - e.base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e.base.toNat) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hp43
        omega
    exact (hadm.stackApart p hstk).1 hcd

  have hLoadMix13 : bytesLoaded (mixBytes a.preset) (e.base + 128#64) s13.mem :=
    bytesLoaded_preserved (fun p hp => (hMem13_outside_stack p (hNotStk_mix p hp)).trans (hMem0 p).symm) hLoadMix0
  have hLoadCaller13 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s13.mem :=
    bytesLoaded_preserved (fun p hp => (hMem13_outside_stack p (fun hstk => hCodeOfStk p hstk (by rw [linkedBytes_size] at hp; exact hp))).trans (hMem0 p).symm) hLoadCaller0

  -- Step 13..22: `lantern_get_randao_mix` via `step_mix_call`
  let shiftedEpNat := (e.cpu.regs.get .rsp - 24#64).toNat
  let scratchOutNat := (e.cpu.regs.get .rsp - 60#64).toNat
  have hShiftedEp_eq : e.cpu.regs.get .rsp - 24#64 = addr shiftedEpNat := by
    apply BitVec.eq_of_toNat_eq; simp [addr, shiftedEpNat]
  have hScratchOut_eq : e.cpu.regs.get .rsp - 60#64 = addr scratchOutNat := by
    apply BitVec.eq_of_toNat_eq; simp [addr, scratchOutNat]
  have hShiftedEp_fit : Fits shiftedEpNat 8 := by
    unfold Fits shiftedEpNat; rw [rsp_sub_toNat _ 24 hRspLo (by decide)]; omega
  have hScratchOut_fit : Fits scratchOutNat 32 := by
    unfold Fits scratchOutNat; rw [rsp_sub_toNat _ 60 hRspLo (by decide)]; omega
  have hRdi13 : s13.regs.get .rdi = addr a.state := by
    rw [hRegs13 _ (by decide), hRegs12 _ (by decide), hRegs11 _ (by decide),
      hRegs10, hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRdi5]
  have hRsi13 : s13.regs.get .rsi = addr shiftedEpNat := by
    rw [hRegs13 _ (by decide), hRegs12 _ (by decide), hRsi11, hRegs10, hRegs9,
      hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5, ← hShiftedEp_eq]
    rw [rsp_sub_add_eq (e.cpu.regs.get .rsp) 72 48 (by decide)]
  have hRdx13 : s13.regs.get .rdx = addr scratchOutNat := by
    rw [hRegs13 _ (by decide), hRdx12, hRegs11 _ (by decide), hRegs10, hRegs9, hRegs8 _ (by decide),
      hRegs7, hRegs6, hRsp5, rsp_sub_add_eq (e.cpu.regs.get .rsp) 72 12 (by decide), ← hScratchOut_eq]
  have hRetAddr13 : s13.mem.readSize .q (s13.regs.get .rsp) = e.base + 56#64 := by
    have hfit80 : Fits (e.cpu.regs.get .rsp - 80#64).toNat 8 := by
      unfold Fits; rw [rsp_sub_toNat _ 80 hRspLo (by decide)]; omega
    rw [hMem13, hRsp13, hRsp12, rsp_sub_sub_eq]
    change (s12.mem.writeSize .q (e.cpu.regs.get .rsp - 80#64) (s12.rip + 5#64)).readSize .q
        (e.cpu.regs.get .rsp - 80#64) = e.base + 56#64
    rw [readSize_q_writeSize_q _ _ _ hfit80, hRip12_eq, BitVec.add_assoc]; rfl
  have hRetCan13 : canonical (e.base + 56#64) = true :=
    (hLoadCaller13.2 ⟨56, by rw [linkedBytes_size]; decide⟩).1
  have hRetApart13 : ∀ k < 8, ¬Within scratchOutNat 32 (s13.regs.get .rsp + BitVec.ofNat 64 k) := by
    intro k hk hw; rw [hRsp13_eq] at hw
    have hr := (e.cpu.regs.get .rsp).isLt
    unfold Within scratchOutNat at hw
    rw [rsp_sub_toNat _ 60 hRspLo (by decide), BitVec.toNat_add, rsp_sub_toNat _ 80 hRspLo (by decide),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
    omega
  have hOutNotCode13 : ∀ q, Within scratchOutNat 32 q →
      ¬((q - (e.base + 128#64)).toNat < (mixBytes a.preset).size) := by
    intro q hq hcd
    unfold Within scratchOutNat at hq
    rw [rsp_sub_toNat _ 60 hRspLo (by decide)] at hq
    exact hNotStk_mix q hcd (hStack_in q (by omega) (by omega))
  have hRsp13_fit : Fits (s13.regs.get .rsp).toNat 8 := by
    rw [hRsp13_eq]; exact fits_rsp_sub _ 80 8 hRspLo (by decide) (by decide)

  obtain ⟨fMix, trMix, hRunMix, hClMix, hLenMix, hLiveMix, hRipMix, hRspMix, hRaxMix, hDfMix,
      hPresRegsMix, hRcxMix, hPresMix, hWroteMix, hObsMix, hMixAccF, hMixAccT⟩ :=
    step_mix_call a.preset (e.base + 128#64) s13
      (addr a.state) (addr shiftedEpNat) (addr scratchOutNat) (e.base + 56#64)
      a.state shiftedEpNat scratchOutNat
      rfl rfl rfl hStateFit hShiftedEp_fit hScratchOut_fit
      hLive13 hRip13_eq hLoadMix13 hRdi13 hRsi13 hRdx13 hRsp13_fit hRetAddr13 hRetCan13 hRetApart13 hOutNotCode13

  -- Stack contents at s13
  have hS7_dom : ∀ p, Within a.domain_type 4 p → s7.mem.read p = m p := by
    intro p hp
    rw [hMem7, writeN_read_at_of_within (by rw [hRegs6, hRsp5]; exact rsp_sub_add_within_fits _ 72 56 8 hRspLo hRspHi (by decide) (by decide) (by decide))
      (fun hw => by rw [hRegs6, hRsp5] at hw; have hb := within_rsp_sub_add_in_stack80 _ p 72 56 8 hRspLo (by decide) (by decide) hw; exact (hadm.stackApart p (hStack_in p hb.1 hb.2)).2.1 (Or.inr (Or.inr hp)))]
    rw [hMem6, writeN_read_at_of_within (by rw [hRsp5]; exact rsp_sub_add_within_fits _ 72 48 8 hRspLo hRspHi (by decide) (by decide) (by decide))
      (fun hw => by rw [hRsp5] at hw; have hb := within_rsp_sub_add_in_stack80 _ p 72 48 8 hRspLo (by decide) (by decide) hw; exact (hadm.stackApart p (hStack_in p hb.1 hb.2)).2.1 (Or.inr (Or.inr hp)))]
    rw [hMem5_eq, hMem0]
  have hR9_13 : s13.regs.get .r9 = BitVec.ofNat 64 (readLE m a.domain_type 4) := by
    rw [hRegs13 _ (by decide), hRegs12 _ (by decide), hRegs11 _ (by decide),
      hRegs10, hRegs9, hR9_8, hRegs7, hRegs6, hRdx5]
    have hrd : s7.mem.readSize .d (addr a.domain_type) = s7.mem.readN (addr a.domain_type) 4 := rfl
    rw [hrd]
    apply BitVec.eq_of_toNat_eq
    let mDom : Lantern.Reference.Memory := fun p => if Within a.domain_type 4 p then m p else s7.mem.read p
    have hread_m := readN_toNat_eq_readLE s7.mem mDom a.domain_type 4
      (fun p => by dsimp only [mDom]; split; exact hS7_dom p (by assumption); rfl)
      (by unfold Fits at hDomFit; omega) (by decide)
    have hle_dom : readLE mDom a.domain_type 4 = readLE m a.domain_type 4 := by
      apply readLE_congr
      intro k hk
      unfold byteAt; apply congrArg UInt8.ofBitVec; dsimp only [mDom]
      rw [ite_eq_left (by unfold Within; unfold Fits at hDomFit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
    have hread_eq : (s7.mem.readN (addr a.domain_type) 4).toNat = readLE m a.domain_type 4 :=
      hread_m.trans hle_dom
    have h32_lt : readLE m a.domain_type 4 < 2 ^ 32 := by
      have hb : ∀ w b, readLE m b w < 2 ^ (8 * w) := by
        intro w; induction w with
        | zero => intro b; simp [readLE]
        | succ w ih =>
          intro b; unfold readLE
          have hba : (byteAt m b).toNat < 256 := (byteAt m b).toBitVec.isLt
          have hw := ih (b + 1)
          rw [show 8 * (w + 1) = 8 + 8 * w by omega, Nat.pow_add, show 2 ^ 8 = 256 by decide]
          omega
      exact hb 4 a.domain_type
    have h64_lt : readLE m a.domain_type 4 < 2 ^ 64 := by omega
    dsimp only [Value.trunc]
    rw [show Size.d.mask = 0xffffffff#64 from rfl, BitVec.toNat_and,
      show (0xffffffff#64 : Val).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hread_eq, Nat.mod_eq_of_lt h32_lt,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64_lt]
  have hS13_msg_dom : ∀ j < 4,
      s13.mem.read (addr ((e.cpu.regs.get .rsp - 72#64).toNat + j)) =
        BitVec.ofNat 8 (byteAt m (a.domain_type + j)).toNat := by
    intro j hj
    have h72_fit4 : Fits (e.cpu.regs.get .rsp - 72#64).toNat 4 := fits_rsp_sub _ 72 4 hRspLo (by decide) (by decide)
    have hnot13 : ¬Within (s12.regs.get .rsp - 8#64).toNat 8 (addr ((e.cpu.regs.get .rsp - 72#64).toNat + j)) := by
      intro hw; rw [hRsp12, rsp_sub_sub_eq, show (72 + 8 : Nat) = 80 from rfl] at hw
      have hwb := within_rsp_sub_to_bounds _ _ 80 8 hRspLo (by decide) (by decide) hw
      have ha_eq : (addr ((e.cpu.regs.get .rsp - 72#64).toNat + j)).toNat = (e.cpu.regs.get .rsp).toNat - 72 + j := by
        have hr := (e.cpu.regs.get .rsp).isLt; rw [addr, BitVec.toNat_ofNat, rsp_sub_toNat _ 72 hRspLo (by decide), Nat.mod_eq_of_lt (by omega)]
      omega
    have hnot10 : ¬Within (s9.regs.get .rsp + 4#64).toNat 8 (addr ((e.cpu.regs.get .rsp - 72#64).toNat + j)) := by
      intro hw; rw [hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5] at hw
      have hwb := within_rsp_sub_add_to_bounds _ _ 72 4 8 hRspLo (by decide) (by decide) (by decide) hw
      have ha_eq : (addr ((e.cpu.regs.get .rsp - 72#64).toNat + j)).toNat = (e.cpu.regs.get .rsp).toNat - 72 + j := by
        have hr := (e.cpu.regs.get .rsp).isLt; rw [addr, BitVec.toNat_ofNat, rsp_sub_toNat _ 72 hRspLo (by decide), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hMem13, writeN_read_at_of_within (by rw [hRsp12, rsp_sub_sub_eq]; exact fits_rsp_sub _ 80 8 hRspLo (by decide) (by decide)) hnot13]
    rw [hMem12, hMem11, hMem10,
      writeN_read_at_of_within (by rw [hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]; exact rsp_sub_add_within_fits _ 72 4 8 hRspLo hRspHi (by decide) (by decide) (by decide)) hnot10]
    rw [hMem9]
    have hbase9 : s8.regs.get .rsp = addr (e.cpu.regs.get .rsp - 72#64).toNat := by
      rw [hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]
      apply BitVec.eq_of_toNat_eq; simp [addr]
    rw [hbase9, writeN_read_inside s8.mem (Value.trunc .d (s8.regs.get .r9)) 4
      (e.cpu.regs.get .rsp - 72#64).toNat h72_fit4 j hj]
    have hr9_val : Value.trunc .d (s8.regs.get .r9) =
        Value.trunc .d (s7.mem.readN (addr a.domain_type) 4) := by
      rw [hR9_8, hRegs7, hRegs6, hRdx5]
      exact trunc_d_idemp _
    rw [hr9_val, trunc_d_byte _ j hj, readN_four_byte s7.mem a.domain_type hDomFit j hj]
    rw [hS7_dom (addr (a.domain_type + j)) (by
      unfold Within; unfold Fits at hDomFit
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
    simp [byteAt]

  have hS13_msg_ep : ∀ j < 8,
      s13.mem.read (addr ((e.cpu.regs.get .rsp - 72#64).toNat + 4 + j)) =
        BitVec.ofNat 8 (byteAt m (a.epoch + j)).toNat := by
    intro j hj
    have hnot13 : ¬Within (s12.regs.get .rsp - 8#64).toNat 8
        (addr ((e.cpu.regs.get .rsp - 72#64).toNat + 4 + j)) := by
      intro hw; rw [hRsp12, rsp_sub_sub_eq, show (72 + 8 : Nat) = 80 from rfl] at hw
      have hwb := within_rsp_sub_to_bounds _ _ 80 8 hRspLo (by decide) (by decide) hw
      have hr := (e.cpu.regs.get .rsp).isLt
      have ha_eq : (addr ((e.cpu.regs.get .rsp - 72#64).toNat + 4 + j)).toNat = (e.cpu.regs.get .rsp).toNat - 72 + 4 + j := by
        rw [addr, BitVec.toNat_ofNat, rsp_sub_toNat _ 72 hRspLo (by decide), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hMem13, writeN_read_at_of_within (by rw [hRsp12, rsp_sub_sub_eq]; exact fits_rsp_sub _ 80 8 hRspLo (by decide) (by decide)) hnot13]
    rw [hMem12, hMem11, hMem10]
    have hbase10 : s9.regs.get .rsp + 4#64 = addr ((e.cpu.regs.get .rsp - 72#64).toNat + 4) := by
      rw [hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]
      have hr := (e.cpu.regs.get .rsp).isLt
      apply BitVec.eq_of_toNat_eq
      rw [addr, BitVec.toNat_add, rsp_sub_toNat _ 72 hRspLo (by decide), show (4#64 : Val).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hrax9 : s9.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by
      rw [hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRax5]
    have hfit72_4 : Fits ((e.cpu.regs.get .rsp - 72#64).toNat + 4) 8 := by
      unfold Fits; have hr := (e.cpu.regs.get .rsp).isLt; rw [rsp_sub_toNat _ 72 hRspLo (by decide)]; omega
    rw [hbase10, hrax9, show addr ((e.cpu.regs.get .rsp - 72#64).toNat + 4 + j) =
      addr (((e.cpu.regs.get .rsp - 72#64).toNat + 4) + j) by rw [Nat.add_assoc]]
    rw [writeN_read_inside s9.mem (BitVec.ofNat 64 (u64At m a.epoch)) 8
      ((e.cpu.regs.get .rsp - 72#64).toNat + 4) hfit72_4 j hj]
    exact u64At_toNat_byte m a.epoch j hj

  have hS13_shiftedEp : u64At s13.mem.read shiftedEpNat =
      shiftedEpoch a.preset (u64At m a.epoch) := by
    have hmem_sh : ∀ p, Within shiftedEpNat 8 p →
        s13.mem.read p = (s5.mem.writeN (addr shiftedEpNat) (s5.regs.get .r8) 8).read p := by
      intro p hp
      dsimp only [shiftedEpNat] at hp
      rw [hMem13, writeN_read_at_of_within (by rw [hRsp12, rsp_sub_sub_eq]; exact fits_rsp_sub _ 80 8 hRspLo (by decide) (by decide))
        (by rw [hRsp12, rsp_sub_sub_eq]; exact not_within_sub80_shifted24 (e.cpu.regs.get .rsp) p hRspLo hp)]
      rw [hMem12, hMem11, hMem10, writeN_read_at_of_within (by rw [hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]; exact rsp_sub_add_within_fits _ 72 4 8 hRspLo hRspHi (by decide) (by decide) (by decide))
        (by rw [hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]; exact not_within_shifted24 (e.cpu.regs.get .rsp) p 72 4 8 hRspLo (by decide) (by decide) (by decide) hp)]
      rw [hMem9, writeN_read_at_of_within (by rw [hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]; simpa only [BitVec.add_zero] using rsp_sub_add_within_fits _ 72 0 4 hRspLo hRspHi (by decide) (by decide) (by decide))
        (by rw [hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]; exact not_within_sub72_shifted24 (e.cpu.regs.get .rsp) p hRspLo hp)]
      rw [hMem8, hMem7, writeN_read_at_of_within (by rw [hRegs6, hRsp5]; exact rsp_sub_add_within_fits _ 72 56 8 hRspLo hRspHi (by decide) (by decide) (by decide))
        (by rw [hRegs6, hRsp5]; exact not_within_shifted24 (e.cpu.regs.get .rsp) p 72 56 8 hRspLo (by decide) (by decide) (by decide) hp)]
      rw [hMem6, hRsp5, rsp_sub_add_eq _ 72 48 (by decide), ← hShiftedEp_eq]
    have hread_congr : u64At s13.mem.read shiftedEpNat =
        u64At (s5.mem.writeN (addr shiftedEpNat) (s5.regs.get .r8) 8).read shiftedEpNat := by
      unfold u64At
      suffices ∀ w off, off + w ≤ 8 →
          readLE s13.mem.read (shiftedEpNat + off) w =
            readLE (s5.mem.writeN (addr shiftedEpNat) (s5.regs.get .r8) 8).read (shiftedEpNat + off) w by
        simpa using this 8 0 (by omega)
      intro w
      induction w with
      | zero => intro _ _; rfl
      | succ w ih =>
        intro off hw; unfold readLE
        have hb : byteAt s13.mem.read (shiftedEpNat + off) =
            byteAt (s5.mem.writeN (addr shiftedEpNat) (s5.regs.get .r8) 8).read (shiftedEpNat + off) := by
          unfold byteAt; apply congrArg UInt8.ofBitVec
          exact hmem_sh _ (by unfold Within; unfold Fits at hShiftedEp_fit; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        have htl : readLE s13.mem.read (shiftedEpNat + off + 1) w =
            readLE (s5.mem.writeN (addr shiftedEpNat) (s5.regs.get .r8) 8).read (shiftedEpNat + off + 1) w := by
          rw [Nat.add_assoc]; exact ih (off + 1) (by omega)
        rw [hb, htl]
    rw [hread_congr]
    unfold u64At
    rw [readLE_writeN s5.mem shiftedEpNat 8 (s5.regs.get .r8) (by unfold Fits at hShiftedEp_fit; omega) (by decide)]
    rw [hR8_5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNoOv, show (256 : Nat) ^ 8 = 2 ^ 64 by decide,
      Nat.mod_eq_of_lt hNoOv]
    rfl

  have hS13_outSlot : s13.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = addr a.out := by
    have hslot : e.cpu.regs.get .rsp - 16#64 = s6.regs.get .rsp + 0x38#64 := by
      rw [hRegs6, hRsp5, rsp_sub_add_eq _ 72 56 (by decide)]
    have hslot_fit : Fits (s6.regs.get .rsp + 0x38#64).toNat 8 := by
      rw [← hslot]; exact fits_rsp_sub _ 16 8 hRspLo (by decide) (by decide)
    have hcongr : s13.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) =
        s7.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) := by
      apply readSize_q_congr (fits_rsp_sub _ 16 8 hRspLo (by decide) (by decide))
      intro j hj
      rw [hMem13, writeN_read_at_of_within (by rw [hRsp12, rsp_sub_sub_eq]; exact fits_rsp_sub _ 80 8 hRspLo (by decide) (by decide))
        (by rw [hRsp12, rsp_sub_sub_eq]; exact not_within_sub80_add16_j _ j hj hRspLo)]
      rw [hMem12, hMem11, hMem10, writeN_read_at_of_within (by rw [hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]; exact rsp_sub_add_within_fits _ 72 4 8 hRspLo hRspHi (by decide) (by decide) (by decide))
        (by rw [hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]; exact not_within_sub_16_j _ 72 4 8 j hRspLo (by decide) (by decide) (by decide) hj)]
      rw [hMem9, writeN_read_at_of_within (by rw [hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]; simpa only [BitVec.add_zero] using rsp_sub_add_within_fits _ 72 0 4 hRspLo hRspHi (by decide) (by decide) (by decide))
        (by rw [hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]; exact not_within_sub72_add16_j _ j hj hRspLo)]
      rw [hMem8]
    change s13.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = addr a.out
    rw [hcongr, hMem7, hslot]
    change (s6.mem.writeSize .q (s6.regs.get .rsp + 0x38#64) (s6.regs.get .rcx)).readSize .q
        (s6.regs.get .rsp + 0x38#64) = addr a.out
    rw [readSize_q_writeSize_q _ _ _ hslot_fit, hRegs6, hRcx5]

  -- Properties after `fMix`:
  have hfMix_out_slot : fMix.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = addr a.out := by
    rw [← hS13_outSlot]
    apply readSize_q_congr (fits_rsp_sub _ 16 8 hRspLo (by decide) (by decide))
    intro j hj
    exact hPresMix _ (not_within_sub60_sub16 _ j hj hRspLo)
  have hfMix_outside_stack : ∀ p, ¬stack e p → fMix.mem.read p = m p := by
    intro p hns
    rw [hPresMix p (fun hw => hns (by
      unfold Within scratchOutNat at hw; rw [rsp_sub_toNat _ 60 hRspLo (by decide)] at hw
      exact hStack_in p (by omega) (by omega)))]
    exact hMem13_outside_stack p hns

  have hLoadCallerMix : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base fMix.mem :=
    bytesLoaded_preserved (fun p hp => (hfMix_outside_stack p (fun hstk => hCodeOfStk p hstk (by rw [linkedBytes_size] at hp; exact hp))).trans (hMem0 p).symm) hLoadCaller0
  have hfMix_rsp_eq : fMix.regs.get .rsp = e.cpu.regs.get .rsp - 72#64 := by
    rw [hRspMix, hRsp13_eq, rsp_sub_add_eq _ 80 8 (by decide)]
  have hfMix_df_eq : fMix.flags.df = false := by
    rw [hDfMix, hDf13, hDf12, hDf11, hDf10, hDf9, hDf8, hDf7, hDf6, hDf5_eq]

  -- Steps 23..26: `i38`, `i3b`, `i40`, `i45 dispSha`
  have hf14 : e.fetch fMix = some i38 :=
    hFetchCaller fMix 56 i38 hLoadCallerMix hRipMix rfl (by decide)
  obtain ⟨s14, hs14_raw⟩ : ∃ s14, s14 = X86.step i38 fMix := ⟨_, rfl⟩
  have ⟨hLive14, hMem14, hRip14, hDf14, hRdi14, hRegs14⟩ := step_i38 fMix hLiveMix
  rw [← hs14_raw] at hLive14 hMem14 hRip14 hDf14 hRdi14 hRegs14
  have hLoadCaller14 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s14.mem := by
    rw [hMem14]; exact hLoadCallerMix

  have hf15 : e.fetch s14 = some i3b :=
    hFetchCaller s14 59 i3b hLoadCaller14 (by rw [hRip14, hRipMix, BitVec.add_assoc]; rfl) rfl (by decide)
  obtain ⟨s15, hs15_raw⟩ : ∃ s15, s15 = X86.step i3b s14 := ⟨_, rfl⟩
  have ⟨hLive15, hMem15, hRip15, hDf15, hRsi15, hRegs15⟩ := step_i3b s14 hLive14
  rw [← hs15_raw] at hLive15 hMem15 hRip15 hDf15 hRsi15 hRegs15
  have hLoadCaller15 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s15.mem := by
    rw [hMem15]; exact hLoadCaller14

  have hf16 : e.fetch s15 = some i40 :=
    hFetchCaller s15 64 i40 hLoadCaller15 (by rw [hRip15, hRip14, hRipMix, BitVec.add_assoc, BitVec.add_assoc]; rfl) rfl (by decide)
  obtain ⟨s16, hs16_raw⟩ : ∃ s16, s16 = X86.step i40 s15 := ⟨_, rfl⟩
  have ⟨hLive16, hMem16, hRip16, hDf16, hRdx16, hRegs16⟩ := step_i40 s15 hLive15
  rw [← hs16_raw] at hLive16 hMem16 hRip16 hDf16 hRdx16 hRegs16
  have hLoadCaller16 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s16.mem := by
    rw [hMem16]; exact hLoadCaller15

  have hRip16_eq : s16.rip = e.base + 69#64 := by
    rw [hRip16, hRip15, hRip14, hRipMix, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hCallShaTarget : s16.rip + 5#64 + dispSha = e.base + 192#64 := by
    rw [hRip16_eq]; dsimp only [dispSha]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hf17 : e.fetch s16 = some (i45 dispSha) :=
    hFetchCaller s16 69 (i45 dispSha) hLoadCaller16 hRip16_eq rfl (by decide)
  obtain ⟨sPre, hsPre_raw⟩ : ∃ sPre, sPre = X86.step (i45 dispSha) s16 := ⟨_, rfl⟩
  have ⟨hLivePre, hMemPre, hRipPre, hDfPre, hRspPre, hRegsPre⟩ :=
    step_call dispSha s16 hLive16 (by rw [hCallShaTarget]; exact hcan2)
  have hsPre_step : X86.step { op := .call (.rel dispSha), len := 5 } s16 = sPre := hsPre_raw.symm
  rw [hsPre_step] at hLivePre hMemPre hRipPre hDfPre hRspPre hRegsPre

  have hRsp16_eq : s16.regs.get .rsp = e.cpu.regs.get .rsp - 72#64 := by
    rw [hRegs16 _ (by decide), hRegs15 _ (by decide), hRegs14 _ (by decide), hfMix_rsp_eq]
  have hRspPre_eq : sPre.regs.get .rsp = e.cpu.regs.get .rsp - 80#64 := by
    rw [hRspPre, hRsp16_eq, rsp_sub_sub_eq]
  have hRipPre_eq : sPre.rip = e.base + 192#64 := by
    rw [hRipPre, hCallShaTarget]
  have hDfPre_eq : sPre.flags.df = false := by
    rw [hDfPre, hDf16, hDf15, hDf14, hfMix_df_eq]

  -- Preimage on stack at `sPre`:
  let msgAddr := (e.cpu.regs.get .rsp - 72#64).toNat
  have hMsgAddr_fit : Fits msgAddr 44 := fits_rsp_sub _ 72 44 hRspLo (by decide) (by decide)
  have hPre_outside_stack : ∀ p, ¬stack e p → sPre.mem.read p = m p := by
    intro p hns
    rw [hMemPre, writeN_read_at_of_within (by rw [hRsp16_eq, rsp_sub_sub_eq]; exact fits_rsp_sub _ 80 8 hRspLo (by decide) (by decide))
      (fun hw => by rw [hRsp16_eq, rsp_sub_sub_eq] at hw; have hb := within_rsp_sub_in_stack80 _ p 80 8 hRspLo (by decide) (by decide) hw; exact hns (hStack_in p hb.1 hb.2))]
    rw [hMem16, hMem15, hMem14]
    exact hfMix_outside_stack p hns
  have hLoadShaPre : bytesLoaded (shaShortBytes dispCrypto) (e.base + 192#64) sPre.mem :=
    bytesLoaded_preserved (fun p hp => (hPre_outside_stack p (fun hstk => (hadm.stackApart p hstk).1 (by
      show (p - e.base).toNat < e.textSize; rw [htextSize]; rw [shaShortLinkedBytes_size] at hp
      have hb := e.base.isLt; have hp_lt := p.isLt
      have h192 : (e.base + 192#64).toNat = e.base.toNat + 192 := by
        rw [BitVec.toNat_add, show (192#64 : Val).toNat = 192 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_sub, h192] at hp; rw [BitVec.toNat_sub]
      by_cases hle : e.base.toNat + 192 ≤ p.toNat
      · rw [show 2 ^ 64 - (e.base.toNat + 192) + p.toNat = 2 ^ 64 + (p.toNat - (e.base.toNat + 192)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hp
        rw [show 2 ^ 64 - e.base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e.base.toNat) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hp; omega))).trans (hMem0 p).symm) hLoadSha0
  have hLoadCryptoPre : Crypto.X86_64.ImageLoaded (e.base + 272#64) sPre.mem :=
    imageLoaded_preserved (by
      have h272 : (e.base + 272#64).toNat = e.base.toNat + 272 := by
        rw [BitVec.toNat_add, show (272#64 : Val).toNat = 272 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [h272, shaImage_size]; omega)
      hLoadCrypto0 (fun p hp => (hPre_outside_stack p (fun hstk => (hadm.stackApart p hstk).1 (by
      show (p - e.base).toNat < e.textSize; rw [htextSize]
      rcases hp with ⟨hp1, hp2⟩
      dsimp only [Crypto.X86_64.imageRegion] at hp1 hp2
      have h272 : (e.base + 272#64).toNat = e.base.toNat + 272 := by
        rw [BitVec.toNat_add, show (272#64 : Val).toNat = 272 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [h272] at hp1 hp2
      rw [shaImage_size] at hp2
      have hb := e.base.isLt; have hp_lt := p.isLt
      rw [BitVec.toNat_sub]
      rw [show 2 ^ 64 - e.base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e.base.toNat) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega))).trans (hMem0 p).symm)
  have hPre_msg_eq : bytesAt sPre.mem.read msgAddr 44 = seedMsgBytes m a := by
    apply seedMsgBytes_eq_bytesAt_msg
    · intro j hj
      have hr := (e.cpu.regs.get .rsp).isLt
      have hm_eq : msgAddr = (e.cpu.regs.get .rsp).toNat - 72 := rsp_sub_toNat _ 72 hRspLo (by decide)
      have hnot_pre : ¬Within (s16.regs.get .rsp - 8#64).toNat 8 (addr (msgAddr + j)) := by
        intro hw; rw [hRsp16_eq, rsp_sub_sub_eq, show (72 + 8 : Nat) = 80 from rfl] at hw
        have := within_rsp_sub_to_bounds _ _ 80 8 hRspLo (by decide) (by decide) hw
        have ha : (addr (msgAddr + j)).toNat = msgAddr + j := by rw [addr, BitVec.toNat_ofNat, hm_eq, Nat.mod_eq_of_lt (by omega)]
        omega
      have hpres_mix : ¬Within scratchOutNat 32 (addr (msgAddr + j)) := by
        unfold Within scratchOutNat
        have ha : (addr (msgAddr + j)).toNat = msgAddr + j := by rw [addr, BitVec.toNat_ofNat, hm_eq, Nat.mod_eq_of_lt (by omega)]
        rw [rsp_sub_toNat _ 60 hRspLo (by decide), ha, hm_eq]; omega
      apply byteAt_eq_of_mem_read
      rw [hMemPre, writeN_read_at_of_within (by rw [hRsp16_eq, rsp_sub_sub_eq]; exact fits_rsp_sub _ 80 8 hRspLo (by decide) (by decide)) hnot_pre,
        hMem16, hMem15, hMem14, hPresMix _ hpres_mix]
      exact hS13_msg_dom j hj
    · intro j hj
      have hr := (e.cpu.regs.get .rsp).isLt
      have hm_eq : msgAddr = (e.cpu.regs.get .rsp).toNat - 72 := rsp_sub_toNat _ 72 hRspLo (by decide)
      have hnot_pre : ¬Within (s16.regs.get .rsp - 8#64).toNat 8 (addr (msgAddr + 4 + j)) := by
        intro hw; rw [hRsp16_eq, rsp_sub_sub_eq, show (72 + 8 : Nat) = 80 from rfl] at hw
        have := within_rsp_sub_to_bounds _ _ 80 8 hRspLo (by decide) (by decide) hw
        have ha : (addr (msgAddr + 4 + j)).toNat = msgAddr + 4 + j := by rw [addr, BitVec.toNat_ofNat, hm_eq, Nat.mod_eq_of_lt (by omega)]
        omega
      have hpres_mix : ¬Within scratchOutNat 32 (addr (msgAddr + 4 + j)) := by
        unfold Within scratchOutNat
        have ha : (addr (msgAddr + 4 + j)).toNat = msgAddr + 4 + j := by rw [addr, BitVec.toNat_ofNat, hm_eq, Nat.mod_eq_of_lt (by omega)]
        rw [rsp_sub_toNat _ 60 hRspLo (by decide), ha, hm_eq]; omega
      apply byteAt_eq_of_mem_read
      rw [hMemPre, writeN_read_at_of_within (by rw [hRsp16_eq, rsp_sub_sub_eq]; exact fits_rsp_sub _ 80 8 hRspLo (by decide) (by decide)) hnot_pre,
        hMem16, hMem15, hMem14, hPresMix _ hpres_mix]
      exact hS13_msg_ep j hj
    · intro j hj
      have hr := (e.cpu.regs.get .rsp).isLt
      have hm_eq : msgAddr = (e.cpu.regs.get .rsp).toNat - 72 := rsp_sub_toNat _ 72 hRspLo (by decide)
      have hnot_pre : ¬Within (s16.regs.get .rsp - 8#64).toNat 8 (addr (msgAddr + 12 + j)) := by
        intro hw; rw [hRsp16_eq, rsp_sub_sub_eq, show (72 + 8 : Nat) = 80 from rfl] at hw
        have := within_rsp_sub_to_bounds _ _ 80 8 hRspLo (by decide) (by decide) hw
        have ha : (addr (msgAddr + 12 + j)).toNat = msgAddr + 12 + j := by rw [addr, BitVec.toNat_ofNat, hm_eq, Nat.mod_eq_of_lt (by omega)]
        omega
      have hadd : addr (msgAddr + 12 + j) = addr (scratchOutNat + j) := by
        rw [hm_eq, show scratchOutNat = (e.cpu.regs.get .rsp).toNat - 60 from rsp_sub_toNat _ 60 hRspLo (by decide),
          show (e.cpu.regs.get .rsp).toNat - 72 + 12 + j = (e.cpu.regs.get .rsp).toNat - 60 + j by omega]
      have hsrc_not_stk : ¬stack e (addr (a.state + randaoMixesOffset a.preset +
          32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + j)) := by
        intro hstk
        have hidx : shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset <
            epochsPerHistoricalVector a.preset :=
          Nat.mod_lt _ (by cases a.preset <;> decide)
        have hrand := randao_fits a.preset
        exact (hadm.stackApart _ hstk).2.1 (Or.inl (by
          unfold Within; unfold Fits at hStateFit
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
      apply byteAt_eq_of_mem_read
      rw [hMemPre, writeN_read_at_of_within (by rw [hRsp16_eq, rsp_sub_sub_eq]; exact fits_rsp_sub _ 80 8 hRspLo (by decide) (by decide)) hnot_pre,
        hMem16, hMem15, hMem14, hadd, hWroteMix j hj, hS13_shiftedEp, hMem13_outside_stack _ hsrc_not_stk]
      apply BitVec.eq_of_toNat_eq; simp [byteAt]

  have hPre_args : ∀ g ∈ sysvArgRegs,
      sPre.regs.get g =
        if g = .rdi then BitVec.ofNat 64 msgAddr
        else if g = .rsi then 44#64
        else if g = .rdx then BitVec.ofNat 64 a.out
        else if g = .rcx then
          BitVec.ofNat 64 (32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset))
        else if g = .r8 then
          BitVec.ofNat 64 (u64At m a.epoch + seedLookaheadOffset a.preset)
        else BitVec.ofNat 64 (readLE m a.domain_type 4) := by
    intro g hg
    simp only [sysvArgRegs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [↓reduceIte]
      rw [hRegsPre _ (by decide), hRegs16 _ (by decide), hRegs15 _ (by decide), hRdi14, hfMix_rsp_eq]
      apply BitVec.eq_of_toNat_eq; simp [msgAddr]
    · simp only [reduceCtorEq, ↓reduceIte]
      rw [hRegsPre _ (by decide), hRegs16 _ (by decide), hRsi15]
    · simp only [reduceCtorEq, ↓reduceIte]
      rw [hRegsPre _ (by decide), hRdx16, hMem15, hMem14, hRegs15 _ (by decide), hRegs14 _ (by decide),
        show fMix.regs.get .rsp + 0x38#64 = e.cpu.regs.get .rsp - 16#64 by rw [hfMix_rsp_eq, rsp_sub_add_eq _ 72 56 (by decide)],
        hfMix_out_slot]
    · simp only [reduceCtorEq, ↓reduceIte]
      rw [hRegsPre _ (by decide), hRegs16 _ (by decide), hRegs15 _ (by decide), hRegs14 _ (by decide),
        hRcxMix, hS13_shiftedEp]
    · simp only [reduceCtorEq, ↓reduceIte]
      rw [hRegsPre _ (by decide), hRegs16 _ (by decide), hRegs15 _ (by decide), hRegs14 _ (by decide),
        hPresRegsMix .r8 (by decide) (by decide) (by decide),
        hRegs13 _ (by decide), hRegs12 _ (by decide), hRegs11 _ (by decide), hRegs10, hRegs9,
        hRegs8 _ (by decide), hRegs7, hRegs6, hR8_5]
    · simp only [reduceCtorEq, ↓reduceIte]
      rw [hRegsPre _ (by decide), hRegs16 _ (by decide), hRegs15 _ (by decide), hRegs14 _ (by decide),
        hPresRegsMix .r9 (by decide) (by decide) (by decide), hR9_13]

  have hPre_saved : ∀ g ∈ sysvCalleeSaved, sPre.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne : g ≠ .rsp ∧ g ≠ .rdi ∧ g ≠ .rsi ∧ g ≠ .rdx ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .r9 := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    rw [hRegsPre g hne.1, hRegs16 g hne.2.2.2.1, hRegs15 g hne.2.2.1, hRegs14 g hne.2.1,
      hPresRegsMix g hne.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1,
      hRegs13 g hne.1, hRegs12 g hne.2.2.2.1, hRegs11 g hne.2.2.1, hRegs10, hRegs9,
      hRegs8 g hne.2.2.2.2.2.2, hRegs7, hRegs6, hSaved5 g hg]

  have hShaRetAddr : sPre.mem.readSize .q (sPre.regs.get .rsp) = e.base + 74#64 := by
    rw [hMemPre, hRspPre_eq, hRsp16_eq, rsp_sub_sub_eq]
    rw [show e.cpu.regs.get .rsp - BitVec.ofNat 64 (72 + 8) = e.cpu.regs.get .rsp - 80#64 from rfl]
    change (s16.mem.writeSize .q (e.cpu.regs.get .rsp - 80#64) (s16.rip + 5#64)).readSize .q (e.cpu.regs.get .rsp - 80#64) =
      e.base + 74#64
    rw [readSize_q_writeSize_q _ _ _ (fits_rsp_sub (e.cpu.regs.get .rsp) 80 8 hRspLo (by decide) (by decide)),
      hRip16_eq, BitVec.add_assoc]; rfl
  have hShaRetCan : canonical (e.base + 74#64) = true :=
    (hLoadCaller16.2 ⟨74, by rw [linkedBytes_size]; decide⟩).1

  have hPre_ret_slot : ∀ j < 8,
      sPre.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
        e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj
    have hr := (e.cpu.regs.get .rsp).isLt
    have hj_add : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hnot_pre : ¬Within (s16.regs.get .rsp - 8#64).toNat 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro hw; rw [hRsp16_eq, rsp_sub_sub_eq] at hw
      exact within_rsp_sub_not_mem (e.cpu.regs.get .rsp) _ 80 8 hRspLo (by decide) (by decide) (fun k hk heq => by
        have ht := congrArg BitVec.toNat heq
        rw [hj_add, BitVec.toNat_add, rsp_sub_toNat _ 80 hRspLo (by decide), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
        omega) hw
    have hnot_mix : ¬Within scratchOutNat 32 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro hw
      exact within_rsp_sub_not_mem (e.cpu.regs.get .rsp) _ 60 32 hRspLo (by decide) (by decide) (fun k hk heq => by
        have ht := congrArg BitVec.toNat heq
        rw [hj_add, BitVec.toNat_add, rsp_sub_toNat _ 80 hRspLo (by decide), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
        omega) hw
    have hnot_13 : ∀ (off len : Nat), off ≤ 80 → len ≤ off →
        ¬Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 off).toNat len (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro off len hoff hle hw
      exact within_rsp_sub_not_mem (e.cpu.regs.get .rsp) _ off len hRspLo hoff hle (fun k hk heq => by
        have ht := congrArg BitVec.toNat heq
        rw [hj_add, BitVec.toNat_add, rsp_sub_toNat _ 80 hRspLo (by decide), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
        omega) hw
    rw [hMemPre, writeN_read_at_of_within (by rw [hRsp16_eq, rsp_sub_sub_eq]; exact fits_rsp_sub _ 80 8 hRspLo (by decide) (by decide)) hnot_pre,
      hMem16, hMem15, hMem14, hPresMix _ hnot_mix]
    rw [hMem13, writeN_read_at_of_within (by rw [hRsp12, rsp_sub_sub_eq]; exact fits_rsp_sub _ 80 8 hRspLo (by decide) (by decide))
        (by rw [hRsp12, rsp_sub_sub_eq]; exact hnot_13 80 8 (by omega) (by omega))]
    rw [hMem12, hMem11, hMem10,
      writeN_read_at_of_within (by rw [hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]; exact rsp_sub_add_within_fits _ 72 4 8 hRspLo hRspHi (by decide) (by decide) (by decide))
        (by rw [hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5, rsp_sub_add_eq _ 72 4 (by decide)]; exact hnot_13 68 8 (by omega) (by omega))]
    rw [hMem9,
      writeN_read_at_of_within (by rw [hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]; simpa using rsp_sub_add_within_fits _ 72 0 4 hRspLo hRspHi (by decide) (by decide) (by decide))
        (by rw [hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]; exact hnot_13 72 4 (by omega) (by omega))]
    rw [hMem8, hMem7,
      writeN_read_at_of_within (by rw [hRegs6, hRsp5]; exact rsp_sub_add_within_fits _ 72 56 8 hRspLo hRspHi (by decide) (by decide) (by decide))
        (by rw [hRegs6, hRsp5, rsp_sub_add_eq _ 72 56 (by decide)]; exact hnot_13 16 8 (by omega) (by omega))]
    rw [hMem6,
      writeN_read_at_of_within (by rw [hRsp5]; exact rsp_sub_add_within_fits _ 72 48 8 hRspLo hRspHi (by decide) (by decide) (by decide))
        (by rw [hRsp5, rsp_sub_add_eq _ 72 48 (by decide)]; exact hnot_13 24 8 (by omega) (by omega))]
    rw [hMem5_eq]

  let pre12 : List (Val × Instr) :=
    [(e.cpu.rip, i00), (s1.rip, i04), (s2.rip, i07 a.preset), (s3.rip, i0e), (s4.rip, i11),
     (s5.rip, i13), (s6.rip, i18), (s7.rip, i1d), (s8.rip, i20), (s9.rip, i24),
     (s10.rip, i29), (s11.rip, i2e)]
  let preTr1 : List (Val × Instr) := pre12 ++ [(s12.rip, i33 dispMix)]
  let midTr : List (Val × Instr) :=
    [(fMix.rip, i38), (s14.rip, i3b), (s15.rip, i40), (s16.rip, i45 dispSha)]
  let preMidTr : List (Val × Instr) := preTr1 ++ trMix ++ midTr

  have hRunMix_e : Run e.fetch s13 trMix fMix := by
    apply run_mono (f1 := fetchAt (mixBytes a.preset) (mixInstrAt a.preset) (e.base + 128#64))
    · intro s i hf; rw [hfetchEq]; exact fetchAt_mix_agree e.base a.preset hbaseFit s i hf
    · exact hRunMix
  have hRunMid : Run e.fetch fMix midTr sPre :=
    .step hLiveMix hf14 (by rw [← hs14_raw]; exact .step hLive14 hf15 (by rw [← hs15_raw]; exact .step hLive15 hf16 (by rw [← hs16_raw]; exact .step hLive16 hf17 (by rw [← hsPre_raw]; exact .nil sPre))))
  have hRunMixMid : Run e.fetch s13 (trMix ++ midTr) sPre :=
    run_append hRunMix_e hRunMid
  have hRunPre : Run e.fetch e.cpu preMidTr sPre := by
    have htr_eq : preMidTr = pre12 ++ ((s12.rip, i33 dispMix) :: (trMix ++ midTr)) := by
      simp only [preMidTr, preTr1, List.append_assoc, List.cons_append, List.nil_append]
    rw [htr_eq]
    exact .step hLive0 hf0 (by rw [← hs1_raw]; exact .step hLive1 hf1 (by rw [← hs2_raw]; exact .step hLive2 hf2 (by rw [← hs3_raw]; exact .step hLive3 hf3 (by rw [← hs4_raw]; exact .step hLive4 hf4 (by rw [← hs5_raw]; exact .step hLive5 hf5 (by rw [← hs6_raw]; exact .step hLive6 hf6 (by rw [← hs7_raw]; exact .step hLive7 hf7 (by rw [← hs8_raw]; exact .step hLive8 hf8 (by rw [← hs9_raw]; exact .step hLive9 hf9 (by rw [← hs10_raw]; exact .step hLive10 hf10 (by rw [← hs11_raw]; exact .step hLive11 hf11 (by rw [← hs12_raw]; exact .step hLive12 hf12 (by rw [← hs13_raw]; exact hRunMixMid)))))))))))))

  have hClCombine : ∀ trSha postTr : List (Val × Instr),
      closes 0 trSha = true → closes 0 postTr = true →
      closes 0 (preMidTr ++ trSha ++ postTr) = true := by
    intro trSha postTr hClS hClP
    have htr_eq : preMidTr ++ trSha ++ postTr =
        pre12 ++ ((s12.rip, i33 dispMix) :: (trMix ++ (midTr ++ trSha ++ postTr))) := by
      simp only [preMidTr, preTr1, List.append_assoc, List.cons_append, List.nil_append]
    rw [htr_eq]
    have hClMid : closes 0 (midTr ++ trSha ++ postTr) = true := by
      simp only [midTr, List.cons_append, List.nil_append]
      rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
        closes_prefix_noncall_nonret rfl rfl]
      exact closes_call_append rfl rfl hClS hClP
    dsimp only [pre12]
    simp only [List.cons_append, List.nil_append]
    rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
      closes_prefix_noncall_nonret (by cases a.preset <;> rfl) (by cases a.preset <;> rfl),
      closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
      closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
      closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
      closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
      closes_prefix_noncall_nonret rfl rfl]
    exact closes_call_append rfl rfl hClMix hClMid

  have hExecPre1 : runFinalCpu e.cpu (preTr1.map Prod.snd) = s13 := by
    simp [preTr1, pre12, runFinalCpu, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw,
      ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw, ← hs10_raw, ← hs11_raw, ← hs12_raw, ← hs13_raw]
  have hExecMix : runFinalCpu s13 (trMix.map Prod.snd) = fMix := runFinalCpu_of_run hRunMix_e
  have hExecMid : runFinalCpu fMix (midTr.map Prod.snd) = sPre := by
    simp [midTr, runFinalCpu, ← hs14_raw, ← hs15_raw, ← hs16_raw, ← hsPre_raw]
  have hObsPre : observe e.cpu (preMidTr.map Prod.snd) =
      observe e.cpu (preTr1.map Prod.snd) ++
      observe s13 (trMix.map Prod.snd) ++
      observe fMix (midTr.map Prod.snd) := by
    simp only [preMidTr, List.map_append]
    rw [observe_append, runFinalCpu_append, hExecPre1, hExecMix, observe_append, hExecPre1, List.append_assoc]

  have hCallsPre1 : calls e (observe e.cpu (preTr1.map Prod.snd)) = ["lantern_get_randao_mix"] := by
    have hc0 : callName e e.cpu i00 = none := rfl
    have hc1 : callName e s1 i04 = none := rfl
    have hc2 : callName e s2 (i07 a.preset) = none := by cases a.preset <;> rfl
    have hc3 : callName e s3 i0e = none := rfl
    have hc4 : callName e s4 i11 = none := rfl
    have hc5 : callName e s5 i13 = none := rfl
    have hc6 : callName e s6 i18 = none := rfl
    have hc7 : callName e s7 i1d = none := rfl
    have hc8 : callName e s8 i20 = none := rfl
    have hc9 : callName e s9 i24 = none := rfl
    have hc10 : callName e s10 i29 = none := rfl
    have hc11 : callName e s11 i2e = none := rfl
    have hc12 : callName e s12 (i33 dispMix) = some "lantern_get_randao_mix" := by
      unfold callName i33; dsimp only; rw [hCallMixTarget, hname1]
    dsimp only [calls, preTr1, pre12]
    simp only [List.map_cons, List.map_nil, observe, List.cons_append, List.nil_append,
      ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw,
      ← hs8_raw, ← hs9_raw, ← hs10_raw, ← hs11_raw, ← hs12_raw]
    simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12]
  have hCallsMix : calls e (observe s13 (trMix.map Prod.snd)) = [] := by
    unfold calls
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    exact callName_eq_none_of_isCall_false e x.1 x.2 (hObsMix x hx).2.1
  have hCallsMid : calls e (observe fMix (midTr.map Prod.snd)) = ["lantern_sha256_short"] := by
    have hc14 : callName e fMix i38 = none := rfl
    have hc15 : callName e s14 i3b = none := rfl
    have hc16 : callName e s15 i40 = none := rfl
    have hc17 : callName e s16 (i45 dispSha) = some "lantern_sha256_short" := by
      unfold callName i45; dsimp only; rw [hCallShaTarget, hname2]
    dsimp only [calls, midTr]
    simp only [List.map_cons, List.map_nil, observe, ← hs14_raw, ← hs15_raw, ← hs16_raw]
    simp [hc14, hc15, hc16, hc17]
  have hCallsPre : calls e (observe e.cpu (preMidTr.map Prod.snd)) =
      ["lantern_get_randao_mix", "lantern_sha256_short"] := by
    rw [hObsPre, calls_append, calls_append, hCallsPre1, hCallsMix, hCallsMid]; rfl

  have hLenPre : preMidTr.length = 27 := by
    dsimp only [preMidTr, preTr1, pre12, midTr]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [hLenMix]

  have hAccPre1_F : fnDataBytes e false (observe e.cpu (preTr1.map Prod.snd)) =
      (List.map (fun j => addr a.epoch + BitVec.ofNat 64 j) (List.range 8)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) ++
      (List.map (fun j => addr a.domain_type + BitVec.ofNat 64 j) (List.range 4)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    have hrsi1' : s1.regs.get .rsi = addr a.epoch := hRsi1
    have hrdx7' : s7.regs.get .rdx = addr a.domain_type := by rw [hRegs7, hRegs6, hRdx5]
    dsimp only [fnDataBytes, fnAccessList, preTr1, pre12]
    simp only [List.map_cons, List.map_nil, observe, List.cons_append, List.nil_append,
      ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw,
      ← hs8_raw, ← hs9_raw, ← hs10_raw, ← hs11_raw, ← hs12_raw,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      acc_i00, acc_i04, acc_i07, acc_i0e, acc_i11, acc_i13, acc_i18, acc_i1d, acc_i20, acc_i24,
      acc_i29, acc_i2e, acc_i33]
    simp [hrsi1', hrdx7', DataAccess.addresses, List.filter_append]

  have hAccPre1_T : fnDataBytes e true (observe e.cpu (preTr1.map Prod.snd)) = [] := by
    have hr := (e.cpu.regs.get .rsp).isLt
    have hstk5 : ∀ j < 8, stack e ((s5.regs.get .rsp + 0x30#64) + BitVec.ofNat 64 j) := fun j hj => by
      rw [hRsp5, rsp_sub_add_eq _ 72 48 (by decide)]
      have hadd : (e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat - 24 + j := by
        rw [BitVec.toNat_add, rsp_sub_toNat _ 24 hRspLo (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact hStack_in _ (by rw [hadd]; omega) (by rw [hadd]; omega)
    have hstk6 : ∀ j < 8, stack e ((s6.regs.get .rsp + 0x38#64) + BitVec.ofNat 64 j) := fun j hj => by
      rw [hRegs6, hRsp5, rsp_sub_add_eq _ 72 56 (by decide)]
      have hadd : (e.cpu.regs.get .rsp - 16#64 + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat - 16 + j := by
        rw [BitVec.toNat_add, rsp_sub_toNat _ 16 hRspLo (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact hStack_in _ (by rw [hadd]; omega) (by rw [hadd]; omega)
    have hstk8 : ∀ j < 4, stack e (s8.regs.get .rsp + BitVec.ofNat 64 j) := fun j hj => by
      rw [hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]
      have hadd : (e.cpu.regs.get .rsp - 72#64 + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat - 72 + j := by
        rw [BitVec.toNat_add, rsp_sub_toNat _ 72 hRspLo (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact hStack_in _ (by rw [hadd]; omega) (by rw [hadd]; omega)
    have hstk9 : ∀ j < 8, stack e ((s9.regs.get .rsp + 4#64) + BitVec.ofNat 64 j) := fun j hj => by
      rw [hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5, rsp_sub_add_eq _ 72 4 (by decide)]
      have hadd : (e.cpu.regs.get .rsp - 68#64 + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat - 68 + j := by
        rw [BitVec.toNat_add, rsp_sub_toNat _ 68 hRspLo (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact hStack_in _ (by rw [hadd]; omega) (by rw [hadd]; omega)
    have hstk12 : ∀ j < 8, stack e ((s12.regs.get .rsp - 8#64) + BitVec.ofNat 64 j) := fun j hj => by
      rw [hRsp12, rsp_sub_sub_eq]
      have hadd : (e.cpu.regs.get .rsp - 80#64 + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat - 80 + j := by
        rw [BitVec.toNat_add, rsp_sub_toNat _ 80 hRspLo (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact hStack_in _ (by rw [hadd]; omega) (by rw [hadd]; omega)
    have hf5' := fnDataBytes_filter_stack_range e true (s5.regs.get .rsp + 0x30#64) 8 hstk5
    have hf6' := fnDataBytes_filter_stack_range e true (s6.regs.get .rsp + 0x38#64) 8 hstk6
    have hf8' := fnDataBytes_filter_stack_range e true (s8.regs.get .rsp) 4 hstk8
    have hf9' := fnDataBytes_filter_stack_range e true (s9.regs.get .rsp + 4#64) 8 hstk9
    have hf12' := fnDataBytes_filter_stack_range e true (s12.regs.get .rsp - 8#64) 8 hstk12
    have hfilt : (fnAccessList (observe e.cpu (preTr1.map Prod.snd))).filter (·.write == true) =
        [⟨true, s5.regs.get .rsp + 0x30#64, 8⟩,
         ⟨true, s6.regs.get .rsp + 0x38#64, 8⟩,
         ⟨true, s8.regs.get .rsp, 4⟩,
         ⟨true, s9.regs.get .rsp + 4#64, 8⟩,
         ⟨true, s12.regs.get .rsp - 8#64, 8⟩] := by
      dsimp only [fnAccessList, preTr1, pre12]
      simp only [List.map_cons, List.map_nil, observe, List.cons_append, List.nil_append,
        ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw,
        ← hs8_raw, ← hs9_raw, ← hs10_raw, ← hs11_raw, ← hs12_raw,
        List.flatMap_cons, List.flatMap_nil, List.append_nil,
        acc_i00, acc_i04, acc_i07, acc_i0e, acc_i11, acc_i13, acc_i18, acc_i1d, acc_i20, acc_i24,
        acc_i29, acc_i2e, acc_i33]
      rfl
    dsimp only [fnDataBytes]
    rw [hfilt]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    dsimp only [DataAccess.addresses] at hf5' hf6' hf8' hf9' hf12' ⊢
    rw [hf5', hf6', hf8', hf9', hf12']; rfl

  have hAccMix_F : fnDataBytes e false (observe s13 (trMix.map Prod.snd)) =
      (List.map (fun j => addr (a.state + randaoMixesOffset a.preset +
          32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + j))
        (List.range 16)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) ++
      (List.map (fun j => addr (a.state + randaoMixesOffset a.preset +
          32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + 16 + j))
        (List.range 16)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    have hr := (e.cpu.regs.get .rsp).isLt
    have hstk_ep := fnDataBytes_filter_stack_range e false (addr shiftedEpNat) 8 (fun j hj => by
      rw [← hShiftedEp_eq]
      have hadd : (e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat - 24 + j := by
        rw [BitVec.toNat_add, rsp_sub_toNat _ 24 hRspLo (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact hStack_in _ (by rw [hadd]; omega) (by rw [hadd]; omega))
    have hstk_rsp := fnDataBytes_filter_stack_range e false (s13.regs.get .rsp) 8 (fun j hj => by
      rw [hRsp13_eq]
      have hadd : (e.cpu.regs.get .rsp - 80#64 + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat - 80 + j := by
        rw [BitVec.toNat_add, rsp_sub_toNat _ 80 hRspLo (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact hStack_in _ (by rw [hadd]; omega) (by rw [hadd]; omega))
    unfold fnDataBytes
    rw [hMixAccF, hS13_shiftedEp]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [hstk_ep, hstk_rsp, List.nil_append, List.append_nil]
    have hr1 : DataAccess.addresses ⟨false, addr (a.state + randaoMixesOffset a.preset +
        32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset)), 16⟩ =
        List.map (fun j => addr (a.state + randaoMixesOffset a.preset +
          32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + j)) (List.range 16) := by
      simp only [DataAccess.addresses]; apply List.map_congr_left
      intro j hj; simp only [List.mem_range] at hj
      have hidx : shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset <
          epochsPerHistoricalVector a.preset := Nat.mod_lt _ (by cases a.preset <;> decide)
      have hrand := randao_fits a.preset
      exact addr_add_nat _ j (by unfold Fits at hStateFit; omega)
    have hr2 : DataAccess.addresses ⟨false, addr (a.state + randaoMixesOffset a.preset +
        32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + 16), 16⟩ =
        List.map (fun j => addr (a.state + randaoMixesOffset a.preset +
          32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + 16 + j)) (List.range 16) := by
      simp only [DataAccess.addresses]; apply List.map_congr_left
      intro j hj; simp only [List.mem_range] at hj
      have hidx : shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset <
          epochsPerHistoricalVector a.preset := Nat.mod_lt _ (by cases a.preset <;> decide)
      have hrand := randao_fits a.preset
      exact addr_add_nat _ j (by unfold Fits at hStateFit; omega)
    rw [hr1, hr2]
  have hAccMix_T : fnDataBytes e true (observe s13 (trMix.map Prod.snd)) = [] := by
    have hr := (e.cpu.regs.get .rsp).isLt
    have hstk_o0 := fnDataBytes_filter_stack_range e true (addr scratchOutNat) 16 (fun j hj => by
      rw [← hScratchOut_eq]
      have hadd : (e.cpu.regs.get .rsp - 60#64 + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat - 60 + j := by
        rw [BitVec.toNat_add, rsp_sub_toNat _ 60 hRspLo (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact hStack_in _ (by rw [hadd]; omega) (by rw [hadd]; omega))
    have hstk_o1 := fnDataBytes_filter_stack_range e true (addr (scratchOutNat + 16)) 16 (fun j hj => by
      have hadd : addr (scratchOutNat + 16) = e.cpu.regs.get .rsp - 44#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [addr, BitVec.toNat_ofNat, rsp_sub_toNat _ 44 hRspLo (by decide)]
        simp only [scratchOutNat]; rw [rsp_sub_toNat _ 60 hRspLo (by decide), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hadd]
      have hadd2 : (e.cpu.regs.get .rsp - 44#64 + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat - 44 + j := by
        rw [BitVec.toNat_add, rsp_sub_toNat _ 44 hRspLo (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact hStack_in _ (by rw [hadd2]; omega) (by rw [hadd2]; omega))
    unfold fnDataBytes
    rw [hMixAccT]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    rw [hstk_o0, hstk_o1, List.nil_append]

  have hAccMid_F : fnDataBytes e false (observe fMix (midTr.map Prod.snd)) = [] := by
    have hr := (e.cpu.regs.get .rsp).isLt
    have hstk15 := fnDataBytes_filter_stack_range e false (s15.regs.get .rsp + 0x38#64) 8 (fun j hj => by
      rw [hRegs15 _ (by decide), hRegs14 _ (by decide), hfMix_rsp_eq, rsp_sub_add_eq _ 72 56 (by decide)]
      have hadd : (e.cpu.regs.get .rsp - 16#64 + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat - 16 + j := by
        rw [BitVec.toNat_add, rsp_sub_toNat _ 16 hRspLo (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact hStack_in _ (by rw [hadd]; omega) (by rw [hadd]; omega))
    dsimp only [fnDataBytes, fnAccessList, midTr]
    simp only [List.map_cons, List.map_nil, observe, ← hs14_raw, ← hs15_raw, ← hs16_raw,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      acc_i38, acc_i3b, acc_i40, acc_i45,
      List.filter_cons, List.filter_nil, List.filter_append, List.nil_append, List.append_nil]
    simpa [DataAccess.addresses] using hstk15
  have hAccMid_T : fnDataBytes e true (observe fMix (midTr.map Prod.snd)) = [] := by
    have hr := (e.cpu.regs.get .rsp).isLt
    have hstk16 := fnDataBytes_filter_stack_range e true (s16.regs.get .rsp - 8#64) 8 (fun j hj => by
      rw [hRsp16_eq, rsp_sub_sub_eq]
      have hadd : (e.cpu.regs.get .rsp - 80#64 + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat - 80 + j := by
        rw [BitVec.toNat_add, rsp_sub_toNat _ 80 hRspLo (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact hStack_in _ (by rw [hadd]; omega) (by rw [hadd]; omega))
    dsimp only [fnDataBytes, fnAccessList, midTr]
    simp only [List.map_cons, List.map_nil, observe, ← hs14_raw, ← hs15_raw, ← hs16_raw,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      acc_i38, acc_i3b, acc_i40, acc_i45,
      List.filter_cons, List.filter_nil, List.filter_append, List.nil_append, List.append_nil]
    simpa [DataAccess.addresses] using hstk16

  have hAccPre_F : fnDataBytes e false (observe e.cpu (preMidTr.map Prod.snd)) =
      ((List.map (fun j => addr a.epoch + BitVec.ofNat 64 j) (List.range 8)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) ++
      (List.map (fun j => addr a.domain_type + BitVec.ofNat 64 j) (List.range 4)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) ++
      (List.map (fun j => addr (a.state + randaoMixesOffset a.preset +
          32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + j))
        (List.range 16)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) ++
      (List.map (fun j => addr (a.state + randaoMixesOffset a.preset +
          32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + 16 + j))
        (List.range 16)).filter
        (fun p => !decide (stack e p) && !decide (code e p))) := by
    rw [hObsPre, fnDataBytes_append, fnDataBytes_append, hAccPre1_F, hAccMix_F, hAccMid_F,
      List.append_nil]
    simp only [List.append_assoc]
  have hAccPre_T : fnDataBytes e true (observe e.cpu (preMidTr.map Prod.snd)) = [] := by
    rw [hObsPre, fnDataBytes_append, fnDataBytes_append, hAccPre1_T, hAccMix_T, hAccMid_T]; rfl

  have hStkPre : ∀ x ∈ observe e.cpu (preMidTr.map Prod.snd),
      (e.cpu.regs.get .rsp + 8#64 - x.1.regs.get .rsp).toNat ≤ 736 := by
    intro x hx
    rw [hObsPre] at hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · simp only [preTr1, pre12, observe, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
        ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw, ← hs10_raw, ← hs11_raw,
        ← hs12_raw, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact stk_use_zero _
      · rw [hRsp1]; exact stk_use_sub _ 72 (by decide)
      · rw [hRegs2 _ (by decide), hRsp1]; exact stk_use_sub _ 72 (by decide)
      · rw [hRegs3 _ (by decide), hRegs2 _ (by decide), hRsp1]; exact stk_use_sub _ 72 (by decide)
      · rw [hRegs4 _ (by decide), hRegs3 _ (by decide), hRegs2 _ (by decide), hRsp1]; exact stk_use_sub _ 72 (by decide)
      · rw [hRsp5]; exact stk_use_sub _ 72 (by decide)
      · rw [hRegs6, hRsp5]; exact stk_use_sub _ 72 (by decide)
      · rw [hRegs7, hRegs6, hRsp5]; exact stk_use_sub _ 72 (by decide)
      · rw [hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]; exact stk_use_sub _ 72 (by decide)
      · rw [hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]; exact stk_use_sub _ 72 (by decide)
      · rw [hRegs10, hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]; exact stk_use_sub _ 72 (by decide)
      · rw [hRegs11 _ (by decide), hRegs10, hRegs9, hRegs8 _ (by decide), hRegs7, hRegs6, hRsp5]; exact stk_use_sub _ 72 (by decide)
      · rw [hRsp12]; exact stk_use_sub _ 72 (by decide)
    · have hxrsp := (hObsMix x hx).1
      rw [hxrsp, hRsp13_eq]; exact stk_use_sub _ 80 (by decide)
    · simp only [midTr, observe, List.map_cons, List.map_nil, ← hs14_raw, ← hs15_raw,
        ← hs16_raw, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hfMix_rsp_eq]; exact stk_use_sub _ 72 (by decide)
      · rw [hRegs14 _ (by decide), hfMix_rsp_eq]; exact stk_use_sub _ 72 (by decide)
      · rw [hRegs15 _ (by decide), hRegs14 _ (by decide), hfMix_rsp_eq]; exact stk_use_sub _ 72 (by decide)
      · rw [hRsp16_eq]; exact stk_use_sub _ 72 (by decide)

  exact ⟨sPre, preMidTr, hRunPre, hClCombine, runFinalCpu_of_run hRunPre, hCallsPre, hLenPre,
    hAccPre_F, hAccPre_T, hStkPre, hLivePre, hLoadShaPre, hLoadCryptoPre, hRipPre_eq,
    hRspPre_eq, hDfPre_eq, hShaRetAddr, hShaRetCan, hPre_outside_stack, hPre_ret_slot,
    hPre_msg_eq, hPre_args, hPre_saved⟩

private theorem eval_fn_overflow (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : HasCalleePreset e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 736)
    (hNoOv : ¬(u64At m a.epoch + seedLookaheadOffset a.preset < 2 ^ 64)) :
    ∃ tr f,
      Run e.fetch e.cpu tr f ∧
      closes 0 tr = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (fnProject e f tr) ∧
      Returned e f ∧
      (fnProject e f tr).calls = [] ∧
      (fnProject e f tr).steps = 8 ∧
      (fnProject e f tr).writes = [] ∧
      (fnProject e f tr).reads =
        (List.map (fun j => addr a.epoch + BitVec.ofNat 64 j) (List.range 8)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) := by
  rcases hent with ⟨hStateAlign, hStateFit, hEpAlign, hEpFit, hDomAlign, hDomFit,
    hOutAlign, hOutFit, hOutApartState, hOutApartEp, hOutApartDom, hOvSplit⟩
  rcases hfix with ⟨htextSize, hentryOff, hvalid, hbaseFit, hcan1, hcan2, hcan3,
    hcanShaReg, hname1, hname2, hname3, hfetchEq, hloadedEq⟩
  have hload0 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base e.cpu.mem ∧
      bytesLoaded (mixBytes a.preset) (e.base + 128#64) e.cpu.mem ∧
      bytesLoaded (shaShortBytes dispCrypto) (e.base + 192#64) e.cpu.mem ∧
      Crypto.X86_64.ImageLoaded (e.base + 272#64) e.cpu.mem := by
    have := hadm.loaded; rw [hloadedEq] at this; exact this
  rcases hload0 with ⟨hLoadCaller0, hLoadMix0, hLoadSha0, hLoadCrypto0⟩
  have hLive0 : e.cpu.ms = none := hadm.live
  have hRip0 : e.cpu.rip = e.base := by
    have := hadm.pc; rw [hentryOff] at this; simpa using this
  have hDf0 : e.cpu.flags.df = false := hadm.direction
  have hStkFits : 736 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧
      (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
    have := hadm.stackFits; rw [hbound] at this; exact this
  have hRspLo : 728 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  have hRspHi : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hStkFits.2
  have hRspFit : Fits (e.cpu.regs.get .rsp).toNat 8 := by unfold Fits; omega
  have hRetCan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true :=
    hadm.returnCanonical
  have hMem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hArgLen : (argsList a).length = 4 := rfl
  have hArgRdi : e.cpu.regs.get .rdi = BitVec.ofNat 64 a.state := by
    simpa [argsList, GetSeed.argsList, sysvArgRegs] using hadm.argValues 0 (by simp [argsList, GetSeed.argsList])
  have hArgRsi : e.cpu.regs.get .rsi = BitVec.ofNat 64 a.epoch := by
    simpa [argsList, GetSeed.argsList, sysvArgRegs] using hadm.argValues 1 (by simp [argsList, GetSeed.argsList])
  have hArgRdx : e.cpu.regs.get .rdx = BitVec.ofNat 64 a.domain_type := by
    simpa [argsList, GetSeed.argsList, sysvArgRegs] using hadm.argValues 2 (by simp [argsList, GetSeed.argsList])
  have hArgRcx : e.cpu.regs.get .rcx = BitVec.ofNat 64 a.out := by
    simpa [argsList, GetSeed.argsList, sysvArgRegs] using hadm.argValues 3 (by simp [argsList, GetSeed.argsList])
  have hFetchCaller : ∀ (s : Cpu) (off : Nat) (i : Instr),
      bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s.mem →
      s.rip = e.base + BitVec.ofNat 64 off →
      instrAt a.preset dispMix dispSha off = some i →
      off + i.len ≤ 89 →
      e.fetch s = some i := by
    intro s off i hl hr hi hlt
    rw [hfetchEq]
    apply fetchAt_caller_agree e.base a.preset hbaseFit
    exact fetchAt_of_loaded (linkedBytes a.preset dispMix dispSha) (instrAt a.preset dispMix dispSha)
      e.base s off i hl hr hi (by rw [linkedBytes_size]; exact hlt) (by omega)
  have hStack_in : ∀ p,
      (e.cpu.regs.get .rsp).toNat - 80 ≤ p.toNat →
      p.toNat < (e.cpu.regs.get .rsp).toNat + 8 →
      stack e p := by
    intro p hp_lo hp_hi
    show (p - (e.cpu.regs.get .rsp + 8#64 - BitVec.ofNat 64 e.bound)).toNat < e.bound
    rw [hbound]
    exact bv_stk_lt728_nat (e.cpu.regs.get .rsp) p hRspLo (by omega) hp_hi
  have hStack_rsp0 : ∀ j < 8, stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj
    have hr := (e.cpu.regs.get .rsp).isLt
    have hj_add : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    apply hStack_in <;> rw [hj_add] <;> omega
  have hCodeOfStk : ∀ p, stack e p → ¬((p - e.base).toNat < 89) := fun p hstk hp =>
    (hadm.stackApart p hstk).1 (by show (p - e.base).toNat < e.textSize; rw [htextSize]; omega)

  -- Common steps 0..4
  have hf0 : e.fetch e.cpu = some i00 :=
    hFetchCaller e.cpu 0 i00 hLoadCaller0 (by rw [hRip0]; simp) rfl (by decide)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i00 e.cpu := ⟨_, rfl⟩
  have ⟨hLive1, hMem1, hRip1, hDf1, hRsp1, hRegs1⟩ := step_i00 e.cpu hLive0
  rw [← hs1_raw] at hLive1 hMem1 hRip1 hDf1 hRsp1 hRegs1
  have hLoadCaller1 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s1.mem := by
    rw [hMem1]; exact hLoadCaller0
  have hf1 : e.fetch s1 = some i04 :=
    hFetchCaller s1 4 i04 hLoadCaller1 (by rw [hRip1, hRip0]) rfl (by decide)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i04 s1 := ⟨_, rfl⟩
  have ⟨hLive2, hMem2, hRip2, hDf2, hRax2, hRegs2⟩ := step_i04 s1 hLive1
  rw [← hs2_raw] at hLive2 hMem2 hRip2 hDf2 hRax2 hRegs2
  have hLoadCaller2 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s2.mem := by
    rw [hMem2]; exact hLoadCaller1
  have hf2 : e.fetch s2 = some (i07 a.preset) :=
    hFetchCaller s2 7 (i07 a.preset) hLoadCaller2 (by rw [hRip2, hRip1, hRip0, BitVec.add_assoc]; rfl)
      rfl (by cases a.preset <;> decide)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step (i07 a.preset) s2 := ⟨_, rfl⟩
  have ⟨hLive3, hMem3, hRip3, hDf3, hR8_3, hRegs3⟩ := step_i07 a.preset s2 hLive2
  rw [← hs3_raw] at hLive3 hMem3 hRip3 hDf3 hR8_3 hRegs3
  have hLoadCaller3 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s3.mem := by
    rw [hMem3]; exact hLoadCaller2
  have hf3 : e.fetch s3 = some i0e :=
    hFetchCaller s3 14 i0e hLoadCaller3 (by rw [hRip3, hRip2, hRip1, hRip0, BitVec.add_assoc, BitVec.add_assoc]; cases a.preset <;> rfl)
      rfl (by decide)
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i0e s3 := ⟨_, rfl⟩
  have ⟨hLive4, hMem4, hRip4, hDf4, hCf4, hR8_4, hRegs4⟩ := step_i0e s3 hLive3
  rw [← hs4_raw] at hLive4 hMem4 hRip4 hDf4 hCf4 hR8_4 hRegs4
  have hLoadCaller4 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s4.mem := by
    rw [hMem4]; exact hLoadCaller3

  have hRsi1 : s1.regs.get .rsi = addr a.epoch := by
    rw [hRegs1 _ (by decide), hArgRsi]
  have hRax3 : s3.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hRegs3 _ (by decide), hRax2, hMem1, hRsi1]
    apply BitVec.eq_of_toNat_eq
    rw [readSize_q_u64At e.cpu.mem m a.epoch hMem0 hEpFit, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Lantern.Reference.GetRandaoMix.u64At_lt m a.epoch)]
  have hR8_3_eq : s3.regs.get .r8 = BitVec.ofNat 64 (seedLookaheadOffset a.preset) := hR8_3
  have hSeedOff_lt : seedLookaheadOffset a.preset < 2 ^ 64 := by
    cases a.preset <;> decide
  have hCf4_eq : s4.flags.cf =
      decide (2 ^ 64 ≤ u64At m a.epoch + seedLookaheadOffset a.preset) := by
    rw [hCf4, hR8_3_eq, hRax3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hSeedOff_lt,
      Nat.mod_eq_of_lt (Lantern.Reference.GetRandaoMix.u64At_lt m a.epoch),
      Nat.add_comm]
  have hRip4_eq : s4.rip = e.base + 17#64 := by
    rw [hRip4, hRip3, hRip2, hRip1, hRip0, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; cases a.preset <;> rfl
  have hCanJcc : canonical (s4.rip + 2#64 + 0x3c#64) = true := by
    rw [hRip4_eq]
    have h79 : (e.base + 17#64 + 2#64 + 0x3c#64) = e.base + 79#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [h79]
    exact (hLoadCaller4.2 ⟨79, by rw [linkedBytes_size]; decide⟩).1

  have hf4 : e.fetch s4 = some i11 :=
    hFetchCaller s4 17 i11 hLoadCaller4 hRip4_eq rfl (by decide)
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i11 s4 := ⟨_, rfl⟩
  have ⟨hLive5, hMem5, hRip5, hDf5, hRegs5⟩ := step_i11 s4 hLive4 hCanJcc
  rw [← hs5_raw] at hLive5 hMem5 hRip5 hDf5 hRegs5
  have hLoadCaller5 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s5.mem := by
    rw [hMem5]; exact hLoadCaller4
  have hRsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp - 72#64 := by
    rw [hRegs5, hRegs4 _ (by decide), hRegs3 _ (by decide), hRegs2 _ (by decide), hRsp1]
  have hMem5_eq : s5.mem = e.cpu.mem := by
    rw [hMem5, hMem4, hMem3, hMem2, hMem1]
  have hDf5_eq : s5.flags.df = false := by
    rw [hDf5, hDf4, hDf3, hDf2, hDf1, hDf0]

  -- Helper for `calleeSaved` preservation across s0..s5
  have hSaved5 : ∀ g, g ∈ sysvCalleeSaved → s5.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r8 := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
    rw [hRegs5, hRegs4 g hne.2.2, hRegs3 g hne.2.2, hRegs2 g hne.2.1, hRegs1 g hne.1]

  have hOvV : 2 ^ 64 ≤ u64At m a.epoch + epochsPerHistoricalVector a.preset := by
    have hle : seedLookaheadOffset a.preset ≤ epochsPerHistoricalVector a.preset := by
      cases a.preset <;> decide
    omega
  have hCf4_true : s4.flags.cf = true := by
    rw [hCf4_eq]; exact decide_eq_true (by omega)
  have hRip5_eq : s5.rip = e.base + 79#64 := by
    rw [hRip5, hCf4_true]; simp [hRip4_eq, BitVec.add_assoc]

  -- Step 5: `i4f` (`mov $4, %eax`) at +79 -> +84
  have hf5 : e.fetch s5 = some i4f :=
    hFetchCaller s5 79 i4f hLoadCaller5 hRip5_eq rfl (by decide)
  obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i4f s5 := ⟨_, rfl⟩
  have ⟨hLive6, hMem6, hRip6, hDf6, hRax6, hRegs6⟩ := step_i4f s5 hLive5
  rw [← hs6_raw] at hLive6 hMem6 hRip6 hDf6 hRax6 hRegs6
  have hLoadCaller6 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s6.mem := by
    rw [hMem6]; exact hLoadCaller5

  -- Step 6: `i54` (`add $72, %rsp`) at +84 -> +88
  have hRip6_eq : s6.rip = e.base + 84#64 := by
    rw [hRip6, hRip5_eq, BitVec.add_assoc]; rfl
  have hf6 : e.fetch s6 = some i54 :=
    hFetchCaller s6 84 i54 hLoadCaller6 hRip6_eq rfl (by decide)
  obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i54 s6 := ⟨_, rfl⟩
  have ⟨hLive7, hMem7, hRip7, hDf7, hRsp7, hRegs7⟩ := step_add_rsp_72 s6 hLive6
  rw [← hs7_raw] at hLive7 hMem7 hRip7 hDf7 hRsp7 hRegs7
  have hLoadCaller7 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s7.mem := by
    rw [hMem7]; exact hLoadCaller6
  have hRsp7_eq : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hRsp7, hRegs6 _ (by decide), hRsp5, BitVec.sub_add_cancel]
  have hRip7_eq : s7.rip = e.base + 88#64 := by
    rw [hRip7, hRip6_eq, BitVec.add_assoc]; rfl
  have hMem7_eq : s7.mem = e.cpu.mem := by rw [hMem7, hMem6, hMem5_eq]
  have hRetCan7 : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
    rw [hMem7_eq, hRsp7_eq]; exact hRetCan

  -- Step 7: `i58` (`ret`) at +88
  have hf7 : e.fetch s7 = some i58 :=
    hFetchCaller s7 88 i58 hLoadCaller7 hRip7_eq rfl (by decide)
  obtain ⟨f, hf_raw⟩ : ∃ f, f = X86.step i58 s7 := ⟨_, rfl⟩
  have ⟨hLiveF, hMemF, hRipF, hRspF, hRegsF, hDfF⟩ := step_ret s7 hLive7 hRetCan7
  rw [← hf_raw] at hLiveF hMemF hRipF hRspF hRegsF hDfF

  let tr : List (Val × Instr) :=
    [(e.cpu.rip, i00), (s1.rip, i04), (s2.rip, i07 a.preset), (s3.rip, i0e), (s4.rip, i11),
     (s5.rip, i4f), (s6.rip, i54), (s7.rip, i58)]
  have hRunAll : Run e.fetch e.cpu tr f := by
    dsimp only [tr]
    exact .step hLive0 hf0 (by rw [← hs1_raw]; exact .step hLive1 hf1 (by rw [← hs2_raw]; exact .step hLive2 hf2 (by rw [← hs3_raw]; exact .step hLive3 hf3 (by rw [← hs4_raw]; exact .step hLive4 hf4 (by rw [← hs5_raw]; exact .step hLive5 hf5 (by rw [← hs6_raw]; exact .step hLive6 hf6 (by rw [← hs7_raw]; exact .step hLive7 hf7 (by rw [← hf_raw]; exact .nil _))))))))
  have hClAll : closes 0 tr = true := by
    cases a.preset <;> rfl
  have hRaxF : f.regs.get .rax = 4#64 := by
    rw [hRegsF .rax (by decide), hRegs7 .rax (by decide), hRax6]
  have hMemF_eq : f.mem = e.cpu.mem := by rw [hMemF, hMem7_eq]
  have hObs_ov : observe e.cpu (tr.map Prod.snd) =
      [(e.cpu, i00), (s1, i04), (s2, i07 a.preset), (s3, i0e), (s4, i11),
       (s5, i4f), (s6, i54), (s7, i58)] := by
    simp [tr, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw]
  have hReadsOv : (fnProject e f tr).reads =
      (List.map (fun j => addr a.epoch + BitVec.ofNat 64 j) (List.range 8)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    have hstk7 := fnDataBytes_filter_stack_range e false (s7.regs.get .rsp) 8 (fun j hj => by
      rw [hRsp7_eq]; exact hStack_rsp0 j hj)
    have hacc : fnAccessList (observe e.cpu (tr.map Prod.snd)) =
        [⟨false, addr a.epoch, 8⟩, ⟨false, s7.regs.get .rsp, 8⟩] := by
      dsimp only [fnAccessList]
      rw [hObs_ov]
      simp only [List.flatMap_cons, List.flatMap_nil, acc_i00, acc_i04, acc_i07, acc_i0e, acc_i11,
        acc_i4f, acc_i54, acc_i58, List.append_nil, List.nil_append, hRsi1]
      rfl
    dsimp only [fnProject, fnDataBytes]
    rw [hacc]
    change ((List.map (fun j => addr a.epoch + BitVec.ofNat 64 j) (List.range 8)) ++
        (List.map (fun j => s7.regs.get .rsp + BitVec.ofNat 64 j) (List.range 8))).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = _
    dsimp only [DataAccess.addresses] at hstk7
    rw [List.filter_append, hstk7, List.append_nil]
  have hWritesOv : (fnProject e f tr).writes = [] := by
    have hacc : fnAccessList (observe e.cpu (tr.map Prod.snd)) =
        [⟨false, s1.regs.get .rsi, 8⟩, ⟨false, s7.regs.get .rsp, 8⟩] := by
      dsimp only [fnAccessList]
      rw [hObs_ov]
      simp only [List.flatMap_cons, List.flatMap_nil, acc_i00, acc_i04, acc_i07, acc_i0e, acc_i11,
        acc_i4f, acc_i54, acc_i58, List.append_nil, List.nil_append]
      rfl
    dsimp only [fnProject, fnDataBytes]
    rw [hacc]
    rfl
  have hCallsOv : (fnProject e f tr).calls = [] := by
    have hc0 : callName e e.cpu i00 = none := rfl
    have hc1 : callName e s1 i04 = none := rfl
    have hc2 : callName e s2 (i07 a.preset) = none := by cases a.preset <;> rfl
    have hc3 : callName e s3 i0e = none := rfl
    have hc4 : callName e s4 i11 = none := rfl
    have hc5 : callName e s5 i4f = none := rfl
    have hc6 : callName e s6 i54 = none := rfl
    have hc7 : callName e s7 i58 = none := rfl
    dsimp only [fnProject, calls]
    rw [hObs_ov]
    simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  have hStackOv : (fnProject e f tr).stack ≤ 736 := by
    dsimp only [fnProject, stackUse]
    rw [hObs_ov]
    apply foldl_max_le _ _ 0 736 (by omega)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stk_use_zero _
    · rw [hRsp1]; exact stk_use_sub _ 72 (by decide)
    · rw [hRegs2 _ (by decide), hRsp1]; exact stk_use_sub _ 72 (by decide)
    · rw [hRegs3 _ (by decide), hRegs2 _ (by decide), hRsp1]; exact stk_use_sub _ 72 (by decide)
    · rw [hRegs4 _ (by decide), hRegs3 _ (by decide), hRegs2 _ (by decide), hRsp1]; exact stk_use_sub _ 72 (by decide)
    · rw [hRsp5]; exact stk_use_sub _ 72 (by decide)
    · rw [hRegs6 _ (by decide), hRsp5]; exact stk_use_sub _ 72 (by decide)
    · rw [hRsp7_eq]; exact stk_use_zero _
  have hGuarOv : spec.Guarantees .x86_64 stepBound (stack e) m a (fnProject e f tr) :=
    { result := by
        show GetSeed.spec.result m a (f.regs.get .rax).toNat (fnProject e f tr).after
        dsimp only [GetSeed.spec, GetSeed.result]
        rw [ethLibSeed_eq_overflow m a hOvV, show (f.regs.get .rax).toNat = Status.INVALID_OVERFLOW by rw [hRaxF]; rfl]
        refine ⟨rfl, fun p _ => ?_⟩
        change f.mem.read p = m p
        rw [hMemF_eq, hMem0]
      writes := fun p hp => by rw [hWritesOv] at hp; cases hp
      reads := fun p hp => by
        left
        rw [hReadsOv] at hp
        simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
        right; left; unfold Within; unfold Fits at hEpFit
        rw [addr_add_nat a.epoch j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      unchanged := fun p _ _ _ => by change f.mem.read p = m p; rw [hMemF_eq, hMem0]
      rollback := fun _ _ hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hCallsOv] at hc; cases hc
      stack := hStackOv
      steps := by
        dsimp only [fnProject, tr, stepBound]
        rw [ite_eq_right hNoOv]; simp
      effects := rfl }
  have hRetOv : Returned e f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hRipF, hMem7_eq, hRsp7_eq]
    · rw [hRspF, hRsp7_eq]; rfl
    · intro g hg
      have hne : g ≠ .rsp ∧ g ≠ .rax := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
      rw [hRegsF g hne.1, hRegs7 g hne.1, hRegs6 g hne.2, hSaved5 g hg]
    · rw [hDfF, hDf7, hDf6, hDf5_eq]
  exact ⟨tr, f, hRunAll, hClAll, hGuarOv, hRetOv, hCallsOv, by dsimp only [fnProject, tr]; rfl, hWritesOv, hReadsOv⟩

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : HasCalleePreset e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 736) :
    ∃ tr f,
      Run e.fetch e.cpu tr f ∧
      closes 0 tr = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (fnProject e f tr) ∧
      Returned e f ∧
      (u64At m a.epoch + seedLookaheadOffset a.preset < 2 ^ 64 →
        ∃ sPre : Cpu, ∃ fSha : Cpu, ∃ trSha : List (Val × Instr),
          let eSha := mkShaEnv e sPre
          let msgAddr := (e.cpu.regs.get .rsp - 72#64).toNat
          Lantern.X86_64.lantern_sha256_short.machine.admissible eSha sPre.mem.read ⟨msgAddr, 44, a.out⟩ ∧
          shaShortSpec.entry sPre.mem.read ⟨msgAddr, 44, a.out⟩ ∧
          Run eSha.fetch eSha.cpu trSha fSha ∧
          closes 0 trSha = true ∧
          sPre.rip = e.base + 192#64 ∧
          sPre.regs.get .rsp = e.cpu.regs.get .rsp - 80#64 ∧
          sPre.flags.df = false ∧
          (∀ g ∈ sysvArgRegs,
            sPre.regs.get g =
              if g = .rdi then BitVec.ofNat 64 msgAddr
              else if g = .rsi then 44#64
              else if g = .rdx then BitVec.ofNat 64 a.out
              else if g = .rcx then
                BitVec.ofNat 64 (32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset))
              else if g = .r8 then
                BitVec.ofNat 64 (u64At m a.epoch + seedLookaheadOffset a.preset)
              else BitVec.ofNat 64 (readLE m a.domain_type 4)) ∧
          bytesAt sPre.mem.read msgAddr 44 = seedMsgBytes m a ∧
          (fnProject e f tr).calls = "lantern_get_randao_mix" :: "lantern_sha256_short" ::
            (project eSha fSha trSha).calls ∧
          (fnProject e f tr).steps = 29 + (project eSha fSha trSha).steps ∧
          (fnProject e f tr).reads =
            ((List.map (fun j => addr a.epoch + BitVec.ofNat 64 j) (List.range 8)).filter
              (fun p => !decide (stack e p) && !decide (code e p)) ++
            (List.map (fun j => addr a.domain_type + BitVec.ofNat 64 j) (List.range 4)).filter
              (fun p => !decide (stack e p) && !decide (code e p)) ++
            (List.map (fun j => addr (a.state + randaoMixesOffset a.preset +
                32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + j))
              (List.range 16)).filter
              (fun p => !decide (stack e p) && !decide (code e p)) ++
            (List.map (fun j => addr (a.state + randaoMixesOffset a.preset +
                32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + 16 + j))
              (List.range 16)).filter
              (fun p => !decide (stack e p) && !decide (code e p)) ++
            (project eSha fSha trSha).reads.filter
              (fun p => !decide (stack e p) && !decide (code e p))) ∧
          (fnProject e f tr).writes = (project eSha fSha trSha).writes) ∧
      (¬(u64At m a.epoch + seedLookaheadOffset a.preset < 2 ^ 64) →
        (fnProject e f tr).calls = [] ∧
        (fnProject e f tr).steps = 8 ∧
        (fnProject e f tr).writes = [] ∧
        (fnProject e f tr).reads =
          (List.map (fun j => addr a.epoch + BitVec.ofNat 64 j) (List.range 8)).filter
            (fun p => !decide (stack e p) && !decide (code e p))) := by
  by_cases hNoOv : u64At m a.epoch + seedLookaheadOffset a.preset < 2 ^ 64
  · obtain ⟨sPre, preMidTr, hRunPre, hClCombine, hExecPre, hCallsPre, hLenPre,
        hAccPre_F, hAccPre_T, hStkPre, hLivePre, hLoadShaPre, hLoadCryptoPre, hRipPre_eq,
        hRspPre_eq, hDfPre_eq, hShaRetAddr, hShaRetCan, hPre_outside_stack, hPre_ret_slot,
        hPre_msg_eq, hPre_args, hPre_saved⟩ :=
      eval_ok_pre_sha e m a hent hfix hadm hbound hNoOv
    rcases hent with ⟨hStateAlign, hStateFit, hEpAlign, hEpFit, hDomAlign, hDomFit,
      hOutAlign, hOutFit, hOutApartState, hOutApartEp, hOutApartDom, hOvSplit⟩
    rcases hfix with ⟨htextSize, hentryOff, hvalid, hbaseFit, hcan1, hcan2, hcan3,
      hcanShaReg, hname1, hname2, hname3, hfetchEq, hloadedEq⟩
    have hload0 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base e.cpu.mem :=
      (by have := hadm.loaded; rw [hloadedEq] at this; exact this.1)
    have hStkFits : 736 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧
        (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
      have := hadm.stackFits; rw [hbound] at this; exact this
    have hRspLo : 728 ≤ (e.cpu.regs.get .rsp).toNat := by omega
    have hRspHi : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hStkFits.2
    have hRspFit : Fits (e.cpu.regs.get .rsp).toNat 8 := by unfold Fits; omega
    have hRetCan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true :=
      hadm.returnCanonical
    have hMem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
    have hFetchCaller : ∀ (s : Cpu) (off : Nat) (i : Instr),
        bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s.mem →
        s.rip = e.base + BitVec.ofNat 64 off →
        instrAt a.preset dispMix dispSha off = some i →
        off + i.len ≤ 89 →
        e.fetch s = some i := by
      intro s off i hl hr hi hlt
      rw [hfetchEq]
      apply fetchAt_caller_agree e.base a.preset hbaseFit
      exact fetchAt_of_loaded (linkedBytes a.preset dispMix dispSha) (instrAt a.preset dispMix dispSha)
        e.base s off i hl hr hi (by rw [linkedBytes_size]; exact hlt) (by omega)
    have hStack_in : ∀ p,
        (e.cpu.regs.get .rsp).toNat - 80 ≤ p.toNat →
        p.toNat < (e.cpu.regs.get .rsp).toNat + 8 →
        stack e p := by
      intro p hp_lo hp_hi
      show (p - (e.cpu.regs.get .rsp + 8#64 - BitVec.ofNat 64 e.bound)).toNat < e.bound
      rw [hbound]
      exact bv_stk_lt728_nat (e.cpu.regs.get .rsp) p hRspLo (by omega) hp_hi
    have hStack_rsp0 : ∀ j < 8, stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj
      have hr := (e.cpu.regs.get .rsp).isLt
      have hj_add : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat + j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      apply hStack_in <;> rw [hj_add] <;> omega
    have hCodeOfStk : ∀ p, stack e p → ¬((p - e.base).toNat < 89) := fun p hstk hp =>
      (hadm.stackApart p hstk).1 (by show (p - e.base).toNat < e.textSize; rw [htextSize]; omega)
    have hNoOvV : u64At m a.epoch + epochsPerHistoricalVector a.preset < 2 ^ 64 := by
      rcases hOvSplit with h | h <;> omega
    let msgAddr := (e.cpu.regs.get .rsp - 72#64).toNat
    have hMsgAddr_fit : Fits msgAddr 44 := fits_rsp_sub _ 72 44 hRspLo (by decide) (by decide)
    let eSha := mkShaEnv e sPre
    let aSha : Lantern.Reference.Sha256Short.Args := ⟨msgAddr, 44, a.out⟩
    have hShaEntry : shaShortSpec.entry sPre.mem.read aSha := by
      refine ⟨by dsimp only [aSha]; unfold Fits at hMsgAddr_fit; omega, by dsimp only [aSha]; decide,
        hMsgAddr_fit, hOutAlign, hOutFit, ?_⟩
      by_contra hna
      unfold Apart at hna
      have hnot : ¬(msgAddr + 44 ≤ a.out) ∧ ¬(a.out + 32 ≤ msgAddr) := by dsimp only [aSha] at hna; omega
      let pNat := max msgAddr a.out
      have hle_m : msgAddr ≤ pNat := le_max_left _ _
      have hle_o : a.out ≤ pNat := le_max_right _ _
      have hlt_max : pNat < msgAddr + 44 ∧ pNat < a.out + 32 := by
        rcases max_choice msgAddr a.out with h | h <;> dsimp only [pNat] <;> omega
      have hm_eq : msgAddr = (e.cpu.regs.get .rsp).toNat - 72 := rsp_sub_toNat _ 72 hRspLo (by decide)
      have hp_stk : stack e (addr pNat) := by
        have hr := (e.cpu.regs.get .rsp).isLt
        have hlt : pNat < 2 ^ 64 := by unfold Fits at hMsgAddr_fit hOutFit; omega
        apply hStack_in (addr pNat)
        · rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
        · rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
      have hp_out : Within a.out 32 (addr pNat) := by
        have hlt : pNat < 2 ^ 64 := by unfold Fits at hMsgAddr_fit hOutFit; omega
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
      exact (hadm.stackApart (addr pNat) hp_stk).2.2 hp_out
    have hShaStack : ∀ p, stack eSha p → stack e p ∧ (e.cpu.regs.get .rsp - 728#64 ≤ p ∧ p < e.cpu.regs.get .rsp - 72#64) := by
      intro p hp
      change (p - (sPre.regs.get .rsp + 8#64 - BitVec.ofNat 64 656)).toNat < 656 at hp
      rw [hRspPre_eq] at hp
      have hbd := bv_sub_in_656_bounds (e.cpu.regs.get .rsp) p hRspLo hp
      have hstk : stack e p := by
        show (p - (e.cpu.regs.get .rsp + 8#64 - BitVec.ofNat 64 e.bound)).toNat < e.bound
        rw [hbound]
        exact bv_stk_lt728_nat (e.cpu.regs.get .rsp) p hRspLo hbd.1 (by omega)
      have hp_lo : e.cpu.regs.get .rsp - 728#64 ≤ p := by
        rw [BitVec.le_def, rsp_sub_toNat _ 728 hRspLo (by decide)]; exact hbd.1
      have hp_hi : p < e.cpu.regs.get .rsp - 72#64 := by
        rw [BitVec.lt_def, rsp_sub_toNat _ 72 hRspLo (by decide)]; exact hbd.2
      exact ⟨hstk, hp_lo, hp_hi⟩
    have hShaCode : ∀ p, code eSha p → code e p := by
      intro p hp
      change (p - (e.base + 192#64)).toNat < 80 + 1200 at hp
      show (p - e.base).toNat < e.textSize; rw [htextSize]
      have hb := e.base.isLt; have hp_lt := p.isLt
      have h192 : (e.base + 192#64).toNat = e.base.toNat + 192 := by
        rw [BitVec.toNat_add, show (192#64 : Val).toNat = 192 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_sub, h192] at hp; rw [BitVec.toNat_sub]
      by_cases hle : e.base.toNat + 192 ≤ p.toNat
      · rw [show 2 ^ 64 - (e.base.toNat + 192) + p.toNat = 2 ^ 64 + (p.toNat - (e.base.toNat + 192)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hp
        rw [show 2 ^ 64 - e.base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e.base.toNat) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hp; omega
    have hShaAdm : Lantern.X86_64.lantern_sha256_short.machine.admissible eSha sPre.mem.read aSha := by
      have hdisp : (e.base + 272#64) - ((e.base + 192#64) + 56#64) = 24#64 := by bv_omega
      refine ⟨⟨rfl, rfl, ?_, e.base + 272#64, ?_, ?_, ?_, hcanShaReg, ?_, ?_, ?_⟩, ?_, rfl⟩
      · dsimp only [eSha, mkShaEnv]
        have hb := e.base.isLt
        rw [BitVec.toNat_add, show (192#64 : Val).toNat = 192 from rfl, Nat.mod_eq_of_lt (by omega)]
        omega
      · simpa [eSha, mkShaEnv] using hname3
      · dsimp only [eSha, mkShaEnv]
        have hb := e.base.isLt
        rw [BitVec.toNat_add, show (192#64 : Val).toNat = 192 from rfl, Nat.mod_eq_of_lt (by omega),
          BitVec.toNat_add, show (272#64 : Val).toNat = 272 from rfl, Nat.mod_eq_of_lt (by omega)]
        omega
      · dsimp only [eSha, mkShaEnv]
        have hb := e.base.isLt
        rw [BitVec.toNat_add, show (272#64 : Val).toNat = 272 from rfl, Nat.mod_eq_of_lt (by omega),
          BitVec.toNat_add, show (192#64 : Val).toNat = 192 from rfl, Nat.mod_eq_of_lt (by omega),
          shaImage_size]
      · dsimp only [eSha, mkShaEnv]; rw [hdisp]; rfl
      · dsimp only [eSha, mkShaEnv]; rw [hdisp]; rfl
      · dsimp only [eSha, mkShaEnv]; rw [hdisp]; rfl
      · refine
          { valid := trivial
            loaded := ⟨hLoadShaPre, hLoadCryptoPre⟩
            live := hLivePre
            pc := by change sPre.rip = (e.base + 192#64) + 0#64; rw [hRipPre_eq]; simp
            memory := fun _ => rfl
            argCount := by simp [Lantern.Reference.Sha256Short.argsList]
            argFit := by
              intro x hx
              simp only [Lantern.Reference.Sha256Short.argsList, aSha, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · have := hMsgAddr_fit; unfold Fits at this; omega
              · decide
              · have := hOutFit; unfold Fits at this; omega
            argValues := by
              intro i hi
              simp only [Lantern.Reference.Sha256Short.argsList, List.length_cons, List.length_nil] at hi
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
              · simpa [eSha, mkShaEnv, sysvArgRegs, Lantern.Reference.Sha256Short.argsList, aSha, msgAddr] using
                  hPre_args .rdi (by simp [sysvArgRegs])
              · simpa [eSha, mkShaEnv, sysvArgRegs, Lantern.Reference.Sha256Short.argsList, aSha] using
                  hPre_args .rsi (by simp [sysvArgRegs])
              · simpa [eSha, mkShaEnv, sysvArgRegs, Lantern.Reference.Sha256Short.argsList, aSha] using
                  hPre_args .rdx (by simp [sysvArgRegs])
            direction := hDfPre_eq
            aligned := by
              change (sPre.regs.get .rsp).toNat % 16 = 8
              have hr := (e.cpu.regs.get .rsp).isLt
              rw [hRspPre_eq, rsp_sub_toNat _ 80 hRspLo (by decide)]
              have ha := hadm.aligned
              omega
            stackFits := by
              change (656 ≤ (sPre.regs.get .rsp).toNat + 8 ∧ (sPre.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
              have hr := (e.cpu.regs.get .rsp).isLt
              rw [hRspPre_eq, rsp_sub_toNat _ 80 hRspLo (by decide)]
              omega
            returnCanonical := by
              change canonical (sPre.mem.readSize .q (sPre.regs.get .rsp)) = true
              rw [hShaRetAddr]; exact hShaRetCan
            stackApart := by
              intro p hp
              have ⟨hstk_p, _, _⟩ := hShaStack p hp
              have ⟨hnc, _, hnw⟩ := hadm.stackApart p hstk_p
              refine ⟨fun hc => hnc (hShaCode p hc), ?_, hnw⟩
              intro hr
              change Within aSha.bytes aSha.n p at hr
              unfold Within at hr
              rw [show aSha.bytes = (e.cpu.regs.get .rsp).toNat - 72 from rsp_sub_toNat _ 72 hRspLo (by decide),
                show aSha.n = 44 from rfl] at hr
              have ⟨_, _, hhi⟩ := hShaStack p hp
              rw [BitVec.lt_def, rsp_sub_toNat _ 72 hRspLo (by decide)] at hhi
              omega
            dataApart := fun p hp hc => hadm.dataApart p hp (hShaCode p hc)
            codePerm := fun p hc => hadm.codePerm p (hShaCode p hc)
            stackPerm := fun p hp => hadm.stackPerm p (hShaStack p hp).1
            readPerm := fun p hr => by
              change Within aSha.bytes aSha.n p at hr
              unfold Within at hr
              rw [show aSha.bytes = (e.cpu.regs.get .rsp).toNat - 72 from rsp_sub_toNat _ 72 hRspLo (by decide),
                show aSha.n = 44 from rfl] at hr
              have hstk_p : stack e p := by
                have := (e.cpu.regs.get .rsp).isLt
                exact hStack_in p (by omega) (by omega)
              exact (hadm.stackPerm p hstk_p).1
            writePerm := fun p hw => hadm.writePerm p hw }
    have hShaWitness := Lantern.X86_64.lantern_sha256_short.equal eSha sPre.mem.read aSha hShaEntry hShaAdm
    rcases hShaWitness with ⟨⟨fSha, _, trSha, hRunSha, hClSha, rfl⟩, hShaSpec⟩
    obtain ⟨hGuarSha, hRetSha⟩ := hShaSpec fSha (project eSha fSha trSha) ⟨trSha, hRunSha, hClSha, rfl⟩
    have hShaRetRip : fSha.rip = e.base + 74#64 := by
      have := hRetSha.1; dsimp only [eSha, mkShaEnv] at this; rw [this, hShaRetAddr]
    have hShaLive : fSha.ms = none :=
      Run.closes_live_of_rip_ne_74 e.base hbaseFit hRunSha hClSha hShaRetRip
    have hShaRetRsp : fSha.regs.get .rsp = e.cpu.regs.get .rsp - 72#64 := by
      have := hRetSha.2.1; dsimp only [eSha, mkShaEnv] at this
      rw [this, hRspPre_eq]
      change e.cpu.regs.get .rsp - 80#64 + 8#64 = e.cpu.regs.get .rsp - 72#64
      exact rsp_sub_add_eq _ 80 8 (by decide)
    have hfSha_outside_out_and_stk : ∀ p, ¬stack e p → ¬Within a.out 32 p → fSha.mem.read p = m p := by
      intro p hns hno
      have hns_sha : ¬Lantern.X86_64.lantern_sha256_short.machine.stack eSha p := fun hs => hns (hShaStack p hs).1
      have h1 : (project eSha fSha trSha).after p = sPre.mem.read p :=
        hGuarSha.unchanged p hno (fun hf => False.elim hf) hns_sha
      change fSha.mem.read p = sPre.mem.read p at h1
      exact h1.trans (hPre_outside_stack p hns)
    have hLoadCallerSha : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base fSha.mem :=
      bytesLoaded_preserved (fun p hp =>
        (hfSha_outside_out_and_stk p
          (fun hstk => hCodeOfStk p hstk (by rw [linkedBytes_size] at hp; exact hp))
          (fun hw => hadm.dataApart p hw (by show (p - e.base).toNat < e.textSize; rw [htextSize]; rw [linkedBytes_size] at hp; omega))).trans
          (hMem0 p).symm)
        hload0
    have hfSha_retTarget : fSha.mem.readSize .q (e.cpu.regs.get .rsp) =
        e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      apply readSize_q_congr hRspFit
      intro j hj
      have hr := (e.cpu.regs.get .rsp).isLt
      have hj_add : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat + j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hns_sha : ¬Lantern.X86_64.lantern_sha256_short.machine.stack eSha (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro hs; have ⟨_, _, hhi⟩ := hShaStack _ hs
        rw [BitVec.lt_def, hj_add, rsp_sub_toNat _ 72 hRspLo (by decide)] at hhi; omega
      have hno : ¬Within a.out 32 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
        (hadm.stackApart _ (hStack_rsp0 j hj)).2.2
      have h1 : (project eSha fSha trSha).after (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
          sPre.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
        hGuarSha.unchanged _ hno (fun hf => False.elim hf) hns_sha
      change fSha.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
          sPre.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) at h1
      rw [h1]
      exact hPre_ret_slot j hj
    have hf18 : e.fetch fSha = some i4a :=
      hFetchCaller fSha 74 i4a hLoadCallerSha hShaRetRip rfl (by decide)
    obtain ⟨s18, hs18_raw⟩ : ∃ s18, s18 = X86.step i4a fSha := ⟨_, rfl⟩
    have ⟨hLive18, hMem18, hRip18, hDf18, hRsp18, hRegs18⟩ := step_add_rsp_72 fSha hShaLive
    rw [← hs18_raw] at hLive18 hMem18 hRip18 hDf18 hRsp18 hRegs18
    have hLoadCaller18 : bytesLoaded (linkedBytes a.preset dispMix dispSha) e.base s18.mem := by
      rw [hMem18]; exact hLoadCallerSha
    have hRsp18_eq : s18.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hRsp18, hShaRetRsp, BitVec.sub_add_cancel]
    have hRip18_eq : s18.rip = e.base + 78#64 := by
      rw [hRip18, hShaRetRip, BitVec.add_assoc]; rfl
    have hRetCan18 : canonical (s18.mem.readSize .q (s18.regs.get .rsp)) = true := by
      rw [hMem18, hRsp18_eq, hfSha_retTarget]; exact hRetCan
    have hf19 : e.fetch s18 = some i4e :=
      hFetchCaller s18 78 i4e hLoadCaller18 hRip18_eq rfl (by decide)
    obtain ⟨f, hf_raw⟩ : ∃ f, f = X86.step i4e s18 := ⟨_, rfl⟩
    have ⟨hLiveF, hMemF, hRipF, hRspF, hRegsF, hDfF⟩ := step_ret s18 hLive18 hRetCan18
    rw [← hf_raw] at hLiveF hMemF hRipF hRspF hRegsF hDfF
    let postTr : List (Val × Instr) := [(fSha.rip, i4a), (s18.rip, i4e)]
    let tr : List (Val × Instr) := preMidTr ++ trSha ++ postTr
    have hRunSha_e : Run e.fetch sPre trSha fSha := by
      apply run_mono (f1 := eSha.fetch)
      · intro s i hf; rw [hfetchEq]; exact fetchAt_sha_agree e.base a.preset s i hf
      · exact hRunSha
    have hRunPost : Run e.fetch fSha postTr f :=
      .step hShaLive hf18 (by rw [← hs18_raw]; exact .step hLive18 hf19 (by rw [← hf_raw]; exact .nil f))
    have hRunAll : Run e.fetch e.cpu tr f :=
      run_append (run_append hRunPre hRunSha_e) hRunPost
    have hClPost : closes 0 postTr = true := by
      dsimp only [postTr]
      rw [closes_prefix_noncall_nonret rfl rfl]
      rfl
    have hClAll : closes 0 tr = true := by
      dsimp only [tr]; exact hClCombine trSha postTr hClSha hClPost
    have hExecSha : runFinalCpu sPre (trSha.map Prod.snd) = fSha := runFinalCpu_of_run hRunSha_e
    have hObs_eq : observe e.cpu (tr.map Prod.snd) =
        observe e.cpu (preMidTr.map Prod.snd) ++
        observe sPre (trSha.map Prod.snd) ++
        observe fSha (postTr.map Prod.snd) := by
      simp only [tr, List.map_append]
      rw [observe_append, observe_append, runFinalCpu_append, hExecPre, hExecSha, List.append_assoc]
    have hCallsSha : calls e (observe sPre (trSha.map Prod.snd)) = (project eSha fSha trSha).calls := rfl
    have hCallsPost : calls e (observe fSha (postTr.map Prod.snd)) = [] := by
      dsimp only [calls, postTr, observe, List.map_cons, List.map_nil, List.filterMap, callName, i4a, i4e]
      rfl
    have hCallsAll : (fnProject e f tr).calls = "lantern_get_randao_mix" :: "lantern_sha256_short" ::
        (project eSha fSha trSha).calls := by
      dsimp only [fnProject]
      rw [hObs_eq, calls_append, calls_append, hCallsPre, hCallsSha, hCallsPost]
      simp
    have hStepsAll : (fnProject e f tr).steps = 29 + (project eSha fSha trSha).steps := by
      dsimp only [fnProject, project, tr, postTr]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [hLenPre]; omega
    have hAccSha_F : fnDataBytes e false (observe sPre (trSha.map Prod.snd)) =
        (project eSha fSha trSha).reads.filter (fun p => !decide (stack e p) && !decide (code e p)) := by
      have hRunSha' : Run (fetchWithSha (fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto)
          (e.base + 192#64)) (e.base + 272#64)) sPre trSha fSha := hRunSha
      rw [fnDataBytes_eq_filter_contract hRunSha' (fun q hq => (hShaStack q hq).1) hShaCode false]
      rfl
    have hAccSha_T : fnDataBytes e true (observe sPre (trSha.map Prod.snd)) =
        (project eSha fSha trSha).writes := by
      have hRunSha' : Run (fetchWithSha (fetchAt (shaShortBytes dispCrypto) (shaShortInstrAt dispCrypto)
          (e.base + 192#64)) (e.base + 272#64)) sPre trSha fSha := hRunSha
      rw [fnDataBytes_eq_filter_contract hRunSha' (fun q hq => (hShaStack q hq).1) hShaCode true]
      apply List.filter_eq_self.mpr
      intro p hp
      rcases hGuarSha.writes p hp with hwr_sha | hrf
      · have hns : ¬stack e p := fun hstk => (hadm.stackApart p hstk).2.2 hwr_sha
        have hnc : ¬code e p := hadm.dataApart p hwr_sha
        simp [hns, hnc]
      · cases hrf
    have hAccPost_F : fnDataBytes e false (observe fSha (postTr.map Prod.snd)) = [] := by
      have hstk18 := fnDataBytes_filter_stack_range e false (s18.regs.get .rsp) 8 (fun j hj => by
        rw [hRsp18_eq]; exact hStack_rsp0 j hj)
      have h_4a : fnAccessOf i4a fSha = [] := acc_i4a fSha
      have h_4e : fnAccessOf i4e s18 = [⟨false, s18.regs.get .rsp, 8⟩] := acc_i4e s18
      change fnDataBytes e false (observe (fSha : Cpu) ([i4a, i4e])) = []
      dsimp only [fnDataBytes, fnAccessList, observe]
      rw [← hs18_raw, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, h_4a, h_4e]
      change List.filter (fun p => !decide (stack e p) && !decide (code e p))
        (List.map (fun j => s18.regs.get .rsp + BitVec.ofNat 64 j) (List.range 8)) = []
      exact hstk18
    have hAccPost_T : fnDataBytes e true (observe fSha (postTr.map Prod.snd)) = [] := by
      have h_4a : fnAccessOf i4a fSha = [] := acc_i4a fSha
      have h_4e : fnAccessOf i4e s18 = [⟨false, s18.regs.get .rsp, 8⟩] := acc_i4e s18
      change fnDataBytes e true (observe (fSha : Cpu) ([i4a, i4e])) = []
      dsimp only [fnDataBytes, fnAccessList, observe]
      rw [← hs18_raw, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, h_4a, h_4e]
      rfl
    have hReadsAll : (fnProject e f tr).reads =
        ((List.map (fun j => addr a.epoch + BitVec.ofNat 64 j) (List.range 8)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ++
        (List.map (fun j => addr a.domain_type + BitVec.ofNat 64 j) (List.range 4)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ++
        (List.map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + j))
          (List.range 16)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ++
        (List.map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset) + 16 + j))
          (List.range 16)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ++
        (project eSha fSha trSha).reads.filter
          (fun p => !decide (stack e p) && !decide (code e p))) := by
      dsimp only [fnProject]
      rw [hObs_eq, fnDataBytes_append, fnDataBytes_append, hAccPre_F, hAccSha_F, hAccPost_F,
        List.append_nil, List.append_assoc]
    have hWritesAll : (fnProject e f tr).writes = (project eSha fSha trSha).writes := by
      dsimp only [fnProject]
      rw [hObs_eq, fnDataBytes_append, fnDataBytes_append, hAccPre_T, hAccSha_T, hAccPost_T]
      simp
    have hStackLe : (fnProject e f tr).stack ≤ 736 := by
      dsimp only [fnProject, stackUse]
      rw [hObs_eq]
      apply foldl_max_le _ _ 0 736 (by omega)
      intro x hx
      simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hStkPre x hx
      · have hsha_stk : (eSha.cpu.regs.get .rsp + 8#64 - x.1.regs.get .rsp).toNat ≤ 656 := by
          have h1 := hGuarSha.stack
          dsimp only [project, stackUse, shaShortSpec] at h1
          exact le_trans (foldl_max_ge (fun y => (eSha.cpu.regs.get .rsp + 8#64 - y.1.regs.get .rsp).toNat)
            (observe sPre (trSha.map Prod.snd)) 0 x hx) h1
        have hdiff := stk_sub_diff_80 (e.cpu.regs.get .rsp) (x.1.regs.get .rsp) hStkFits
          (by simpa [eSha, mkShaEnv, hRspPre_eq] using hsha_stk)
        change (e.cpu.regs.get .rsp + 8#64 - x.1.regs.get .rsp).toNat ≤ 736
        rw [hdiff]
        have h2 : (e.cpu.regs.get .rsp - 80#64 + 8#64 - x.1.regs.get .rsp).toNat ≤ 656 := by
          simpa [eSha, mkShaEnv, hRspPre_eq] using hsha_stk
        omega
      · simp only [postTr, observe, List.map_cons, List.map_nil, ← hs18_raw, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · change (e.cpu.regs.get .rsp + 8#64 - fSha.regs.get .rsp).toNat ≤ 736
          rw [hShaRetRsp]; exact stk_use_sub _ 72 (by decide)
        · change (e.cpu.regs.get .rsp + 8#64 - s18.regs.get .rsp).toNat ≤ 736
          rw [hRsp18_eq]; exact stk_use_zero _
    have hRaxF : f.regs.get .rax = 0#64 := by
      rw [hRegsF .rax (by decide), hRegs18 .rax (by decide)]
      have hs := hGuarSha.result.1
      change (fSha.regs.get .rax).toNat = Status.OK at hs
      apply BitVec.eq_of_toNat_eq; simpa [Status.OK] using hs
    have hMemF_eq : f.mem = fSha.mem := by rw [hMemF, hMem18]
    have hGuarF : spec.Guarantees .x86_64 stepBound (stack e) m a (fnProject e f tr) := by
      have hres := holdsBytes_of_sha256Short m sPre.mem.read fSha.mem.read a msgAddr hNoOvV
        hPre_msg_eq (by
          have h := hGuarSha.result
          dsimp only [shaShortSpec, Sha256Short.spec, Sha256Short.result] at h
          exact h.2)
      rcases hres with ⟨seed, hseed_eq, hholds_seed⟩
      refine
        { result := by
            show spec.result m a (f.regs.get .rax).toNat (fnProject e f tr).after
            dsimp only [spec, result, GetSeed.spec, GetSeed.result]
            rw [hseed_eq, show (f.regs.get .rax).toNat = Status.OK by rw [hRaxF]; rfl]
            refine ⟨rfl, ?_⟩
            dsimp only [HoldsBytes, fnProject, project] at hholds_seed ⊢
            rw [hMemF_eq]; exact hholds_seed
          writes := fun p hp => by
            rw [hWritesAll] at hp
            rcases hGuarSha.writes p hp with hw | hrf
            · exact Or.inl hw
            · cases hrf
          reads := fun p hp => by
            rw [hReadsAll] at hp
            simp only [List.mem_append] at hp
            rcases hp with (((hp1 | hp2) | hp3) | hp4) | hp_sha
            · left; right; left
              simp only [List.mem_filter, List.mem_map, List.mem_range] at hp1
              rcases hp1 with ⟨⟨j, hj, rfl⟩, _⟩
              unfold Within; unfold Fits at hEpFit
              rw [addr_add_nat a.epoch j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            · left; right; right
              simp only [List.mem_filter, List.mem_map, List.mem_range] at hp2
              rcases hp2 with ⟨⟨j, hj, rfl⟩, _⟩
              unfold Within; unfold Fits at hDomFit
              rw [addr_add_nat a.domain_type j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            · left; left
              simp only [List.mem_filter, List.mem_map, List.mem_range] at hp3
              rcases hp3 with ⟨⟨j, hj, rfl⟩, _⟩
              unfold Within; unfold Fits at hStateFit
              have hidx : shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset <
                  epochsPerHistoricalVector a.preset := Nat.mod_lt _ (by cases a.preset <;> decide)
              have hrand := randao_fits a.preset
              rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            · left; left
              simp only [List.mem_filter, List.mem_map, List.mem_range] at hp4
              rcases hp4 with ⟨⟨j, hj, rfl⟩, _⟩
              unfold Within; unfold Fits at hStateFit
              have hidx : shiftedEpoch a.preset (u64At m a.epoch) % epochsPerHistoricalVector a.preset <
                  epochsPerHistoricalVector a.preset := Nat.mod_lt _ (by cases a.preset <;> decide)
              have hrand := randao_fits a.preset
              rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [List.mem_filter] at hp_sha
              have hns_p : ¬stack e p := by
                have := hp_sha.2
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
                exact this.1
              rcases hGuarSha.reads p hp_sha.1 with hr_s | hw_s | hrf_s
              · exfalso
                unfold Sha256Short.spec Sha256Short.readable Within at hr_s
                dsimp only [aSha, msgAddr] at hr_s
                rw [show (e.cpu.regs.get .rsp - 72#64).toNat = (e.cpu.regs.get .rsp).toNat - 72 from
                  rsp_sub_toNat _ 72 hRspLo (by decide)] at hr_s
                have := (e.cpu.regs.get .rsp).isLt
                exact hns_p (hStack_in p (by omega) (by omega))
              · exact Or.inr (Or.inl hw_s)
              · cases hrf_s
          unchanged := fun p hnw _ hns => by
            change f.mem.read p = m p
            rw [hMemF_eq]
            exact hfSha_outside_out_and_stk p hns hnw
          rollback := fun _ _ hp => False.elim hp
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by
            rw [hCallsAll] at hc
            simp only [List.mem_cons] at hc
            rcases hc with rfl | rfl | hc
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
            · have hsc := hGuarSha.calls c hc
              change c ∈ ["crypto_sha256"] at hsc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hsc
              subst hsc
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          stack := hStackLe
          steps := by
            rw [hStepsAll]
            have hss : (project eSha fSha trSha).steps ≤ Lantern.X86_64.lantern_sha256_short.stepBound sPre.mem.read aSha :=
              hGuarSha.steps
            have hconst : Lantern.X86_64.lantern_sha256_short.stepBound sPre.mem.read aSha =
                Lantern.X86_64.lantern_sha256_short.stepBound m ⟨0, 44, a.out⟩ := rfl
            unfold stepBound
            simp only [hNoOv, ↓reduceIte]
            omega
          effects := rfl }
    have hRetF : Returned e f := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hRipF, hMem18, hRsp18_eq, hfSha_retTarget]
      · rw [hRspF, hRsp18_eq]; rfl
      · intro g hg
        have hne : g ≠ .rsp := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hs_saved := hRetSha.2.2.1 g hg
        dsimp only [eSha, mkShaEnv] at hs_saved
        rw [hRegsF g hne, hRegs18 g hne, hs_saved, hPre_saved g hg]
      · rw [hDfF, hDf18, hRetSha.2.2.2]
    refine ⟨tr, f, hRunAll, hClAll, hGuarF, hRetF, fun _ => ?_, fun h => absurd hNoOv h⟩
    exact ⟨sPre, fSha, trSha, hShaAdm, hShaEntry, hRunSha, hClSha, hRipPre_eq, hRspPre_eq,
      hDfPre_eq, hPre_args, hPre_msg_eq, hCallsAll, hStepsAll, hReadsAll, hWritesAll⟩
  · obtain ⟨tr, f, hRunAll, hClAll, hGuarOv, hRetOv, hCallsOv, hStepsOv, hWritesOv, hReadsOv⟩ :=
      eval_fn_overflow e m a hent hfix hadm hbound hNoOv
    exact ⟨tr, f, hRunAll, hClAll, hGuarOv, hRetOv, fun h => absurd h hNoOv,
      fun _ => ⟨hCallsOv, hStepsOv, hWritesOv, hReadsOv⟩⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨_, hadm, hbound⟩, hfix⟩
  obtain ⟨tr, f, hrun, hcl, hguar, hret, _, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, fnProject e f tr, tr, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 hent1 hent2 ⟨⟨_, hadm1, hb1⟩, hfix1⟩ ⟨⟨_, hadm2, hb2⟩, hfix2⟩
    hpub hpubMem hex1 hex2
  change Env at e1 e2
  obtain ⟨tr1, f1', hrun1, hcl1, _, _, hOk1, hOv1⟩ := eval_fn e1 m1 a hent1 hfix1 hadm1 hb1
  obtain ⟨tr2, f2', hrun2, hcl2, _, _, hOk2, hOv2⟩ := eval_fn e2 m2 a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨tr1', hr1', hc1', hp1⟩
  rcases hex2 with ⟨tr2', hr2', hc2', hp2⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr2' hc2'
  rcases hpub with ⟨hbase, htext, _, hbd, _, hrsp, _, hargs⟩
  have hPubRead : ∀ p, spec.readable m1 a p → m1 p = m2 p := fun p hp => hpubMem p hp id
  have hEpEq : u64At m1 a.epoch = u64At m2 a.epoch :=
    shiftedEpoch_congr m1 m2 a hent1.2.2.2.1 hPubRead
  have hStkEq : ∀ p, stack e1 p ↔ stack e2 p := fun p => by
    simp [stack, stackLow, hrsp, hbd]
  have hCodeEq : ∀ p, Contract.code e1 p ↔ Contract.code e2 p := fun p => by
    simp [Contract.code, hbase, htext]
  have hFiltEq : ∀ l : List Lantern.Reference.Address,
      l.filter (fun p => !decide (stack e1 p) && !decide (code e1 p)) =
      l.filter (fun p => !decide (stack e2 p) && !decide (code e2 p)) := by
    intro l; congr 1; funext p
    have hs : decide (stack e1 p) = decide (stack e2 p) := by rw [decide_eq_decide]; exact hStkEq p
    have hc : decide (code e1 p) = decide (code e2 p) := by rw [decide_eq_decide]; exact hCodeEq p
    rw [hs, hc]
  rw [hp1, hp2]
  by_cases hNoOv : u64At m1 a.epoch + seedLookaheadOffset a.preset < 2 ^ 64
  · have hNoOv2 : u64At m2 a.epoch + seedLookaheadOffset a.preset < 2 ^ 64 := by
      rw [← hEpEq]; exact hNoOv
    obtain ⟨sPre1, fSha1, trSha1, hShaAdm1, hShaEnt1, hrunSha1, hclSha1, hpc1, hrsp1, hdf1,
        hargs1, hmsg1, hcalls1, hsteps1, hreads1, hwrites1⟩ := hOk1 hNoOv
    obtain ⟨sPre2, fSha2, trSha2, hShaAdm2, hShaEnt2, hrunSha2, hclSha2, hpc2, hrsp2, hdf2,
        hargs2, hmsg2, hcalls2, hsteps2, hreads2, hwrites2⟩ := hOk2 hNoOv2
    let msgAddr := (e1.cpu.regs.get .rsp - 72#64).toNat
    have hMsgAddr_eq : (e2.cpu.regs.get .rsp - 72#64).toNat = msgAddr := by
      simp [msgAddr, hrsp]
    have hDomEq : readLE m1 a.domain_type 4 = readLE m2 a.domain_type 4 := by
      have hdomFit := hent1.2.2.2.2.2.1
      suffices ∀ w off, off + w ≤ 4 → readLE m1 (a.domain_type + off) w = readLE m2 (a.domain_type + off) w by
        simpa using this 4 0 (by omega)
      intro w
      induction w with
      | zero => intro _ _; rfl
      | succ w ih =>
        intro off hw; unfold readLE
        have hb : byteAt m1 (a.domain_type + off) = byteAt m2 (a.domain_type + off) := by
          unfold byteAt; apply congrArg UInt8.ofBitVec
          exact hPubRead (addr (a.domain_type + off)) (Or.inr (Or.inr (by
            unfold Within; unfold Fits at hdomFit
            rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)))
        have htl : readLE m1 (a.domain_type + off + 1) w = readLE m2 (a.domain_type + off + 1) w := by
          rw [Nat.add_assoc]; exact ih (off + 1) (by omega)
        rw [hb, htl]
    have hSameSha : Lantern.X86_64.lantern_sha256_short.machine.samePublic
        (mkShaEnv e1 sPre1) (mkShaEnv e2 sPre2) := by
      refine ⟨?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · dsimp only [mkShaEnv]; rw [hbase]
      · dsimp only [mkShaEnv]; rw [hpc1, hpc2, hbase]
      · dsimp only [mkShaEnv]; rw [hrsp1, hrsp2, hrsp]
      · dsimp only [mkShaEnv]; rw [hdf1, hdf2]
      · intro g hg
        dsimp only [mkShaEnv]
        rw [hargs1 g hg, hargs2 g hg, hMsgAddr_eq, hEpEq, hDomEq]
    have hShaMemPub : ∀ p, shaShortSpec.readable sPre1.mem.read ⟨msgAddr, 44, a.out⟩ p →
        sPre1.mem.read p = sPre2.mem.read p := by
      intro p hp
      change msgAddr ≤ p.toNat ∧ p.toNat < msgAddr + 44 at hp
      have hj : p.toNat - msgAddr < 44 := by omega
      let j := p.toNat - msgAddr
      have hp_eq : p = addr (msgAddr + j) := by
        apply BitVec.eq_of_toNat_eq
        have hlt : msgAddr + j < 2 ^ 64 := by
          have := p.isLt; omega
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        simp [j]; omega
      have hseed_eq := seedMsgBytes_congr m1 m2 a hent1.2.1 hent1.2.2.2.1 hent1.2.2.2.2.2.1 hPubRead
      have hba1 : (bytesAt sPre1.mem.read msgAddr 44).data[j]! =
          (bytesAt sPre2.mem.read msgAddr 44).data[j]! := by
        have hmsg2' : bytesAt sPre2.mem.read msgAddr 44 = seedMsgBytes m2 a := by
          simpa [hMsgAddr_eq] using hmsg2
        exact congrArg (fun ba : ByteArray => ba.data[j]!) (hmsg1.trans (hseed_eq.trans hmsg2'.symm))
      have hlen1 : j < (bytesAt sPre1.mem.read msgAddr 44).data.size := by
        change j < (bytesAt sPre1.mem.read msgAddr 44).size; rw [bytesAt_size]; exact hj
      have hlen2 : j < (bytesAt sPre2.mem.read msgAddr 44).data.size := by
        change j < (bytesAt sPre2.mem.read msgAddr 44).size; rw [bytesAt_size]; exact hj
      rw [getElem!_pos (bytesAt sPre1.mem.read msgAddr 44).data j hlen1,
        getElem!_pos (bytesAt sPre2.mem.read msgAddr 44).data j hlen2] at hba1
      have hb1 : (bytesAt sPre1.mem.read msgAddr 44).data[j]'hlen1 = byteAt sPre1.mem.read (msgAddr + j) := by
        simp [bytesAt]
      have hb2 : (bytesAt sPre2.mem.read msgAddr 44).data[j]'hlen2 = byteAt sPre2.mem.read (msgAddr + j) := by
        simp [bytesAt]
      rw [hb1, hb2] at hba1
      rw [hp_eq]
      exact congrArg UInt8.toBitVec hba1
    have hMsgAddr_eq2 : (e2.cpu.regs.get .rsp - 72#64).toNat = msgAddr := by
      simp [msgAddr, hrsp]
    have hShaPub := Lantern.X86_64.lantern_sha256_short.publicTrace
      (mkShaEnv e1 sPre1) (mkShaEnv e2 sPre2) sPre1.mem.read sPre2.mem.read ⟨msgAddr, 44, a.out⟩
      fSha1 fSha2 (project (mkShaEnv e1 sPre1) fSha1 trSha1) (project (mkShaEnv e2 sPre2) fSha2 trSha2)
      hShaEnt1 (by rw [← hMsgAddr_eq2]; exact hShaEnt2)
      hShaAdm1 (by rw [← hMsgAddr_eq2]; exact hShaAdm2)
      hSameSha (fun p hp _ => hShaMemPub p hp) ⟨trSha1, hrunSha1, hclSha1, rfl⟩
      ⟨trSha2, hrunSha2, hclSha2, rfl⟩
    rcases hShaPub with ⟨hShaRd, hShaWr, hShaCalls, _, hShaSteps⟩
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · rw [hreads1, hreads2, hEpEq, hShaRd, hFiltEq, hFiltEq, hFiltEq, hFiltEq, hFiltEq]
    · rw [hwrites1, hwrites2, hShaWr]
    · rw [hcalls1, hcalls2, hShaCalls]
    · rw [hsteps1, hsteps2, hShaSteps]
  · have hNoOv2 : ¬(u64At m2 a.epoch + seedLookaheadOffset a.preset < 2 ^ 64) := by
      rw [← hEpEq]; exact hNoOv
    obtain ⟨hc1, hs1, hw1, hr1⟩ := hOv1 hNoOv
    obtain ⟨hc2, hs2, hw2, hr2⟩ := hOv2 hNoOv2
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · rw [hr1, hr2, hFiltEq]
    · rw [hw1, hw2]
    · rw [hc1, hc2]
    · rw [hs1, hs2]

section Witness

private def wBase : Val := 0x100000#64
private def wMixBase : Val := wBase + 128#64
private def wShaShortBase : Val := wBase + 192#64
private def wCryptoShaBase : Val := wBase + 272#64
private def wArgs : Args := ⟨.minimal, 0x200000, 0x210000, 0x220000, 0x230000⟩
private def wRsp : Val := 0x300008#64
private def wRet : Val := 0x400000#64
private def wShaBytes : ByteArray := ByteArray.mk Crypto.X86_64.image

private theorem wShaBytes_size : wShaBytes.size = 1200 := by
  change Crypto.X86_64.image.size = 1200; exact shaImage_size

private def mkQuadCodeMem : Mem :=
  { bytes :=
      (List.finRange (linkedBytes .minimal dispMix dispSha).size).map
        (fun j => (wBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (linkedBytes .minimal dispMix dispSha)[j.val].toNat)) ++
      (List.finRange (mixBytes .minimal).size).map
        (fun j => (wMixBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (mixBytes .minimal)[j.val].toNat)) ++
      (List.finRange (shaShortBytes dispCrypto).size).map
        (fun j => (wShaShortBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (shaShortBytes dispCrypto)[j.val].toNat)) ++
      (List.finRange wShaBytes.size).map
        (fun j => (wCryptoShaBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 wShaBytes[j.val].toNat)) }

private def wMem : Mem := mkQuadCodeMem.writeSize .q wRsp wRet

private theorem find?_finRange_bytes_mem {bytes : ByteArray} {base : Val}
    (hfit : base.toNat + bytes.size ≤ 2 ^ 64)
    (ks : List (Fin bytes.size)) (k : Fin bytes.size) (hk : k ∈ ks) :
    (ks.map (fun j => (base + BitVec.ofNat 64 j.val, BitVec.ofNat 8 bytes[j.val].toNat))).find?
      (fun p => p.1 == base + BitVec.ofNat 64 k.val) =
      some (base + BitVec.ofNat 64 k.val, BitVec.ofNat 8 bytes[k.val].toNat) := by
  induction ks with
  | nil => cases hk
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases heq : hd = k
    · subst heq; simp
    · have hne : (base + BitVec.ofNat 64 hd.val == base + BitVec.ofNat 64 k.val) = false := by
        rw [beq_eq_false_iff_ne]; intro ht; apply heq; apply Fin.ext
        have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp ht)
        have ha : hd.val < 2 ^ 64 := by have := hd.isLt; omega
        have hk' : k.val < 2 ^ 64 := by have := k.isLt; omega
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk'] at h1
        exact h1
      rw [hne]; exact ih (List.mem_of_ne_of_mem (Ne.symm heq) hk)

private theorem find?_finRange_bytes_none {bytes : ByteArray} {base p : Val}
    (hfit : base.toNat + bytes.size ≤ 2 ^ 64)
    (hout : p.toNat < base.toNat ∨ base.toNat + bytes.size ≤ p.toNat)
    (ks : List (Fin bytes.size)) :
    (ks.map (fun j => (base + BitVec.ofNat 64 j.val, BitVec.ofNat 8 bytes[j.val].toNat))).find?
      (fun x => x.1 == p) = none := by
  induction ks with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?_cons]
    have hne : (base + BitVec.ofNat 64 hd.val == p) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have h1 := congrArg BitVec.toNat heq
      have hlt : hd.val < bytes.size := hd.isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      omega
    rw [hne]; exact ih

private theorem canon_lt47 (x : Val) (hlt : x.toNat < 2 ^ 47) : canonical x = true := by
  have hsh : x >>> 47 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
  simp [canonical, hsh]

private theorem wMem_outside_rsp {p : Val} (hnot : ¬Within wRsp.toNat 8 p) :
    wMem.read p = mkQuadCodeMem.read p := by
  rw [wMem, Mem.writeSize, Size.bytes]
  exact writeN_read_at_of_within (by unfold Fits wRsp; decide) hnot

private theorem wMem_callerLoaded :
    bytesLoaded (linkedBytes .minimal dispMix dispSha) wBase wMem := by
  have hfit1 : wBase.toNat + (linkedBytes .minimal dispMix dispSha).size ≤ 2 ^ 64 := by
    rw [linkedBytes_size]; decide
  have hload0 : bytesLoaded (linkedBytes .minimal dispMix dispSha) wBase mkQuadCodeMem := by
    refine ⟨hfit1, fun k => ⟨?_, ?_⟩⟩
    · have hk : k.val < 89 := by simpa [linkedBytes_size] using k.isLt
      apply canon_lt47
      have h0 : wBase.toNat = 0x100000 := rfl
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [Mem.read, mkQuadCodeMem, List.append_assoc, List.find?_append]
      rw [find?_finRange_bytes_mem hfit1 _ k (List.mem_finRange k)]; simp
  refine bytesLoaded_preserved (fun p hp => ?_) hload0
  rw [linkedBytes_size] at hp
  exact wMem_outside_rsp (fun hw => by unfold Within wRsp at hw; unfold wBase at hp; bv_omega)

private theorem wMem_mixLoaded :
    bytesLoaded (mixBytes .minimal) wMixBase wMem := by
  have hm : (mixBytes .minimal).size = 40 := mixBytes_size .minimal
  have hfit0 : wBase.toNat + (linkedBytes .minimal dispMix dispSha).size ≤ 2 ^ 64 := by
    rw [linkedBytes_size]; decide
  have hfit1 : wMixBase.toNat + (mixBytes .minimal).size ≤ 2 ^ 64 := by
    rw [hm]; decide
  have hload0 : bytesLoaded (mixBytes .minimal) wMixBase mkQuadCodeMem := by
    refine ⟨hfit1, fun k => ⟨?_, ?_⟩⟩
    · have hk : k.val < 40 := by rw [← hm]; exact k.isLt
      apply canon_lt47
      have h0 : wMixBase.toNat = 0x100080 := rfl
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · have hout0 : (wMixBase + BitVec.ofNat 64 k.val).toNat < wBase.toNat ∨
          wBase.toNat + (linkedBytes .minimal dispMix dispSha).size ≤ (wMixBase + BitVec.ofNat 64 k.val).toNat := by
        right; rw [linkedBytes_size]
        have hk : k.val < 40 := by rw [← hm]; exact k.isLt
        have h0 : wMixBase.toNat = 0x100080 := rfl
        have hb : wBase.toNat = 0x100000 := rfl
        rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hb]
        omega
      simp only [Mem.read, mkQuadCodeMem, List.append_assoc, List.find?_append]
      rw [find?_finRange_bytes_none hfit0 hout0, find?_finRange_bytes_mem hfit1 _ k (List.mem_finRange k)]; simp
  refine bytesLoaded_preserved (fun p hp => ?_) hload0
  rw [hm] at hp
  exact wMem_outside_rsp (fun hw => by unfold Within wRsp at hw; unfold wMixBase wBase at hp; bv_omega)

private theorem wMem_shaShortLoaded :
    bytesLoaded (shaShortBytes dispCrypto) wShaShortBase wMem := by
  have hfit0 : wBase.toNat + (linkedBytes .minimal dispMix dispSha).size ≤ 2 ^ 64 := by
    rw [linkedBytes_size]; decide
  have hfit1 : wMixBase.toNat + (mixBytes .minimal).size ≤ 2 ^ 64 := by
    rw [mixBytes_size]; decide
  have hfit2 : wShaShortBase.toNat + (shaShortBytes dispCrypto).size ≤ 2 ^ 64 := by
    rw [shaShortLinkedBytes_size]; decide
  have hload0 : bytesLoaded (shaShortBytes dispCrypto) wShaShortBase mkQuadCodeMem := by
    refine ⟨hfit2, fun k => ⟨?_, ?_⟩⟩
    · have hk : k.val < 66 := by simpa [shaShortLinkedBytes_size] using k.isLt
      apply canon_lt47
      have h0 : wShaShortBase.toNat = 0x1000c0 := rfl
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · have h0' : wShaShortBase.toNat = 0x1000c0 := rfl
      have hk : k.val < 66 := by simpa [shaShortLinkedBytes_size] using k.isLt
      have hval : (wShaShortBase + BitVec.ofNat 64 k.val).toNat = 0x1000c0 + k.val := by
        rw [BitVec.toNat_add, h0', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hout0 : (wShaShortBase + BitVec.ofNat 64 k.val).toNat < wBase.toNat ∨
          wBase.toNat + (linkedBytes .minimal dispMix dispSha).size ≤ (wShaShortBase + BitVec.ofNat 64 k.val).toNat := by
        right; rw [linkedBytes_size, hval]; have hb : wBase.toNat = 0x100000 := rfl; rw [hb]; omega
      have hout1 : (wShaShortBase + BitVec.ofNat 64 k.val).toNat < wMixBase.toNat ∨
          wMixBase.toNat + (mixBytes .minimal).size ≤ (wShaShortBase + BitVec.ofNat 64 k.val).toNat := by
        right; have hms : (mixBytes .minimal).size = 40 := rfl
        have hm : wMixBase.toNat = 0x100080 := rfl
        rw [hms, hval, hm]; omega
      simp only [Mem.read, mkQuadCodeMem, List.append_assoc, List.find?_append]
      rw [find?_finRange_bytes_none hfit0 hout0, find?_finRange_bytes_none hfit1 hout1,
        find?_finRange_bytes_mem hfit2 _ k (List.mem_finRange k)]; simp
  refine bytesLoaded_preserved (fun p hp => ?_) hload0
  rw [shaShortLinkedBytes_size] at hp
  exact wMem_outside_rsp (fun hw => by unfold Within wRsp at hw; unfold wShaShortBase wBase at hp; bv_omega)

private theorem wMem_cryptoLoaded :
    Crypto.X86_64.ImageLoaded wCryptoShaBase wMem := by
  intro i hi
  have hi' : i < 1200 := by rw [shaImage_size] at hi; exact hi
  have hfit0 : wBase.toNat + (linkedBytes .minimal dispMix dispSha).size ≤ 2 ^ 64 := by
    rw [linkedBytes_size]; decide
  have hfit1 : wMixBase.toNat + (mixBytes .minimal).size ≤ 2 ^ 64 := by
    rw [mixBytes_size]; decide
  have hfit2 : wShaShortBase.toNat + (shaShortBytes dispCrypto).size ≤ 2 ^ 64 := by
    rw [shaShortLinkedBytes_size]; decide
  have hfit3 : wCryptoShaBase.toNat + wShaBytes.size ≤ 2 ^ 64 := by
    rw [wShaBytes_size]; decide
  let k : Fin wShaBytes.size := ⟨i, by rw [wShaBytes_size]; exact hi'⟩
  have h0' : wCryptoShaBase.toNat = 0x100110 := rfl
  have hval : (wCryptoShaBase + BitVec.ofNat 64 i).toNat = 0x100110 + i := by
    rw [BitVec.toNat_add, h0', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hout0 : (wCryptoShaBase + BitVec.ofNat 64 i).toNat < wBase.toNat ∨
      wBase.toNat + (linkedBytes .minimal dispMix dispSha).size ≤ (wCryptoShaBase + BitVec.ofNat 64 i).toNat := by
    right; rw [linkedBytes_size, hval]; have hb : wBase.toNat = 0x100000 := rfl; rw [hb]; omega
  have hout1 : (wCryptoShaBase + BitVec.ofNat 64 i).toNat < wMixBase.toNat ∨
      wMixBase.toNat + (mixBytes .minimal).size ≤ (wCryptoShaBase + BitVec.ofNat 64 i).toNat := by
    right; have hms : (mixBytes .minimal).size = 40 := rfl
    have hm : wMixBase.toNat = 0x100080 := rfl
    rw [hms, hval, hm]; omega
  have hout2 : (wCryptoShaBase + BitVec.ofNat 64 i).toNat < wShaShortBase.toNat ∨
      wShaShortBase.toNat + (shaShortBytes dispCrypto).size ≤ (wCryptoShaBase + BitVec.ofNat 64 i).toNat := by
    right; rw [shaShortLinkedBytes_size, hval]; have hs : wShaShortBase.toNat = 0x1000c0 := rfl; rw [hs]; omega
  have hnot_rsp : ¬Within wRsp.toNat 8 (wCryptoShaBase + BitVec.ofNat 64 i) := by
    unfold Within wRsp; rw [hval]; have : (0x300008#64 : Val).toNat = 0x300008 := rfl; rw [this]; omega
  rw [wMem_outside_rsp hnot_rsp]
  simp only [Mem.read, mkQuadCodeMem, List.append_assoc, List.find?_append]
  rw [find?_finRange_bytes_none hfit0 hout0, find?_finRange_bytes_none hfit1 hout1,
    find?_finRange_bytes_none hfit2 hout2]
  have hmem := find?_finRange_bytes_mem hfit3 (List.finRange wShaBytes.size) k (List.mem_finRange k)
  change (List.map (fun j : Fin wShaBytes.size =>
      (wCryptoShaBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 wShaBytes[j.val].toNat))
      (List.finRange wShaBytes.size)).find?
      (fun x => x.1 == wCryptoShaBase + BitVec.ofNat 64 i) =
      some (wCryptoShaBase + BitVec.ofNat 64 i, BitVec.ofNat 8 Crypto.X86_64.image[i].toNat) at hmem
  change (match (List.map (fun j : Fin wShaBytes.size =>
      (wCryptoShaBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 wShaBytes[j.val].toNat))
      (List.finRange wShaBytes.size)).find?
      (fun x => x.1 == wCryptoShaBase + BitVec.ofNat 64 i) with
    | some p => p.2
    | none => 0) = Crypto.X86_64.image[i]!.toBitVec
  rw [hmem]
  change (BitVec.ofNat 8 Crypto.X86_64.image[i].toNat) = Crypto.X86_64.image[i]!.toBitVec
  rw [getElem!_pos Crypto.X86_64.image i (by rw [shaImage_size]; exact hi')]
  apply BitVec.eq_of_toNat_eq; simp

private theorem wMem_read_ep_zero (j : Nat) (hj : j < 8) :
    wMem.read (addr (wArgs.epoch + j)) = 0#8 := by
  have hfit0 : wBase.toNat + (linkedBytes .minimal dispMix dispSha).size ≤ 2 ^ 64 := by
    rw [linkedBytes_size]; decide
  have hfit1 : wMixBase.toNat + (mixBytes .minimal).size ≤ 2 ^ 64 := by
    rw [mixBytes_size]; decide
  have hfit2 : wShaShortBase.toNat + (shaShortBytes dispCrypto).size ≤ 2 ^ 64 := by
    rw [shaShortLinkedBytes_size]; decide
  have hfit3 : wCryptoShaBase.toNat + wShaBytes.size ≤ 2 ^ 64 := by
    rw [wShaBytes_size]; decide
  have hp : (addr (wArgs.epoch + j)).toNat = 0x210000 + j := by
    rw [addr, BitVec.toNat_ofNat]; unfold wArgs; dsimp only; exact Nat.mod_eq_of_lt (by omega)
  have hnot_rsp : ¬Within wRsp.toNat 8 (addr (wArgs.epoch + j)) := by
    unfold Within wRsp; rw [hp]; have : (0x300008#64 : Val).toNat = 0x300008 := rfl; rw [this]; omega
  rw [wMem_outside_rsp hnot_rsp]
  simp only [Mem.read, mkQuadCodeMem, List.append_assoc, List.find?_append]
  have hb0 : wBase.toNat + (linkedBytes .minimal dispMix dispSha).size ≤ (addr (wArgs.epoch + j)).toNat := by
    rw [linkedBytes_size, hp]; have : wBase.toNat = 0x100000 := rfl; rw [this]; omega
  have hb1 : wMixBase.toNat + (mixBytes .minimal).size ≤ (addr (wArgs.epoch + j)).toNat := by
    have hms : (mixBytes .minimal).size = 40 := rfl
    have hm : wMixBase.toNat = 0x100080 := rfl
    rw [hms, hp, hm]; omega
  have hb2 : wShaShortBase.toNat + (shaShortBytes dispCrypto).size ≤ (addr (wArgs.epoch + j)).toNat := by
    rw [shaShortLinkedBytes_size, hp]; have : wShaShortBase.toNat = 0x1000c0 := rfl; rw [this]; omega
  have hb3 : wCryptoShaBase.toNat + wShaBytes.size ≤ (addr (wArgs.epoch + j)).toNat := by
    rw [wShaBytes_size, hp]; have : wCryptoShaBase.toNat = 0x100110 := rfl; rw [this]; omega
  rw [find?_finRange_bytes_none hfit0 (Or.inr hb0),
    find?_finRange_bytes_none hfit1 (Or.inr hb1),
    find?_finRange_bytes_none hfit2 (Or.inr hb2),
    find?_finRange_bytes_none hfit3 (Or.inr hb3)]
  rfl

private def wCpu : Cpu :=
  { (default : Cpu) with
    rip := wBase
    regs := ((((Regs.set default .rdi (BitVec.ofNat 64 wArgs.state)).set .rsi
      (BitVec.ofNat 64 wArgs.epoch)).set .rdx (BitVec.ofNat 64 wArgs.domain_type)).set .rcx
      (BitVec.ofNat 64 wArgs.out)).set .rsp wRsp
    mem := wMem
    flags := { (default : Flags) with df := false }
    ms := none }

private def wEnv : Env :=
  { base := wBase
    textSize := 192 + 80 + 1200
    fetch := combinedFetch wBase .minimal
    loaded := fun mem =>
      bytesLoaded (linkedBytes .minimal dispMix dispSha) wBase mem ∧
      bytesLoaded (mixBytes .minimal) wMixBase mem ∧
      bytesLoaded (shaShortBytes dispCrypto) wShaShortBase mem ∧
      Crypto.X86_64.ImageLoaded wCryptoShaBase mem
    valid := True
    calleeName := fun a =>
      if a == wMixBase then "lantern_get_randao_mix"
      else if a == wShaShortBase then "lantern_sha256_short"
      else if a == wCryptoShaBase then "crypto_sha256"
      else ""
    cpu := wCpu
    authority :=
      { readable := fun _ => True
        writable := fun p => Within wArgs.out 32 p ∨ (p - (wRsp + 8#64 - 736#64)).toNat < 736
        executable := fun p => (p - wBase).toNat < 1472 }
    bound := 736
    entryOffset := 0 }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hcp_w : HasCalleePreset wEnv .minimal := by
    refine ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, ?_, rfl, rfl, rfl, rfl, rfl⟩
    intro p hp
    apply canon_lt47
    have hc0 : (wBase + 272#64 : Val).toNat = 0x100110 := rfl
    have hlt2 : p.toNat < 0x100110 + 1200 := by
      have := hp.2; dsimp only [Crypto.X86_64.imageRegion] at this
      rw [show wEnv.base = wBase from rfl, hc0, shaImage_size] at this
      exact this
    omega
  refine ⟨wEnv, wMem.read, wArgs, ?_, ⟨⟨⟨.minimal, hcp_w⟩, ?_, rfl⟩, hcp_w⟩⟩
  · refine ⟨rfl, by unfold Fits wArgs; decide, rfl, by unfold Fits wArgs; decide,
      rfl, by unfold Fits wArgs; decide, rfl, by unfold Fits wArgs; decide,
      by unfold Apart wArgs; decide, by unfold Apart wArgs; decide, by unfold Apart wArgs; decide,
      Or.inl ?_⟩
    have hu64 : u64At wMem.read wArgs.epoch = 0 := by
      unfold u64At
      have h0 : ∀ off len, off + len ≤ 8 → readLE wMem.read (wArgs.epoch + off) len = 0 := by
        intro off len hle; induction len generalizing off with
        | zero => rfl
        | succ len ih =>
          unfold readLE
          have hb : byteAt wMem.read (wArgs.epoch + off) = 0 := by
            unfold byteAt; rw [wMem_read_ep_zero off (by omega)]; rfl
          rw [hb, show wArgs.epoch + off + 1 = wArgs.epoch + (off + 1) by omega, ih (off + 1) (by omega)]
          rfl
      exact h0 0 8 (by omega)
    rw [hu64]; decide
  · refine
      { valid := trivial
        loaded := ⟨wMem_callerLoaded, wMem_mixLoaded, wMem_shaShortLoaded, wMem_cryptoLoaded⟩
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          dsimp only [argsList, GetSeed.argsList, wArgs] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> decide
        argValues := by
          intro i hi
          match i with
          | 0 => decide +revert
          | 1 => decide +revert
          | 2 => decide +revert
          | 3 => decide +revert
          | _ + 4 => change _ < 4 at hi; omega
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by
          change canonical (wMem.readSize .q wRsp) = true
          have h1 : wMem.readSize .q wRsp = wRet := by
            rw [wMem, Mem.writeSize, Size.bytes]
            apply BitVec.eq_of_toNat_eq
            have hle := readSize_q_u64At (mkQuadCodeMem.writeN wRsp wRet 8)
              (mkQuadCodeMem.writeN wRsp wRet 8).read wRsp.toNat (fun _ => rfl) (by unfold Fits wRsp; decide)
            have hwr := readLE_write8 mkQuadCodeMem wRsp.toNat wRet (by unfold Fits wRsp; decide)
            have haddr : addr wRsp.toNat = wRsp := by apply BitVec.eq_of_toNat_eq; simp [addr, wRsp]
            change ((mkQuadCodeMem.writeN wRsp wRet 8).readSize .q wRsp).toNat = wRet.toNat
            rw [← haddr]; exact hle.trans hwr
          rw [h1]; decide
        stackApart := ?_
        dataApart := ?_
        codePerm := fun p hc => ⟨trivial, hc⟩
        stackPerm := fun p hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun p hw => ⟨trivial, Or.inl hw⟩ }
    · intro p hstk
      change (p - (wRsp + 8#64 - BitVec.ofNat 64 736)).toNat < 736 at hstk
      unfold wRsp at hstk
      refine ⟨?_, ?_, ?_⟩
      · intro hcode; unfold Lantern.Proofs.X86_64.Contract.code wEnv wBase at hcode; dsimp only at hcode; bv_omega
      · change ¬(Within wArgs.state (beaconStateMinBytes .minimal) p ∨ Within wArgs.epoch 8 p ∨
          Within wArgs.domain_type 4 p)
        unfold Within wArgs beaconStateMinBytes; dsimp only; bv_omega
      · change ¬Within wArgs.out 32 p; unfold Within wArgs; dsimp only; bv_omega
    · intro p hw hcode
      change Within wArgs.out 32 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold Lantern.Proofs.X86_64.Contract.code wEnv wBase at hcode; dsimp only at hcode; bv_omega

end Witness

end Lantern.Proofs.X86_64.lantern_get_seed

namespace Lantern.X86_64.lantern_get_seed

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetSeed.Args :=
  Lantern.Proofs.X86_64.lantern_get_seed.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetSeed.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_get_seed.stepBound

abbrev equal :
    Lantern.Reference.GetSeed.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_seed.equal

abbrev publicTrace :
    Lantern.Reference.GetSeed.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_seed.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.GetSeed.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_seed.nonVacuity

end Lantern.X86_64.lantern_get_seed
