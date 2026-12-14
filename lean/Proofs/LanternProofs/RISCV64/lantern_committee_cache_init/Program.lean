import LanternReference.CommitteeCacheInit
import LanternProofs.RISCV64.lantern_committee_cache_size.Execution
import LanternModels.RISCV64.lantern_committee_cache_initImage

namespace Lantern.RISCV64.lantern_committee_cache_init

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open lantern_committee_cache_size (iFrame iSave iLoad iBaseMain iBaseMinimal iBaseLow iNot iLimit
  iOverflow iSuccess iRestore iUnframe iReturn)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def rawBytes : Preset → ByteArray
  | .mainnet => Lantern.Models.RISCV64.lantern_committee_cache_init.bytes0
  | .minimal => Lantern.Models.RISCV64.lantern_committee_cache_init.bytes1

def relocations : Preset → List Relocation
  | .mainnet => Lantern.Models.RISCV64.lantern_committee_cache_init.relocations0
  | .minimal => Lantern.Models.RISCV64.lantern_committee_cache_init.relocations1

def byteCount : Preset → Nat
  | .mainnet => 88
  | .minimal => 86

def fetchSize (_ : Preset) : Nat := 88

def overflowOffset : Preset → Nat
  | .mainnet => 26
  | .minimal => 24

def capacityOffset (p : Preset) : Nat := overflowOffset p + 16
def epilogueOffset (p : Preset) : Nat := overflowOffset p + 56

/-- Both local branch relocations target the same epilogue. -/
def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  if i = overflowOffset p + 1 then 0xec#8
  else if i = capacityOffset p + 1 then 0x64#8
  else if i = overflowOffset p + 3 ∨ i = capacityOffset p + 3 then 0x02#8
  else (rawBytes p)[i]!.toBitVec

def halfAt (p : Preset) (i : Nat) : BitVec 16 := linkedByte p (i + 1) ++ linkedByte p i
def wordAt (p : Preset) (i : Nat) : BitVec 32 :=
  linkedByte p (i + 3) ++ linkedByte p (i + 2) ++ linkedByte p (i + 1) ++ linkedByte p i

def CodeLoaded (base : Addr) (p : Preset) (m : Lantern.Reference.Memory) : Prop :=
  ∀ i < byteCount p, m (base + BitVec.ofNat 64 i) = linkedByte p i

def CodePlaced (base : Addr) (p : Preset) : Prop := RAMWindow base (fetchSize p)

theorem relocationTargets (p : Preset) :
    (rawBytes p).size = byteCount p ∧
    relocations p =
      [⟨overflowOffset p, if p = .mainnet then ".local+0x52" else ".local+0x50", "R_RISCV_BRANCH"⟩,
       ⟨capacityOffset p, if p = .mainnet then ".local+0x52" else ".local+0x50", "R_RISCV_BRANCH"⟩] ∧
    wordAt p (overflowOffset p) = 0x0253ec63#32 ∧
    wordAt p (capacityOffset p) = 0x027e6463#32 ∧
    overflowOffset p + 56 = epilogueOffset p ∧ capacityOffset p + 40 = epilogueOffset p := by
  cases p <;> decide

abbrev iOverflowBranch : instruction := .Make_instruction_B (.BTYPE (56#13, .Regidx 5#5, .Regidx 7#5, .BLTU))
abbrev iScale : instruction := .Make_instruction_S (.SHIFTIOP (5#6, .Regidx 5#5, .Regidx 7#5, .SLLI))
abbrev iAdd : instruction := .Make_instruction_C (.C_ADD (.Regidx 7#5, .Regidx 6#5))
abbrev iLoadExtent : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 28#5, false, 8))
abbrev iSmall : instruction := .Make_instruction_C (.C_LI (1#6, .Regidx 10#5))
abbrev iCapacityBranch : instruction := .Make_instruction_B (.BTYPE (40#13, .Regidx 7#5, .Regidx 28#5, .BLTU))
abbrev iStoreCount : instruction := .Make_instruction_S (.STORE (8#12, .Regidx 5#5, .Regidx 11#5, 8))
abbrev iStoreNext : instruction := .Make_instruction_S (.STORE (16#12, .Regidx 0#5, .Regidx 11#5, 8))
abbrev iScaleStride : instruction := .Make_instruction_S (.SHIFTIOP (3#6, .Regidx 5#5, .Regidx 6#5, .SLLI))
abbrev iEntryStride : instruction := .Make_instruction_I (.ITYPE (152#12, .Regidx 6#5, .Regidx 6#5, .ADDI))
abbrev iEntryCursor : instruction := .Make_instruction_I (.ITYPE (24#12, .Regidx 11#5, .Regidx 28#5, .ADDI))
abbrev iEntryCount : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 7#5))
abbrev iMarker : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 0#5, .Regidx 28#5, 8))
abbrev iAdvance : instruction := .Make_instruction_C (.C_ADD (.Regidx 28#5, .Regidx 6#5))
abbrev iDecrease : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 7#5))
abbrev iNext : instruction := .Make_instruction_B (.BTYPE (-8#13, .Regidx 0#5, .Regidx 7#5, .BNE))

theorem decodeBranches (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x0253ec63#32).run m = .ok iOverflowBranch m ∧
    (ext_decode 0x027e6463#32).run m = .ok iCapacityBranch m ∧
    (ext_decode 0xfe039ce3#32).run m = .ok iNext m := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    unfold ext_decode encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl)

theorem variant (p : Preset) (f : Fork) :
    ∃ v ∈ Lantern.Models.RISCV64.lantern_committee_cache_init.variants,
      v.preset = p ∧ v.fork = some f ∧ v.os = none ∧
      v.imageIdx = (if p = .mainnet then 0 else 1) := by
  cases p <;> cases f <;> decide

theorem byteCount_le_fetchSize (p : Preset) : byteCount p ≤ fetchSize p := by cases p <;> decide

/-- Encodings at each offset, including the exact linked failure branch destinations. -/
def encoded (p : Preset) : List (Nat × (BitVec 16 ⊕ BitVec 32)) :=
  let d := overflowOffset p
  [(0, .inl 0x1101), (2, .inl 0xe806), (4, .inr 0x00053283)] ++
    (if p = .mainnet then [(8, .inr 0x00130337), (12, .inr 0x27830313)]
     else [(8, .inl 0x6315), (10, .inr 0xe7830313)]) ++
  [(d - 10, .inr 0xfff34393), (d - 6, .inr 0x0053d393), (d - 2, .inl 0x4511),
   (d, .inr 0x0253ec63), (d + 4, .inr 0x00529393), (d + 8, .inl 0x939a),
   (d + 10, .inr 0x0005be03), (d + 14, .inl 0x4505), (d + 16, .inr 0x027e6463),
   (d + 20, .inr 0x0055b423), (d + 24, .inr 0x0005b823), (d + 28, .inr 0x00329313),
   (d + 32, .inr 0x09830313), (d + 36, .inr 0x01858e13), (d + 40, .inl 0x4391),
   (d + 42, .inr 0x000e3023), (d + 46, .inl 0x9e1a), (d + 48, .inl 0x13fd),
   (d + 50, .inr 0xfe039ce3), (d + 54, .inl 0x4501), (d + 56, .inl 0x60c2),
   (d + 58, .inl 0x6105), (d + 60, .inl 0x8082)]

def cpuProgram (p : Preset) : List instruction :=
  [iFrame, iSave, iLoad, if p = .mainnet then iBaseMain else iBaseMinimal,
   iBaseLow (if p = .mainnet then 0x278 else 0xe78), iNot, iLimit, iOverflow, iOverflowBranch,
   iScale, iAdd, iLoadExtent, iSmall, iCapacityBranch, iStoreCount, iStoreNext, iScaleStride,
   iEntryStride, iEntryCursor, iEntryCount, iMarker, iAdvance, iDecrease, iNext, iSuccess,
   iRestore, iUnframe, iReturn]

def encodingMatches (p : Preset) : Nat × (BitVec 16 ⊕ BitVec 32) → Bool
  | (off, .inl hw) => (off + 2 ≤ byteCount p) && halfAt p off == hw && isRVC hw
  | (off, .inr w) => (off + 4 ≤ byteCount p) && wordAt p off == w && !isRVC (halfAt p off)

theorem encodingsMatch (p : Preset) : (encoded p).all (encodingMatches p) = true := by
  cases p <;> decide

private theorem regidx_bne (a b : BitVec 5) : (regidx.Regidx a != regidx.Regidx b) = (a != b) := rfl

theorem decodeCompressedBody (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x939a#16).run m = .ok iAdd m ∧
    (ext_decode_compressed 0x4505#16).run m = .ok iSmall m ∧
    (ext_decode_compressed 0x4391#16).run m = .ok iEntryCount m ∧
    (ext_decode_compressed 0x9e1a#16).run m = .ok iAdvance m ∧
    (ext_decode_compressed 0x13fd#16).run m = .ok iDecrease m := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    unfold ext_decode_compressed encdec_compressed_backwards <;>
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, sp,
      LeanRV64D.Functions.xlen, LeanRV64D.zero_extend, Sail.BitVec.zeroExtend,
      BitVec.zeroExtend, regidx_bne, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb]

theorem decodeBaseBody (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x00529393#32).run m = .ok iScale m ∧
    (ext_decode 0x0005be03#32).run m = .ok iLoadExtent m ∧
    (ext_decode 0x0055b423#32).run m = .ok iStoreCount m ∧
    (ext_decode 0x0005b823#32).run m = .ok iStoreNext m ∧
    (ext_decode 0x00329313#32).run m = .ok iScaleStride m ∧
    (ext_decode 0x09830313#32).run m = .ok iEntryStride m ∧
    (ext_decode 0x01858e13#32).run m = .ok iEntryCursor m ∧
    (ext_decode 0x000e3023#32).run m = .ok iMarker m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold ext_decode encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl)

noncomputable def decodeEncoding (m : SailMachine) :
    BitVec 16 ⊕ BitVec 32 → EStateM.Result (Sail.Error exception) SailMachine instruction
  | .inl hw => (ext_decode_compressed hw).run m
  | .inr w => (ext_decode w).run m

theorem decodes (p : Preset) (m : SailMachine) (hb : BareMachine m) :
    (encoded p).map (fun entry => decodeEncoding m entry.2) = (cpuProgram p).map (fun inst => .ok inst m) := by
  obtain ⟨hFrame, hSave, hBaseC, hOv, _, _, hSuccess, hRestore, hUnframe, hReturn⟩ :=
    lantern_committee_cache_size.decodeCompressed m hb
  obtain ⟨hLoad, hBaseU, hLowMain, hLowMinimal, hNot, hLimit, _, _⟩ :=
    lantern_committee_cache_size.decodeBase m hb
  obtain ⟨hOvBranch, hCapBranch, hNext⟩ := decodeBranches m hb
  obtain ⟨hAdd, hSmall, hEntryCount, hAdvance, hDecrease⟩ := decodeCompressedBody m hb
  obtain ⟨hScale, hLoadExtent, hStoreCount, hStoreNext, hScaleStride, hEntryStride, hEntryCursor, hMarker⟩ :=
    decodeBaseBody m hb
  cases p <;>
    simp [encoded, cpuProgram, decodeEncoding, hFrame, hSave, hBaseC, hOv, hSuccess, hRestore, hUnframe, hReturn,
      hLoad, hBaseU, hLowMain, hLowMinimal, hNot, hLimit, hOvBranch, hCapBranch, hNext, hAdd, hSmall, hEntryCount,
      hAdvance, hDecrease, hScale, hLoadExtent, hStoreCount, hStoreNext, hScaleStride, hEntryStride, hEntryCursor, hMarker]

end Lantern.RISCV64.lantern_committee_cache_init
