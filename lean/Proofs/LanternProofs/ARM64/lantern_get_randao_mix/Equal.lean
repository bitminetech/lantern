import LanternReference.GetRandaoMix
import LanternModels.ARM64.lantern_get_randao_mixImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_get_randao_mix` (`fork` object, 48/44 bytes, presets `mainnet` and `minimal`,
all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.ARM64.lantern_get_randao_mix

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_randao_mix
open Lantern.Reference
open Lantern.Reference.GetRandaoMix
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetRandaoMix.spec

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def presetTextBytes : Preset → Nat
  | .mainnet => 48
  | .minimal => 44

def tailStart : Preset → Nat
  | .mainnet => 4
  | .minimal => 3

private def wLdrEpoch : BitVec 32 := 0xf9400023#32
private def wmAnd : BitVec 32 := 0x92403c63#32
private def wmMovz : BitVec 32 := 0xd2802910#32
private def wmMovk : BitVec 32 := 0xf2a00110#32
private def wnAnd : BitVec 32 := 0x92401463#32
private def wnMovz : BitVec 32 := 0xd2822910#32

private def wt0 : BitVec 32 := 0x8b100004#32
private def wt1 : BitVec 32 := 0x8b031484#32
private def wt2 : BitVec 32 := 0xa9404490#32
private def wt3 : BitVec 32 := 0xa9004450#32
private def wt4 : BitVec 32 := 0xa9414490#32
private def wt5 : BitVec 32 := 0xa9014450#32
private def wt6 : BitVec 32 := 0xd2800000#32
private def wt7 : BitVec 32 := 0xd65f03c0#32

private def iLdrEpoch : Arm64.Instr :=
  .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)
private def imAnd : Arm64.Instr :=
  .logicalImm .W64 .AND (.gpr 3#5) (.gpr 3#5) 0xffff#64
private def imMovz : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 16#5) 0x148#16 0
private def imMovk : Arm64.Instr :=
  .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
private def inAnd : Arm64.Instr :=
  .logicalImm .W64 .AND (.gpr 3#5) (.gpr 3#5) 0x3f#64
private def inMovz : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 16#5) 0x1148#16 0

private def it0 : Arm64.Instr :=
  .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 0#5) (.gpr 16#5) .LSL 0
private def it1 : Arm64.Instr :=
  .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 4#5) (.gpr 3#5) .LSL 5
private def it2 : Arm64.Instr :=
  .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 4#5) 0#64)
private def it3 : Arm64.Instr :=
  .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 2#5) 0#64)
private def it4 : Arm64.Instr :=
  .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 4#5) 0x10#64)
private def it5 : Arm64.Instr :=
  .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 2#5) 0x10#64)
private def it6 : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def it7 : Arm64.Instr :=
  .ret (.gpr 30#5)

private theorem decLdrEpoch : Arm64.decode wLdrEpoch = some iLdrEpoch := by decide
private theorem decmAnd : Arm64.decode wmAnd = some imAnd := by decide
private theorem decmMovz : Arm64.decode wmMovz = some imMovz := by decide
private theorem decmMovk : Arm64.decode wmMovk = some imMovk := by decide
private theorem decnAnd : Arm64.decode wnAnd = some inAnd := by decide
private theorem decnMovz : Arm64.decode wnMovz = some inMovz := by decide
private theorem dect0 : Arm64.decode wt0 = some it0 := by decide
private theorem dect1 : Arm64.decode wt1 = some it1 := by decide
private theorem dect2 : Arm64.decode wt2 = some it2 := by decide
private theorem dect3 : Arm64.decode wt3 = some it3 := by decide
private theorem dect4 : Arm64.decode wt4 = some it4 := by decide
private theorem dect5 : Arm64.decode wt5 = some it5 := by decide
private theorem dect6 : Arm64.decode wt6 = some it6 := by decide
private theorem dect7 : Arm64.decode wt7 = some it7 := by decide

private theorem presetWords_size (p : Preset) :
    (presetWords p).size = tailStart p + 8 := by
  cases p <;> decide

private theorem presetWords_tail (p : Preset) (k : Nat) (hk : k < 8) :
    (presetWords p)[tailStart p + k]'(by rw [presetWords_size]; omega) =
      match k with
      | 0 => wt0 | 1 => wt1 | 2 => wt2 | 3 => wt3
      | 4 => wt4 | 5 => wt5 | 6 => wt6 | _ => wt7 := by
  cases p <;> match k with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
  | n + 8 => omega

def mkEv (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def HasImage (e : Env) (p : Preset) : Prop :=
  e.prog = Arm64.Program.ofWords e.base (presetWords p).toList ∧
  e.textBytes = presetTextBytes p ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList (fun _ => True)
  { base with
    admissible := fun e m a =>
      HasImage e a.preset ∧
      Admissible (argsList a) (spec.stackBound .arm64 m a)
        (spec.readable m a) (spec.writable m a) e m }

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  match a.preset with
  | .mainnet => 12
  | .minimal => 11

private theorem mix_bounds (p : Preset) :
    randaoMixesOffset p + 32 * epochsPerHistoricalVector p ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem regFile_read_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by
  simp [RegFile.read, RegFile.write]

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.ARM64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.ARM64.Contract.image e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, htb, _, hsb, _, hsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.ARM64.Contract.stack, Lantern.Proofs.ARM64.Contract.image,
    Within, hbase, htb, hsb, hsp]

private theorem dwalk_last_eq (prog : Arm64.Program)
    (mkEv : Arm64.Instr → Arm64.State → Event)
    {s s' : Arm64.State} {i : Arm64.Instr}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = true)
    (halive : (prog.evalInst i s).status = .Running)
    (hs' : s' = prog.evalInst i s) :
    DWalk prog mkEv 0 s s' [mkEv i s] := by
  subst hs'
  exact DWalk.last hrun hfetch hret halive

private theorem dataBytes_append (e : Env) (w : Bool) (xs ys : List Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    calls e (xs ++ ys) = calls e xs ++ calls e ys := by
  simp [calls, List.filterMap_append]

private theorem bv64_and_mask_mod (n k : Nat) (_hn : n < 2 ^ 64) (hk : k ≤ 64) :
    BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (n % 2 ^ k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.testBit_mod_two_pow]
  have hpow : 2 ^ k - 1 < 2 ^ 64 := by
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  by_cases hik : i < k
  · have htb : (2 ^ k - 1).testBit i = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hik
    simp [hik, htb]
  · have htb : (2 ^ k - 1).testBit i = false := by
      rw [Nat.testBit_two_pow_sub_one]; simp [hik]
    simp [hik, htb]

private theorem read64_extractLsb_byte (mem : Arm64.Memory) (s : Nat) (hs : Fits s 8)
    (j : Nat) (hj : j < 8) :
    (mem.read64 (addr s)).extractLsb' (8 * j) 8 = mem.read8 (addr (s + j)) := by
  have ha : ∀ k < 8, addr s + BitVec.ofNat 64 k = addr (s + k) := fun k hk =>
    addr_add_nat s k (by unfold Fits at hs; omega)
  simp only [Arm64.Memory.read64, ha 0 (by omega), ha 1 (by omega), ha 2 (by omega),
    ha 3 (by omega), ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_append,
    BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append,
    BitVec.getLsbD_append, BitVec.getLsbD_append]
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have hkc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

private theorem evalAddSub_W64_ADD (x y : BitVec 64) :
    evalAddSub .W64 .ADD x y = (x + y, none) := by
  simp only [evalAddSub, Bool.false_eq_true, ite_false, addWithCarry64_false_res]

private theorem evalLogical_W64_AND (x y : BitVec 64) (ps : PState) :
    evalLogical .W64 .AND x y ps = (x &&& y, none) := rfl

private theorem tail_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (sMid : Arm64.State)
    (hMidRun : sMid.status = .Running)
    (hMidPc : sMid.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset))
    (hMidSp : sMid.sp = e.state.sp)
    (hMidMem : sMid.mem = e.state.mem)
    (hMidX0 : sMid.readReg64 (.gpr 0#5) = addr a.state)
    (hMidX2 : sMid.readReg64 (.gpr 2#5) = addr a.out)
    (hMidX3 : sMid.readReg64 (.gpr 3#5) =
      BitVec.ofNat 64 (u64At m a.epoch % epochsPerHistoricalVector a.preset))
    (hMidX16 : sMid.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (randaoMixesOffset a.preset))
    (hMidOther : ∀ r : BitVec 5, r ≠ 3#5 → r ≠ 16#5 → r ≠ 31#5 →
      sMid.readReg64 (.gpr r) = e.state.readReg64 (.gpr r)) :
    ∃ evs f,
      DWalk e.prog e.mkEvent 0 sMid f evs ∧
      evs.length = 8 ∧
      f.readReg64 (argReg 0) = BitVec.ofNat 64 Status.OK ∧
      Returned e f ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      HoldsBytes (fun p => f.mem.read8 p) a.out (randaoMixBytes m a) ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat = 0) ∧
      dataBytes e false evs =
        ((List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset)) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      dataBytes e true evs =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      calls e evs = [] := by
  have hEntCopy := hEnt
  obtain ⟨_, hSFits, _, _, _, hOFits, _, _⟩ := hEnt
  obtain ⟨hProg, hText, hMkEv, _hOff⟩ := hImg
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hAdm.loaded
  let idx := u64At m a.epoch % epochsPerHistoricalVector a.preset
  have hidx_lt : idx < epochsPerHistoricalVector a.preset := by
    dsimp only [idx]; apply Nat.mod_lt; cases a.preset <;> decide
  let src := a.state + randaoMixesOffset a.preset + 32 * idx
  have hmix := mix_bounds a.preset
  have hsrc_fit : Fits src 32 := by
    unfold Fits at hSFits ⊢; dsimp only [src]; omega
  have hsrc_fit0 : Fits src 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit8 : Fits (src + 8) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit16 : Fits (src + 16) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hsrc_fit24 : Fits (src + 24) 8 := by unfold Fits at hsrc_fit ⊢; omega
  have hOutFit0 : Fits a.out 8 := by unfold Fits at hOFits ⊢; omega
  have hOutFit8 : Fits (a.out + 8) 8 := by unfold Fits at hOFits ⊢; omega
  have hOutFit16 : Fits (a.out + 16) 8 := by unfold Fits at hOFits ⊢; omega
  have hOutFit24 : Fits (a.out + 24) 8 := by unfold Fits at hOFits ⊢; omega
  have hSrcRead : ∀ k (hk : k < 32), spec.readable m a (addr (src + k)) := fun k hk => by
    apply Or.inl
    have hlt : src + k < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    dsimp only [src]; omega
  have hCanR_src0 : e.state.mem.canRead (addr src) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr src) fun j hj => by
      rw [addr_add_nat src j (by unfold Fits at hsrc_fit; omega)]
      exact hAdm.readPerm _ (hSrcRead j (by omega))
  have hCanR_src8 : e.state.mem.canRead (addr (src + 8)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (src + 8)) fun j hj => by
      rw [addr_add_nat (src + 8) j (by unfold Fits at hsrc_fit; omega), show src + 8 + j = src + (8 + j) by omega]
      exact hAdm.readPerm _ (hSrcRead (8 + j) (by omega))
  have hCanR_src16 : e.state.mem.canRead (addr (src + 16)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (src + 16)) fun j hj => by
      rw [addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; omega), show src + 16 + j = src + (16 + j) by omega]
      exact hAdm.readPerm _ (hSrcRead (16 + j) (by omega))
  have hCanR_src24 : e.state.mem.canRead (addr (src + 24)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (src + 24)) fun j hj => by
      rw [addr_add_nat (src + 24) j (by unfold Fits at hsrc_fit; omega), show src + 24 + j = src + (24 + j) by omega]
      exact hAdm.readPerm _ (hSrcRead (24 + j) (by omega))
  have hOutWrite : ∀ k < 32, spec.writable m a (addr (a.out + k)) := fun k hk => by
    show Within a.out 32 (addr (a.out + k))
    have hlt : a.out + k < 2 ^ 64 := by unfold Fits at hOFits; omega
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  have hCanW_out0 : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem (addr a.out) fun j hj => by
      rw [addr_add_nat a.out j (by unfold Fits at hOFits; omega)]
      exact (hAdm.writePerm _ (hOutWrite j (by omega))).2
  have hCanW_out8 : e.state.mem.canWrite (addr (a.out + 8)) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem (addr (a.out + 8)) fun j hj => by
      rw [addr_add_nat (a.out + 8) j (by unfold Fits at hOFits; omega), show a.out + 8 + j = a.out + (8 + j) by omega]
      exact (hAdm.writePerm _ (hOutWrite (8 + j) (by omega))).2
  have hCanW_out16 : e.state.mem.canWrite (addr (a.out + 16)) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem (addr (a.out + 16)) fun j hj => by
      rw [addr_add_nat (a.out + 16) j (by unfold Fits at hOFits; omega), show a.out + 16 + j = a.out + (16 + j) by omega]
      exact (hAdm.writePerm _ (hOutWrite (16 + j) (by omega))).2
  have hCanW_out24 : e.state.mem.canWrite (addr (a.out + 24)) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem (addr (a.out + 24)) fun j hj => by
      rw [addr_add_nat (a.out + 24) j (by unfold Fits at hOFits; omega), show a.out + 24 + j = a.out + (24 + j) by omega]
      exact (hAdm.writePerm _ (hOutWrite (24 + j) (by omega))).2
  have fetchTail : ∀ (k : Nat) (hk : k < 8) (mem : Arm64.Memory)
      (hL : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded mem)
      (w : BitVec 32) (inst : Arm64.Instr),
      (presetWords a.preset)[tailStart a.preset + k]'(by rw [presetWords_size]; omega) = w →
      Arm64.decode w = some inst →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + k))) = some inst := by
    intro k hk mem hL w inst hw hdec
    rw [hProg, fetch_word_at e.base (presetWords a.preset) mem hL
      ⟨tailStart a.preset + k, by rw [presetWords_size]; omega⟩]
    change Arm64.decode ((presetWords a.preset)[tailStart a.preset + k]'(by rw [presetWords_size]; omega)) = some inst
    rw [hw, hdec]
  have hNotImgW : ∀ (base_w : Nat) (hw_sub : ∀ p, Within base_w 8 p → spec.writable m a p) (i : Nat),
      i < (Arm64.Program.ofWords e.base (presetWords a.preset).toList).code.length →
      ¬Within base_w 8 ((Arm64.Program.ofWords e.base (presetWords a.preset).toList).base + BitVec.ofNat 64 i) := by
    intro base_w hw_sub i hi hw
    apply hAdm.dataApart _ (hw_sub _ hw)
    change Within e.base.toNat e.textBytes _
    have hlen : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).code.length =
        presetTextBytes a.preset := by
      rw [ofWords_code_length]; cases a.preset <;> decide
    unfold Arm64.Program.CodeLoaded at hLoaded
    obtain ⟨_, hfit, _⟩ := hLoaded
    have hb : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).base = e.base := rfl
    rw [hb] at hfit ⊢
    have hlt : e.base.toNat + i < 2 ^ 64 := by omega
    have hi64 : i < 2 ^ 64 := by omega
    have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hlt]
    refine ⟨by rw [hnat]; omega, ?_⟩
    rw [hnat, hText, ← hlen]; omega
  -- Tail step 0: add x4, x0, x16
  have f0 : e.prog.fetchMem sMid.mem sMid.pc = some it0 := by
    rw [hMidMem, hMidPc]
    exact fetchTail 0 (by omega) e.state.mem hLoaded wt0 it0 (presetWords_tail a.preset 0 (by omega)) dect0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst it0 sMid := ⟨_, rfl⟩
  have hSum0 : addr a.state + BitVec.ofNat 64 (randaoMixesOffset a.preset) =
      addr (a.state + randaoMixesOffset a.preset) :=
    addr_add_nat a.state (randaoMixesOffset a.preset) (by unfold Fits at hSFits; omega)
  have s1_eq : s1 = { sMid with
      regs := sMid.regs.write 4#5 (addr (a.state + randaoMixesOffset a.preset))
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1)) } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it0, execAddSubShift, Arm64.State.readReg, Arm64.shiftVal, Arm64.shift64,
      Nat.zero_mod, BitVec.shiftLeft_zero, evalAddSub_W64_ADD, hMidX0, hMidX16,
      hSum0, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (4#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, hMidPc]
    congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  -- Tail step 1: add x4, x4, x3, lsl #5
  have f1 : e.prog.fetchMem s1.mem s1.pc = some it1 := by
    rw [show s1.mem = e.state.mem by rw [s1_eq, hMidMem],
      show s1.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1)) by rw [s1_eq]]
    exact fetchTail 1 (by omega) e.state.mem hLoaded wt1 it1 (presetWords_tail a.preset 1 (by omega)) dect1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst it1 s1 := ⟨_, rfl⟩
  have s1_x4 : s1.readReg64 (.gpr 4#5) = addr (a.state + randaoMixesOffset a.preset) := by
    rw [s1_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 4#5 _
  have s1_x3 : s1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 idx := by
    rw [s1_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 4#5)]
    exact hMidX3
  have hidx_bound : idx < 65536 := by
    have h := hidx_lt
    cases hpa : a.preset <;> rw [hpa] at h <;> simp [epochsPerHistoricalVector] at h <;> omega
  have hShift5 : (BitVec.ofNat 64 idx) <<< 5 = BitVec.ofNat 64 (32 * idx) := by
    apply BitVec.eq_of_toNat_eq
    have hidx64 : idx < 2 ^ 64 := by omega
    have hmul64 : 32 * idx < 2 ^ 64 := by omega
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hidx64, Nat.shiftLeft_eq, show 2 ^ 5 = 32 by decide,
      Nat.mul_comm idx 32, Nat.mod_eq_of_lt hmul64]
  have hSum1 : addr (a.state + randaoMixesOffset a.preset) + BitVec.ofNat 64 (32 * idx) = addr src :=
    addr_add_nat (a.state + randaoMixesOffset a.preset) (32 * idx) (by unfold Fits at hsrc_fit; dsimp only [src] at hsrc_fit; omega)
  have s2_eq : s2 = { s1 with
      regs := s1.regs.write 4#5 (addr src)
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 2)) } := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it1, execAddSubShift, Arm64.State.readReg, Arm64.shiftVal, Arm64.shift64,
      show 5 % 64 = 5 from rfl, evalAddSub_W64_ADD, s1_x4, s1_x3, hShift5,
      hSum1, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (4#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, show s1.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1)) by rw [s1_eq]]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  -- Tail step 2: ldp x16, x17, [x4]
  let v0 := e.state.mem.read64 (addr src)
  let v1 := e.state.mem.read64 (addr (src + 8))
  let v2 := e.state.mem.read64 (addr (src + 16))
  let v3 := e.state.mem.read64 (addr (src + 24))
  have f2 : e.prog.fetchMem s2.mem s2.pc = some it2 := by
    rw [show s2.mem = e.state.mem by rw [s2_eq, s1_eq, hMidMem],
      show s2.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 2)) by rw [s2_eq]]
    exact fetchTail 2 (by omega) e.state.mem hLoaded wt2 it2 (presetWords_tail a.preset 2 (by omega)) dect2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst it2 s2 := ⟨_, rfl⟩
  have s2_x4 : s2.readReg64 (.gpr 4#5) = addr src := by
    rw [s2_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 4#5 _
  have s2_mem : s2.mem = e.state.mem := by rw [s2_eq, s1_eq, hMidMem]
  have hAddSrc8 : addr src + 8#64 = addr (src + 8) :=
    addr_add_nat src 8 (by unfold Fits at hsrc_fit; omega)
  have s3_eq : s3 = { s2 with
      regs := (s2.regs.write 16#5 v0).write 17#5 v1
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 3)) } := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it2, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, s2_x4, BitVec.add_zero, MemWidth.bytes, s2_mem, hAddSrc8,
      hCanR_src0, hCanR_src8, Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false,
      show (16#5 == 31#5) = false from rfl, show (17#5 == 31#5) = false from rfl,
      Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s2.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 2)) by rw [s2_eq]]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  -- Tail step 3: stp x16, x17, [x2]
  have f3 : e.prog.fetchMem s3.mem s3.pc = some it3 := by
    rw [show s3.mem = e.state.mem by rw [s3_eq, s2_mem],
      show s3.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 3)) by rw [s3_eq]]
    exact fetchTail 3 (by omega) e.state.mem hLoaded wt3 it3 (presetWords_tail a.preset 3 (by omega)) dect3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst it3 s3 := ⟨_, rfl⟩
  have s3_x2 : s3.readReg64 (.gpr 2#5) = addr a.out := by
    rw [s3_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 17#5),
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 16#5),
      s2_eq, regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 4#5),
      s1_eq, regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 4#5)]
    exact hMidX2
  have s3_x16 : s3.readReg64 (.gpr 16#5) = v0 := by
    rw [s3_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (16#5 : BitVec 5) ≠ 17#5)]
    exact regFile_read_write_same _ 16#5 _
  have s3_x17 : s3.readReg64 (.gpr 17#5) = v1 := by
    rw [s3_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (17#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 17#5 _
  have s3_mem : s3.mem = e.state.mem := by rw [s3_eq, s2_mem]
  have hAddOut8 : addr a.out + 8#64 = addr (a.out + 8) :=
    addr_add_nat a.out 8 (by unfold Fits at hOFits; omega)
  let mem1 := (e.state.mem.write64 (addr a.out) v0).write64 (addr (a.out + 8)) v1
  have s4_eq : s4 = { s3 with
      mem := mem1
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 4)) } := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it3, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, s3_x2, BitVec.add_zero, MemWidth.bytes, s3_mem, hAddOut8,
      hCanW_out0, hCanW_out8, Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false,
      s3_x16, s3_x17, Arm64.Memory.writeSized,
      Arm64.State.setMem, Arm64.State.advancePC,
      show s3.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 3)) by rw [s3_eq]]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  have hLoaded1 : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded mem1 := by
    unfold Arm64.Program.CodeLoaded at hLoaded ⊢
    obtain ⟨hal, hfit, hcells⟩ := hLoaded
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hnot0 := hNotImgW a.out (fun p hp => by show Within a.out 32 p; change Within a.out 8 p at hp; unfold Within at hp ⊢; omega) i hi
    have hnot8 := hNotImgW (a.out + 8) (fun p hp => by show Within a.out 32 p; change Within (a.out + 8) 8 p at hp; unfold Within at hp ⊢; omega) i hi
    dsimp only [mem1]
    exact ⟨by
        rw [read8_write64_outside _ (a.out + 8) hOutFit8 v1 _ hnot8,
          read8_write64_outside _ a.out hOutFit0 v0 _ hnot0]
        exact (hcells i hi).1,
      by rw [perm_write64, perm_write64]; exact (hcells i hi).2.1,
      isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hcells i hi).2.2)⟩
  -- Tail step 4: ldp x16, x17, [x4, #0x10]
  have f4 : e.prog.fetchMem s4.mem s4.pc = some it4 := by
    rw [show s4.mem = mem1 by rw [s4_eq],
      show s4.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 4)) by rw [s4_eq]]
    exact fetchTail 4 (by omega) mem1 hLoaded1 wt4 it4 (presetWords_tail a.preset 4 (by omega)) dect4
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst it4 s4 := ⟨_, rfl⟩
  have s4_x4 : s4.readReg64 (.gpr 4#5) = addr src := by
    rw [s4_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [s3_eq, regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 17#5),
      regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 16#5)]
    exact s2_x4
  have hAddSrc16 : addr src + 0x10#64 = addr (src + 16) :=
    addr_add_nat src 16 (by unfold Fits at hsrc_fit; omega)
  have hAddSrc24 : addr (src + 16) + 8#64 = addr (src + 24) :=
    addr_add_nat (src + 16) 8 (by unfold Fits at hsrc_fit; omega)
  have hApartSrc16 : ∀ j < 16, ¬Within a.out 32 (addr (src + 16 + j)) := fun j hj hw => by
    have hlt : src + 16 + j < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
    have hwS : Within a.state (beaconStateMinBytes a.preset) (addr (src + 16 + j)) := by
      simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      dsimp only [src]; omega
    rcases hEntCopy.2.2.2.2.2.2.1 with hdisj | hdisj <;> unfold Within at hw hwS <;> omega
  have hmem1_src : ∀ k (hk16 : 16 ≤ k) (hk32 : k < 32), mem1.read8 (addr (src + k)) = e.state.mem.read8 (addr (src + k)) := by
    intro k hk16 hk32
    have hnotW : ¬Within a.out 32 (addr (src + k)) := by
      have := hApartSrc16 (k - 16) (by omega)
      rwa [show src + 16 + (k - 16) = src + k by omega] at this
    have hnot0 : ¬Within a.out 8 (addr (src + k)) := fun h => hnotW (by unfold Within at h ⊢; omega)
    have hnot8 : ¬Within (a.out + 8) 8 (addr (src + k)) := fun h => hnotW (by unfold Within at h ⊢; omega)
    dsimp only [mem1]
    rw [read8_write64_outside _ (a.out + 8) hOutFit8 v1 _ hnot8,
      read8_write64_outside _ a.out hOutFit0 v0 _ hnot0]
  have hmem1_read64_16 : mem1.read64 (addr (src + 16)) = v2 := by
    dsimp only [v2, Arm64.Memory.read64]
    have ha : ∀ j < 8, addr (src + 16) + BitVec.ofNat 64 j = addr (src + (16 + j)) := fun j hj => by
      rw [addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; omega), show src + 16 + j = src + (16 + j) by omega]
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ha 0 (by omega), hmem1_src 16 (by omega) (by omega),
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ha 1 (by omega), hmem1_src 17 (by omega) (by omega),
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ha 2 (by omega), hmem1_src 18 (by omega) (by omega),
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ha 3 (by omega), hmem1_src 19 (by omega) (by omega),
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ha 4 (by omega), hmem1_src 20 (by omega) (by omega),
      show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ha 5 (by omega), hmem1_src 21 (by omega) (by omega),
      show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ha 6 (by omega), hmem1_src 22 (by omega) (by omega),
      show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ha 7 (by omega), hmem1_src 23 (by omega) (by omega)]
  have hmem1_read64_24 : mem1.read64 (addr (src + 24)) = v3 := by
    dsimp only [v3, Arm64.Memory.read64]
    have ha : ∀ j < 8, addr (src + 24) + BitVec.ofNat 64 j = addr (src + (24 + j)) := fun j hj => by
      rw [addr_add_nat (src + 24) j (by unfold Fits at hsrc_fit; omega), show src + 24 + j = src + (24 + j) by omega]
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ha 0 (by omega), hmem1_src 24 (by omega) (by omega),
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ha 1 (by omega), hmem1_src 25 (by omega) (by omega),
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ha 2 (by omega), hmem1_src 26 (by omega) (by omega),
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ha 3 (by omega), hmem1_src 27 (by omega) (by omega),
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ha 4 (by omega), hmem1_src 28 (by omega) (by omega),
      show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ha 5 (by omega), hmem1_src 29 (by omega) (by omega),
      show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ha 6 (by omega), hmem1_src 30 (by omega) (by omega),
      show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ha 7 (by omega), hmem1_src 31 (by omega) (by omega)]
  have hCanR_s4_16 : mem1.canRead (addr (src + 16)) 8 = true := by
    refine canRead8_of_canRead1 mem1 (addr (src + 16)) fun j hj => ?_
    have hp_r : spec.readable m a (addr (src + 16) + BitVec.ofNat 64 j) := by
      rw [addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; omega), show src + 16 + j = src + (16 + j) by omega]
      exact hSrcRead (16 + j) (by omega)
    have hj1 := hAdm.readPerm _ hp_r
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hj1 ⊢
    dsimp only [mem1]
    rw [perm_write64, perm_write64, isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hj1.2)]
    exact ⟨hj1.1, rfl⟩
  have hCanR_s4_24 : mem1.canRead (addr (src + 24)) 8 = true := by
    refine canRead8_of_canRead1 mem1 (addr (src + 24)) fun j hj => ?_
    have hp_r : spec.readable m a (addr (src + 24) + BitVec.ofNat 64 j) := by
      rw [addr_add_nat (src + 24) j (by unfold Fits at hsrc_fit; omega), show src + 24 + j = src + (24 + j) by omega]
      exact hSrcRead (24 + j) (by omega)
    have hj1 := hAdm.readPerm _ hp_r
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hj1 ⊢
    dsimp only [mem1]
    rw [perm_write64, perm_write64, isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hj1.2)]
    exact ⟨hj1.1, rfl⟩
  have s5_eq : s5 = { s4 with
      regs := (s4.regs.write 16#5 v2).write 17#5 v3
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5)) } := by
    rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it4, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, s4_x4, hAddSrc16, hAddSrc24, MemWidth.bytes,
      show s4.mem = mem1 by rw [s4_eq], hCanR_s4_16, hCanR_s4_24,
      Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false,
      show (16#5 == 31#5) = false from rfl, show (17#5 == 31#5) = false from rfl,
      Arm64.Memory.readSized, hmem1_read64_16, hmem1_read64_24,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s4.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 4)) by rw [s4_eq]]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  -- Tail step 5: stp x16, x17, [x2, #0x10]
  have f5 : e.prog.fetchMem s5.mem s5.pc = some it5 := by
    rw [show s5.mem = mem1 by rw [s5_eq, s4_eq],
      show s5.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5)) by rw [s5_eq]]
    exact fetchTail 5 (by omega) mem1 hLoaded1 wt5 it5 (presetWords_tail a.preset 5 (by omega)) dect5
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst it5 s5 := ⟨_, rfl⟩
  have s5_x2 : s5.readReg64 (.gpr 2#5) = addr a.out := by
    rw [s5_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 17#5),
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 16#5), s4_eq]
    exact s3_x2
  have s5_x16 : s5.readReg64 (.gpr 16#5) = v2 := by
    rw [s5_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (16#5 : BitVec 5) ≠ 17#5)]
    exact regFile_read_write_same _ 16#5 _
  have s5_x17 : s5.readReg64 (.gpr 17#5) = v3 := by
    rw [s5_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (17#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 17#5 _
  have hAddOut16 : addr a.out + 0x10#64 = addr (a.out + 16) :=
    addr_add_nat a.out 16 (by unfold Fits at hOFits; omega)
  have hAddOut24 : addr (a.out + 16) + 8#64 = addr (a.out + 24) :=
    addr_add_nat (a.out + 16) 8 (by unfold Fits at hOFits; omega)
  have hCanW_s5_16 : mem1.canWrite (addr (a.out + 16)) 8 = true := by
    simpa only [mem1, Arm64.Memory.canWrite, Arm64.Memory.allPerm, perm_write64] using hCanW_out16
  have hCanW_s5_24 : mem1.canWrite (addr (a.out + 24)) 8 = true := by
    simpa only [mem1, Arm64.Memory.canWrite, Arm64.Memory.allPerm, perm_write64] using hCanW_out24
  let mem2 := (mem1.write64 (addr (a.out + 16)) v2).write64 (addr (a.out + 24)) v3
  have s6_eq : s6 = { s5 with
      mem := mem2
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 6)) } := by
    rw [hs6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it5, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, s5_x2, hAddOut16, hAddOut24, MemWidth.bytes,
      show s5.mem = mem1 by rw [s5_eq, s4_eq], hCanW_s5_16, hCanW_s5_24,
      Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false,
      s5_x16, s5_x17, Arm64.Memory.writeSized,
      Arm64.State.setMem, Arm64.State.advancePC,
      show s5.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5)) by rw [s5_eq]]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  have hLoaded2 : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded mem2 := by
    unfold Arm64.Program.CodeLoaded at hLoaded1 ⊢
    obtain ⟨hal, hfit, hcells⟩ := hLoaded1
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hnot16 := hNotImgW (a.out + 16) (fun p hp => by show Within a.out 32 p; change Within (a.out + 16) 8 p at hp; unfold Within at hp ⊢; omega) i hi
    have hnot24 := hNotImgW (a.out + 24) (fun p hp => by show Within a.out 32 p; change Within (a.out + 24) 8 p at hp; unfold Within at hp ⊢; omega) i hi
    dsimp only [mem2]
    exact ⟨by
        rw [read8_write64_outside _ (a.out + 24) hOutFit24 v3 _ hnot24,
          read8_write64_outside _ (a.out + 16) hOutFit16 v2 _ hnot16]
        exact (hcells i hi).1,
      by rw [perm_write64, perm_write64]; exact (hcells i hi).2.1,
      isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hcells i hi).2.2)⟩
  -- Tail step 6: movz x0, #0
  have f6 : e.prog.fetchMem s6.mem s6.pc = some it6 := by
    rw [show s6.mem = mem2 by rw [s6_eq],
      show s6.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 6)) by rw [s6_eq]]
    exact fetchTail 6 (by omega) mem2 hLoaded2 wt6 it6 (presetWords_tail a.preset 6 (by omega)) dect6
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst it6 s6 := ⟨_, rfl⟩
  have s7_eq : s7 = { s6 with
      regs := s6.regs.write 0#5 0#64
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 7)) } := by
    rw [hs7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it6, execMoveWide, BitVec.zeroExtend, BitVec.setWidth, Arm64.State.writeReg,
      Arm64.State.writeReg64, show (0#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC,
      show s6.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 6)) by rw [s6_eq]]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  -- Tail step 7: ret x30
  have f7 : e.prog.fetchMem s7.mem s7.pc = some it7 := by
    rw [show s7.mem = mem2 by rw [s7_eq, s6_eq],
      show s7.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 7)) by rw [s7_eq]]
    exact fetchTail 7 (by omega) mem2 hLoaded2 wt7 it7 (presetWords_tail a.preset 7 (by omega)) dect7
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst it7 s7 := ⟨_, rfl⟩
  have s7_x30 : s7.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    rw [s7_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 0#5), s6_eq, s5_eq,
      regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 17#5),
      regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 16#5), s4_eq, s3_eq,
      regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 17#5),
      regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 16#5), s2_eq,
      regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 4#5), s1_eq,
      regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 4#5)]
    exact hMidOther 30#5 (by decide) (by decide) (by decide)
  have s8_eq : s8 = { s7 with pc := e.state.readReg64 (.gpr 30#5) } := by
    rw [hs8]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it7, s7_x30, Arm64.State.setPC]
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hMidRun
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
  have hs4_run : s4.status = .Running := by rw [s4_eq]; exact hs3_run
  have hs5_run : s5.status = .Running := by rw [s5_eq]; exact hs4_run
  have hs6_run : s6.status = .Running := by rw [s6_eq]; exact hs5_run
  have hs7_run : s7.status = .Running := by rw [s7_eq]; exact hs6_run
  have hs8_run : s8.status = .Running := by rw [s8_eq]; exact hs7_run
  let ev0 := e.mkEvent it0 sMid
  let ev1 := e.mkEvent it1 s1
  let ev2 := e.mkEvent it2 s2
  let ev3 := e.mkEvent it3 s3
  let ev4 := e.mkEvent it4 s4
  let ev5 := e.mkEvent it5 s5
  let ev6 := e.mkEvent it6 s6
  let ev7 := e.mkEvent it7 s7
  have hwalk : DWalk e.prog e.mkEvent 0 sMid s8 [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7] := by
    refine dwalk_flat_step hMidRun f0 rfl rfl ?_; rw [← hs1]
    refine dwalk_flat_step hs1_run f1 rfl rfl ?_; rw [← hs2]
    refine dwalk_flat_step hs2_run f2 rfl rfl ?_; rw [← hs3]
    refine dwalk_flat_step hs3_run f3 rfl rfl ?_; rw [← hs4]
    refine dwalk_flat_step hs4_run f4 rfl rfl ?_; rw [← hs5]
    refine dwalk_flat_step hs5_run f5 rfl rfl ?_; rw [← hs6]
    refine dwalk_flat_step hs6_run f6 rfl rfl ?_; rw [← hs7]
    exact dwalk_last_eq e.prog e.mkEvent hs7_run f7 rfl (by rw [← hs8]; exact hs8_run) hs8
  have hs1_sp : s1.sp = e.state.sp := by rw [s1_eq, hMidSp]
  have hs2_sp : s2.sp = e.state.sp := by rw [s2_eq, hs1_sp]
  have hs3_sp : s3.sp = e.state.sp := by rw [s3_eq, hs2_sp]
  have hs4_sp : s4.sp = e.state.sp := by rw [s4_eq, hs3_sp]
  have hs5_sp : s5.sp = e.state.sp := by rw [s5_eq, hs4_sp]
  have hs6_sp : s6.sp = e.state.sp := by rw [s6_eq, hs5_sp]
  have hs7_sp : s7.sp = e.state.sp := by rw [s7_eq, hs6_sp]
  have hev0 : ev0 = ⟨sMid.pc, e.state.sp, [], none⟩ := by
    simp [ev0, hMkEv, mkEv, dataAccesses, it0, hMidSp]
  have hev1 : ev1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
    simp [ev1, hMkEv, mkEv, dataAccesses, it1, hs1_sp]
  have hev2 : ev2 = ⟨s2.pc, e.state.sp, [⟨false, addr src, 8⟩, ⟨false, addr (src + 8), 8⟩], none⟩ := by
    simp [ev2, hMkEv, mkEv, dataAccesses, it2, evalAddrMode, s2_x4, hAddSrc8, hs2_sp]
  have hev3 : ev3 = ⟨s3.pc, e.state.sp, [⟨true, addr a.out, 8⟩, ⟨true, addr (a.out + 8), 8⟩], none⟩ := by
    simp [ev3, hMkEv, mkEv, dataAccesses, it3, evalAddrMode, s3_x2, hAddOut8, hs3_sp]
  have hev4 : ev4 = ⟨s4.pc, e.state.sp, [⟨false, addr (src + 16), 8⟩, ⟨false, addr (src + 24), 8⟩], none⟩ := by
    simp [ev4, hMkEv, mkEv, dataAccesses, it4, evalAddrMode, s4_x4, hAddSrc16, hAddSrc24, hs4_sp]
  have hev5 : ev5 = ⟨s5.pc, e.state.sp, [⟨true, addr (a.out + 16), 8⟩, ⟨true, addr (a.out + 24), 8⟩], none⟩ := by
    simp [ev5, hMkEv, mkEv, dataAccesses, it5, evalAddrMode, s5_x2, hAddOut16, hAddOut24, hs5_sp]
  have hev6 : ev6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
    simp [ev6, hMkEv, mkEv, dataAccesses, it6, hs6_sp]
  have hev7 : ev7 = ⟨s7.pc, e.state.sp, [], none⟩ := by
    simp [ev7, hMkEv, mkEv, dataAccesses, it7, hs7_sp]
  refine ⟨[ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7], s8, hwalk, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s8_eq, s7_eq]
    change (s6.regs.write 0#5 0#64).read 0#5 = _
    exact regFile_read_write_same _ 0#5 0#64
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [s8_eq]; rfl
    · rw [s8_eq, s7_eq, s6_eq, hs5_sp]
    · intro k hk1 hk2
      have hk0 : BitVec.ofNat 5 k ≠ 0#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk3 : BitVec.ofNat 5 k ≠ 3#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk4 : BitVec.ofNat 5 k ≠ 4#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk16 : BitVec.ofNat 5 k ≠ 16#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk17 : BitVec.ofNat 5 k ≠ 17#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [s8_eq, s7_eq]; dsimp only [argReg, Arm64.State.readReg64]
      simp only [beq_iff_eq, hk31, ite_false]
      rw [regFile_read_write_ne _ _ hk0, s6_eq, s5_eq,
        regFile_read_write_ne _ _ hk17, regFile_read_write_ne _ _ hk16, s4_eq, s3_eq,
        regFile_read_write_ne _ _ hk17, regFile_read_write_ne _ _ hk16, s2_eq,
        regFile_read_write_ne _ _ hk4, s1_eq, regFile_read_write_ne _ _ hk4]
      have hmo := hMidOther (BitVec.ofNat 5 k) hk3 hk16 hk31
      dsimp only [Arm64.State.readReg64] at hmo
      simp only [beq_iff_eq, hk31, ite_false] at hmo
      exact hmo
    · rw [s8_eq, s7_eq]
      change (s6.regs.write 0#5 0#64).read 18#5 = e.state.readReg64 (.gpr 18#5)
      rw [regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 0#5), s6_eq, s5_eq,
        regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 17#5),
        regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 16#5), s4_eq, s3_eq,
        regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 17#5),
        regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 16#5), s2_eq,
        regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 4#5), s1_eq,
        regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 4#5)]
      exact hMidOther 18#5 (by decide) (by decide) (by decide)
  · intro p hnw
    have hnot0 : ¬Within a.out 8 p := fun h => hnw (by show Within a.out 32 p; unfold Within at h ⊢; omega)
    have hnot8 : ¬Within (a.out + 8) 8 p := fun h => hnw (by show Within a.out 32 p; unfold Within at h ⊢; omega)
    have hnot16 : ¬Within (a.out + 16) 8 p := fun h => hnw (by show Within a.out 32 p; unfold Within at h ⊢; omega)
    have hnot24 : ¬Within (a.out + 24) 8 p := fun h => hnw (by show Within a.out 32 p; unfold Within at h ⊢; omega)
    rw [s8_eq, s7_eq, s6_eq]
    dsimp only [mem2, mem1]
    rw [read8_write64_outside _ (a.out + 24) hOutFit24 v3 p hnot24,
      read8_write64_outside _ (a.out + 16) hOutFit16 v2 p hnot16,
      read8_write64_outside _ (a.out + 8) hOutFit8 v1 p hnot8,
      read8_write64_outside _ a.out hOutFit0 v0 p hnot0,
      hAdm.memory p]
  · intro i
    have hi32 : i.val < 32 := by rw [← randaoMixBytes_size m a]; exact i.isLt
    have hbyte_ref := randaoMixBytes_get m a ⟨i.val, hi32⟩
    dsimp only at hbyte_ref
    change byteAt (fun p => s8.mem.read8 p) (a.out + i.val) = (randaoMixBytes m a)[i.val]'i.isLt
    rw [hbyte_ref]
    have hmem_s8 : s8.mem = mem2 := by rw [s8_eq, s7_eq, s6_eq]
    rw [hmem_s8]
    have hbyte_mem2 : mem2.read8 (addr (a.out + i.val)) = e.state.mem.read8 (addr (src + i.val)) := by
      rcases (by omega : i.val < 8 ∨ (8 ≤ i.val ∧ i.val < 16) ∨ (16 ≤ i.val ∧ i.val < 24) ∨ 24 ≤ i.val) with
        h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
      · have hnot24 : ¬Within (a.out + 24) 8 (addr (a.out + i.val)) := by
          have hlt : a.out + i.val < 2 ^ 64 := by unfold Fits at hOFits; omega
          simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
        have hnot16 : ¬Within (a.out + 16) 8 (addr (a.out + i.val)) := by
          have hlt : a.out + i.val < 2 ^ 64 := by unfold Fits at hOFits; omega
          simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
        have hnot8 : ¬Within (a.out + 8) 8 (addr (a.out + i.val)) := by
          have hlt : a.out + i.val < 2 ^ 64 := by unfold Fits at hOFits; omega
          simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
        dsimp only [mem2, mem1]
        rw [read8_write64_outside _ (a.out + 24) hOutFit24 v3 _ hnot24,
          read8_write64_outside _ (a.out + 16) hOutFit16 v2 _ hnot16,
          read8_write64_outside _ (a.out + 8) hOutFit8 v1 _ hnot8,
          read8_write64_byte _ a.out hOutFit0 v0 i.val h]
        exact read64_extractLsb_byte e.state.mem src hsrc_fit0 i.val h
      · have hnot24 : ¬Within (a.out + 24) 8 (addr (a.out + i.val)) := by
          have hlt : a.out + i.val < 2 ^ 64 := by unfold Fits at hOFits; omega
          simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
        have hnot16 : ¬Within (a.out + 16) 8 (addr (a.out + i.val)) := by
          have hlt : a.out + i.val < 2 ^ 64 := by unfold Fits at hOFits; omega
          simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
        have heq : a.out + i.val = (a.out + 8) + (i.val - 8) := by omega
        have heqs : src + i.val = (src + 8) + (i.val - 8) := by omega
        dsimp only [mem2, mem1]
        rw [read8_write64_outside _ (a.out + 24) hOutFit24 v3 _ hnot24,
          read8_write64_outside _ (a.out + 16) hOutFit16 v2 _ hnot16,
          heq, read8_write64_byte _ (a.out + 8) hOutFit8 v1 (i.val - 8) (by omega), heqs]
        exact read64_extractLsb_byte e.state.mem (src + 8) hsrc_fit8 (i.val - 8) (by omega)
      · have hnot24 : ¬Within (a.out + 24) 8 (addr (a.out + i.val)) := by
          have hlt : a.out + i.val < 2 ^ 64 := by unfold Fits at hOFits; omega
          simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
        have heq : a.out + i.val = (a.out + 16) + (i.val - 16) := by omega
        have heqs : src + i.val = (src + 16) + (i.val - 16) := by omega
        dsimp only [mem2]
        rw [read8_write64_outside _ (a.out + 24) hOutFit24 v3 _ hnot24,
          heq, read8_write64_byte _ (a.out + 16) hOutFit16 v2 (i.val - 16) (by omega), heqs]
        exact read64_extractLsb_byte e.state.mem (src + 16) hsrc_fit16 (i.val - 16) (by omega)
      · have heq : a.out + i.val = (a.out + 24) + (i.val - 24) := by omega
        have heqs : src + i.val = (src + 24) + (i.val - 24) := by omega
        dsimp only [mem2]
        rw [heq, read8_write64_byte _ (a.out + 24) hOutFit24 v3 (i.val - 24) (by omega), heqs]
        exact read64_extractLsb_byte e.state.mem (src + 24) hsrc_fit24 (i.val - 24) (by omega)
    simp only [byteAt]
    rw [hbyte_mem2, hAdm.memory (addr (src + i.val))]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | (rw [hev0, BitVec.sub_self]; rfl)
      | (rw [hev1, BitVec.sub_self]; rfl)
      | (rw [hev2, BitVec.sub_self]; rfl)
      | (rw [hev3, BitVec.sub_self]; rfl)
      | (rw [hev4, BitVec.sub_self]; rfl)
      | (rw [hev5, BitVec.sub_self]; rfl)
      | (rw [hev6, BitVec.sub_self]; rfl)
      | (rw [hev7, BitVec.sub_self]; rfl)
  · simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7]; rfl
  · simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7]; rfl
  · exact calls_eq_nil_of_all e _ fun ev hev => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hev0]
      · rw [hev1]
      · rw [hev2]
      · rw [hev3]
      · rw [hev4]
      · rw [hev5]
      · rw [hev6]
      · rw [hev7]

private theorem mainnet_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hCanR_epoch : e.state.mem.canRead (addr a.epoch) 8 = true)
    (hp : a.preset = .mainnet) :
    ∃ s4 pfxEvs,
      (∀ (f : Arm64.State) (tailEvs : List Event),
        DWalk e.prog e.mkEvent 0 s4 f tailEvs →
        DWalk e.prog e.mkEvent 0 e.state f (pfxEvs ++ tailEvs)) ∧
      s4.status = .Running ∧
      s4.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset) ∧
      s4.sp = e.state.sp ∧
      s4.mem = e.state.mem ∧
      s4.readReg64 (.gpr 0#5) = addr a.state ∧
      s4.readReg64 (.gpr 2#5) = addr a.out ∧
      s4.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch % epochsPerHistoricalVector a.preset) ∧
      s4.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (randaoMixesOffset a.preset) ∧
      (∀ r : BitVec 5, r ≠ 3#5 → r ≠ 16#5 → r ≠ 31#5 →
        s4.readReg64 (.gpr r) = e.state.readReg64 (.gpr r)) ∧
      pfxEvs = [
        ⟨e.state.pc, e.state.sp, [⟨false, addr a.epoch, 8⟩], none⟩,
        ⟨e.base + BitVec.ofNat 64 4, e.state.sp, [], none⟩,
        ⟨e.base + BitVec.ofNat 64 8, e.state.sp, [], none⟩,
        ⟨e.base + BitVec.ofNat 64 12, e.state.sp, [], none⟩] := by
  rcases hImg with ⟨hProg, hText, hMkEv, hOff⟩
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hAdm.loaded
  have hLoadedM : (Arm64.Program.ofWords e.base (presetWords .mainnet).toList).CodeLoaded e.state.mem := by
    rw [← hp]; exact hLoaded
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    have h := hAdm.argRegs 0 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.epoch := by
    have h := hAdm.argRegs 1 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  have hX2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    have h := hAdm.argRegs 2 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hOff]
  have hEpochVal : e.state.mem.read64 (addr a.epoch) = BitVec.ofNat 64 (u64At m a.epoch) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hAdm.memory a.epoch, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (u64At_lt m a.epoch)]
  -- Step 0: ldr x3, [x1]
  have f0 : e.prog.fetchMem e.state.mem e.state.pc = some iLdrEpoch := by
    rw [hPc0, show (0#64 : BitVec 64) = BitVec.ofNat 64 (4 * 0) from rfl, hProg, hp]
    rw [fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨0, by decide⟩]
    exact decLdrEpoch
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrEpoch e.state := ⟨_, rfl⟩
  have hEa0 : evalAddrMode e.state (.Offset (.gpr 1#5) 0#64) = (addr a.epoch, none) := by
    simp only [evalAddrMode, hX1, BitVec.add_zero]
  have s1_eq : s1 = { e.state with
      regs := e.state.regs.write 3#5 (BitVec.ofNat 64 (u64At m a.epoch))
      pc := e.base + BitVec.ofNat 64 4 } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [iLdrEpoch, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa0, MemWidth.bytes, hCanR_epoch, Bool.not_true, Bool.false_eq_true, ite_false,
      show (3#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hEpochVal,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, hPc0, BitVec.add_assoc]
    rfl
  -- Step 1: and x3, x3, #0xffff
  have f1 : e.prog.fetchMem s1.mem s1.pc = some imAnd := by
    rw [show s1.mem = e.state.mem by rw [s1_eq],
      show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq], hProg, hp]
    rw [fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨1, by decide⟩]
    exact decmAnd
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst imAnd s1 := ⟨_, rfl⟩
  have s1_x3 : s1.readReg .W64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [s1_eq]; dsimp only [Arm64.State.readReg, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 3#5 _
  have hAndM : (BitVec.ofNat 64 (u64At m a.epoch) &&& 0xffff#64) =
      BitVec.ofNat 64 (u64At m a.epoch % 65536) := by
    have h := bv64_and_mask_mod (u64At m a.epoch) 16 (u64At_lt m a.epoch) (by omega)
    simpa using h
  have s2_eq : s2 = { s1 with
      regs := s1.regs.write 3#5 (BitVec.ofNat 64 (u64At m a.epoch % 65536))
      pc := e.base + BitVec.ofNat 64 8 } := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [imAnd, execLogicalImm, s1_x3, evalLogical_W64_AND, hAndM,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s1.pc = e.base + BitVec.ofNat 64 4 by rw [s1_eq], BitVec.add_assoc]
    rfl
  -- Step 2: movz x16, #0x148
  have f2 : e.prog.fetchMem s2.mem s2.pc = some imMovz := by
    rw [show s2.mem = e.state.mem by rw [s2_eq, s1_eq],
      show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq], hProg, hp]
    rw [fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨2, by decide⟩]
    exact decmMovz
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst imMovz s2 := ⟨_, rfl⟩
  have s3_eq : s3 = { s2 with
      regs := s2.regs.write 16#5 0x148#64
      pc := e.base + BitVec.ofNat 64 12 } := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [imMovz, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, show s2.pc = e.base + BitVec.ofNat 64 8 by rw [s2_eq], BitVec.add_assoc]
    rfl
  -- Step 3: movk x16, #0x8, lsl #16
  have f3 : e.prog.fetchMem s3.mem s3.pc = some imMovk := by
    rw [show s3.mem = e.state.mem by rw [s3_eq, s2_eq, s1_eq],
      show s3.pc = e.base + BitVec.ofNat 64 (4 * 3) by rw [s3_eq], hProg, hp]
    rw [fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨3, by decide⟩]
    exact decmMovk
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst imMovk s3 := ⟨_, rfl⟩
  have s3_x16 : s3.readReg64 (.gpr 16#5) = 0x148#64 := by
    rw [s3_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 16#5 _
  have s4_eq : s4 = { s3 with
      regs := s3.regs.write 16#5 0x80148#64
      pc := e.base + BitVec.ofNat 64 (4 * tailStart a.preset) } := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [imMovk, execMoveWide, Arm64.State.readReg, s3_x16, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.advancePC,
      show s3.pc = e.base + BitVec.ofNat 64 12 by rw [s3_eq], BitVec.add_assoc, hp]
    rfl
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hAdm.running
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
  have hs4_run : s4.status = .Running := by rw [s4_eq]; exact hs3_run
  let ev0 := e.mkEvent iLdrEpoch e.state
  let ev1 := e.mkEvent imAnd s1
  let ev2 := e.mkEvent imMovz s2
  let ev3 := e.mkEvent imMovk s3
  refine ⟨s4, [ev0, ev1, ev2, ev3], fun f tailEvs hT => ?_, hs4_run,
    by rw [s4_eq], by rw [s4_eq, s3_eq, s2_eq, s1_eq], by rw [s4_eq, s3_eq, s2_eq, s1_eq],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine dwalk_flat_step hAdm.running f0 rfl rfl ?_; rw [← hs1]
    refine dwalk_flat_step hs1_run f1 rfl rfl ?_; rw [← hs2]
    refine dwalk_flat_step hs2_run f2 rfl rfl ?_; rw [← hs3]
    refine dwalk_flat_step hs3_run f3 rfl rfl ?_; rw [← hs4]; exact hT
  · rw [s4_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5), s3_eq,
      regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5), s2_eq,
      regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5), s1_eq,
      regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]
    exact hX0
  · rw [s4_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 16#5), s3_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 16#5), s2_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 3#5), s1_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]
    exact hX2
  · rw [s4_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5), s3_eq,
      regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5), s2_eq,
      regFile_read_write_same, hp]; rfl
  · rw [s4_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_same, hp]; rfl
  · intro r hr3 hr16 hr31
    rw [s4_eq, Arm64.State.readReg64, Arm64.State.readReg64]
    simp only [beq_iff_eq, hr31, ite_false]
    rw [regFile_read_write_ne _ _ hr16, s3_eq, regFile_read_write_ne _ _ hr16, s2_eq,
      regFile_read_write_ne _ _ hr3, s1_eq, regFile_read_write_ne _ _ hr3]
  · have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by rw [s1_eq]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 8 := by rw [s2_eq]
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 12 := by rw [s3_eq]
    have hs1_sp : s1.sp = e.state.sp := by rw [s1_eq]
    have hs2_sp : s2.sp = e.state.sp := by rw [s2_eq, hs1_sp]
    have hs3_sp : s3.sp = e.state.sp := by rw [s3_eq, hs2_sp]
    have hev0 : ev0 = ⟨e.state.pc, e.state.sp, [⟨false, addr a.epoch, 8⟩], none⟩ := by
      simp [ev0, hMkEv, mkEv, dataAccesses, iLdrEpoch, hEa0]
    have hev1 : ev1 = ⟨e.base + BitVec.ofNat 64 4, e.state.sp, [], none⟩ := by
      simp [ev1, hMkEv, mkEv, dataAccesses, imAnd, hs1_pc, hs1_sp]
    have hev2 : ev2 = ⟨e.base + BitVec.ofNat 64 8, e.state.sp, [], none⟩ := by
      simp [ev2, hMkEv, mkEv, dataAccesses, imMovz, hs2_pc, hs2_sp]
    have hev3 : ev3 = ⟨e.base + BitVec.ofNat 64 12, e.state.sp, [], none⟩ := by
      simp [ev3, hMkEv, mkEv, dataAccesses, imMovk, hs3_pc, hs3_sp]
    rw [hev0, hev1, hev2, hev3]

private theorem minimal_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hCanR_epoch : e.state.mem.canRead (addr a.epoch) 8 = true)
    (hp : a.preset = .minimal) :
    ∃ s3 pfxEvs,
      (∀ (f : Arm64.State) (tailEvs : List Event),
        DWalk e.prog e.mkEvent 0 s3 f tailEvs →
        DWalk e.prog e.mkEvent 0 e.state f (pfxEvs ++ tailEvs)) ∧
      s3.status = .Running ∧
      s3.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset) ∧
      s3.sp = e.state.sp ∧
      s3.mem = e.state.mem ∧
      s3.readReg64 (.gpr 0#5) = addr a.state ∧
      s3.readReg64 (.gpr 2#5) = addr a.out ∧
      s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch % epochsPerHistoricalVector a.preset) ∧
      s3.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (randaoMixesOffset a.preset) ∧
      (∀ r : BitVec 5, r ≠ 3#5 → r ≠ 16#5 → r ≠ 31#5 →
        s3.readReg64 (.gpr r) = e.state.readReg64 (.gpr r)) ∧
      pfxEvs = [
        ⟨e.state.pc, e.state.sp, [⟨false, addr a.epoch, 8⟩], none⟩,
        ⟨e.base + BitVec.ofNat 64 4, e.state.sp, [], none⟩,
        ⟨e.base + BitVec.ofNat 64 8, e.state.sp, [], none⟩] := by
  rcases hImg with ⟨hProg, hText, hMkEv, hOff⟩
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hAdm.loaded
  have hLoadedN : (Arm64.Program.ofWords e.base (presetWords .minimal).toList).CodeLoaded e.state.mem := by
    rw [← hp]; exact hLoaded
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    have h := hAdm.argRegs 0 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.epoch := by
    have h := hAdm.argRegs 1 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  have hX2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    have h := hAdm.argRegs 2 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hOff]
  have hEpochVal : e.state.mem.read64 (addr a.epoch) = BitVec.ofNat 64 (u64At m a.epoch) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hAdm.memory a.epoch, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (u64At_lt m a.epoch)]
  -- Step 0: ldr x3, [x1]
  have f0 : e.prog.fetchMem e.state.mem e.state.pc = some iLdrEpoch := by
    rw [hPc0, show (0#64 : BitVec 64) = BitVec.ofNat 64 (4 * 0) from rfl, hProg, hp]
    rw [fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨0, by decide⟩]
    exact decLdrEpoch
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iLdrEpoch e.state := ⟨_, rfl⟩
  have hEa0 : evalAddrMode e.state (.Offset (.gpr 1#5) 0#64) = (addr a.epoch, none) := by
    simp only [evalAddrMode, hX1, BitVec.add_zero]
  have s1_eq : s1 = { e.state with
      regs := e.state.regs.write 3#5 (BitVec.ofNat 64 (u64At m a.epoch))
      pc := e.base + BitVec.ofNat 64 4 } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [iLdrEpoch, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa0, MemWidth.bytes, hCanR_epoch, Bool.not_true, Bool.false_eq_true, ite_false,
      show (3#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hEpochVal,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, hPc0, BitVec.add_assoc]
    rfl
  -- Step 1: and x3, x3, #0x3f
  have f1 : e.prog.fetchMem s1.mem s1.pc = some inAnd := by
    rw [show s1.mem = e.state.mem by rw [s1_eq],
      show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq], hProg, hp]
    rw [fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨1, by decide⟩]
    exact decnAnd
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst inAnd s1 := ⟨_, rfl⟩
  have s1_x3 : s1.readReg .W64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [s1_eq]; dsimp only [Arm64.State.readReg, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 3#5 _
  have hAndN : (BitVec.ofNat 64 (u64At m a.epoch) &&& 0x3f#64) =
      BitVec.ofNat 64 (u64At m a.epoch % 64) := by
    have h := bv64_and_mask_mod (u64At m a.epoch) 6 (u64At_lt m a.epoch) (by omega)
    simpa using h
  have s2_eq : s2 = { s1 with
      regs := s1.regs.write 3#5 (BitVec.ofNat 64 (u64At m a.epoch % 64))
      pc := e.base + BitVec.ofNat 64 8 } := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [inAnd, execLogicalImm, s1_x3, evalLogical_W64_AND, hAndN,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s1.pc = e.base + BitVec.ofNat 64 4 by rw [s1_eq], BitVec.add_assoc]
    rfl
  -- Step 2: movz x16, #0x1148
  have f2 : e.prog.fetchMem s2.mem s2.pc = some inMovz := by
    rw [show s2.mem = e.state.mem by rw [s2_eq, s1_eq],
      show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq], hProg, hp]
    rw [fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨2, by decide⟩]
    exact decnMovz
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst inMovz s2 := ⟨_, rfl⟩
  have s3_eq : s3 = { s2 with
      regs := s2.regs.write 16#5 0x1148#64
      pc := e.base + BitVec.ofNat 64 (4 * tailStart a.preset) } := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [inMovz, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, show s2.pc = e.base + BitVec.ofNat 64 8 by rw [s2_eq], BitVec.add_assoc, hp]
    rfl
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hAdm.running
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
  let ev0 := e.mkEvent iLdrEpoch e.state
  let ev1 := e.mkEvent inAnd s1
  let ev2 := e.mkEvent inMovz s2
  refine ⟨s3, [ev0, ev1, ev2], fun f tailEvs hT => ?_, hs3_run,
    by rw [s3_eq], by rw [s3_eq, s2_eq, s1_eq], by rw [s3_eq, s2_eq, s1_eq],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine dwalk_flat_step hAdm.running f0 rfl rfl ?_; rw [← hs1]
    refine dwalk_flat_step hs1_run f1 rfl rfl ?_; rw [← hs2]
    refine dwalk_flat_step hs2_run f2 rfl rfl ?_; rw [← hs3]; exact hT
  · rw [s3_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5), s2_eq,
      regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5), s1_eq,
      regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]
    exact hX0
  · rw [s3_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 16#5), s2_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 3#5), s1_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]
    exact hX2
  · rw [s3_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5), s2_eq,
      regFile_read_write_same, hp]; rfl
  · rw [s3_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_same, hp]; rfl
  · intro r hr3 hr16 hr31
    rw [s3_eq, Arm64.State.readReg64, Arm64.State.readReg64]
    simp only [beq_iff_eq, hr31, ite_false]
    rw [regFile_read_write_ne _ _ hr16, s2_eq, regFile_read_write_ne _ _ hr3, s1_eq,
      regFile_read_write_ne _ _ hr3]
  · have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by rw [s1_eq]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 8 := by rw [s2_eq]
    have hs1_sp : s1.sp = e.state.sp := by rw [s1_eq]
    have hs2_sp : s2.sp = e.state.sp := by rw [s2_eq, hs1_sp]
    have hev0 : ev0 = ⟨e.state.pc, e.state.sp, [⟨false, addr a.epoch, 8⟩], none⟩ := by
      simp [ev0, hMkEv, mkEv, dataAccesses, iLdrEpoch, hEa0]
    have hev1 : ev1 = ⟨e.base + BitVec.ofNat 64 4, e.state.sp, [], none⟩ := by
      simp [ev1, hMkEv, mkEv, dataAccesses, inAnd, hs1_pc, hs1_sp]
    have hev2 : ev2 = ⟨e.base + BitVec.ofNat 64 8, e.state.sp, [], none⟩ := by
      simp [ev2, hMkEv, mkEv, dataAccesses, inMovz, hs2_pc, hs2_sp]
    rw [hev0, hev1, hev2]

private theorem finish_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (pfxEvs : List Event) (sMid : Arm64.State)
    (hPfxWalk : ∀ f tailEvs, DWalk e.prog e.mkEvent 0 sMid f tailEvs →
      DWalk e.prog e.mkEvent 0 e.state f (pfxEvs ++ tailEvs))
    (hMidRun : sMid.status = .Running)
    (hMidPc : sMid.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset))
    (hMidSp : sMid.sp = e.state.sp) (hMidMem : sMid.mem = e.state.mem)
    (hMidX0 : sMid.readReg64 (.gpr 0#5) = addr a.state)
    (hMidX2 : sMid.readReg64 (.gpr 2#5) = addr a.out)
    (hMidX3 : sMid.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch % epochsPerHistoricalVector a.preset))
    (hMidX16 : sMid.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (randaoMixesOffset a.preset))
    (hMidOther : ∀ r : BitVec 5, r ≠ 3#5 → r ≠ 16#5 → r ≠ 31#5 →
      sMid.readReg64 (.gpr r) = e.state.readReg64 (.gpr r))
    (hpfxSp : ∀ ev ∈ pfxEvs, (e.state.sp - ev.low).toNat = 0)
    (hpfxRd : dataBytes e false pfxEvs = ((List.range 8).map fun j => addr a.epoch + BitVec.ofNat 64 j).filter (pubFilter e))
    (hpfxWr : dataBytes e true pfxEvs = [])
    (hpfxCl : calls e pfxEvs = [])
    (hpfxLen : pfxEvs.length + 8 = (if a.preset = .mainnet then 12 else 11))
    (hpfxBound : pfxEvs.length + 8 ≤ stepBound m a) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Lantern.Proofs.ARM64.Contract.stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads =
        ((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset)) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      (project e f evs).writes =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps = (if a.preset = .mainnet then 12 else 11) := by
  have hEntCopy := hent
  obtain ⟨_, hSFits, _, hEFits, _, hOFits, _, _⟩ := hent
  let idx := u64At m a.epoch % epochsPerHistoricalVector a.preset
  have hidx_lt : idx < epochsPerHistoricalVector a.preset := by
    dsimp only [idx]; apply Nat.mod_lt; cases a.preset <;> decide
  let src := a.state + randaoMixesOffset a.preset + 32 * idx
  have hmix := mix_bounds a.preset
  have hsrc_fit : Fits src 32 := by
    unfold Fits at hSFits ⊢; dsimp only [src]; omega
  have hEpochRead : ∀ j < 8, spec.readable m a (addr a.epoch + BitVec.ofNat 64 j) := fun j hj =>
    Or.inr (by simpa using addr_within_sub hEFits (off := 0) (by omega) hj)
  have hSrcRead : ∀ k < 32, spec.readable m a (addr (src + k)) := fun k hk => by
    apply Or.inl
    have hlt : src + k < 2 ^ 64 := by unfold Fits at hsrc_fit; omega
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    dsimp only [src]; omega
  have hOutWrite : ∀ k < 32, spec.writable m a (addr (a.out + k)) := fun k hk => by
    show Within a.out 32 (addr (a.out + k))
    have hlt : a.out + k < 2 ^ 64 := by unfold Fits at hOFits; omega
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  obtain ⟨tailEvs, f, hTailWalk, hTailLen, hTailX0, hTailRet, hTailUnch, hTailHold,
      hTailSp, hTailRd, hTailWr, hTailCalls⟩ :=
    tail_exec e m a hEntCopy hImg hAdm sMid hMidRun hMidPc hMidSp hMidMem hMidX0 hMidX2 hMidX3 hMidX16 hMidOther
  have hWalk := hPfxWalk f tailEvs hTailWalk
  have hRds : (project e f (pfxEvs ++ tailEvs)).reads =
      ((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr src + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (src + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (src + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (src + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    change dataBytes e false (pfxEvs ++ tailEvs) = _
    rw [dataBytes_append, hpfxRd, hTailRd]
    dsimp only [src, idx]
    simp only [List.filter_append, List.append_assoc]
  have hWrs : (project e f (pfxEvs ++ tailEvs)).writes =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) := by
    change dataBytes e true (pfxEvs ++ tailEvs) = _
    rw [dataBytes_append, hpfxWr, List.nil_append, hTailWr]
  have hCls : (project e f (pfxEvs ++ tailEvs)).calls = [] := by
    change calls e (pfxEvs ++ tailEvs) = []
    rw [calls_append, hpfxCl, hTailCalls, List.append_nil]
  refine ⟨f, pfxEvs ++ tailEvs, hWalk, ?_, hTailRet, hRds, hWrs, hCls, rfl, ?_⟩
  · refine
      { result := by
          change spec.result m a (f.readReg64 (argReg 0)).toNat f.mem.read8
          rw [hTailX0]
          exact ⟨rfl, hTailHold⟩
        writes := by
          intro p hp
          change p ∈ (project e f (pfxEvs ++ tailEvs)).writes at hp
          rw [hWrs] at hp
          simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨(((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩), _⟩
          · rw [addr_add_nat a.out j (by unfold Fits at hOFits; omega)]; exact Or.inl (hOutWrite j (by omega))
          · rw [addr_add_nat (a.out + 8) j (by unfold Fits at hOFits; omega), show a.out + 8 + j = a.out + (8 + j) by omega]
            exact Or.inl (hOutWrite (8 + j) (by omega))
          · rw [addr_add_nat (a.out + 16) j (by unfold Fits at hOFits; omega), show a.out + 16 + j = a.out + (16 + j) by omega]
            exact Or.inl (hOutWrite (16 + j) (by omega))
          · rw [addr_add_nat (a.out + 24) j (by unfold Fits at hOFits; omega), show a.out + 24 + j = a.out + (24 + j) by omega]
            exact Or.inl (hOutWrite (24 + j) (by omega))
        reads := by
          intro p hp
          change p ∈ (project e f (pfxEvs ++ tailEvs)).reads at hp
          rw [hRds] at hp
          simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩), _⟩
          · exact Or.inl (hEpochRead j hj)
          · rw [addr_add_nat src j (by unfold Fits at hsrc_fit; omega)]; exact Or.inl (hSrcRead j (by omega))
          · rw [addr_add_nat (src + 8) j (by unfold Fits at hsrc_fit; omega), show src + 8 + j = src + (8 + j) by omega]
            exact Or.inl (hSrcRead (8 + j) (by omega))
          · rw [addr_add_nat (src + 16) j (by unfold Fits at hsrc_fit; omega), show src + 16 + j = src + (16 + j) by omega]
            exact Or.inl (hSrcRead (16 + j) (by omega))
          · rw [addr_add_nat (src + 24) j (by unfold Fits at hsrc_fit; omega), show src + 24 + j = src + (24 + j) by omega]
            exact Or.inl (hSrcRead (24 + j) (by omega))
        unchanged := fun p hnw _ _ => hTailUnch p hnw
        rollback := fun _ p hst => False.elim hst
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hCls] at hc; simp at hc
        stack := stackUse_le_of_all e _ 0 fun ev hev => by
          rw [List.mem_append] at hev
          rcases hev with hev | hev
          · exact Nat.le_of_eq (hpfxSp ev hev)
          · exact Nat.le_of_eq (hTailSp ev hev)
        steps := by
          change (pfxEvs ++ tailEvs).length ≤ stepBound m a
          rw [List.length_append, hTailLen]; exact hpfxBound
        effects := rfl }
  · change (pfxEvs ++ tailEvs).length = (if a.preset = .mainnet then 12 else 11)
    rw [List.length_append, hTailLen]; exact hpfxLen

private theorem eval_mainnet (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hp : a.preset = .mainnet) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Lantern.Proofs.ARM64.Contract.stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads =
        ((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset)) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      (project e f evs).writes =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps = 12 := by
  have hEntCopy := hent
  obtain ⟨_, _, _, hEFits, _⟩ := hent
  have hEpochRead : ∀ j < 8, spec.readable m a (addr a.epoch + BitVec.ofNat 64 j) := fun j hj =>
    Or.inr (by simpa using addr_within_sub hEFits (off := 0) (by omega) hj)
  have hCanR_epoch : e.state.mem.canRead (addr a.epoch) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr a.epoch) fun j hj => hAdm.readPerm _ (hEpochRead j hj)
  obtain ⟨s4, pfxEvs, hPfxWalk, hs4_run, hs4_pc, hs4_sp, hs4_mem, hs4_x0, hs4_x2, hs4_x3, hs4_x16, hs4_oth, hpfx⟩ :=
    mainnet_prefix e m a hImg hAdm hCanR_epoch hp
  subst hpfx
  have hMain : (if a.preset = .mainnet then 12 else 11) = 12 := by simp [hp]
  have hRes := finish_eval e m a hEntCopy hImg hAdm
    [⟨e.state.pc, e.state.sp, [⟨false, addr a.epoch, 8⟩], none⟩,
     ⟨e.base + BitVec.ofNat 64 4, e.state.sp, [], none⟩,
     ⟨e.base + BitVec.ofNat 64 8, e.state.sp, [], none⟩,
     ⟨e.base + BitVec.ofNat 64 12, e.state.sp, [], none⟩]
    s4 hPfxWalk hs4_run hs4_pc hs4_sp hs4_mem hs4_x0 hs4_x2 hs4_x3 hs4_x16 hs4_oth
    (fun ev hev => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl <;> rw [BitVec.sub_self] <;> rfl)
    (by simp [dataBytes]; rfl)
    (by simp [dataBytes])
    (calls_eq_nil_of_all e _ fun ev hev => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl <;> rfl)
    (by simp [hp])
    (by simp [stepBound, hp])
  rw [hMain] at hRes
  exact hRes

private theorem eval_minimal (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hp : a.preset = .minimal) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Lantern.Proofs.ARM64.Contract.stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads =
        ((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset)) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      (project e f evs).writes =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps = 11 := by
  have hEntCopy := hent
  obtain ⟨_, _, _, hEFits, _⟩ := hent
  have hEpochRead : ∀ j < 8, spec.readable m a (addr a.epoch + BitVec.ofNat 64 j) := fun j hj =>
    Or.inr (by simpa using addr_within_sub hEFits (off := 0) (by omega) hj)
  have hCanR_epoch : e.state.mem.canRead (addr a.epoch) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr a.epoch) fun j hj => hAdm.readPerm _ (hEpochRead j hj)
  obtain ⟨s3, pfxEvs, hPfxWalk, hs3_run, hs3_pc, hs3_sp, hs3_mem, hs3_x0, hs3_x2, hs3_x3, hs3_x16, hs3_oth, hpfx⟩ :=
    minimal_prefix e m a hImg hAdm hCanR_epoch hp
  subst hpfx
  have hMin : (if a.preset = .mainnet then 12 else 11) = 11 := by simp [hp]
  have hRes := finish_eval e m a hEntCopy hImg hAdm
    [⟨e.state.pc, e.state.sp, [⟨false, addr a.epoch, 8⟩], none⟩,
     ⟨e.base + BitVec.ofNat 64 4, e.state.sp, [], none⟩,
     ⟨e.base + BitVec.ofNat 64 8, e.state.sp, [], none⟩]
    s3 hPfxWalk hs3_run hs3_pc hs3_sp hs3_mem hs3_x0 hs3_x2 hs3_x3 hs3_x16 hs3_oth
    (fun ev hev => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl <;> rw [BitVec.sub_self] <;> rfl)
    (by simp [dataBytes]; rfl)
    (by simp [dataBytes])
    (calls_eq_nil_of_all e _ fun ev hev => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl <;> rfl)
    (by simp [hp])
    (by simp [stepBound, hp])
  rw [hMin] at hRes
  exact hRes

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Lantern.Proofs.ARM64.Contract.stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads =
        ((List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset)) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.state + randaoMixesOffset a.preset +
            32 * (u64At m a.epoch % epochsPerHistoricalVector a.preset) + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      (project e f evs).writes =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter (pubFilter e) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps = (if a.preset = .mainnet then 12 else 11) := by
  cases hp : a.preset
  · simpa [hp] using eval_mainnet e m a hent hImg hAdm hp
  · simpa [hp] using eval_minimal e m a hent hImg hAdm hp

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hImg, hAdm⟩
  obtain ⟨f, evs, hwalk, hguar, hret, _⟩ := eval_fn e m a hent hImg hAdm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hImg1, hAdm1⟩ ⟨hImg2, hAdm2⟩ hpub hsame hex1 hex2
  obtain ⟨f₁', evs₁', hw₁', _, _, hrds₁, hwrs₁, hcls₁, heff₁, hstp₁⟩ :=
    eval_fn e₁ m₁ a hent1 hImg1 hAdm1
  obtain ⟨f₂', evs₂', hw₂', _, _, hrds₂, hwrs₂, hcls₂, heff₂, hstp₂⟩ :=
    eval_fn e₂ m₂ a hent2 hImg2 hAdm2
  rcases hex1 with ⟨evs₁, hw₁, hproj₁⟩
  rcases hex2 with ⟨evs₂, hw₂, hproj₂⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₁' hw₁
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₂' hw₂
  rw [hproj₁, hproj₂]
  have hpf := pubFilter_eq hpub
  have hidx : u64At m₁ a.epoch % epochsPerHistoricalVector a.preset =
      u64At m₂ a.epoch % epochsPerHistoricalVector a.preset := by
    have heq : u64At m₁ a.epoch = u64At m₂ a.epoch := by
      have hbytes : ∀ j < 8, byteAt m₁ (a.epoch + j) = byteAt m₂ (a.epoch + j) := fun j hj => by
        have hp_pub : spec.readable m₁ a (addr (a.epoch + j)) := Or.inr (by
          change entry m₁ a at hent1; unfold entry Fits at hent1
          have hlt : a.epoch + j < 2 ^ 64 := by omega
          simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega)
        have hm := hsame _ hp_pub id
        simp only [byteAt]; rw [hm]
      simp only [u64At, readLE]
      have b0 := hbytes 0 (by omega); simp only [Nat.add_zero] at b0; have b1 := hbytes 1 (by omega)
      have b2 := hbytes 2 (by omega); have b3 := hbytes 3 (by omega)
      have b4 := hbytes 4 (by omega); have b5 := hbytes 5 (by omega)
      have b6 := hbytes 6 (by omega); have b7 := hbytes 7 (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3, b4, b5, b6, b7]
    rw [heq]
  refine ⟨?_, ?_, hcls₁.trans hcls₂.symm, heff₁.trans heff₂.symm, hstp₁.trans hstp₂.symm⟩
  · rw [hrds₁, hrds₂, hpf, hidx]
  · rw [hwrs₁, hwrs₂, hpf]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x180000, 0x200000⟩
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x500000#64
  let prog := Arm64.Program.ofWords base words1.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
           (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) ∨
           (0x200000 ≤ p.toNat ∧ p.toNat < 0x200020) then
          some (some Perm.rw, 0#8)
        else codeMem.cells p }
  let regs : RegFile :=
    ((((default : RegFile).write 0#5 (addr a.state)).write 1#5 (addr a.epoch)).write 2#5 (addr a.out))
  let s : Arm64.State :=
    { regs := regs
      sp := sp
      pc := base
      pstate := PState.ofBits4 0#4
      mem := mem
      status := .Running }
  let e : Env :=
    { state := s
      prog := prog
      base := base
      textBytes := 44
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hCodeLoad : prog.CodeLoaded codeMem :=
    mkCodeMem_codeLoaded base words1 (by decide) (by decide)
  have hLoaded : prog.CodeLoaded mem := by
    unfold Arm64.Program.CodeLoaded at hCodeLoad ⊢
    obtain ⟨hal, hfit, hbytes⟩ := hCodeLoad
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hlen : prog.code.length = 44 := by
      simpa [prog] using (ofWords_code_length base words1.toList).trans (by decide)
    have hi44 : i < 44 := by rw [hlen] at hi; exact hi
    have haddr : (prog.base + BitVec.ofNat 64 i).toNat = 0x400000 + i := by
      change (0x400000#64 + BitVec.ofNat 64 i).toNat = 0x400000 + i
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0x400000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x400000 + i < 2 ^ 64)]
    have hnotData : ¬((0x100000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x101be8) ∨
        (0x180000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x180008) ∨
        (0x200000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x200020)) := by
      rw [haddr]; omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) =
        codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; rw [ite_eq_right hnotData]
    change mem.read8 _ = prog.code[i] ∧ mem.perm _ = some Perm.rx ∧ mem.isLazyFree _ = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact hbytes i hi
  refine ⟨e, fun p => mem.read8 p, a, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · refine ⟨by decide, by unfold Fits a beaconStateMinBytes; decide, by decide,
      by unfold Fits a; decide, by decide, by unfold Fits a; decide,
      Or.inr (by unfold a beaconStateMinBytes; decide), Or.inr (by unfold a; decide)⟩
  · refine
      { loaded := hLoaded
        placed := by change (0x400000#64 : BitVec 64).toNat + 44 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, s, regs, argReg, argsList, a, Arm64.State.readReg64,
              Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        dataApart := fun p hw hc => by
          change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200020 at hw
          change 0x400000 ≤ p.toNat ∧ p.toNat < 0x40002c at hc
          omega
        stackPerm := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        readPerm := fun p hp => by
          have hmem : (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
              (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) := hp
          have hcond : (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
              (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200020) :=
            hmem.elim Or.inl (fun h => Or.inr (Or.inl h))
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
            simp only [mem, hcond, ite_true]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        writePerm := fun p hp => by
          change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200020 at hp
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [mem]; simp [hp]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide }

end Lantern.ARM64.lantern_get_randao_mix
