import LanternReference.GetIndexForNewValidator
import LanternModels.ARM64.lantern_get_index_for_new_validatorImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_get_index_for_new_validator` (`fork` object, 24/16 bytes, presets `mainnet` and `minimal`,
all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.ARM64.lantern_get_index_for_new_validator

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_index_for_new_validator
open Lantern.Reference
open Lantern.Reference.GetIndexForNewValidator
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetIndexForNewValidator.spec

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def presetTextBytes : Preset → Nat
  | .mainnet => 24
  | .minimal => 16

def tailStart : Preset → Nat
  | .mainnet => 3
  | .minimal => 1

private def wm0 : BitVec 32 := 0xd2802610#32
private def wm1 : BitVec 32 := 0xf2a00110#32
private def wm2 : BitVec 32 := 0xf8706802#32
private def wn0 : BitVec 32 := 0xf9489802#32

private def wt0 : BitVec 32 := 0xf9000022#32
private def wt1 : BitVec 32 := 0xd2800000#32
private def wt2 : BitVec 32 := 0xd65f03c0#32

private def im0 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x130#16 0
private def im1 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
private def im2 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
private def in0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 0x1130#64)

private def it0 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private def it1 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def it2 : Arm64.Instr := .ret (.gpr 30#5)

private theorem decm0 : Arm64.decode wm0 = some im0 := by decide
private theorem decm1 : Arm64.decode wm1 = some im1 := by decide
private theorem decm2 : Arm64.decode wm2 = some im2 := by decide
private theorem decn0 : Arm64.decode wn0 = some in0 := by decide
private theorem dect0 : Arm64.decode wt0 = some it0 := by decide
private theorem dect1 : Arm64.decode wt1 = some it1 := by decide
private theorem dect2 : Arm64.decode wt2 = some it2 := by decide

private theorem presetWords_size (p : Preset) :
    (presetWords p).size = tailStart p + 3 := by
  cases p <;> decide

private theorem presetWords_tail (p : Preset) (k : Nat) (hk : k < 3) :
    (presetWords p)[tailStart p + k]'(by rw [presetWords_size]; omega) =
      match k with | 0 => wt0 | 1 => wt1 | _ => wt2 := by
  cases p <;> match k with
  | 0 => rfl | 1 => rfl | 2 => rfl
  | n + 3 => omega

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

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 6

private theorem offset_fits (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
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

private theorem tail_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (sMid : Arm64.State)
    (hMidRun : sMid.status = .Running)
    (hMidPc : sMid.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset))
    (hMidSp : sMid.sp = e.state.sp)
    (hMidMem : sMid.mem = e.state.mem)
    (hMidX2 : sMid.readReg64 (.gpr 2#5) = e.state.mem.read64 (addr (a.state + validatorsCountOffset a.preset)))
    (hMidX1 : sMid.readReg64 (.gpr 1#5) = addr a.out)
    (hMidOther : ∀ r : BitVec 5, r ≠ 2#5 → r ≠ 16#5 → r ≠ 31#5 →
      sMid.readReg64 (.gpr r) = e.state.readReg64 (.gpr r)) :
    ∃ evs f,
      DWalk e.prog e.mkEvent 0 sMid f evs ∧
      evs.length = 3 ∧
      f.readReg64 (argReg 0) = BitVec.ofNat 64 Status.OK ∧
      Returned e f ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      HoldsU64 f.mem.read8 a.out (u64At m (a.state + validatorsCountOffset a.preset)) ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat = 0) ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
        Lantern.Proofs.ARM64.Contract.stack e p ∨
          (if acc.write then spec.writable m a p else spec.readable m a p)) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs =
        ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      calls e evs = [] := by
  obtain ⟨_, _hSFits, _, hOFits, _⟩ := hEnt
  obtain ⟨hProg, hText, hMkEv, _hOff⟩ := hImg
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hAdm.loaded
  have hOutWrite : ∀ j < 8, spec.writable m a (addr a.out + BitVec.ofNat 64 j) := fun j hj => by
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa using addr_within_sub hOFits (off := 0) (by omega) hj
  have hCanW_out : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem (addr a.out) fun j hj => (hAdm.writePerm _ (hOutWrite j hj)).2
  let val := e.state.mem.read64 (addr (a.state + validatorsCountOffset a.preset))
  have fetchTail : ∀ (k : Nat) (hk : k < 3) (mem : Arm64.Memory)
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
  -- Tail step 0: str x2, [x1]
  have f0 : e.prog.fetchMem sMid.mem sMid.pc = some it0 := by
    rw [hMidMem, hMidPc]
    exact fetchTail 0 (by omega) e.state.mem hLoaded wt0 it0 (presetWords_tail a.preset 0 (by omega)) dect0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst it0 sMid := ⟨_, rfl⟩
  have s1_eq : s1 = { sMid with
      mem := e.state.mem.write64 (addr a.out) val
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1)) } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it0, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, hMidX1, BitVec.add_zero, MemWidth.bytes, hMidMem, hCanW_out,
      Bool.not_true, Bool.false_eq_true, ite_false, hMidX2,
      Arm64.Memory.writeSized, Arm64.State.setMem, Arm64.State.advancePC, hMidPc]
    congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  have hLoaded1 : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded s1.mem := by
    rw [s1_eq]
    unfold Arm64.Program.CodeLoaded at hLoaded ⊢
    obtain ⟨hal, hfit, hcells⟩ := hLoaded
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hnotW : ¬Within a.out 8 ((Arm64.Program.ofWords e.base (presetWords a.preset).toList).base +
        BitVec.ofNat 64 i) := by
      intro hw
      apply hAdm.dataApart _ hw
      change Within e.base.toNat e.textBytes _
      have hlen : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).code.length =
          presetTextBytes a.preset := by
        rw [ofWords_code_length]; cases a.preset <;> decide
      have hb : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).base = e.base := rfl
      rw [hb] at hfit ⊢
      have hlt : e.base.toNat + i < 2 ^ 64 := by omega
      have hi64 : i < 2 ^ 64 := by omega
      have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hlt]
      refine ⟨by rw [hnat]; omega, ?_⟩
      rw [hnat, hText, ← hlen]; omega
    exact ⟨by rw [read8_write64_outside _ a.out hOFits val _ hnotW]; exact (hcells i hi).1,
      by rw [perm_write64]; exact (hcells i hi).2.1,
      isLazyFree_write64_false _ _ _ _ (hcells i hi).2.2⟩
  -- Tail step 1: movz x0, #0
  have f1 : e.prog.fetchMem s1.mem s1.pc = some it1 := by
    rw [show s1.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1)) by rw [s1_eq]]
    exact fetchTail 1 (by omega) s1.mem hLoaded1 wt1 it1 (presetWords_tail a.preset 1 (by omega)) dect1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst it1 s1 := ⟨_, rfl⟩
  have s2_eq : s2 = { s1 with
      regs := s1.regs.write 0#5 0#64
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 2)) } := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it1, execMoveWide, BitVec.zeroExtend, BitVec.setWidth, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.advancePC,
      show s1.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1)) by rw [s1_eq]]
    congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  -- Tail step 2: ret x30
  have f2 : e.prog.fetchMem s2.mem s2.pc = some it2 := by
    rw [show s2.mem = s1.mem by rw [s2_eq],
      show s2.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 2)) by rw [s2_eq]]
    exact fetchTail 2 (by omega) s1.mem hLoaded1 wt2 it2 (presetWords_tail a.preset 2 (by omega)) dect2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst it2 s2 := ⟨_, rfl⟩
  have s2_x30 : s2.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    rw [s2_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 0#5), s1_eq]
    exact hMidOther 30#5 (by decide) (by decide) (by decide)
  have s3_eq : s3 = { s2 with pc := e.state.readReg64 (.gpr 30#5) } := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it2, s2_x30, Arm64.State.setPC]
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hMidRun
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
  let ev0 := e.mkEvent it0 sMid
  let ev1 := e.mkEvent it1 s1
  let ev2 := e.mkEvent it2 s2
  have hwalk : DWalk e.prog e.mkEvent 0 sMid s3 [ev0, ev1, ev2] := by
    refine dwalk_flat_step hMidRun f0 rfl rfl ?_
    rw [← hs1]
    refine dwalk_flat_step hs1_run f1 rfl rfl ?_
    rw [← hs2]
    exact dwalk_last_eq e.prog e.mkEvent hs2_run f2 rfl (by rw [← hs3]; exact hs3_run) hs3
  have hev0 : ev0 = ⟨sMid.pc, e.state.sp, [⟨true, addr a.out, 8⟩], none⟩ := by
    simp [ev0, hMkEv, mkEv, dataAccesses, it0, evalAddrMode, hMidX1, hMidSp]
  have hev1 : ev1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
    simp [ev1, hMkEv, mkEv, dataAccesses, it1, s1_eq, hMidSp]
  have hev2 : ev2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
    simp [ev2, hMkEv, mkEv, dataAccesses, it2, s2_eq, s1_eq, hMidSp]
  refine ⟨[ev0, ev1, ev2], s3, hwalk, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s3_eq, s2_eq]
    change (s1.regs.write 0#5 0#64).read 0#5 = _
    exact regFile_read_write_same _ 0#5 0#64
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [s3_eq]; rfl
    · rw [s3_eq, s2_eq, s1_eq, hMidSp]
    · intro k hk1 hk2
      have hk0 : BitVec.ofNat 5 k ≠ 0#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk2' : BitVec.ofNat 5 k ≠ 2#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk16 : BitVec.ofNat 5 k ≠ 16#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := fun h => by
        have := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [s3_eq, s2_eq]; dsimp only [argReg, Arm64.State.readReg64]
      simp only [beq_iff_eq, hk31, ite_false]
      rw [regFile_read_write_ne _ _ hk0, s1_eq]
      have hmo := hMidOther (BitVec.ofNat 5 k) hk2' hk16 hk31
      dsimp only [Arm64.State.readReg64] at hmo
      simp only [beq_iff_eq, hk31, ite_false] at hmo
      exact hmo
    · rw [s3_eq, s2_eq]
      change (s1.regs.write 0#5 0#64).read 18#5 = e.state.readReg64 (.gpr 18#5)
      rw [regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 0#5), s1_eq]
      exact hMidOther 18#5 (by decide) (by decide) (by decide)
  · intro p hnw
    rw [s3_eq, s2_eq, s1_eq, read8_write64_outside _ a.out hOFits val p hnw, hAdm.memory p]
  · refine ⟨u64At_lt m _, ?_⟩
    rw [s3_eq, s2_eq, s1_eq, readLE_write64 _ a.out val hOFits]
    exact read64_toNat_eq_u64At e.state.mem m hAdm.memory (a.state + validatorsCountOffset a.preset)
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · rw [hev0, BitVec.sub_self]; rfl
    · rw [hev1, BitVec.sub_self]; rfl
    · rw [hev2, BitVec.sub_self]; rfl
  · intro ev hev acc hacc p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · rw [hev0] at hacc; simp only [List.mem_singleton] at hacc; subst hacc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (hOutWrite j hj)
    · rw [hev1] at hacc; simp at hacc
    · rw [hev2] at hacc; simp at hacc
  · simp [dataBytes, hev0, hev1, hev2]
  · simp [dataBytes, hev0, hev1, hev2]; rfl
  · exact calls_eq_nil_of_all e _ fun ev hev => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl
      · rw [hev0]
      · rw [hev1]
      · rw [hev2]

private theorem step_im0 (prog : Arm64.Program) (base : BitVec 64) (s : Arm64.State)
    (hpc : s.pc = base + BitVec.ofNat 64 0) :
    prog.evalInst im0 s = { s with
      regs := s.regs.write 16#5 0x130#64
      pc := base + BitVec.ofNat 64 4 } := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc]
  simp only [im0, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, hpc, BitVec.add_assoc]
  rfl

private theorem step_im1 (prog : Arm64.Program) (base : BitVec 64) (s : Arm64.State)
    (hx16 : s.readReg64 (.gpr 16#5) = 0x130#64)
    (hpc : s.pc = base + BitVec.ofNat 64 4) :
    prog.evalInst im1 s = { s with
      regs := s.regs.write 16#5 0x80130#64
      pc := base + BitVec.ofNat 64 8 } := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc]
  simp only [im1, execMoveWide, Arm64.State.readReg, hx16, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, hpc, BitVec.add_assoc]
  rfl

private theorem step_im2 (prog : Arm64.Program) (base : BitVec 64) (s : Arm64.State)
    (target : BitVec 64)
    (hea : evalAddrMode s (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) = (target, none))
    (hcan : s.mem.canRead target 8 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 8) :
    prog.evalInst im2 s = { s with
      regs := s.regs.write 2#5 (s.mem.read64 target)
      pc := base + BitVec.ofNat 64 12 } := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc]
  simp only [im2, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hea, MemWidth.bytes, hcan, Bool.not_true, Bool.false_eq_true, ite_false,
    show (2#5 == 31#5) = false from rfl, Arm64.Memory.readSized,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    hpc, BitVec.add_assoc]
  rfl

private theorem mainnet_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hCanR_count : e.state.mem.canRead (addr (a.state + validatorsCountOffset a.preset)) 8 = true)
    (hp : a.preset = .mainnet) :
    ∃ s3 pfxEvs,
      (∀ (f : Arm64.State) (tailEvs : List Event),
        DWalk e.prog e.mkEvent 0 s3 f tailEvs →
        DWalk e.prog e.mkEvent 0 e.state f (pfxEvs ++ tailEvs)) ∧
      s3.status = .Running ∧
      s3.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset) ∧
      s3.sp = e.state.sp ∧
      s3.mem = e.state.mem ∧
      s3.readReg64 (.gpr 2#5) = e.state.mem.read64 (addr (a.state + validatorsCountOffset a.preset)) ∧
      s3.readReg64 (.gpr 1#5) = addr a.out ∧
      (∀ r : BitVec 5, r ≠ 2#5 → r ≠ 16#5 → r ≠ 31#5 →
        s3.readReg64 (.gpr r) = e.state.readReg64 (.gpr r)) ∧
      pfxEvs = [
        ⟨e.state.pc, e.state.sp, [], none⟩,
        ⟨e.base + BitVec.ofNat 64 4, e.state.sp, [], none⟩,
        ⟨e.base + BitVec.ofNat 64 8, e.state.sp,
          [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩], none⟩] := by
  rcases hImg with ⟨hProg, hText, hMkEv, hOff⟩
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hAdm.loaded
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    have h := hAdm.argRegs 0 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.out := by
    have h := hAdm.argRegs 1 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hOff]
  have hLoadedM : (Arm64.Program.ofWords e.base (presetWords .mainnet).toList).CodeLoaded e.state.mem := by
    rw [← hp]; exact hLoaded
  have f0 : e.prog.fetchMem e.state.mem e.state.pc = some im0 := by
    rw [hPc0, show (0#64 : BitVec 64) = BitVec.ofNat 64 (4 * 0) from rfl, hProg, hp]
    have hft := fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨0, by decide⟩
    rw [hft]; exact decm0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst im0 e.state := ⟨_, rfl⟩
  have s1_eq : s1 = { e.state with
      regs := e.state.regs.write 16#5 0x130#64
      pc := e.base + BitVec.ofNat 64 4 } := by
    rw [hs1]; exact step_im0 e.prog e.base e.state hPc0
  have f1 : e.prog.fetchMem s1.mem s1.pc = some im1 := by
    rw [show s1.mem = e.state.mem by rw [s1_eq],
      show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq], hProg, hp]
    have hft := fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨1, by decide⟩
    rw [hft]; exact decm1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst im1 s1 := ⟨_, rfl⟩
  have s1_x16 : s1.readReg64 (.gpr 16#5) = 0x130#64 := by
    rw [s1_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 16#5 _
  have s2_eq : s2 = { s1 with
      regs := s1.regs.write 16#5 0x80130#64
      pc := e.base + BitVec.ofNat 64 8 } := by
    rw [hs2]; exact step_im1 e.prog e.base s1 s1_x16 (by rw [s1_eq])
  have f2 : e.prog.fetchMem s2.mem s2.pc = some im2 := by
    rw [show s2.mem = e.state.mem by rw [s2_eq, s1_eq],
      show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq], hProg, hp]
    have hft := fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨2, by decide⟩
    rw [hft]; exact decm2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst im2 s2 := ⟨_, rfl⟩
  have s2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by
    rw [s2_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5), s1_eq,
      regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]
    exact hX0
  have s2_x16 : s2.readReg64 (.gpr 16#5) = 0x80130#64 := by
    rw [s2_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 16#5 _
  have hMainAddr : addr a.state + 0x80130#64 = addr (a.state + validatorsCountOffset a.preset) := by
    rw [hp]; exact (BitVec.ofNat_add a.state 0x80130).symm
  have hOffMain : addr a.state + extendVal .W64 0x80130#64 .UXTX 0 =
      addr (a.state + validatorsCountOffset a.preset) := by
    simp only [extendVal, BitVec.shiftLeft_zero]
    exact hMainAddr
  have hEaMain : evalAddrMode s2 (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) =
      (addr (a.state + validatorsCountOffset a.preset), none) := by
    simp only [evalAddrMode, s2_x0, s2_x16, hOffMain]
  have s2_mem : s2.mem = e.state.mem := by rw [s2_eq, s1_eq]
  have hCanR_s2 : s2.mem.canRead (addr (a.state + validatorsCountOffset a.preset)) 8 = true := by
    rw [s2_mem]; exact hCanR_count
  have s3_eq : s3 = { s2 with
      regs := s2.regs.write 2#5 (e.state.mem.read64 (addr (a.state + validatorsCountOffset a.preset)))
      pc := e.base + BitVec.ofNat 64 (4 * tailStart a.preset) } := by
    rw [hs3]
    have hst := step_im2 e.prog e.base s2 (addr (a.state + validatorsCountOffset a.preset))
      hEaMain hCanR_s2 (by rw [s2_eq])
    rw [hst, s2_mem, hp]
    rfl
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hAdm.running
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
  let ev0 := e.mkEvent im0 e.state
  let ev1 := e.mkEvent im1 s1
  let ev2 := e.mkEvent im2 s2
  refine ⟨s3, [ev0, ev1, ev2], fun f tailEvs hT => ?_, hs3_run,
    by rw [s3_eq], by rw [s3_eq, s2_eq, s1_eq], by rw [s3_eq, s2_eq, s1_eq],
    by rw [s3_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]; exact regFile_read_write_same _ 2#5 _,
    by rw [s3_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]; rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 2#5), s2_eq, regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 16#5), s1_eq, regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 16#5)]; exact hX1,
    fun r hr2 hr16 hr31 => by
      rw [s3_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, hr31, ite_false]
      rw [regFile_read_write_ne _ _ hr2, s2_eq, regFile_read_write_ne _ _ hr16, s1_eq,
        regFile_read_write_ne _ _ hr16],
    ?_⟩
  · refine dwalk_flat_step hAdm.running f0 rfl rfl ?_
    rw [← hs1]
    refine dwalk_flat_step hs1_run f1 rfl rfl ?_
    rw [← hs2]
    refine dwalk_flat_step hs2_run f2 rfl rfl ?_
    rw [← hs3]; exact hT
  · have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 4 := by rw [s1_eq]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 8 := by rw [s2_eq]
    have hs2_sp : s2.sp = e.state.sp := by rw [s2_eq, s1_eq]
    have hs1_sp : s1.sp = e.state.sp := by rw [s1_eq]
    have hev0 : ev0 = ⟨e.state.pc, e.state.sp, [], none⟩ := by simp [ev0, hMkEv, mkEv, dataAccesses, im0]
    have hev1 : ev1 = ⟨e.base + BitVec.ofNat 64 4, e.state.sp, [], none⟩ := by
      simp [ev1, hMkEv, mkEv, dataAccesses, im1, hs1_pc, hs1_sp]
    have hev2 : ev2 = ⟨e.base + BitVec.ofNat 64 8, e.state.sp, [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩], none⟩ := by
      simp [ev2, hMkEv, mkEv, dataAccesses, im2, hEaMain, hs2_pc, hs2_sp]
    rw [hev0, hev1, hev2]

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
        ((List.range 8).map fun j =>
          addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      (project e f evs).writes =
        ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps = 6 := by
  have hEntCopy := hent
  rcases hent with ⟨_, hSFits, _, hOFits, _⟩
  rcases hImg with ⟨hProg, hText, hMkEv, hOff⟩
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hAdm.loaded
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    have h := hAdm.argRegs 0 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.out := by
    have h := hAdm.argRegs 1 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hOff]
  have hCountRead : ∀ j < 8,
      spec.readable m a (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) :=
    fun j hj => addr_within_sub hSFits (offset_fits a.preset) hj
  have hCanR_count : e.state.mem.canRead (addr (a.state + validatorsCountOffset a.preset)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.state + validatorsCountOffset a.preset))
      fun j hj => hAdm.readPerm _ (hCountRead j hj)
  have hImgCopy : HasImage e a.preset := ⟨hProg, hText, hMkEv, hOff⟩
  obtain ⟨s3, pfxEvs, hPfxWalk, hs3_run, hs3_pc, hs3_sp, hs3_mem, hs3_x2, hs3_x1, hs3_oth, hpfx⟩ :=
    mainnet_prefix e m a hImgCopy hAdm hCanR_count hp
  obtain ⟨tailEvs, f, hTailWalk, hTailLen, hTailX0, hTailRet, hTailUnch, hTailHold,
      hTailSp, hTailAcc, hTailRd, hTailWr, hTailCalls⟩ :=
    tail_exec e m a hEntCopy hImgCopy hAdm s3 hs3_run hs3_pc hs3_sp hs3_mem hs3_x2 hs3_x1 hs3_oth
  let ev0 : Event := ⟨e.state.pc, e.state.sp, [], none⟩
  let ev1 : Event := ⟨e.base + BitVec.ofNat 64 4, e.state.sp, [], none⟩
  let ev2 : Event := ⟨e.base + BitVec.ofNat 64 8, e.state.sp,
    [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩], none⟩
  have hWalk : DWalk e.prog e.mkEvent 0 e.state f (ev0 :: ev1 :: ev2 :: tailEvs) := by
    have hw := hPfxWalk f tailEvs hTailWalk
    rw [hpfx] at hw
    exact hw
  have hev0 : ev0 = ⟨e.state.pc, e.state.sp, [], none⟩ := rfl
  have hev1 : ev1 = ⟨e.base + BitVec.ofNat 64 4, e.state.sp, [], none⟩ := rfl
  have hev2 : ev2 = ⟨e.base + BitVec.ofNat 64 8, e.state.sp,
    [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩], none⟩ := rfl
  have hRds : (project e f (ev0 :: ev1 :: ev2 :: tailEvs)).reads =
      ((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j).filter (pubFilter e) := by
    change dataBytes e false ([ev0, ev1, ev2] ++ tailEvs) = _
    rw [dataBytes_append, hTailRd, List.append_nil]
    simp [dataBytes, hev0, hev1, hev2]; rfl
  have hWrs : (project e f (ev0 :: ev1 :: ev2 :: tailEvs)).writes =
      ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter (pubFilter e) := by
    change dataBytes e true ([ev0, ev1, ev2] ++ tailEvs) = _
    rw [dataBytes_append, hTailWr]
    simp [dataBytes, hev0, hev1, hev2]
  have hCls : (project e f (ev0 :: ev1 :: ev2 :: tailEvs)).calls = [] := by
    change calls e ([ev0, ev1, ev2] ++ tailEvs) = []
    rw [calls_append, hTailCalls, List.append_nil]
    simp [calls, hev0, hev1, hev2]
  refine ⟨f, ev0 :: ev1 :: ev2 :: tailEvs, hWalk, ?_, hTailRet, ?_, hWrs, hCls, rfl, ?_⟩
  · refine
      { result := ?_
        writes := ?_
        reads := ?_
        unchanged := fun p hnw _ _ => hTailUnch p hnw
        rollback := fun _ p hst => False.elim hst
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hCls] at hc; simp at hc
        stack := ?_
        steps := by change (ev0 :: ev1 :: ev2 :: tailEvs).length ≤ stepBound m a; simp [hTailLen, stepBound]
        effects := rfl }
    · change spec.result m a (f.readReg64 (argReg 0)).toNat f.mem.read8
      rw [hTailX0]
      refine ⟨rfl, ?_⟩
      rw [newValidatorIndex_eq]
      exact hTailHold
    · intro p hp
      change p ∈ (project e f (ev0 :: ev1 :: ev2 :: tailEvs)).writes at hp
      rw [hWrs] at hp
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      exact Or.inl (addr_within_sub hOFits (off := 0) (by omega) hj)
    · intro p hp
      change p ∈ (project e f (ev0 :: ev1 :: ev2 :: tailEvs)).reads at hp
      rw [hRds] at hp
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      exact Or.inl (hCountRead j hj)
    · exact stackUse_le_of_all e _ 0 fun ev hev => by
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | hev
        · rw [hev0, BitVec.sub_self]; decide
        · rw [hev1, BitVec.sub_self]; decide
        · rw [hev2, BitVec.sub_self]; decide
        · rw [hTailSp ev hev]; decide
  · exact hRds
  · change (ev0 :: ev1 :: ev2 :: tailEvs).length = 6
    simp [hTailLen]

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
        ((List.range 8).map fun j =>
          addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      (project e f evs).writes =
        ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps = 4 := by
  have hEntCopy := hent
  rcases hent with ⟨_, hSFits, _, hOFits, _⟩
  rcases hImg with ⟨hProg, hText, hMkEv, hOff⟩
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hAdm.loaded
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    have h := hAdm.argRegs 0 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.out := by
    have h := hAdm.argRegs 1 (by simp [argsList])
    simpa [argsList, argReg, addr] using h
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hOff]
  have hCountRead : ∀ j < 8,
      spec.readable m a (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) :=
    fun j hj => addr_within_sub hSFits (offset_fits a.preset) hj
  have hCanR_count : e.state.mem.canRead (addr (a.state + validatorsCountOffset a.preset)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.state + validatorsCountOffset a.preset))
      fun j hj => hAdm.readPerm _ (hCountRead j hj)
  have hImgCopy : HasImage e a.preset := ⟨hProg, hText, hMkEv, hOff⟩
  have hLoadedN : (Arm64.Program.ofWords e.base (presetWords .minimal).toList).CodeLoaded e.state.mem := by
    rw [← hp]; exact hLoaded
  have f0 : e.prog.fetchMem e.state.mem e.state.pc = some in0 := by
    rw [hPc0, show (0#64 : BitVec 64) = BitVec.ofNat 64 (4 * 0) from rfl, hProg, hp]
    have hft := fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨0, by decide⟩
    rw [hft]; exact decn0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst in0 e.state := ⟨_, rfl⟩
  have hMinAddr : addr a.state + 0x1130#64 = addr (a.state + validatorsCountOffset a.preset) := by
    rw [hp]; apply BitVec.eq_of_toNat_eq; simp [addr, validatorsCountOffset, BitVec.toNat_add, Nat.mod_add_mod]
  have hEaMin : evalAddrMode e.state (.Offset (.gpr 0#5) 0x1130#64) =
      (addr (a.state + validatorsCountOffset a.preset), none) := by
    simp only [evalAddrMode, hX0, hMinAddr]
  have hCanR_n : e.state.mem.canRead (addr (a.state + validatorsCountOffset .minimal)) 8 = true :=
    hp ▸ hCanR_count
  have s1_eq : s1 = { e.state with
      regs := e.state.regs.write 2#5 (e.state.mem.read64 (addr (a.state + validatorsCountOffset a.preset)))
      pc := e.base + BitVec.ofNat 64 (4 * tailStart a.preset) } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [in0, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEaMin, MemWidth.bytes, Arm64.Memory.readSized, hp, hCanR_n,
      Bool.not_true, Bool.false_eq_true, ite_false,
      show (2#5 == 31#5) = false from rfl,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, hPc0,
      BitVec.add_assoc]
    rfl
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hAdm.running
  obtain ⟨tailEvs, f, hTailWalk, hTailLen, hTailX0, hTailRet, hTailUnch, hTailHold,
      hTailSp, hTailAcc, hTailRd, hTailWr, hTailCalls⟩ :=
    tail_exec e m a hEntCopy hImgCopy hAdm s1 hs1_run
      (by rw [s1_eq])
      (by rw [s1_eq])
      (by rw [s1_eq])
      (by rw [s1_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]; exact regFile_read_write_same _ 2#5 _)
      (by rw [s1_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]; rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 2#5)]; exact hX1)
      (fun r hr2 _ hr31 => by
        rw [s1_eq, Arm64.State.readReg64, Arm64.State.readReg64]
        simp only [beq_iff_eq, hr31, ite_false]
        exact regFile_read_write_ne _ _ hr2)
  let ev0 := e.mkEvent in0 e.state
  have hWalk : DWalk e.prog e.mkEvent 0 e.state f (ev0 :: tailEvs) :=
    dwalk_flat_step hAdm.running f0 rfl rfl (by rw [← hs1]; exact hTailWalk)
  have hev0 : ev0 = ⟨e.state.pc, e.state.sp, [⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩], none⟩ := by
    simp [ev0, hMkEv, mkEv, dataAccesses, in0, evalAddrMode, hX0, hMinAddr]
  have hRds : (project e f (ev0 :: tailEvs)).reads =
      ((List.range 8).map fun j => addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j).filter (pubFilter e) := by
    change dataBytes e false ([ev0] ++ tailEvs) = _
    rw [dataBytes_append, hTailRd, List.append_nil]
    simp [dataBytes, hev0]; rfl
  have hWrs : (project e f (ev0 :: tailEvs)).writes =
      ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter (pubFilter e) := by
    change dataBytes e true ([ev0] ++ tailEvs) = _
    rw [dataBytes_append, hTailWr]
    simp [dataBytes, hev0]
  have hCls : (project e f (ev0 :: tailEvs)).calls = [] := by
    change calls e ([ev0] ++ tailEvs) = []
    rw [calls_append, hTailCalls, List.append_nil]
    simp [calls, hev0]
  refine ⟨f, ev0 :: tailEvs, hWalk, ?_, hTailRet, ?_, hWrs, hCls, rfl, ?_⟩
  · refine
      { result := ?_
        writes := ?_
        reads := ?_
        unchanged := fun p hnw _ _ => hTailUnch p hnw
        rollback := fun _ p hst => False.elim hst
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hCls] at hc; simp at hc
        stack := ?_
        steps := by change (ev0 :: tailEvs).length ≤ stepBound m a; simp [hTailLen, stepBound]
        effects := rfl }
    · change spec.result m a (f.readReg64 (argReg 0)).toNat f.mem.read8
      rw [hTailX0]
      refine ⟨rfl, ?_⟩
      rw [newValidatorIndex_eq]
      exact hTailHold
    · intro p hp
      change p ∈ (project e f (ev0 :: tailEvs)).writes at hp
      rw [hWrs] at hp
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      exact Or.inl (addr_within_sub hOFits (off := 0) (by omega) hj)
    · intro p hp
      change p ∈ (project e f (ev0 :: tailEvs)).reads at hp
      rw [hRds] at hp
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      exact Or.inl (hCountRead j hj)
    · exact stackUse_le_of_all e _ 0 fun ev hev => by
        simp only [List.mem_cons] at hev
        rcases hev with rfl | hev
        · rw [hev0, BitVec.sub_self]; decide
        · rw [hTailSp ev hev]; decide
  · exact hRds
  · change (ev0 :: tailEvs).length = 4
    simp [hTailLen]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Lantern.Proofs.ARM64.Contract.stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads =
        ((List.range 8).map fun j =>
          addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      (project e f evs).writes =
        ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter (pubFilter e) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps = (if a.preset = .mainnet then 6 else 4) := by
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
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hImg1, hAdm1⟩ ⟨hImg2, hAdm2⟩ hpub _ hex1 hex2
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
  refine ⟨?_, ?_, hcls₁.trans hcls₂.symm, heff₁.trans heff₂.symm, hstp₁.trans hstp₂.symm⟩
  · rw [hrds₁, hrds₂, hpf]
  · rw [hwrs₁, hwrs₂, hpf]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x200000⟩
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x500000#64
  let prog := Arm64.Program.ofWords base words1.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
           (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) then
          some (some Perm.rw, 0#8)
        else codeMem.cells p }
  let regs : RegFile := (((default : RegFile).write 0#5 (addr a.state)).write 1#5 (addr a.out))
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
      textBytes := 16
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
    have hlen : prog.code.length = 16 := by
      simpa [prog] using (ofWords_code_length base words1.toList).trans (by decide)
    have hi16 : i < 16 := by rw [hlen] at hi; exact hi
    have haddr : (prog.base + BitVec.ofNat 64 i).toNat = 0x400000 + i := by
      change (0x400000#64 + BitVec.ofNat 64 i).toNat = 0x400000 + i
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0x400000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x400000 + i < 2 ^ 64)]
    have hnotData : ¬((0x100000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x101be8) ∨
        (0x200000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x200008)) := by
      rw [haddr]; omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) =
        codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; rw [ite_eq_right hnotData]
    change mem.read8 _ = prog.code[i] ∧ mem.perm _ = some Perm.rx ∧ mem.isLazyFree _ = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact hbytes i hi
  refine ⟨e, fun p => mem.read8 p, a, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · refine ⟨by decide, by unfold Fits a beaconStateMinBytes; decide, by decide,
      by unfold Fits a; decide, Or.inr (by unfold a beaconStateMinBytes; decide)⟩
  · refine
      { loaded := hLoaded
        placed := by change (0x400000#64 : BitVec 64).toNat + 16 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [e, s, regs, argReg, argsList, a, Arm64.State.readReg64,
              Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, a] at hx
          rcases hx with rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        dataApart := fun p hw hc => by
          change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 at hw
          change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400010 at hc
          omega
        stackPerm := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        readPerm := fun p hp => by
          change 0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8 at hp
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [mem]; simp [hp]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        writePerm := fun p hp => by
          change 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 at hp
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [mem]; simp [hp]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide }

end Lantern.ARM64.lantern_get_index_for_new_validator
