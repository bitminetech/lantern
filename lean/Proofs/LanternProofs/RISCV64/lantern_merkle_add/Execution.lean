import LanternProofs.RISCV64.lantern_merkle_add.Call

/-! Unrelaxed RV64 caller execution and its physical return sequence. -/
noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_merkle_add

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference

abbrev i_ldsp_112 : instruction := .Make_instruction_C (.C_LDSP (0x0e#6, .Regidx 1#5))
abbrev i_ldsp_120 : instruction := .Make_instruction_C (.C_LDSP (0x0f#6, .Regidx 9#5))
abbrev i_ldsp_128 : instruction := .Make_instruction_C (.C_LDSP (0x10#6, .Regidx 18#5))
abbrev i_ldsp_136 : instruction := .Make_instruction_C (.C_LDSP (0x11#6, .Regidx 19#5))
abbrev i_ldsp_144 : instruction := .Make_instruction_C (.C_LDSP (0x12#6, .Regidx 20#5))
abbrev i_ldsp_152 : instruction := .Make_instruction_C (.C_LDSP (0x13#6, .Regidx 21#5))
abbrev i_ldsp_160 : instruction := .Make_instruction_C (.C_LDSP (0x14#6, .Regidx 22#5))
abbrev i_ldsp_168 : instruction := .Make_instruction_C (.C_LDSP (0x15#6, .Regidx 23#5))
abbrev i_ldsp_176 : instruction := .Make_instruction_C (.C_LDSP (0x16#6, .Regidx 24#5))
abbrev i_ldsp_184 : instruction := .Make_instruction_C (.C_LDSP (0x17#6, .Regidx 25#5))
abbrev i_ldsp_192 : instruction := .Make_instruction_C (.C_LDSP (0x18#6, .Regidx 26#5))
abbrev i_sp_add208 : instruction := .Make_instruction_C (.C_ADDI16SP 0x0d#6)
abbrev i_ret_ra   : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

abbrev i_clear_a0 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))

theorem reg_dec (w : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards w).run s = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) s := rfl

theorem decode_zero_reg : zreg = .Regidx 0#5 := rfl
theorem decode_reg_beq (r q : BitVec 5) : ((.Regidx r : regidx) == .Regidx q) = (r == q) := rfl
theorem decode_reg_bne (r q : BitVec 5) : ((.Regidx r : regidx) != .Regidx q) = (r != q) := rfl

theorem run_currentlyEnabled_zca (s : SailMachine)
    (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s := by
  have hc : (currentlyEnabled .Ext_C).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]
    simp [hartSupports, run_map, run_andM, Functions.xlen, Functions.not, run_readRegister s hm]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hc, hartSupports, run_andM, run_map]

theorem run_currentlyEnabled_pause (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports]

theorem run_currentlyEnabled_zicfilp (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  have hcsr : (currentlyEnabled .Ext_Zicsr).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]; simp [hartSupports]
  have hlpe : (get_xLPE .Machine).run s = .ok false s := by
    rw [get_xLPE.eq_def]
    simp only [run_bind, run_readRegister s hs, run_pure]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hcsr, hlpe, run_readRegister s hp, hartSupports, run_andM]

set_option linter.unusedSimpArgs false in
private theorem dec16_batch3 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x70c6#16).run s = .ok i_ldsp_112 s ∧
    (ext_decode_compressed 0x74e6#16).run s = .ok i_ldsp_120 s ∧
    (ext_decode_compressed 0x690a#16).run s = .ok i_ldsp_128 s ∧
    (ext_decode_compressed 0x69aa#16).run s = .ok i_ldsp_136 s ∧
    (ext_decode_compressed 0x6a4a#16).run s = .ok i_ldsp_144 s ∧
    (ext_decode_compressed 0x6aea#16).run s = .ok i_ldsp_152 s ∧
    (ext_decode_compressed 0x7b0a#16).run s = .ok i_ldsp_160 s ∧
    (ext_decode_compressed 0x7baa#16).run s = .ok i_ldsp_168 s ∧
    (ext_decode_compressed 0x7c4a#16).run s = .ok i_ldsp_176 s ∧
    (ext_decode_compressed 0x7cea#16).run s = .ok i_ldsp_184 s ∧
    (ext_decode_compressed 0x6d0e#16).run s = .ok i_ldsp_192 s ∧
    (ext_decode_compressed 0x6169#16).run s = .ok i_sp_add208 s ∧
    (ext_decode_compressed 0x8082#16).run s = .ok i_ret_ra s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_currentlyEnabled_zca s hm])


private theorem decodeClear (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok i_clear_a0 s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_currentlyEnabled_zca s board.misa]

def cregReg (rs : cregidx) : Reg :=
  match creg2reg_idx rs with
  | .Regidx r => r

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) rd (s.pc + (imm ++ 0#12).signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ANDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 &&& imm.signExtend 64)
  | .Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SLLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 <<< shamt.toNat)
  | .Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SRLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 >>> shamt.toNat)
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))
  | .Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8)) =>
      { s with pc := (cpuAdvance s 4).pc,
               mem := store64Mem s.mem (s.reg rs1 + imm.signExtend 64) (s.reg rs2) }
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BNE)) =>
      { s with pc := if s.reg rs1 ≠ s.reg rs2 then s.pc + imm.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      { s with pc := if (s.reg rs1).toNat < (s.reg rs2).toNat then s.pc + imm.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd)) =>
      cpuPut { s with pc := (s.reg rs1 + imm.signExtend 64) &&& (~~~1#64) } rd (cpuAdvance s 4).pc
  | .Make_instruction_C (.C_ADDI16SP imm) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (imm +++ 0#4).signExtend 64)
  | .Make_instruction_C (.C_ADDI4SPN (rd, imm)) =>
      cpuPut (cpuAdvance s 2) (cregReg rd) (s.reg 2#5 + (imm +++ 0#2).zeroExtend 64)
  | .Make_instruction_C (.C_SDSP (imm, .Regidx rs2)) =>
      { s with pc := (cpuAdvance s 2).pc,
               mem := store64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) (s.reg rs2) }
  | .Make_instruction_C (.C_LDSP (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64))
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64)
  | .Make_instruction_C (.C_ADDI (imm, .Regidx rsd)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + imm.signExtend 64)
  | .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rs2)
  | .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2)
  | .Make_instruction_C (.C_J imm) =>
      { s with pc := s.pc + (imm +++ 0#1).signExtend 64 }
  | .Make_instruction_C (.C_JR (.Regidx rs1)) =>
      { s with pc := s.reg rs1 }
  | _ => s

def instrAccesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx base, _, _, width)) =>
      [⟨false, s.reg base + imm.signExtend 64, width.toNat⟩]
  | .Make_instruction_S (.STORE (imm, _, .Regidx base, width)) =>
      [⟨true, s.reg base + imm.signExtend 64, width.toNat⟩]
  | .Make_instruction_C (.C_SDSP (imm, _)) =>
      [⟨true, s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | .Make_instruction_C (.C_LDSP (imm, _)) =>
      [⟨false, s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | _ => []

def isRetInst : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx rs1)) => rs1 == 1#5
  | _ => false

def mkEvent (s : CPU) (inst : instruction) : Event :=
  { pc := s.pc
    sp := s.reg 2#5
    accesses := instrAccesses s inst
    target := match inst with
      | .Make_instruction_J (.JALR (imm, .Regidx rs1, _)) =>
          some ((s.reg rs1 + imm.signExtend 64) &&& (~~~1#64))
      | _ => none }

inductive SailWalk (span : Nat) (cryptoBase shaBase : Addr) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | last {m m' : SailMachine} {s : CPU} {inst : instruction} :
      s.pc ≠ shaBase →
      stepScalar.run m = .ok (some inst) m' →
      isRetInst inst = true →
      StateAgrees ramWindowPred m' (cpuStep s inst) →
      SailWalk span cryptoBase shaBase m s m' (cpuStep s inst) [mkEvent s inst]
  | step {m m' mf : SailMachine} {s sf : CPU} {inst : instruction} {evs : List Event} :
      s.pc ≠ shaBase →
      stepScalar.run m = .ok (some inst) m' →
      isRetInst inst = false →
      StateAgrees ramWindowPred m' (cpuStep s inst) →
      SailWalk span cryptoBase shaBase m' (cpuStep s inst) mf sf evs →
      SailWalk span cryptoBase shaBase m s mf sf (mkEvent s inst :: evs)
  | callSha {m mSha mf : SailMachine} {s sSha sf : CPU} {evsSha evsPost : List Event} :
      s.pc = shaBase →
      Lantern.RISCV64.lantern_sha256_short.SailWalk span shaBase cryptoBase m s mSha sSha evsSha →
      SailWalk span cryptoBase shaBase mSha sSha mf sf evsPost →
      SailWalk span cryptoBase shaBase m s mf sf (evsSha ++ evsPost)

private theorem SailWalk.last' {span : Nat} {cryptoBase shaBase : Addr} {m m' : SailMachine} {s s1 : CPU} {inst : instruction}
    (hne : s.pc ≠ shaBase)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hr : isRetInst inst = true)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1) :
    SailWalk span cryptoBase shaBase m s m' s1 [mkEvent s inst] :=
  heq ▸ SailWalk.last hne hs hr (heq ▸ hag)

theorem SailWalk.step' {span : Nat} {cryptoBase shaBase : Addr} {m m' mf : SailMachine} {s s1 sf : CPU} {inst : instruction} {evs : List Event}
    (hne : s.pc ≠ shaBase)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hr : isRetInst inst = false)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1)
    (rest : SailWalk span cryptoBase shaBase m' s1 mf sf evs) :
    SailWalk span cryptoBase shaBase m s mf sf (mkEvent s inst :: evs) :=
  SailWalk.step hne hs hr (heq ▸ hag) (heq ▸ rest)


theorem rvc_fetch_pre {caller short : Addr} {s : CPU} {off : Nat}
    (window : RAMWindow caller 274) (baseEven : caller.toNat % 2 = 0)
    (hload : CallerLoaded caller short s.mem)
    (hpc : s.pc = caller + BitVec.ofNat 64 off) (room : off + 2 ≤ 272) (offEven : off % 2 = 0)
    (fixed : off + 1 < 0x88 ∨ 0x90 ≤ off)
    {hw : BitVec 16} (hhw : fixedHalfAt off = hw) (hrvc : isRVC hw = true) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    readValue s.mem s.pc 2 = hw ∧
    isRVC hw = true := by
  have w2 : RAMWindow (caller + BitVec.ofNat 64 off) 2 := window.offset (by omega)
  have w4 : RAMWindow (caller + BitVec.ofNat 64 off) 4 := window.offset (by omega)
  have evenPC : s.pc.toNat % 2 = 0 := by
    have fit := window.noWrap
    rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : caller.toNat + off < 2 ^ 64),
      Nat.add_mod, baseEven, offEven]
  refine ⟨evenPC, hpc ▸ w2, fun _ => hpc ▸ w4,
    fun _ => hpc ▸ canReadSpan_of_ramWindow _ 2 w2,
    fun _ => hpc ▸ canReadSpan_of_ramWindow _ 4 w4, ?_, hrvc⟩
  rw [hpc, ← hhw]
  apply readFixedHalf hload (by omega) fixed

theorem step_rvc_gpr {caller short : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow caller 274) (hbase8 : caller.toNat % 2 = 0)
    (hload : CallerLoaded caller short s.mem)
    (off : Nat) (hpc : s.pc = caller + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ 272) (hoff2 : off % 2 = 0)
    (fixed : off + 1 < 0x88 ∨ 0x90 ≤ off)
    (hw : BitVec 16) (hhw : fixedHalfAt off = hw) (hrvc : isRVC hw = true)
    (inst : instruction)
    (hdec : (ext_decode_compressed hw).run m = .ok inst m)
    (expanded : instruction) (dst : Reg) (val : Addr)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) dst val)) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuPut (cpuAdvance s 2) dst val) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 fixed hhw hrvc
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr_expanded m s agree board 2 inst expanded dst val hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', hag'⟩

theorem sdsp_imm_eq (imm6 : BitVec 6) :
    ((imm6 +++ 0#3).zeroExtend 12 : BitVec 12).signExtend 64 = (imm6 +++ 0#3).zeroExtend 64 := by
  revert imm6; decide

private theorem retire_load_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := read64Mem s.mem a
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s bytes) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

private theorem step_c_ldsp {caller short : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow caller 274) (hbase8 : caller.toNat % 2 = 0)
    (hload : CallerLoaded caller short s.mem)
    (off : Nat) (hpc : s.pc = caller + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ 272) (hoff2 : off % 2 = 0)
    (fixed : off + 1 < 0x88 ∨ 0x90 ≤ off)
    (hw : BitVec 16) (hhw : fixedHalfAt off = hw) (hrvc : isRVC hw = true)
    (imm6 : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_LDSP (imm6, .Regidx rd))) m)
    (hwin : RAMWindow (s.reg 2#5 + (imm6 +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (imm6 +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some (.Make_instruction_C (.C_LDSP (imm6, .Regidx rd)))) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s (.Make_instruction_C (.C_LDSP (imm6, .Regidx rd)))) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 fixed hhw hrvc
  have himm := sdsp_imm_eq imm6
  have hwin' : RAMWindow (s.reg 2#5 + ((imm6 +++ 0#3).zeroExtend 12 : BitVec 12).signExtend 64) 8 := by
    simpa only [himm] using hwin
  obtain ⟨m', hret, hb', hag'⟩ := retire_load_8_expanded m s agree board 2
    (.Make_instruction_C (.C_LDSP (imm6, .Regidx rd))) 2#5 rd ((imm6 +++ 0#3).zeroExtend 12)
    hwin' (by simpa only [himm] using hal) (canReadSpan_of_ramWindow _ 8 hwin') rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr _ hdec hret, hb', ?_⟩
  simpa only [cpuStep, himm] using hag'

private theorem step_ret_ra_inst {caller short : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow caller 274) (hbase8 : caller.toNat % 2 = 0)
    (hload : CallerLoaded caller short s.mem) (hpc : s.pc = caller + BitVec.ofNat 64 0x10e)
    (hra2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i_ret_ra) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i_ret_ra) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) (by decide) (rfl : fixedHalfAt 0x10e = 0x8082#16) rfl
  let target := s.reg 1#5
  have hret := retire_jump_expanded m s agree board 2 i_ret_ra
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))) target rfl
    (run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
      (board.of_system (SystemRegistersAgree.setNextPC m _)) 1#5 0#5 (cpuAdvance s 2).pc
      (lookup_setNextPC m _) hra2)
  obtain ⟨m', hret', hb', hag'⟩ := hret
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i_ret_ra
    (dec16_batch3 m board.misa).2.2.2.2.2.2.2.2.2.2.2.2 hret', hb', ?_⟩
  simpa only [cpuStep, target] using hag'

theorem cpuPut_reg_ne {s : CPU} {d r : Reg} {v : Addr} (hne : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · simp [hr0, hne]

theorem cpuPut_reg_eq {s : CPU} {d : Reg} {v : Addr} (h : d ≠ 0#5) :
    (cpuPut s d v).reg d = v := by
  rw [cpuPut_reg]
  simp [h]

def restoreEvents (base sp0 : Addr) : List Event :=
  let sp1 := sp0 - 208#64
  [ { pc := base + BitVec.ofNat 64 0xf6, sp := sp1, accesses := [⟨false, sp1 + 112#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0xf8, sp := sp1, accesses := [⟨false, sp1 + 120#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0xfa, sp := sp1, accesses := [⟨false, sp1 + 128#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0xfc, sp := sp1, accesses := [⟨false, sp1 + 136#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0xfe, sp := sp1, accesses := [⟨false, sp1 + 144#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x100, sp := sp1, accesses := [⟨false, sp1 + 152#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x102, sp := sp1, accesses := [⟨false, sp1 + 160#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x104, sp := sp1, accesses := [⟨false, sp1 + 168#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x106, sp := sp1, accesses := [⟨false, sp1 + 176#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x108, sp := sp1, accesses := [⟨false, sp1 + 184#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x10a, sp := sp1, accesses := [⟨false, sp1 + 192#64, 8⟩], target := none },
    { pc := base + BitVec.ofNat 64 0x10c, sp := sp1, accesses := [], target := none },
    { pc := base + BitVec.ofNat 64 0x10e, sp := sp0, accesses := [], target := none } ]

theorem runRestore {e : Lantern.Proofs.RISCV64.Contract.Env}
    (caller : Addr) (hplaced : RAMWindow caller 274) (hbase8 : caller.toNat % 2 = 0)
    (stackSlot : ∀ off, off + 8 ≤ 208 →
      RAMWindow (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 off) 8)
    (slotAligned : ∀ off, off ≤ 208 → off % 8 = 0 →
      (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 off).toNat % 8 = 0)
    (returnEven : (e.cpu.reg 1#5).toNat % 2 = 0)
    (apart : ∀ off, off < 272 → caller + BitVec.ofNat 64 off ≠ e.base)
    {ms : SailMachine} {ss : CPU} (hb : ScalarBoard ms) (hag : StateAgrees ramWindowPred ms ss)
    (hpc : ss.pc = caller + BitVec.ofNat 64 0xf6)
    (hsp : ss.reg 2#5 = e.cpu.reg 2#5 - 208#64)
    (hgp_eq : ss.reg 3#5 = e.cpu.reg 3#5)
    (htp_eq : ss.reg 4#5 = e.cpu.reg 4#5)
    (hs0_eq : ss.reg 8#5 = e.cpu.reg 8#5)
    (hs11_eq : ss.reg 27#5 = e.cpu.reg 27#5)
    (hload : CallerLoaded caller e.base ss.mem)
    (hRa : read64Mem ss.mem (ss.reg 2#5 + 112#64) = e.cpu.reg 1#5)
    (hS1 : read64Mem ss.mem (ss.reg 2#5 + 120#64) = e.cpu.reg 9#5)
    (hS2 : read64Mem ss.mem (ss.reg 2#5 + 128#64) = e.cpu.reg 18#5)
    (hS3 : read64Mem ss.mem (ss.reg 2#5 + 136#64) = e.cpu.reg 19#5)
    (hS4 : read64Mem ss.mem (ss.reg 2#5 + 144#64) = e.cpu.reg 20#5)
    (hS5 : read64Mem ss.mem (ss.reg 2#5 + 152#64) = e.cpu.reg 21#5)
    (hS6 : read64Mem ss.mem (ss.reg 2#5 + 160#64) = e.cpu.reg 22#5)
    (hS7 : read64Mem ss.mem (ss.reg 2#5 + 168#64) = e.cpu.reg 23#5)
    (hS8 : read64Mem ss.mem (ss.reg 2#5 + 176#64) = e.cpu.reg 24#5)
    (hS9 : read64Mem ss.mem (ss.reg 2#5 + 184#64) = e.cpu.reg 25#5)
    (hS10 : read64Mem ss.mem (ss.reg 2#5 + 192#64) = e.cpu.reg 26#5) :
    ∃ fSail fCpu,
      SailWalk e.textBytes (Lantern.RISCV64.lantern_sha256_short.shaAddress e) e.base ms ss fSail fCpu (restoreEvents caller (e.cpu.reg 2#5)) ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      fCpu.mem = ss.mem ∧ ScalarBoard fSail ∧
      StateAgrees ramWindowPred fSail fCpu ∧ fCpu.reg 10#5 = ss.reg 10#5 := by
  have hadd2 (k : Nat) : (caller + BitVec.ofNat 64 k) + 2#64 = caller + BitVec.ofNat 64 (k + 2) := by
    rw [BitVec.add_assoc, show (2#64 : Addr) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
  have ldsp_step : ∀ {m_cur : SailMachine} {s_cur : CPU} {off : Nat} {imm6 : BitVec 6} {rd : Reg} (slotOff : Nat),
      ScalarBoard m_cur → StateAgrees ramWindowPred m_cur s_cur →
      s_cur.pc = caller + BitVec.ofNat 64 off → s_cur.reg 2#5 = e.cpu.reg 2#5 - 208#64 →
      s_cur.mem = ss.mem → off + 2 ≤ 272 → off % 2 = 0 → 0x90 ≤ off → isRVC (fixedHalfAt off) = true →
      (ext_decode_compressed (fixedHalfAt off)).run m_cur = .ok (.Make_instruction_C (.C_LDSP (imm6, .Regidx rd))) m_cur →
      (imm6 +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 slotOff → slotOff + 8 ≤ 208 → slotOff % 8 = 0 →
      rd ≠ 0#5 → rd ≠ 2#5 →
      ∃ m' s', ScalarBoard m' ∧ StateAgrees ramWindowPred m' s' ∧
        stepScalar.run m_cur = .ok (some (.Make_instruction_C (.C_LDSP (imm6, .Regidx rd)))) m' ∧
        s' = cpuStep s_cur (.Make_instruction_C (.C_LDSP (imm6, .Regidx rd))) ∧
        s'.pc = caller + BitVec.ofNat 64 (off + 2) ∧ s'.reg 2#5 = e.cpu.reg 2#5 - 208#64 ∧
        s'.reg rd = read64Mem ss.mem (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 slotOff) ∧
        (∀ reg, reg ≠ rd → s'.reg reg = s_cur.reg reg) ∧ s'.mem = ss.mem ∧
        mkEvent s_cur (.Make_instruction_C (.C_LDSP (imm6, .Regidx rd))) =
          { pc := caller + BitVec.ofNat 64 off, sp := e.cpu.reg 2#5 - 208#64,
            accesses := [⟨false, e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 slotOff, 8⟩], target := none } := by
    intro m_cur s_cur off imm6 rd slotOff hb_c hag_c hpc_c hsp_c hmem_c hfit hoff2 later hrvc hdec himm hsl hsl8 hrd0 hrd2
    have hwin : RAMWindow (s_cur.reg 2#5 + (imm6 +++ 0#3).zeroExtend 64) 8 := by
      rw [hsp_c, himm]; exact stackSlot slotOff hsl
    have hal : (s_cur.reg 2#5 + (imm6 +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
      rw [hsp_c, himm]; exact slotAligned slotOff (by omega) hsl8
    obtain ⟨m', hs_step, hb', hag'⟩ := step_c_ldsp hb_c hag_c hplaced hbase8 (hmem_c ▸ hload) off hpc_c hfit hoff2 (Or.inr later)
      (fixedHalfAt off) rfl hrvc imm6 rd hdec hwin hal
    obtain ⟨s', hs'_def⟩ : ∃ s', s' = cpuStep s_cur (.Make_instruction_C (.C_LDSP (imm6, .Regidx rd))) := ⟨_, rfl⟩
    rw [← hs'_def] at hag'
    refine ⟨m', s', hb', hag', hs_step, hs'_def, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs'_def]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpc_c, hadd2]
    · rw [hs'_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hrd2.symm, cpuAdvance_reg, hsp_c]
    · rw [hs'_def]; simp only [cpuStep]; rw [cpuPut_reg_eq hrd0, hmem_c, hsp_c, himm]
    · intro reg hne; rw [hs'_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hne, cpuAdvance_reg]
    · rw [hs'_def]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem, hmem_c]
    · simp only [mkEvent, instrAccesses, hpc_c, hsp_c, himm]
  -- 11× c.ldsp: 0xf6..0x10a
  obtain ⟨m1, s1, hb1, hag1, hs0, hs1_def, hs1_pc, hs1_sp, hs1_1, hs1_reg, hs1_mem, hev0⟩ :=
    ldsp_step 112 hb hag hpc hsp rfl (by decide) (by decide) (by decide) (by decide) (dec16_batch3 ms hb.misa).1 (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨m2, s2, hb2, hag2, hs1, hs2_def, hs2_pc, hs2_sp, hs2_9, hs2_reg, hs2_mem, hev1⟩ :=
    ldsp_step 120 hb1 hag1 hs1_pc hs1_sp hs1_mem (by decide) (by decide) (by decide) (by decide) (dec16_batch3 m1 hb1.misa).2.1 (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨m3, s3, hb3, hag3, hs2, hs3_def, hs3_pc, hs3_sp, hs3_18, hs3_reg, hs3_mem, hev2⟩ :=
    ldsp_step 128 hb2 hag2 hs2_pc hs2_sp hs2_mem (by decide) (by decide) (by decide) (by decide) (dec16_batch3 m2 hb2.misa).2.2.1 (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨m4, s4, hb4, hag4, hs3, hs4_def, hs4_pc, hs4_sp, hs4_19, hs4_reg, hs4_mem, hev3⟩ :=
    ldsp_step 136 hb3 hag3 hs3_pc hs3_sp hs3_mem (by decide) (by decide) (by decide) (by decide) (dec16_batch3 m3 hb3.misa).2.2.2.1 (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨m5, s5, hb5, hag5, hs4, hs5_def, hs5_pc, hs5_sp, hs5_20, hs5_reg, hs5_mem, hev4⟩ :=
    ldsp_step 144 hb4 hag4 hs4_pc hs4_sp hs4_mem (by decide) (by decide) (by decide) (by decide) (dec16_batch3 m4 hb4.misa).2.2.2.2.1 (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨m6, s6, hb6, hag6, hs5, hs6_def, hs6_pc, hs6_sp, hs6_21, hs6_reg, hs6_mem, hev5⟩ :=
    ldsp_step 152 hb5 hag5 hs5_pc hs5_sp hs5_mem (by decide) (by decide) (by decide) (by decide) (dec16_batch3 m5 hb5.misa).2.2.2.2.2.1 (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨m7, s7, hb7, hag7, hs6, hs7_def, hs7_pc, hs7_sp, hs7_22, hs7_reg, hs7_mem, hev6⟩ :=
    ldsp_step 160 hb6 hag6 hs6_pc hs6_sp hs6_mem (by decide) (by decide) (by decide) (by decide) (dec16_batch3 m6 hb6.misa).2.2.2.2.2.2.1 (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨m8, s8, hb8, hag8, hs7, hs8_def, hs8_pc, hs8_sp, hs8_23, hs8_reg, hs8_mem, hev7⟩ :=
    ldsp_step 168 hb7 hag7 hs7_pc hs7_sp hs7_mem (by decide) (by decide) (by decide) (by decide) (dec16_batch3 m7 hb7.misa).2.2.2.2.2.2.2.1 (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨m9, s9, hb9, hag9, hs8, hs9_def, hs9_pc, hs9_sp, hs9_24, hs9_reg, hs9_mem, hev8⟩ :=
    ldsp_step 176 hb8 hag8 hs8_pc hs8_sp hs8_mem (by decide) (by decide) (by decide) (by decide) (dec16_batch3 m8 hb8.misa).2.2.2.2.2.2.2.2.1 (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨m10, s10, hb10, hag10, hs9, hs10_def, hs10_pc, hs10_sp, hs10_25, hs10_reg, hs10_mem, hev9⟩ :=
    ldsp_step 184 hb9 hag9 hs9_pc hs9_sp hs9_mem (by decide) (by decide) (by decide) (by decide) (dec16_batch3 m9 hb9.misa).2.2.2.2.2.2.2.2.2.1 (by decide) (by omega) (by omega) (by decide) (by decide)
  obtain ⟨m11, s11, hb11, hag11, hs10, hs11_def, hs11_pc, hs11_sp, hs11_26, hs11_reg, hs11_mem, hev10⟩ :=
    ldsp_step 192 hb10 hag10 hs10_pc hs10_sp hs10_mem (by decide) (by decide) (by decide) (by decide) (dec16_batch3 m10 hb10.misa).2.2.2.2.2.2.2.2.2.2.1 (by decide) (by omega) (by omega) (by decide) (by decide)
  -- 0x10c: c.addi16sp +208
  have hs_sp208 : ∃ m', stepScalar.run m11 = .ok (some i_sp_add208) m' ∧ ScalarBoard m' ∧
      StateAgrees ramWindowPred m' (cpuStep s11 i_sp_add208) := by
    have hsp := step_rvc_gpr hb11 hag11 hplaced hbase8 (hs11_mem ▸ hload) 0x10c hs11_pc (by decide) (by decide) (by decide)
      0x6169#16 rfl (by decide) i_sp_add208 (dec16_batch3 m11 hb11.misa).2.2.2.2.2.2.2.2.2.2.2.1
      (.Make_instruction_I (.ITYPE (0x0d0#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
      (s11.reg 2#5 + (0x0d0#12 : BitVec 12).signExtend 64) rfl
      (exec_ITYPE (setNextPC m11 (cpuAdvance s11 2).pc) s11 (hag11.regs.next _) 0x0d0#12 2#5 2#5 .ADDI)
    simpa only [cpuStep, show ((0x0d#6 : BitVec 6) +++ 0#4).signExtend 64 = (0x0d0#12 : BitVec 12).signExtend 64 from by decide] using hsp
  obtain ⟨m12, hs11, hb12, hag12⟩ := hs_sp208
  obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = cpuStep s11 i_sp_add208 := ⟨_, rfl⟩
  rw [← hs12_def] at hag12
  have hs12_pc : s12.pc = caller + BitVec.ofNat 64 0x10e := by
    rw [hs12_def]; simp only [cpuStep]; rw [cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs11_pc, hadd2]
  have hs12_sp : s12.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs12_def]; simp only [cpuStep]; rw [cpuPut_reg_eq (by decide), hs11_sp,
      show ((0x0d#6 : BitVec 6) +++ 0#4).signExtend 64 = 208#64 from by decide, BitVec.sub_add_cancel]
  have hs12_reg : ∀ reg, reg ≠ 2#5 → s12.reg reg = s11.reg reg := fun reg hne => by
    rw [hs12_def]; simp only [cpuStep]; rw [cpuPut_reg_ne hne, cpuAdvance_reg]
  have hs12_mem : s12.mem = ss.mem := by
    rw [hs12_def]; simp only [cpuStep]; rw [cpuPut_mem, cpuAdvance_mem, hs11_mem]
  have hev11 : mkEvent s11 i_sp_add208 = { pc := caller + BitVec.ofNat 64 0x10c, sp := e.cpu.reg 2#5 - 208#64, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs11_pc, hs11_sp]
  -- 0x10e: c.jr ra
  have hs12_ra : s12.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs12_reg _ (by decide), hs11_reg _ (by decide), hs10_reg _ (by decide), hs9_reg _ (by decide),
      hs8_reg _ (by decide), hs7_reg _ (by decide), hs6_reg _ (by decide), hs5_reg _ (by decide),
      hs4_reg _ (by decide), hs3_reg _ (by decide), hs2_reg _ (by decide), hs1_1, show BitVec.ofNat 64 112 = 112#64 from rfl, ← hsp, hRa]
  have hra2 : (s12.reg 1#5).toNat % 2 = 0 := by rw [hs12_ra]; exact returnEven
  obtain ⟨m13, hs12, hb13, hag13⟩ := step_ret_ra_inst hb12 hag12 hplaced hbase8 (hs12_mem ▸ hload) hs12_pc hra2
  obtain ⟨fCpu, hf_def⟩ : ∃ fCpu, fCpu = cpuStep s12 i_ret_ra := ⟨_, rfl⟩
  rw [← hf_def] at hag13
  have hf_pc : fCpu.pc = e.cpu.reg 1#5 := by rw [hf_def]; simp only [cpuStep, hs12_ra]
  have hf_reg : ∀ reg, fCpu.reg reg = s12.reg reg := fun reg => by rw [hf_def]; dsimp only [cpuStep]; rfl
  have hf_mem : fCpu.mem = ss.mem := by rw [hf_def]; simp only [cpuStep, hs12_mem]
  have hev12 : mkEvent s12 i_ret_ra = { pc := caller + BitVec.ofNat 64 0x10e, sp := e.cpu.reg 2#5, accesses := [], target := none } := by
    simp only [mkEvent, instrAccesses, hs12_pc, hs12_sp]
  have hf_pres : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hf_reg, hs12_sp]
    · rw [hf_reg, hs12_reg _ (by decide), hs11_reg _ (by decide), hs10_reg _ (by decide), hs9_reg _ (by decide),
        hs8_reg _ (by decide), hs7_reg _ (by decide), hs6_reg _ (by decide), hs5_reg _ (by decide),
        hs4_reg _ (by decide), hs3_reg _ (by decide), hs2_reg _ (by decide), hs1_reg _ (by decide), hgp_eq]
    · rw [hf_reg, hs12_reg _ (by decide), hs11_reg _ (by decide), hs10_reg _ (by decide), hs9_reg _ (by decide),
        hs8_reg _ (by decide), hs7_reg _ (by decide), hs6_reg _ (by decide), hs5_reg _ (by decide),
        hs4_reg _ (by decide), hs3_reg _ (by decide), hs2_reg _ (by decide), hs1_reg _ (by decide), htp_eq]
    · rw [hf_reg, hs12_reg _ (by decide), hs11_reg _ (by decide), hs10_reg _ (by decide), hs9_reg _ (by decide),
        hs8_reg _ (by decide), hs7_reg _ (by decide), hs6_reg _ (by decide), hs5_reg _ (by decide),
        hs4_reg _ (by decide), hs3_reg _ (by decide), hs2_reg _ (by decide), hs1_reg _ (by decide), hs0_eq]
    · rw [hf_reg, hs12_reg _ (by decide), hs11_reg _ (by decide), hs10_reg _ (by decide), hs9_reg _ (by decide),
        hs8_reg _ (by decide), hs7_reg _ (by decide), hs6_reg _ (by decide), hs5_reg _ (by decide),
        hs4_reg _ (by decide), hs3_reg _ (by decide), hs2_9, show BitVec.ofNat 64 120 = 120#64 from rfl, ← hsp, hS1]
    · rw [hf_reg, hs12_reg _ (by decide), hs11_reg _ (by decide), hs10_reg _ (by decide), hs9_reg _ (by decide),
        hs8_reg _ (by decide), hs7_reg _ (by decide), hs6_reg _ (by decide), hs5_reg _ (by decide),
        hs4_reg _ (by decide), hs3_18, show BitVec.ofNat 64 128 = 128#64 from rfl, ← hsp, hS2]
    · rw [hf_reg, hs12_reg _ (by decide), hs11_reg _ (by decide), hs10_reg _ (by decide), hs9_reg _ (by decide),
        hs8_reg _ (by decide), hs7_reg _ (by decide), hs6_reg _ (by decide), hs5_reg _ (by decide),
        hs4_19, show BitVec.ofNat 64 136 = 136#64 from rfl, ← hsp, hS3]
    · rw [hf_reg, hs12_reg _ (by decide), hs11_reg _ (by decide), hs10_reg _ (by decide), hs9_reg _ (by decide),
        hs8_reg _ (by decide), hs7_reg _ (by decide), hs6_reg _ (by decide), hs5_20, show BitVec.ofNat 64 144 = 144#64 from rfl, ← hsp, hS4]
    · rw [hf_reg, hs12_reg _ (by decide), hs11_reg _ (by decide), hs10_reg _ (by decide), hs9_reg _ (by decide),
        hs8_reg _ (by decide), hs7_reg _ (by decide), hs6_21, show BitVec.ofNat 64 152 = 152#64 from rfl, ← hsp, hS5]
    · rw [hf_reg, hs12_reg _ (by decide), hs11_reg _ (by decide), hs10_reg _ (by decide), hs9_reg _ (by decide),
        hs8_reg _ (by decide), hs7_22, show BitVec.ofNat 64 160 = 160#64 from rfl, ← hsp, hS6]
    · rw [hf_reg, hs12_reg _ (by decide), hs11_reg _ (by decide), hs10_reg _ (by decide), hs9_reg _ (by decide),
        hs8_23, show BitVec.ofNat 64 168 = 168#64 from rfl, ← hsp, hS7]
    · rw [hf_reg, hs12_reg _ (by decide), hs11_reg _ (by decide), hs10_reg _ (by decide), hs9_24, show BitVec.ofNat 64 176 = 176#64 from rfl, ← hsp, hS8]
    · rw [hf_reg, hs12_reg _ (by decide), hs11_reg _ (by decide), hs10_25, show BitVec.ofNat 64 184 = 184#64 from rfl, ← hsp, hS9]
    · rw [hf_reg, hs12_reg _ (by decide), hs11_26, show BitVec.ofNat 64 192 = 192#64 from rfl, ← hsp, hS10]
    · rw [hf_reg, hs12_reg _ (by decide), hs11_reg _ (by decide), hs10_reg _ (by decide), hs9_reg _ (by decide),
        hs8_reg _ (by decide), hs7_reg _ (by decide), hs6_reg _ (by decide), hs5_reg _ (by decide),
        hs4_reg _ (by decide), hs3_reg _ (by decide), hs2_reg _ (by decide), hs1_reg _ (by decide), hs11_eq]
  have w12 := SailWalk.last' (span := e.textBytes) (cryptoBase := Lantern.RISCV64.lantern_sha256_short.shaAddress e) (shaBase := e.base) (by rw [hs12_pc]; exact apart 0x10e (by decide)) hs12 rfl hf_def hag13
  have w11 := SailWalk.step' (by rw [hs11_pc]; exact apart 0x10c (by decide)) hs11 rfl hs12_def hag12 w12
  have w10 := SailWalk.step' (by rw [hs10_pc]; exact apart 0x10a (by decide)) hs10 rfl hs11_def hag11 w11
  have w9  := SailWalk.step' (by rw [hs9_pc]; exact apart 0x108 (by decide)) hs9 rfl hs10_def hag10 w10
  have w8  := SailWalk.step' (by rw [hs8_pc]; exact apart 0x106 (by decide)) hs8 rfl hs9_def hag9 w9
  have w7  := SailWalk.step' (by rw [hs7_pc]; exact apart 0x104 (by decide)) hs7 rfl hs8_def hag8 w8
  have w6  := SailWalk.step' (by rw [hs6_pc]; exact apart 0x102 (by decide)) hs6 rfl hs7_def hag7 w7
  have w5  := SailWalk.step' (by rw [hs5_pc]; exact apart 0x100 (by decide)) hs5 rfl hs6_def hag6 w6
  have w4  := SailWalk.step' (by rw [hs4_pc]; exact apart 0xfe (by decide)) hs4 rfl hs5_def hag5 w5
  have w3  := SailWalk.step' (by rw [hs3_pc]; exact apart 0xfc (by decide)) hs3 rfl hs4_def hag4 w4
  have w2  := SailWalk.step' (by rw [hs2_pc]; exact apart 0xfa (by decide)) hs2 rfl hs3_def hag3 w3
  have w1  := SailWalk.step' (by rw [hs1_pc]; exact apart 0xf8 (by decide)) hs1 rfl hs2_def hag2 w2
  have w0  := SailWalk.step' (by rw [hpc]; exact apart 0xf6 (by decide)) hs0 rfl hs1_def hag1 w1
  have hevs : [mkEvent ss i_ldsp_112, mkEvent s1 i_ldsp_120, mkEvent s2 i_ldsp_128, mkEvent s3 i_ldsp_136,
      mkEvent s4 i_ldsp_144, mkEvent s5 i_ldsp_152, mkEvent s6 i_ldsp_160, mkEvent s7 i_ldsp_168,
      mkEvent s8 i_ldsp_176, mkEvent s9 i_ldsp_184, mkEvent s10 i_ldsp_192, mkEvent s11 i_sp_add208,
      mkEvent s12 i_ret_ra] = restoreEvents caller (e.cpu.reg 2#5) := by
    rw [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12]; rfl
  rw [hevs] at w0
  have status : fCpu.reg 10#5 = ss.reg 10#5 := by
    rw [hf_reg, hs12_reg _ (by decide), hs11_reg _ (by decide), hs10_reg _ (by decide),
      hs9_reg _ (by decide), hs8_reg _ (by decide), hs7_reg _ (by decide), hs6_reg _ (by decide),
      hs5_reg _ (by decide), hs4_reg _ (by decide), hs3_reg _ (by decide), hs2_reg _ (by decide),
      hs1_reg _ (by decide)]
  exact ⟨m13, fCpu, w0, hf_pc, hf_pres, hf_mem, hb13, hag13, status⟩

theorem runEpilogue {e : Lantern.Proofs.RISCV64.Contract.Env}
    (caller : Addr) (hplaced : RAMWindow caller 274) (hbase8 : caller.toNat % 2 = 0)
    (stackSlot : ∀ off, off + 8 ≤ 208 →
      RAMWindow (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 off) 8)
    (slotAligned : ∀ off, off ≤ 208 → off % 8 = 0 →
      (e.cpu.reg 2#5 - 208#64 + BitVec.ofNat 64 off).toNat % 8 = 0)
    (returnEven : (e.cpu.reg 1#5).toNat % 2 = 0)
    (apart : ∀ off, off < 272 → caller + BitVec.ofNat 64 off ≠ e.base)
    {ms : SailMachine} {ss : CPU} (hb : ScalarBoard ms) (hag : StateAgrees ramWindowPred ms ss)
    (hpc : ss.pc = caller + BitVec.ofNat 64 0xf4)
    (hsp : ss.reg 2#5 = e.cpu.reg 2#5 - 208#64)
    (hgp_eq : ss.reg 3#5 = e.cpu.reg 3#5)
    (htp_eq : ss.reg 4#5 = e.cpu.reg 4#5)
    (hs0_eq : ss.reg 8#5 = e.cpu.reg 8#5)
    (hs11_eq : ss.reg 27#5 = e.cpu.reg 27#5)
    (hload : CallerLoaded caller e.base ss.mem)
    (hRa : read64Mem ss.mem (ss.reg 2#5 + 112#64) = e.cpu.reg 1#5)
    (hS1 : read64Mem ss.mem (ss.reg 2#5 + 120#64) = e.cpu.reg 9#5)
    (hS2 : read64Mem ss.mem (ss.reg 2#5 + 128#64) = e.cpu.reg 18#5)
    (hS3 : read64Mem ss.mem (ss.reg 2#5 + 136#64) = e.cpu.reg 19#5)
    (hS4 : read64Mem ss.mem (ss.reg 2#5 + 144#64) = e.cpu.reg 20#5)
    (hS5 : read64Mem ss.mem (ss.reg 2#5 + 152#64) = e.cpu.reg 21#5)
    (hS6 : read64Mem ss.mem (ss.reg 2#5 + 160#64) = e.cpu.reg 22#5)
    (hS7 : read64Mem ss.mem (ss.reg 2#5 + 168#64) = e.cpu.reg 23#5)
    (hS8 : read64Mem ss.mem (ss.reg 2#5 + 176#64) = e.cpu.reg 24#5)
    (hS9 : read64Mem ss.mem (ss.reg 2#5 + 184#64) = e.cpu.reg 25#5)
    (hS10 : read64Mem ss.mem (ss.reg 2#5 + 192#64) = e.cpu.reg 26#5) :
    ∃ fSail fCpu,
      SailWalk e.textBytes (Lantern.RISCV64.lantern_sha256_short.shaAddress e) e.base ms ss fSail fCpu (⟨caller + 0xf4#64, e.cpu.reg 2#5 - 208#64, [], none⟩ :: restoreEvents caller (e.cpu.reg 2#5)) ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      fCpu.mem = ss.mem ∧ ScalarBoard fSail ∧
      StateAgrees ramWindowPred fSail fCpu ∧ fCpu.reg 10#5 = 0#64 := by
  let next := cpuPut (cpuAdvance ss 2) 10#5 0#64
  have decode := decodeClear ms hb
  obtain ⟨m1, step, board, agree⟩ := step_rvc_gpr hb hag hplaced hbase8 hload 0xf4 hpc
    (by decide) (by decide) (by decide) 0x4501#16 rfl (by decide) i_clear_a0 decode
    (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI))) 10#5 0#64 rfl
    (by simpa [CPU.reg] using (exec_ITYPE (setNextPC ms (cpuAdvance ss 2).pc)
      ss (hag.regs.next _) 0#12 0#5 10#5 .ADDI))
  have nextPC : next.pc = caller + BitVec.ofNat 64 0xf6 := by
    change (cpuPut (cpuAdvance ss 2) 10#5 0#64).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hpc, BitVec.add_assoc]
    rfl
  have nextReg {r : Reg} (h : r ≠ 10#5) : next.reg r = ss.reg r := by
    change (cpuPut (cpuAdvance ss 2) 10#5 0#64).reg r = _
    rw [cpuPut_reg_ne h, cpuAdvance_reg]
  have nextSP : next.reg 2#5 = e.cpu.reg 2#5 - 208#64 := (nextReg (by decide)).trans hsp
  have nextMem : next.mem = ss.mem := by simp [next]
  have hcode : CallerLoaded caller e.base next.mem := nextMem ▸ hload
  obtain ⟨fSail, fCpu, walked, ret, regs, mem, finalBoard, finalAgree, status⟩ :=
    runRestore caller hplaced hbase8 stackSlot slotAligned returnEven apart board agree nextPC
      nextSP ((nextReg (by decide)).trans hgp_eq) ((nextReg (by decide)).trans htp_eq)
      ((nextReg (by decide)).trans hs0_eq) ((nextReg (by decide)).trans hs11_eq) hcode
      (by rw [nextMem, nextReg (by decide)]; exact hRa)
      (by rw [nextMem, nextReg (by decide)]; exact hS1)
      (by rw [nextMem, nextReg (by decide)]; exact hS2)
      (by rw [nextMem, nextReg (by decide)]; exact hS3)
      (by rw [nextMem, nextReg (by decide)]; exact hS4)
      (by rw [nextMem, nextReg (by decide)]; exact hS5)
      (by rw [nextMem, nextReg (by decide)]; exact hS6)
      (by rw [nextMem, nextReg (by decide)]; exact hS7)
      (by rw [nextMem, nextReg (by decide)]; exact hS8)
      (by rw [nextMem, nextReg (by decide)]; exact hS9)
      (by rw [nextMem, nextReg (by decide)]; exact hS10)
  have complete := SailWalk.step' (by rw [hpc]; exact apart 0xf4 (by decide))
    step rfl (rfl : next = cpuStep ss i_clear_a0) agree walked
  have event : mkEvent ss i_clear_a0 =
      ⟨caller + 0xf4#64, e.cpu.reg 2#5 - 208#64, [], none⟩ := by
    simp only [mkEvent, instrAccesses, hpc, hsp]
  rw [event] at complete
  exact ⟨fSail, fCpu, complete, ret, regs, mem.trans nextMem, finalBoard, finalAgree, by
    rw [status]
    exact cpuPut_reg_eq (by decide)⟩

end Lantern.Proofs.RISCV64.lantern_merkle_add
