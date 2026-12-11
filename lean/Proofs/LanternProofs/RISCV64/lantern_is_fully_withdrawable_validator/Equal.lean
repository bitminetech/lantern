import LanternReference.IsFullyWithdrawableValidator
import LanternReference.HasEth1WithdrawalCredential
import LanternReference.IsCompoundingWithdrawalCredential
import LanternReference.HasCompoundingWithdrawalCredential
import LanternReference.HasExecutionWithdrawalCredential
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_fully_withdrawable_validatorImage
import LanternModels.RISCV64.lantern_has_eth1_withdrawal_credentialImage
import LanternModels.RISCV64.lantern_is_compounding_withdrawal_credentialImage
import LanternModels.RISCV64.lantern_has_compounding_withdrawal_credentialImage
import LanternModels.RISCV64.lantern_has_execution_withdrawal_credentialImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.lantern_has_eth1_withdrawal_credential.Equal
import LanternProofs.RISCV64.lantern_has_execution_withdrawal_credential.Equal

import LanternProofs.RISCV64.lantern_is_fully_withdrawable_validator.ExecTrace
import LanternProofs.RISCV64.lantern_is_fully_withdrawable_validator.Steps

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_is_fully_withdrawable_validator

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_fully_withdrawable_validator
open Lantern.Reference
open Lantern.Reference.IsFullyWithdrawableValidator
open Lantern.Contract
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

/-! ## Caller Prefix (`i00..i08`, 9 steps) -/

private theorem cpu_with_mem_pc (s : CPU) (m' : Lantern.Reference.Memory) :
    ({ s with mem := m' } : CPU).pc = s.pc := rfl

private theorem store64Mem_outside (m : Lantern.Reference.Memory) (base : Addr) (v : BitVec 64)
    (hNoWrap : base.toNat + 8 ≤ 2 ^ 64) (p : Addr) (hOut : ¬Within base.toNat 8 p) :
    store64Mem m base v p = m p :=
  ExecTrace.store64Mem_outside m base v hNoWrap p hOut

private theorem sub64_add8  (x : Addr) : x - 64#64 + 8#64  = x - 56#64 := by bv_omega
private theorem sub64_add16 (x : Addr) : x - 64#64 + 16#64 = x - 48#64 := by bv_omega
private theorem sub64_add24 (x : Addr) : x - 64#64 + 24#64 = x - 40#64 := by bv_omega
private theorem sub64_add32 (x : Addr) : x - 64#64 + 32#64 = x - 32#64 := by bv_omega
private theorem sub64_add48 (x : Addr) : x - 64#64 + 48#64 = x - 16#64 := by bv_omega
private theorem sub64_add64 (x : Addr) : x - 64#64 + 64#64 = x := by bv_omega

private theorem reg_of_cpuPut_ne (s : CPU) (k : Nat) (d : Reg) (v : Addr) (r : Nat)
    (hr : r ∈ lp64dPreservedRegs) (hd : BitVec.ofNat 5 r ≠ d) :
    (cpuPut (cpuAdvance s k) d v).reg (BitVec.ofNat 5 r) = s.reg (BitVec.ofNat 5 r) := by
  have hr0 : BitVec.ofNat 5 r ≠ 0#5 := by revert hr; clear hd; revert r; decide
  rw [cpuPut_reg, cpuAdvance_reg]; simp only [hd, ↓reduceIte]
  exact ite_eq_right_iff.mpr (fun h => absurd h hr0)

set_option maxHeartbeats 500000 in
private theorem eval_caller_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi : BitVec 20) (lo : BitVec 12) (calleeBase : Addr)
    (hText : e.textBytes = bytes0.size)
    (hEntry : e.entryOffset = 0)
    (hBoard : e.board = ScalarBoard e.sail)
    (hView : e.view = StateAgrees e.canRead e.sail e.cpu)
    (hImgRead : e.imageRead = (∀ p, image e p → e.canRead p 1 = true))
    (hPlaced : e.placed = (RAMWindow e.base 68 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < bytes0.size, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i))
    (hCallee : (e.base + 14#64 + (hi.signExtend 64 <<< 12)) + lo.signExtend 64 = calleeBase)
    (hCallee4 : calleeBase.toNat % 4 = 0)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ (m9 : SailMachine) (s9 : CPU) (evsPre : List Event),
      evsPre.length = 9 ∧
      ScalarBoard m9 ∧
      StateAgrees e.canRead m9 s9 ∧
      s9.pc = calleeBase ∧
      s9.reg 1#5 = e.base + 22#64 ∧
      s9.reg 2#5 = e.cpu.reg 2#5 - 64#64 ∧
      s9.reg 10#5 = addr a.validator ∧
      s9.reg 11#5 = e.cpu.reg 2#5 - 32#64 ∧
      (∀ j < 8, s9.mem (s9.reg 2#5 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8) ∧
      (∀ j < 8, s9.mem (s9.reg 2#5 + 8#64 + BitVec.ofNat 64 j) = (addr a.balance).extractLsb' (8 * j) 8) ∧
      (∀ j < 8, s9.mem (s9.reg 2#5 + 16#64 + BitVec.ofNat 64 j) = (addr a.epoch).extractLsb' (8 * j) 8) ∧
      (∀ j < 8, s9.mem (s9.reg 2#5 + 24#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8) ∧
      (∀ j < 8, s9.mem (s9.reg 2#5 + 48#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8) ∧
      (∀ i < 68, s9.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i) ∧
      (∀ p, ¬Within (s9.reg 2#5).toNat 64 p → s9.mem p = m p) ∧
      (∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ fSail fCpu evsTail, SailDWalk e.canRead 1 m9 s9 fSail fCpu evsTail →
        SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu (evsPre ++ evsTail)) ∧
      (evsPre.flatMap Event.accesses).filter (fun da => !da.write) = [] ∧
      (evsPre.flatMap Event.accesses).filter (fun da => da.write) =
        [{ write := true, address := e.cpu.reg 2#5 - 16#64, bytes := 8 },
         { write := true, address := e.cpu.reg 2#5 - 64#64, bytes := 8 },
         { write := true, address := e.cpu.reg 2#5 - 56#64, bytes := 8 },
         { write := true, address := e.cpu.reg 2#5 - 48#64, bytes := 8 },
         { write := true, address := e.cpu.reg 2#5 - 40#64, bytes := 8 }] ∧
      evsPre.filterMap (fun ev => ev.target.map e.calleeName) = [e.calleeName calleeBase] ∧
      (∀ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 64) := by
  have hB0 : ScalarBoard e.sail := hBoard ▸ hadmBase.board
  have hA0 : StateAgrees e.canRead e.sail e.cpu := hView ▸ hadmBase.view
  have hImg : ∀ p, Within e.base.toNat 68 p → e.canRead p 1 = true := fun p hp =>
    (hImgRead ▸ hadmBase.imageRead) p (by have hsz : bytes0.size = 68 := rfl; simpa [image, hText, hsz] using hp)
  have hPl : RAMWindow e.base 68 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 68, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := by
    have hsz : bytes0.size = 68 := rfl; simpa [hsz] using (hPlaced ▸ hadmBase.placed)
  rcases hPl with ⟨hBaseWin, hBase4, hCode0⟩
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [hEntry] using hadmBase.pc
  have hSpRange : 0x80000000 + 64 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have hsr := hadmBase.stackRAM
    dsimp only [spec, IsFullyWithdrawableValidator.spec] at hsr
    have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    rw [hr2] at hsr
    cases hf : isElectraOrLater a.fork <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hsr <;>
      exact ⟨by omega, hsr.2⟩
  have hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0 := hadmBase.spAligned
  have hA0_0 : e.cpu.reg 10#5 = addr a.validator := hadmBase.argRegs 0 (by simp [argsList])
  have hA1_0 : e.cpu.reg 11#5 = addr a.balance := hadmBase.argRegs 1 (by simp [argsList])
  have hA2_0 : e.cpu.reg 12#5 = addr a.epoch := hadmBase.argRegs 2 (by simp [argsList])
  have hA3_0 : e.cpu.reg 13#5 = addr a.out := hadmBase.argRegs 3 (by simp [argsList])
  have h64le : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hImm60 : (((60#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64 : BitVec 64) = -64#64 := by decide
  have hSub64 : e.cpu.reg 2#5 + (-64#64) = e.cpu.reg 2#5 - 64#64 := by bv_omega
  -- Step 0: i00 (c.addi16sp -64)
  obtain ⟨m1, hs0, hB1, hA1⟩ :=
    step_i00 e.sail e.cpu e.base hi lo hB0 hA0 hBaseWin hBase4 hImg hCode0 hPc0
  let s1 := cpuStep e.cpu i00
  have hs1_def : s1 = cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 - 64#64) := by
    change cpuPut (cpuAdvance e.cpu 2) 2#5 (e.cpu.reg 2#5 + (((60#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) = _
    rw [hImm60, hSub64]
  have hPc1 : s1.pc = e.base + BitVec.ofNat 64 2 := by rw [hs1_def, cpuPut_pc, cpuAdvance_pc, hPc0, BitVec.add_zero]
  have hSp1 : s1.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    rw [hs1_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
  have hSp1_nat : (s1.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 64 := by
    rw [hSp1, BitVec.toNat_sub_of_le h64le]; rfl
  have hSlot (off : Nat) (hoff : off + 8 ≤ 64) (hoff8 : off % 8 = 0 := by omega) :
      RAMWindow (s1.reg 2#5 + BitVec.ofNat 64 off) 8 ∧ (s1.reg 2#5 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    have hnat : (s1.reg 2#5 + BitVec.ofNat 64 off).toNat = (e.cpu.reg 2#5).toNat - 64 + off := by
      rw [BitVec.toNat_add, hSp1_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    refine ⟨by unfold RAMWindow; rw [hnat]; omega, ?_⟩
    rw [hnat]; omega
  have hCode1 : ∀ i < 68, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi_ => by
    rw [hs1_def, cpuPut_mem, cpuAdvance_mem]; exact hCode0 i hi_
  have hOutside1 : ∀ p, ¬Within (s1.reg 2#5).toNat 64 p → s1.mem p = m p := fun p _ => by
    rw [hs1_def, cpuPut_mem, cpuAdvance_mem]; exact hadmBase.memory p
  -- Step 1: i01 (c.sdsp ra, 48(sp))
  obtain ⟨m2, hs1, hB2, hA2⟩ :=
    step_sdsp_gen m1 s1 e.base 2 (by decide) (by decide) 0xf806#16 i01 1#5 48#12
      (dec_i01 m1 hB1) (by rw [hPc1, read16_linked s1 e.base hi lo 2 (by decide) hCode1]; simp [linkedByte]; decide)
      (by decide) rfl (by simp [cpuStep, show (48#12 : BitVec 12).signExtend 64 = 48#64 from rfl])
      hB1 hA1 hBaseWin hBase4 hImg hPc1
      (by rw [show (48#12 : BitVec 12).signExtend 64 = 48#64 from rfl]; exact (hSlot 48 (by omega)).1)
      (by rw [show (48#12 : BitVec 12).signExtend 64 = 48#64 from rfl]; exact (hSlot 48 (by omega)).2)
  let s2 := cpuStep s1 i01
  have hs2_def : s2 = { cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + 48#64) (s1.reg 1#5) } := rfl
  have hPc2 : s2.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs2_def, cpu_with_mem_pc, cpuAdvance_pc, hPc1, BitVec.add_assoc, show 2#64 + 2#64 = 4#64 from rfl]
  have hSp2 : s2.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs2_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg]; exact hSp1
  have hOutside2 : ∀ p, ¬Within (s1.reg 2#5).toNat 64 p → s2.mem p = m p := fun p hp => by
    rw [hs2_def]; dsimp only; rw [store64Mem_outside s1.mem (s1.reg 2#5 + 48#64) (s1.reg 1#5)
      (hSlot 48 (by omega)).1.noWrap p
      (fun hw => hp (by unfold Within at hw ⊢; rw [show (s1.reg 2#5 + 48#64).toNat = (s1.reg 2#5).toNat + 48 by
        rw [BitVec.toNat_add, hSp1_nat, show (48#64 : BitVec 64).toNat = 48 from rfl,
          Nat.mod_eq_of_lt (by omega)]] at hw; omega))]
    exact hOutside1 p hp
  have hNotImgIn64 : ∀ p, Within (s1.reg 2#5).toNat 64 p → ¬image e p := fun p hp him => by
    apply (hadmBase.stackApart p ?_).1 him
    unfold stack; have hsb := hadmBase.stackBound; simp only [spec, IsFullyWithdrawableValidator.spec] at hsb
    have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    rw [hr2, hsb]; unfold Within at hp; rw [hSp1_nat] at hp
    cases isElectraOrLater a.fork
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]; omega
  have hCode2 : ∀ i < 68, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi_ => by
    by_cases hw : Within (s1.reg 2#5).toNat 64 (e.base + BitVec.ofNat 64 i)
    · exfalso; refine hNotImgIn64 _ hw ?_
      unfold image Within; rw [hText]; have hsz : bytes0.size = 68 := rfl; have := hBaseWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hOutside2 _ hw, ← hadmBase.memory]; exact hCode0 i hi_
  -- Step 2: i02 (c.sdsp a0, 0(sp))
  have ha0_12 : s2.reg 2#5 + (0#12 : BitVec 12).signExtend 64 = s2.reg 2#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m3, hs2, hB3, hA3⟩ :=
    step_sdsp_gen m2 s2 e.base 4 (by decide) (by decide) 0xe02a#16 i02 10#5 0#12
      (dec_i02 m2 hB2) (by rw [hPc2, read16_linked s2 e.base hi lo 4 (by decide) hCode2]; simp [linkedByte]; decide)
      (by decide) rfl (by change { cpuAdvance s2 2 with mem := ExecTrace.store64Mem s2.mem (s2.reg 2#5) (s2.reg 10#5) } = _; rw [ha0_12]; rfl)
      hB2 hA2 hBaseWin hBase4 hImg hPc2
      (by rw [ha0_12, hSp2, ← hSp1]; simpa only [BitVec.add_zero] using (hSlot 0 (by omega)).1)
      (by rw [ha0_12, hSp2, ← hSp1]; simpa only [BitVec.add_zero] using (hSlot 0 (by omega)).2)
  let s3 := cpuStep s2 i02
  have hs3_def : s3 = { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 2#5) (s2.reg 10#5) } := rfl
  have hPc3 : s3.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs3_def, cpu_with_mem_pc, cpuAdvance_pc, hPc2, BitVec.add_assoc, show 4#64 + 2#64 = 6#64 from rfl]
  have hSp3 : s3.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs3_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg]; exact hSp2
  have hOutside3 : ∀ p, ¬Within (s1.reg 2#5).toNat 64 p → s3.mem p = m p := fun p hp => by
    rw [hs3_def]; dsimp only; rw [store64Mem_outside s2.mem (s2.reg 2#5) (s2.reg 10#5)
      (by rw [hSp2, ← hSp1]; simpa only [BitVec.add_zero] using (hSlot 0 (by omega)).1.noWrap) p
      (fun hw => hp (by unfold Within at hw ⊢; rw [hSp2, ← hSp1] at hw; omega))]
    exact hOutside2 p hp
  have hCode3 : ∀ i < 68, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi_ => by
    by_cases hw : Within (s1.reg 2#5).toNat 64 (e.base + BitVec.ofNat 64 i)
    · exfalso; refine hNotImgIn64 _ hw ?_
      unfold image Within; rw [hText]; have hsz : bytes0.size = 68 := rfl; have := hBaseWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hOutside3 _ hw, ← hadmBase.memory]; exact hCode0 i hi_
  -- Step 3: i03 (c.sdsp a1, 8(sp))
  have ha8_12 : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  obtain ⟨m4, hs3, hB4, hA4⟩ :=
    step_sdsp_gen m3 s3 e.base 6 (by decide) (by decide) 0xe42e#16 i03 11#5 8#12
      (dec_i03 m3 hB3) (by rw [hPc3, read16_linked s3 e.base hi lo 6 (by decide) hCode3]; simp [linkedByte]; decide)
      (by decide) rfl (by change { cpuAdvance s3 2 with mem := ExecTrace.store64Mem s3.mem (s3.reg 2#5 + 8#64) (s3.reg 11#5) } = _; rw [ha8_12]; rfl)
      hB3 hA3 hBaseWin hBase4 hImg hPc3
      (by rw [ha8_12, hSp3, ← hSp1]; exact (hSlot 8 (by omega)).1)
      (by rw [ha8_12, hSp3, ← hSp1]; exact (hSlot 8 (by omega)).2)
  let s4 := cpuStep s3 i03
  have hs4_def : s4 = { cpuAdvance s3 2 with mem := store64Mem s3.mem (s3.reg 2#5 + 8#64) (s3.reg 11#5) } := rfl
  have hPc4 : s4.pc = e.base + BitVec.ofNat 64 8 := by
    rw [hs4_def, cpu_with_mem_pc, cpuAdvance_pc, hPc3, BitVec.add_assoc, show 6#64 + 2#64 = 8#64 from rfl]
  have hSp4 : s4.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs4_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg]; exact hSp3
  have hOutside4 : ∀ p, ¬Within (s1.reg 2#5).toNat 64 p → s4.mem p = m p := fun p hp => by
    rw [hs4_def]; dsimp only; rw [store64Mem_outside s3.mem (s3.reg 2#5 + 8#64) (s3.reg 11#5)
      (by rw [hSp3, ← hSp1]; exact (hSlot 8 (by omega)).1.noWrap) p
      (fun hw => hp (by unfold Within at hw ⊢; rw [hSp3, ← hSp1, BitVec.toNat_add, hSp1_nat,
        show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)] at hw; omega))]
    exact hOutside3 p hp
  have hCode4 : ∀ i < 68, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi_ => by
    by_cases hw : Within (s1.reg 2#5).toNat 64 (e.base + BitVec.ofNat 64 i)
    · exfalso; refine hNotImgIn64 _ hw ?_
      unfold image Within; rw [hText]; have hsz : bytes0.size = 68 := rfl; have := hBaseWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hOutside4 _ hw, ← hadmBase.memory]; exact hCode0 i hi_
  -- Step 4: i04 (c.sdsp a2, 16(sp))
  have ha16_12 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  obtain ⟨m5, hs4, hB5, hA5⟩ :=
    step_sdsp_gen m4 s4 e.base 8 (by decide) (by decide) 0xe832#16 i04 12#5 16#12
      (dec_i04 m4 hB4) (by rw [hPc4, read16_linked s4 e.base hi lo 8 (by decide) hCode4]; simp [linkedByte]; decide)
      (by decide) rfl (by simp [cpuStep, ha16_12])
      hB4 hA4 hBaseWin hBase4 hImg hPc4
      (by rw [ha16_12, hSp4, ← hSp1]; exact (hSlot 16 (by omega)).1)
      (by rw [ha16_12, hSp4, ← hSp1]; exact (hSlot 16 (by omega)).2)
  let s5 := cpuStep s4 i04
  have hs5_def : s5 = { cpuAdvance s4 2 with mem := store64Mem s4.mem (s4.reg 2#5 + 16#64) (s4.reg 12#5) } := rfl
  have hPc5 : s5.pc = e.base + BitVec.ofNat 64 10 := by
    rw [hs5_def, cpu_with_mem_pc, cpuAdvance_pc, hPc4, BitVec.add_assoc, show 8#64 + 2#64 = 10#64 from rfl]
  have hSp5 : s5.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs5_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg]; exact hSp4
  have hOutside5 : ∀ p, ¬Within (s1.reg 2#5).toNat 64 p → s5.mem p = m p := fun p hp => by
    rw [hs5_def]; dsimp only; rw [store64Mem_outside s4.mem (s4.reg 2#5 + 16#64) (s4.reg 12#5)
      (by rw [hSp4, ← hSp1]; exact (hSlot 16 (by omega)).1.noWrap) p
      (fun hw => hp (by unfold Within at hw ⊢; rw [hSp4, ← hSp1, BitVec.toNat_add, hSp1_nat,
        show (16#64 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)] at hw; omega))]
    exact hOutside4 p hp
  have hCode5 : ∀ i < 68, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi_ => by
    by_cases hw : Within (s1.reg 2#5).toNat 64 (e.base + BitVec.ofNat 64 i)
    · exfalso; refine hNotImgIn64 _ hw ?_
      unfold image Within; rw [hText]; have hsz : bytes0.size = 68 := rfl; have := hBaseWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hOutside5 _ hw, ← hadmBase.memory]; exact hCode0 i hi_
  -- Step 5: i05 (c.sdsp a3, 24(sp))
  have ha24_12 : (24#12 : BitVec 12).signExtend 64 = 24#64 := rfl
  obtain ⟨m6, hs5, hB6, hA6⟩ :=
    step_sdsp_gen m5 s5 e.base 10 (by decide) (by decide) 0xec36#16 i05 13#5 24#12
      (dec_i05 m5 hB5) (by rw [hPc5, read16_linked s5 e.base hi lo 10 (by decide) hCode5]; simp [linkedByte]; decide)
      (by decide) rfl (by simp [cpuStep, ha24_12])
      hB5 hA5 hBaseWin hBase4 hImg hPc5
      (by rw [ha24_12, hSp5, ← hSp1]; exact (hSlot 24 (by omega)).1)
      (by rw [ha24_12, hSp5, ← hSp1]; exact (hSlot 24 (by omega)).2)
  let s6 := cpuStep s5 i05
  have hs6_def : s6 = { cpuAdvance s5 2 with mem := store64Mem s5.mem (s5.reg 2#5 + 24#64) (s5.reg 13#5) } := rfl
  have hPc6 : s6.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs6_def, cpu_with_mem_pc, cpuAdvance_pc, hPc5, BitVec.add_assoc, show 10#64 + 2#64 = 12#64 from rfl]
  have hSp6 : s6.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hs6_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg]; exact hSp5
  have hOutside6 : ∀ p, ¬Within (s1.reg 2#5).toNat 64 p → s6.mem p = m p := fun p hp => by
    rw [hs6_def]; dsimp only; rw [store64Mem_outside s5.mem (s5.reg 2#5 + 24#64) (s5.reg 13#5)
      (by rw [hSp5, ← hSp1]; exact (hSlot 24 (by omega)).1.noWrap) p
      (fun hw => hp (by unfold Within at hw ⊢; rw [hSp5, ← hSp1, BitVec.toNat_add, hSp1_nat,
        show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)] at hw; omega))]
    exact hOutside5 p hp
  have hCode6 : ∀ i < 68, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi_ => by
    by_cases hw : Within (s1.reg 2#5).toNat 64 (e.base + BitVec.ofNat 64 i)
    · exfalso; refine hNotImgIn64 _ hw ?_
      unfold image Within; rw [hText]; have hsz : bytes0.size = 68 := rfl; have := hBaseWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hOutside6 _ hw, ← hadmBase.memory]; exact hCode0 i hi_
  -- Step 6: i06 (c.addi4spn a1, sp, 32)
  obtain ⟨m7, hs6, hB7, hA7⟩ :=
    step_i06 m6 s6 e.base hi lo hB6 hA6 hBaseWin hBase4 hImg hCode6 hPc6
  let s7 := cpuStep s6 i06
  have hs7_def : s7 = cpuPut (cpuAdvance s6 2) 11#5 (s6.reg 2#5 + 32#64) := rfl
  have hPc7 : s7.pc = e.base + BitVec.ofNat 64 14 := by
    rw [hs7_def, cpuPut_pc, cpuAdvance_pc, hPc6, BitVec.add_assoc, show 12#64 + 2#64 = 14#64 from rfl]
  have hSp7 : s7.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    rw [hs7_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp6
  have hA1_7 : s7.reg 11#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs7_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hSp6]; bv_omega
  have hCode7 : ∀ i < 68, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi_ => by
    rw [hs7_def, cpuPut_mem, cpuAdvance_mem]; exact hCode6 i hi_
  -- Step 7: i07 (auipc ra, hi)
  obtain ⟨m8, hs7, hB8, hA8⟩ :=
    step_i07 m7 s7 e.base hi lo hB7 hA7 hBaseWin hBase4 hImg hCode7 hPc7
  let s8 := cpuStep s7 (i07 hi)
  have hs8_def : s8 = cpuPut (cpuAdvance s7 4) 1#5 (s7.pc + (hi +++ 0#12).signExtend 64) := rfl
  have hPc8 : s8.pc = e.base + BitVec.ofNat 64 18 := by
    rw [hs8_def, cpuPut_pc, cpuAdvance_pc, hPc7, BitVec.add_assoc, show 14#64 + 4#64 = 18#64 from rfl]
  have hSp8 : s8.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    rw [hs8_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp7
  have hRa8 : s8.reg 1#5 = e.base + 14#64 + (hi.signExtend 64 <<< 12) := by
    rw [hs8_def, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hPc7, ExecTrace.signExtend_auipc_shift]
  have hCode8 : ∀ i < 68, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi_ => by
    rw [hs8_def, cpuPut_mem, cpuAdvance_mem]; exact hCode7 i hi_
  -- Step 8: i08 (jalr ra, lo(ra))
  have hTarget8 : s8.reg 1#5 + lo.signExtend 64 = calleeBase := by rw [hRa8]; exact hCallee
  have hTargetMod8 : (s8.reg 1#5 + lo.signExtend 64).toNat % 2 = 0 := by
    rw [hTarget8]; omega
  obtain ⟨m9, hs8, hB9, hA9⟩ :=
    step_i08 m8 s8 e.base hi lo hB8 hA8 hBaseWin hBase4 hImg hCode8 hPc8 hTargetMod8
  let s9 := cpuStep s8 (i08 lo)
  have hMask8 : Sail.BitVec.update (s8.reg 1#5 + lo.signExtend 64) 0 0#1 = calleeBase := by
    rw [hTarget8]; exact ExecTrace.sail_update_even _ (by omega)
  have hs9_def : s9 = { cpuPut s8 1#5 (cpuAdvance s8 4).pc with pc := calleeBase } := by
    change { cpuPut s8 1#5 (cpuAdvance s8 4).pc with pc := Sail.BitVec.update (s8.reg 1#5 + lo.signExtend 64) 0 0#1 } = _
    rw [hMask8]
  have hPc9 : s9.pc = calleeBase := by rw [hs9_def]
  have hRa9 : s9.reg 1#5 = e.base + 22#64 := by
    rw [hs9_def, ExecTrace.cpu_with_pc_reg, cpuPut_reg]
    simp (config := {decide := true}) only [↓reduceIte]
    rw [cpuAdvance_pc, hPc8, BitVec.add_assoc]; rfl
  have hSp9 : s9.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    rw [hs9_def, ExecTrace.cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp8
  have hA0_9 : s9.reg 10#5 = addr a.validator := by
    rw [hs9_def, ExecTrace.cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hs8_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hs7_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hs6_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
      hs5_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
      hs4_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
      hs3_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
      hs2_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
      hs1_def, cpuPut_reg, cpuAdvance_reg]
    simp (config := {decide := true}) only [↓reduceIte]; exact hA0_0
  have hA1_9 : s9.reg 11#5 = e.cpu.reg 2#5 - 32#64 := by
    rw [hs9_def, ExecTrace.cpu_with_pc_reg, cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hs8_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA1_7
  have hMem9_eq : s9.mem = s6.mem := by
    rw [hs9_def, ExecTrace.cpu_with_pc_mem, cpuPut_mem,
      hs8_def, cpuPut_mem, cpuAdvance_mem, hs7_def, cpuPut_mem, cpuAdvance_mem]
  have hOutside9 : ∀ p, ¬Within (s9.reg 2#5).toNat 64 p → s9.mem p = m p := fun p hp => by
    rw [hMem9_eq]; apply hOutside6; rwa [hSp1, ← hSp9]
  have hCode9 : ∀ i < 68, s9.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi_ => by
    rw [hMem9_eq]; exact hCode6 i hi_

  -- Exact slot contents in s9.mem (= s6.mem):
  have hRegChain (r : Reg) (hr1 : r ≠ 2#5) (hr11 : r ≠ 11#5) (hr1_ : r ≠ 1#5) :
      s6.reg r = e.cpu.reg r := by
    rw [hs6_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
      hs5_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
      hs4_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
      hs3_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
      hs2_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
      hs1_def, cpuPut_reg, cpuAdvance_reg]
    by_cases hr0 : r = 0#5
    · subst hr0; rfl
    · simp only [hr1, ↓reduceIte]
      exact ite_eq_right_iff.mpr (fun h => absurd h hr0)
  have hS1_ra : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]
  have hS2_a0 : s2.reg 10#5 = addr a.validator := by
    rw [hs2_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg, hs1_def, cpuPut_reg, cpuAdvance_reg]
    simp (config := {decide := true}) only [↓reduceIte]; exact hA0_0
  have hS3_a1 : s3.reg 11#5 = addr a.balance := by
    rw [hs3_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg, hs2_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
      hs1_def, cpuPut_reg, cpuAdvance_reg]
    simp (config := {decide := true}) only [↓reduceIte]; exact hA1_0
  have hS4_a2 : s4.reg 12#5 = addr a.epoch := by
    rw [hs4_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg, hs3_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
      hs2_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg, hs1_def, cpuPut_reg, cpuAdvance_reg]
    simp (config := {decide := true}) only [↓reduceIte]; exact hA2_0
  have hS5_a3 : s5.reg 13#5 = addr a.out := by
    rw [hs5_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg, hs4_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
      hs3_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg, hs2_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
      hs1_def, cpuPut_reg, cpuAdvance_reg]
    simp (config := {decide := true}) only [↓reduceIte]; exact hA3_0
  have hDisj (a b : Nat) (ha : a + 8 ≤ 64) (hb : b + 8 ≤ 64) (hab : a + 8 ≤ b ∨ b + 8 ≤ a) (j : Nat) (hj : j < 8) :
      ¬Within (s1.reg 2#5 + BitVec.ofNat 64 a).toNat 8 (s1.reg 2#5 + BitVec.ofNat 64 b + BitVec.ofNat 64 j) := by
    intro hw; unfold Within at hw
    have ha_nat : (s1.reg 2#5 + BitVec.ofNat 64 a).toNat = (e.cpu.reg 2#5).toNat - 64 + a := by
      rw [BitVec.toNat_add, hSp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hbj_nat : (s1.reg 2#5 + BitVec.ofNat 64 b + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 64 + b + j := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, hSp1_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ha_nat, hbj_nat] at hw; omega
  have hMem9_out : ∀ j < 8, s9.mem (s9.reg 2#5 + 24#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8 := fun j hj => by
    rw [hMem9_eq, hSp9, ← hSp1, hs6_def]; dsimp only
    rw [hSp5, ← hSp1, hS5_a3]
    exact ExecTrace.store64Mem_byte s5.mem (s1.reg 2#5 + 24#64) (addr a.out) (hSlot 24 (by omega)).1.noWrap j hj
  have hMem9_ep : ∀ j < 8, s9.mem (s9.reg 2#5 + 16#64 + BitVec.ofNat 64 j) = (addr a.epoch).extractLsb' (8 * j) 8 := fun j hj => by
    rw [hMem9_eq, hSp9, ← hSp1, hs6_def]; dsimp only
    rw [store64Mem_outside _ _ _ (by rw [hSp5, ← hSp1]; exact (hSlot 24 (by omega)).1.noWrap) _
      (by rw [hSp5, ← hSp1]; exact hDisj 24 16 (by omega) (by omega) (Or.inr (by omega)) j hj)]
    rw [hs5_def]; dsimp only; rw [hSp4, ← hSp1, hS4_a2]
    exact ExecTrace.store64Mem_byte s4.mem (s1.reg 2#5 + 16#64) (addr a.epoch) (hSlot 16 (by omega)).1.noWrap j hj
  have hMem9_bal : ∀ j < 8, s9.mem (s9.reg 2#5 + 8#64 + BitVec.ofNat 64 j) = (addr a.balance).extractLsb' (8 * j) 8 := fun j hj => by
    rw [hMem9_eq, hSp9, ← hSp1, hs6_def]; dsimp only
    rw [store64Mem_outside _ _ _ (by rw [hSp5, ← hSp1]; exact (hSlot 24 (by omega)).1.noWrap) _
      (by rw [hSp5, ← hSp1]; exact hDisj 24 8 (by omega) (by omega) (Or.inr (by omega)) j hj)]
    rw [hs5_def]; dsimp only
    rw [store64Mem_outside _ _ _ (by rw [hSp4, ← hSp1]; exact (hSlot 16 (by omega)).1.noWrap) _
      (by rw [hSp4, ← hSp1]; exact hDisj 16 8 (by omega) (by omega) (Or.inr (by omega)) j hj)]
    rw [hs4_def]; dsimp only; rw [hSp3, ← hSp1, hS3_a1]
    exact ExecTrace.store64Mem_byte s3.mem (s1.reg 2#5 + 8#64) (addr a.balance) (hSlot 8 (by omega)).1.noWrap j hj
  have hMem9_val : ∀ j < 8, s9.mem (s9.reg 2#5 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8 := fun j hj => by
    rw [hMem9_eq, hSp9, ← hSp1, hs6_def]; dsimp only
    rw [store64Mem_outside _ _ _ (by rw [hSp5, ← hSp1]; exact (hSlot 24 (by omega)).1.noWrap) _
      (by rw [hSp5, ← hSp1]; simpa only [BitVec.add_zero] using hDisj 24 0 (by omega) (by omega) (Or.inr (by omega)) j hj)]
    rw [hs5_def]; dsimp only
    rw [store64Mem_outside _ _ _ (by rw [hSp4, ← hSp1]; exact (hSlot 16 (by omega)).1.noWrap) _
      (by rw [hSp4, ← hSp1]; simpa only [BitVec.add_zero] using hDisj 16 0 (by omega) (by omega) (Or.inr (by omega)) j hj)]
    rw [hs4_def]; dsimp only
    rw [store64Mem_outside _ _ _ (by rw [hSp3, ← hSp1]; exact (hSlot 8 (by omega)).1.noWrap) _
      (by rw [hSp3, ← hSp1]; simpa only [BitVec.add_zero] using hDisj 8 0 (by omega) (by omega) (Or.inr (by omega)) j hj)]
    rw [hs3_def]; dsimp only; rw [hSp2, ← hSp1, hS2_a0]
    exact ExecTrace.store64Mem_byte s2.mem (s1.reg 2#5) (addr a.validator)
      (by simpa only [BitVec.add_zero] using (hSlot 0 (by omega)).1.noWrap) j hj
  have hMem9_ra : ∀ j < 8, s9.mem (s9.reg 2#5 + 48#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := fun j hj => by
    rw [hMem9_eq, hSp9, ← hSp1, hs6_def]; dsimp only
    rw [store64Mem_outside _ _ _ (by rw [hSp5, ← hSp1]; exact (hSlot 24 (by omega)).1.noWrap) _
      (by rw [hSp5, ← hSp1]; exact hDisj 24 48 (by omega) (by omega) (Or.inl (by omega)) j hj)]
    rw [hs5_def]; dsimp only
    rw [store64Mem_outside _ _ _ (by rw [hSp4, ← hSp1]; exact (hSlot 16 (by omega)).1.noWrap) _
      (by rw [hSp4, ← hSp1]; exact hDisj 16 48 (by omega) (by omega) (Or.inl (by omega)) j hj)]
    rw [hs4_def]; dsimp only
    rw [store64Mem_outside _ _ _ (by rw [hSp3, ← hSp1]; exact (hSlot 8 (by omega)).1.noWrap) _
      (by rw [hSp3, ← hSp1]; exact hDisj 8 48 (by omega) (by omega) (Or.inl (by omega)) j hj)]
    rw [hs3_def]; dsimp only
    rw [store64Mem_outside _ _ _ (by rw [hSp2, ← hSp1]; simpa only [BitVec.add_zero] using (hSlot 0 (by omega)).1.noWrap) _
      (by rw [hSp2, ← hSp1]; simpa only [BitVec.add_zero] using hDisj 0 48 (by omega) (by omega) (Or.inl (by omega)) j hj)]
    rw [hs2_def]; dsimp only; rw [hS1_ra]
    exact ExecTrace.store64Mem_byte s1.mem (s1.reg 2#5 + 48#64) (e.cpu.reg 1#5) (hSlot 48 (by omega)).1.noWrap j hj
  have hPres9 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s9.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    rcases (by simpa [lp64dPreservedRegs] using hr :
      r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
      r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne2
    all_goals
      rw [hs9_def, ExecTrace.cpu_with_pc_reg, cpuPut_reg]
      simp (config := {decide := true}) only [↓reduceIte]
      rw [hs8_def, cpuPut_reg, cpuAdvance_reg]
      simp (config := {decide := true}) only [↓reduceIte]
      rw [hs7_def, cpuPut_reg, cpuAdvance_reg]
      simp (config := {decide := true}) only [↓reduceIte]
      rw [hs6_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
        hs5_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
        hs4_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
        hs3_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
        hs2_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg,
        hs1_def, cpuPut_reg, cpuAdvance_reg]
      simp (config := {decide := true}) only [↓reduceIte]
  let evsPre : List Event :=
    [mkEvent e.cpu i00, mkEvent s1 i01, mkEvent s2 i02, mkEvent s3 i03, mkEvent s4 i04,
     mkEvent s5 i05, mkEvent s6 i06, mkEvent s7 (i07 hi), mkEvent s8 (i08 lo)]
  have hLift : ∀ fSail fCpu evsTail, SailDWalk e.canRead 1 m9 s9 fSail fCpu evsTail →
      SailDWalk e.canRead 0 e.sail e.cpu fSail fCpu (evsPre ++ evsTail) := by
    intro fSail fCpu evsTail hw9
    apply SailDWalk.step (by rfl) (by rfl) hs0 rfl hA1
    apply SailDWalk.step (by rfl) (by rfl) hs1 rfl hA2
    apply SailDWalk.step (by rfl) (by rfl) hs2 rfl hA3
    apply SailDWalk.step (by rfl) (by rfl) hs3 rfl hA4
    apply SailDWalk.step (by rfl) (by rfl) hs4 rfl hA5
    apply SailDWalk.step (by rfl) (by rfl) hs5 rfl hA6
    apply SailDWalk.step (by rfl) (by rfl) hs6 rfl hA7
    apply SailDWalk.step (by rfl) (by rfl) hs7 rfl hA8
    exact SailDWalk.call (by rfl) hs8 rfl hA9 hw9
  have hReadsPre : (evsPre.flatMap Event.accesses).filter (fun da => !da.write) = [] := by
    dsimp only [evsPre]
    simp [mkEvent, dataAccessesAt, ExecTrace.dataAccessesAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt]
  have hWritesPre : (evsPre.flatMap Event.accesses).filter (fun da => da.write) =
      [{ write := true, address := e.cpu.reg 2#5 - 16#64, bytes := 8 },
       { write := true, address := e.cpu.reg 2#5 - 64#64, bytes := 8 },
       { write := true, address := e.cpu.reg 2#5 - 56#64, bytes := 8 },
       { write := true, address := e.cpu.reg 2#5 - 48#64, bytes := 8 },
       { write := true, address := e.cpu.reg 2#5 - 40#64, bytes := 8 }] := by
    have hmk0 : mkEvent e.cpu i00 = ⟨e.cpu.pc, e.cpu.reg 2#5, [], none⟩ := rfl
    have hmk1 : mkEvent s1 i01 = ⟨s1.pc, s1.reg 2#5, [⟨true, s1.reg 2#5 + 48#64, 8⟩], none⟩ := rfl
    have hmk2 : mkEvent s2 i02 = ⟨s2.pc, s2.reg 2#5, [⟨true, s2.reg 2#5, 8⟩], none⟩ := rfl
    have hmk3 : mkEvent s3 i03 = ⟨s3.pc, s3.reg 2#5, [⟨true, s3.reg 2#5 + 8#64, 8⟩], none⟩ := rfl
    have hmk4 : mkEvent s4 i04 = ⟨s4.pc, s4.reg 2#5, [⟨true, s4.reg 2#5 + 16#64, 8⟩], none⟩ := rfl
    have hmk5 : mkEvent s5 i05 = ⟨s5.pc, s5.reg 2#5, [⟨true, s5.reg 2#5 + 24#64, 8⟩], none⟩ := rfl
    have hmk6 : mkEvent s6 i06 = ⟨s6.pc, s6.reg 2#5, [], none⟩ := rfl
    have hmk7 : mkEvent s7 (i07 hi) = ⟨s7.pc, s7.reg 2#5, [], none⟩ := rfl
    have hmk8 : mkEvent s8 (i08 lo) = ⟨s8.pc, s8.reg 2#5, [], some (Sail.BitVec.update (s8.reg 1#5 + lo.signExtend 64) 0 0#1)⟩ := rfl
    dsimp only [evsPre]
    rw [hmk0, hmk1, hmk2, hmk3, hmk4, hmk5, hmk6, hmk7, hmk8]
    simp (config := {decide := true}) [hSp1, hSp2, hSp3, hSp4, hSp5,
      sub64_add48, sub64_add8, sub64_add16, sub64_add24]
  have hCallsPre : evsPre.filterMap (fun ev => ev.target.map e.calleeName) = [e.calleeName calleeBase] := by
    dsimp only [evsPre]
    simp only [mkEvent, targetAt, ExecTrace.targetAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt,
      List.filterMap_cons, List.filterMap_nil, Option.map_none, Option.map_some]
    rw [hMask8]
  have hLowPre : ∀ ev ∈ evsPre, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 64 := by
    have hsub64 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 64#64)).toNat = 64 := by
      have hle : e.cpu.reg 2#5 - 64#64 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_sub_of_le h64le]; omega)
      rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_sub_of_le h64le, show (64#64 : BitVec 64).toNat = 64 from rfl]; omega
    intro ev hev
    dsimp only [evsPre] at hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [mkEvent]
    · simp [mkEvent, hSp1, hsub64]
    · simp [mkEvent, hSp2, hsub64]
    · simp [mkEvent, hSp3, hsub64]
    · simp [mkEvent, hSp4, hsub64]
    · simp [mkEvent, hSp5, hsub64]
    · simp [mkEvent, hSp6, hsub64]
    · simp [mkEvent, hSp7, hsub64]
    · simp [mkEvent, hSp8, hsub64]
  exact ⟨m9, s9, evsPre, rfl, hB9, hA9, hPc9, hRa9, hSp9, hA0_9, hA1_9,
    hMem9_val, hMem9_bal, hMem9_ep, hMem9_out, hMem9_ra, hCode9, hOutside9, hPres9,
    hLift, hReadsPre, hWritesPre, hCallsPre, hLowPre⟩

/-! ## Caller Tail (`i09..i25`) -/

set_option maxHeartbeats 500000 in
private theorem preserved_ne {r k : Nat} (hr : r ∈ lp64dPreservedRegs) (hk : k ∉ lp64dPreservedRegs)
    (hk32 : k < 32 := by decide) :
    BitVec.ofNat 5 r ≠ BitVec.ofNat 5 k := by
  intro h; apply hk
  have h1 : (BitVec.ofNat 5 r).toNat = (BitVec.ofNat 5 k).toNat := congrArg BitVec.toNat h
  have hr32 : r < 32 := by clear h1 h hk hk32; revert hr; revert r; decide
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr32, Nat.mod_eq_of_lt hk32] at h1
  rwa [← h1]

private theorem preserved_ne_two {r : Nat} (hr : r ∈ lp64dPreservedRegs) (hr2 : r ≠ 2) :
    BitVec.ofNat 5 r ≠ 2#5 := by
  intro h; apply hr2
  have h1 : (BitVec.ofNat 5 r).toNat = (2#5 : BitVec 5).toNat := congrArg BitVec.toNat h
  have hr32 : r < 32 := by clear h1 h hr2; revert hr; revert r; decide
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr32] at h1
  exact h1

private theorem eval_from_56 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi : BitVec 20) (lo : BitVec 12) (sFc : CPU)
    (hText : e.textBytes = bytes0.size)
    (_hCR : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hBaseWin : RAMWindow e.base 68) (hBase4 : e.base.toNat % 4 = 0)
    (hImg : ∀ p, Within e.base.toNat 68 p → e.canRead p 1 = true)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (_hEnt : spec.entry m a)
    (hCode : ∀ i < 68, sFc.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hOutsideStk : ∀ p, ¬stack e p → sFc.mem p = m p)
    (hSp : sFc.reg 2#5 = e.cpu.reg 2#5 - 64#64)
    (hMem_ra : ∀ j < 8, sFc.mem (sFc.reg 2#5 + 48#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8)
    (hPres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → sFc.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hSpRange : 0x80000000 + 64 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (hSp_nat : (sFc.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 64)
    (hsub64_le : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 64#64)).toNat ≤ 64)
    (hfit_out : Fits a.out 8)
    (hOutWin : RAMWindow (addr a.out) 8)
    (hOutAlign : (addr a.out).toNat % 8 = 0)
    (hSlotStack48 : RAMWindow (sFc.reg 2#5 + BitVec.ofNat 64 48) 8 ∧
      (sFc.reg 2#5 + BitVec.ofNat 64 48).toNat % 8 = 0 ∧
      canReadSpan e.canRead (sFc.reg 2#5 + BitVec.ofNat 64 48) 8 = true)
    (_hSlotMem_ra : read64Mem sFc.mem (sFc.reg 2#5 + 48#64) = e.cpu.reg 1#5)
    (m56 : SailMachine) (s56 : CPU)
    (hB56 : ScalarBoard m56) (hA56 : StateAgrees e.canRead m56 s56)
    (hPc56 : s56.pc = e.base + BitVec.ofNat 64 56)
    (hSp56 : s56.reg 2#5 = e.cpu.reg 2#5 - 64#64)
    (hA3_56 : s56.reg 13#5 = addr a.out)
    (hT0_56 : s56.reg 5#5 = (if isFullyWithdrawableBool m a then 1#64 else 0#64))
    (hMem56 : s56.mem = sFc.mem)
    (hPres56 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s56.reg (BitVec.ofNat 5 r) = sFc.reg (BitVec.ofNat 5 r)) :
    ∃ (fSail : SailMachine) (fCpu : CPU) (evs56 : List Event),
      SailDWalk e.canRead 0 m56 s56 fSail fCpu evs56 ∧
      evs56.length = 5 ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      fCpu.reg 10#5 = (Status.OK : Addr) ∧
      HoldsU64 fCpu.mem a.out (if isFullyWithdrawableBool m a then 1 else 0) ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → fCpu.mem p = m p) ∧
      (evs56.flatMap Event.accesses).filter (fun da => !da.write) =
        [{ write := false, address := e.cpu.reg 2#5 - 16#64, bytes := 8 }] ∧
      (evs56.flatMap Event.accesses).filter (fun da => da.write) =
        [{ write := true, address := addr a.out, bytes := 8 }] ∧
      evs56.filterMap (fun ev => ev.target.map e.calleeName) = [] ∧
      (∀ ev ∈ evs56, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 64) := by

  -- Step 21: i21 (sd t0, 0(a3))
  obtain ⟨m57, hst21, hB57, hA57⟩ :=
    step_i21 m56 s56 e.base hi lo hB56 hA56 hBaseWin hBase4 hImg
      (fun i hi_ => by rw [hMem56]; exact hCode i hi_) hPc56
      (by rw [hA3_56]; exact hOutWin) (by rw [hA3_56]; exact hOutAlign)
  let s57 := cpuStep s56 i21
  have hs57_sp : s57.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change ({ cpuAdvance s56 4 with mem := _ }).reg 2#5 = _
    rw [ExecTrace.cpu_with_mem_reg, cpuAdvance_reg]; exact hSp56
  have hs57_pc : s57.pc = e.base + BitVec.ofNat 64 60 := by
    change (cpuAdvance s56 4).pc = _; rw [cpuAdvance_pc, hPc56, BitVec.add_assoc]; rfl
  have hs57_mem : s57.mem = store64Mem sFc.mem (addr a.out) (if isFullyWithdrawableBool m a then 1#64 else 0#64) := by
    change store64Mem s56.mem (s56.reg 13#5) (s56.reg 5#5) = _; rw [hMem56, hA3_56, hT0_56]
  have hNotImgOut : ∀ i < 68, ¬Within (addr a.out).toNat 8 (e.base + BitVec.ofNat 64 i) := fun i hi_ hw => by
    refine (hadmBase.dataApart (e.base + BitVec.ofNat 64 i) ?_) ?_
    · dsimp only [spec, IsFullyWithdrawableValidator.spec, writable]; change Within a.out 8 _
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out; omega)] at hw; exact hw
    · unfold image Within; rw [hText]; have hsz : bytes0.size = 68 := rfl; have := hBaseWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hs57_code : ∀ i < 68, s57.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi_ => by
    rw [hs57_mem, store64Mem_outside _ _ _ hOutWin.noWrap _ (hNotImgOut i hi_)]; exact hCode i hi_
  -- Step 22: i22 (c.li a0, 0)
  obtain ⟨m58, hst22, hB58, hA58⟩ :=
    step_i22 m57 s57 e.base hi lo hB57 hA57 hBaseWin hBase4 hImg hs57_code hs57_pc
  let s58 := cpuStep s57 i22
  have hs58_sp : s58.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s57 2) 10#5 _).reg 2#5 = _
    rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs57_sp
  have hs58_pc : s58.pc = e.base + BitVec.ofNat 64 62 := by
    change (cpuAdvance s57 2).pc = _; rw [cpuAdvance_pc, hs57_pc, BitVec.add_assoc]; rfl
  have hs58_a0 : s58.reg 10#5 = (Status.OK : Addr) := by
    change (cpuPut (cpuAdvance s57 2) 10#5 0#64).reg 10#5 = _; rw [cpuPut_reg]; rfl
  have hs58_mem : s58.mem = s57.mem := by
    change (cpuPut (cpuAdvance s57 2) 10#5 _).mem = _; rw [cpuPut_mem, cpuAdvance_mem]
  -- Step 23: i23 (c.ldsp ra, 48(sp))
  have hNotOutRa : ∀ j < 8, ¬Within (addr a.out).toNat 8 (sFc.reg 2#5 + 48#64 + BitVec.ofNat 64 j) := fun j hj hw => by
    refine (hadmBase.stackApart (sFc.reg 2#5 + 48#64 + BitVec.ofNat 64 j) ?_).2.2 ?_
    · unfold stack; have hsb := hadmBase.stackBound; simp only [spec, IsFullyWithdrawableValidator.spec] at hsb
      have hjn : (sFc.reg 2#5 + 48#64 + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 64 + 48 + j := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, hSp_nat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
      rw [hr2, hsb, hjn]; cases isElectraOrLater a.fork
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega
    · change Within a.out 8 _; unfold Within at hw ⊢
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out; omega)] at hw; exact hw
  have hs58_code : ∀ i < 68, s58.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i := fun i hi_ => by
    rw [hs58_mem]; exact hs57_code i hi_
  obtain ⟨m59, hst23, hB59, hA59⟩ :=
    step_ldsp_gen m58 s58 e.base 62 (by decide) (by decide) 0x70c2#16 i23 1#5 48#12
      (dec_i23 m58 hB58) (by rw [hs58_pc, read16_linked s58 e.base hi lo 62 (by decide) hs58_code]; simp [linkedByte]; decide)
      (by decide) rfl (by simp [cpuStep, show (48#12 : BitVec 12).signExtend 64 = 48#64 from rfl])
      hB58 hA58 hBaseWin hBase4 hImg hs58_pc
      (by rw [show (48#12 : BitVec 12).signExtend 64 = 48#64 from rfl, hs58_sp, ← hSp]; exact hSlotStack48.1)
      (by rw [show (48#12 : BitVec 12).signExtend 64 = 48#64 from rfl, hs58_sp, ← hSp]; exact hSlotStack48.2.1)
      (by rw [show (48#12 : BitVec 12).signExtend 64 = 48#64 from rfl, hs58_sp, ← hSp]; exact hSlotStack48.2.2)
  let s59 := cpuStep s58 i23
  have hs59_sp : s59.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s58 2) 1#5 _).reg 2#5 = _
    rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs58_sp
  have hs59_pc : s59.pc = e.base + BitVec.ofNat 64 64 := by
    change (cpuAdvance s58 2).pc = _; rw [cpuAdvance_pc, hs58_pc, BitVec.add_assoc]; rfl
  have hs59_mem : s59.mem = s57.mem := by
    change (cpuPut (cpuAdvance s58 2) 1#5 _).mem = _; rw [cpuPut_mem, cpuAdvance_mem]; exact hs58_mem
  have hs59_ra : s59.reg 1#5 = e.cpu.reg 1#5 := by
    change (cpuPut (cpuAdvance s58 2) 1#5 _).reg 1#5 = _; rw [cpuPut_reg]; simp only [↓reduceIte]
    rw [hs58_mem, hs57_mem, hs58_sp, ← hSp]
    apply ExecTrace.read64Mem_of_bytes; intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show sFc.reg 2#5 + BitVec.ofNat 64 (48 + j) = sFc.reg 2#5 + 48#64 + BitVec.ofNat 64 j by
        rw [BitVec.ofNat_add, BitVec.add_assoc],
      store64Mem_outside _ _ _ hOutWin.noWrap _ (hNotOutRa j hj)]
    exact hMem_ra j hj
  have hs59_a0 : s59.reg 10#5 = (Status.OK : Addr) := by
    change (cpuPut (cpuAdvance s58 2) 1#5 _).reg 10#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs58_a0
  -- Step 24: i24 (c.addi16sp +64)
  have hImm4 : (((4#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64 : BitVec 64) = 64#64 := by decide
  obtain ⟨m60, hst24, hB60, hA60⟩ :=
    step_i24 m59 s59 e.base hi lo hB59 hA59 hBaseWin hBase4 hImg
      (fun i hi_ => by rw [hs59_mem]; exact hs57_code i hi_) hs59_pc
  let s60 := cpuStep s59 i24
  have hs60_pc : s60.pc = e.base + BitVec.ofNat 64 66 := by
    change (cpuAdvance s59 2).pc = _; rw [cpuAdvance_pc, hs59_pc, BitVec.add_assoc]; rfl
  have hs60_sp : s60.reg 2#5 = e.cpu.reg 2#5 := by
    change (cpuPut (cpuAdvance s59 2) 2#5 _).reg 2#5 = _; rw [cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hs59_sp, hImm4, sub64_add64]
  have hs60_ra : s60.reg 1#5 = e.cpu.reg 1#5 := by
    change (cpuPut (cpuAdvance s59 2) 2#5 _).reg 1#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs59_ra
  have hs60_a0 : s60.reg 10#5 = (Status.OK : Addr) := by
    change (cpuPut (cpuAdvance s59 2) 2#5 _).reg 10#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs59_a0
  have hs60_mem : s60.mem = s57.mem := by
    change (cpuPut (cpuAdvance s59 2) 2#5 _).mem = _; rw [cpuPut_mem, cpuAdvance_mem]; exact hs59_mem
  -- Step 25: i25 (c.jr ra)
  have hRaEven60 : (s60.reg 1#5).toNat % 2 = 0 := by rw [hs60_ra]; exact hadmBase.raEven
  obtain ⟨fSail, hst25, _hBF, hAF⟩ :=
    step_i25 m60 s60 e.base hi lo hB60 hA60 hBaseWin hBase4 hImg
      (fun i hi_ => by rw [hs60_mem]; exact hs57_code i hi_) hs60_pc hRaEven60
  let fCpu := cpuStep s60 i25
  have hf_pc : fCpu.pc = e.cpu.reg 1#5 := by
    change s60.reg 1#5 = _; exact hs60_ra
  have hf_mem : fCpu.mem = s57.mem := by
    change ({ s60 with pc := _ }).mem = _; exact hs60_mem
  have hf_a0 : fCpu.reg 10#5 = (Status.OK : Addr) := by
    change ({ s60 with pc := _ }).reg 10#5 = _; rw [ExecTrace.cpu_with_pc_reg]; exact hs60_a0
  have hf_pres : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    by_cases hr2 : r = 2
    · subst hr2; change ({ s60 with pc := _ }).reg 2#5 = _; rw [ExecTrace.cpu_with_pc_reg]; exact hs60_sp
    · have h1 := hPres56 r hr hr2
      have h2 := hPres r hr hr2
      have hne2 : BitVec.ofNat 5 r ≠ 2#5 := preserved_ne_two hr hr2
      have hne1 : BitVec.ofNat 5 r ≠ 1#5 := preserved_ne hr (by decide)
      have hne10 : BitVec.ofNat 5 r ≠ 10#5 := preserved_ne hr (by decide)
      calc fCpu.reg (BitVec.ofNat 5 r)
          = s60.reg (BitVec.ofNat 5 r) := by change ({ s60 with pc := _ }).reg _ = _; rw [ExecTrace.cpu_with_pc_reg]
        _ = s59.reg (BitVec.ofNat 5 r) := reg_of_cpuPut_ne s59 2 2#5 _ r hr hne2
        _ = s58.reg (BitVec.ofNat 5 r) := reg_of_cpuPut_ne s58 2 1#5 _ r hr hne1
        _ = s57.reg (BitVec.ofNat 5 r) := reg_of_cpuPut_ne s57 2 10#5 _ r hr hne10
        _ = s56.reg (BitVec.ofNat 5 r) := by
            change ({ cpuAdvance s56 4 with mem := _ }).reg _ = _
            rw [ExecTrace.cpu_with_mem_reg, cpuAdvance_reg]
        _ = e.cpu.reg (BitVec.ofNat 5 r) := h1.trans h2
  have hf_out : HoldsU64 fCpu.mem a.out (if isFullyWithdrawableBool m a then 1 else 0) := by
    refine ⟨by cases isFullyWithdrawableBool m a <;> decide, ?_⟩
    dsimp only [u64At, readLE, byteAt]
    rw [hf_mem, hs57_mem]
    have hb (j : Nat) (hj : j < 8) :
        store64Mem sFc.mem (addr a.out) (if isFullyWithdrawableBool m a then 1#64 else 0#64) (addr (a.out + j)) =
          (if isFullyWithdrawableBool m a then 1#64 else 0#64).extractLsb' (8 * j) 8 := by
      have ha : addr (a.out + j) = addr a.out + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq; unfold Fits at hfit_out
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a.out + j < 2 ^ 64)]
      rw [ha]; exact ExecTrace.store64Mem_byte sFc.mem (addr a.out) _ hOutWin.noWrap j hj
    have h0 := by simpa using hb 0 (by omega)
    rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
      hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
    cases isFullyWithdrawableBool m a <;> decide
  have hf_unch : ∀ p, ¬Within a.out 8 p → ¬stack e p → fCpu.mem p = m p := by
    intro p hnw hnst
    rw [hf_mem, hs57_mem]
    have hnw' : ¬Within (addr a.out).toNat 8 p := fun hw => hnw (by
      unfold Within at hw ⊢; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out; omega)] at hw; exact hw)
    rw [store64Mem_outside _ _ _ hOutWin.noWrap p hnw']
    exact hOutsideStk p hnst
  let evs56 : List Event :=
    [mkEvent s56 i21, mkEvent s57 i22, mkEvent s58 i23, mkEvent s59 i24, mkEvent s60 i25]
  have hw56 : SailDWalk e.canRead 0 m56 s56 fSail fCpu evs56 := by
    apply SailDWalk.step (by rfl) (by rfl) hst21 rfl hA57
    apply SailDWalk.step (by rfl) (by rfl) hst22 rfl hA58
    apply SailDWalk.step (by rfl) (by rfl) hst23 rfl hA59
    apply SailDWalk.step (by rfl) (by rfl) hst24 rfl hA60
    exact SailDWalk.done (by rfl) hst25 rfl hAF
  refine ⟨fSail, fCpu, evs56, hw56, rfl, hf_pc, hf_pres, hf_a0, hf_out, hf_unch, ?_, ?_, ?_, ?_⟩
  · dsimp only [evs56]
    simp only [mkEvent, dataAccessesAt, ExecTrace.dataAccessesAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hs58_sp, sub64_add48]; rfl
  · dsimp only [evs56]
    simp only [mkEvent, dataAccessesAt, ExecTrace.dataAccessesAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hA3_56]; rfl
  · dsimp only [evs56]
    simp [mkEvent, targetAt, ExecTrace.targetAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]
  · intro ev hev; dsimp only [evs56] at hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    · dsimp only [mkEvent]; rw [hSp56]; exact hsub64_le
    · dsimp only [mkEvent]; rw [hs57_sp]; exact hsub64_le
    · dsimp only [mkEvent]; rw [hs58_sp]; exact hsub64_le
    · dsimp only [mkEvent]; rw [hs59_sp]; exact hsub64_le
    · simp [mkEvent, hs60_sp]

set_option maxHeartbeats 500000 in
private theorem eval_from_46 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi : BitVec 20) (lo : BitVec 12) (sFc : CPU)
    (hText : e.textBytes = bytes0.size)
    (hCR : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hBaseWin : RAMWindow e.base 68) (hBase4 : e.base.toNat % 4 = 0)
    (hImg : ∀ p, Within e.base.toNat 68 p → e.canRead p 1 = true)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (hCode : ∀ i < 68, sFc.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hOutsideStk : ∀ p, ¬stack e p → sFc.mem p = m p)
    (hSp : sFc.reg 2#5 = e.cpu.reg 2#5 - 64#64)
    (hMem_ra : ∀ j < 8, sFc.mem (sFc.reg 2#5 + 48#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8)
    (hPres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → sFc.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hSpRange : 0x80000000 + 64 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (hSp_nat : (sFc.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 64)
    (hsub64_le : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 64#64)).toNat ≤ 64)
    (hfit_out : Fits a.out 8)
    (hBalWin : RAMWindow (addr a.balance) 8)
    (hBalAlign : (addr a.balance).toNat % 8 = 0)
    (hBalPerm : ∀ j < 8, e.canRead (addr a.balance + BitVec.ofNat 64 j) 1 = true)
    (hReadBal : read64Mem sFc.mem (addr a.balance) = BitVec.ofNat 64 (u64At m a.balance))
    (hOutWin : RAMWindow (addr a.out) 8)
    (hOutAlign : (addr a.out).toNat % 8 = 0)
    (hSlotStack48 : RAMWindow (sFc.reg 2#5 + BitVec.ofNat 64 48) 8 ∧
      (sFc.reg 2#5 + BitVec.ofNat 64 48).toNat % 8 = 0 ∧
      canReadSpan e.canRead (sFc.reg 2#5 + BitVec.ofNat 64 48) 8 = true)
    (hSlotMem_ra : read64Mem sFc.mem (sFc.reg 2#5 + 48#64) = e.cpu.reg 1#5)
    (m46 : SailMachine) (s46 : CPU)
    (hB46 : ScalarBoard m46) (hA46 : StateAgrees e.canRead m46 s46)
    (hPc46 : s46.pc = e.base + BitVec.ofNat 64 46)
    (hSp46 : s46.reg 2#5 = e.cpu.reg 2#5 - 64#64)
    (hA1_46 : s46.reg 11#5 = addr a.balance)
    (hA3_46 : s46.reg 13#5 = addr a.out)
    (hT0_46 : s46.reg 5#5 = (if credBool m a && decide (u64At m (a.validator + 120) ≤ u64At m a.epoch) then 1#64 else 0#64))
    (hMem46 : s46.mem = sFc.mem)
    (hPres46 : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s46.reg (BitVec.ofNat 5 r) = sFc.reg (BitVec.ofNat 5 r)) :
    ∃ (fSail : SailMachine) (fCpu : CPU) (evs46 : List Event),
      SailDWalk e.canRead 0 m46 s46 fSail fCpu evs46 ∧
      evs46.length = 7 + (if 0 < u64At m a.balance then 0 else 1) ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      fCpu.reg 10#5 = (Status.OK : Addr) ∧
      HoldsU64 fCpu.mem a.out (if isFullyWithdrawableBool m a then 1 else 0) ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → fCpu.mem p = m p) ∧
      (evs46.flatMap Event.accesses).filter (fun da => !da.write) =
        [{ write := false, address := addr a.balance, bytes := 8 },
         { write := false, address := e.cpu.reg 2#5 - 16#64, bytes := 8 }] ∧
      (evs46.flatMap Event.accesses).filter (fun da => da.write) =
        [{ write := true, address := addr a.out, bytes := 8 }] ∧
      evs46.filterMap (fun ev => ev.target.map e.calleeName) = [] ∧
      (∀ ev ∈ evs46, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 64) := by


  -- Now step i18 (ld t1, 0(a1)) and i19 (bne t1, x0, +6) and optional i20 (c.li t0, 0) from s46
  have ha0_12_bal : s46.reg 11#5 + (0x000#12 : BitVec 12).signExtend 64 = s46.reg 11#5 := by
    rw [show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m47, hst18, hB47, hA47⟩ :=
    step_load8_gen m46 s46 e.base 46 (by decide) (by decide) 0x0005b303#32 i18 11#5 6#5 0x000#12
      rfl (dec_i18 m46 hB46)
      (by rw [hPc46, read32_linked s46 e.base hi lo 46 (by decide) (fun i hi_ => by rw [hMem46]; exact hCode i hi_)]; simp [linkedByte]; decide)
      (by rw [hPc46, read16_linked s46 e.base hi lo 46 (by decide) (fun i hi_ => by rw [hMem46]; exact hCode i hi_)]; simp [linkedByte]; decide)
      (by simp [cpuStep])
      hB46 hA46 hBaseWin hBase4 hImg hPc46
      (by rw [ha0_12_bal, hA1_46]; exact hBalWin)
      (by rw [ha0_12_bal, hA1_46]; exact hBalAlign)
      (by rw [ha0_12_bal, hA1_46]; exact ExecTrace.canReadSpan_of hBalPerm)
  let s47 := cpuStep s46 i18
  have hs47_mem : s47.mem = sFc.mem := by
    change (cpuPut (cpuAdvance s46 4) 6#5 _).mem = _; rw [cpuPut_mem, cpuAdvance_mem]; exact hMem46
  have hs47_sp : s47.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s46 4) 6#5 _).reg 2#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp46
  have hs47_pc : s47.pc = e.base + BitVec.ofNat 64 50 := by
    change (cpuAdvance s46 4).pc = _; rw [cpuAdvance_pc, hPc46, BitVec.add_assoc]; rfl
  have hs47_a3 : s47.reg 13#5 = addr a.out := by
    change (cpuPut (cpuAdvance s46 4) 6#5 _).reg 13#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA3_46
  have hs47_t0 : s47.reg 5#5 = (if credBool m a && decide (u64At m (a.validator + 120) ≤ u64At m a.epoch) then 1#64 else 0#64) := by
    change (cpuPut (cpuAdvance s46 4) 6#5 _).reg 5#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hT0_46
  have hs47_t1 : s47.reg 6#5 = BitVec.ofNat 64 (u64At m a.balance) := by
    change (cpuPut (cpuAdvance s46 4) 6#5 _).reg 6#5 = _; rw [cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hMem46, hA1_46]; exact hReadBal
  obtain ⟨m48, hst19, hB48, hA48⟩ :=
    step_i19 m47 s47 e.base hi lo hB47 hA47 hBaseWin hBase4 hImg (fun i hi_ => by rw [hs47_mem]; exact hCode i hi_) hs47_pc
  let s48 := cpuStep s47 i19
  have hs48_mem : s48.mem = sFc.mem := by
    change ({ s47 with pc := _ }).mem = _; exact hs47_mem
  have hs48_sp : s48.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change ({ s47 with pc := _ }).reg 2#5 = _; rw [ExecTrace.cpu_with_pc_reg]; exact hs47_sp
  have hs48_a3 : s48.reg 13#5 = addr a.out := by
    change ({ s47 with pc := _ }).reg 13#5 = _; rw [ExecTrace.cpu_with_pc_reg]; exact hs47_a3
  have hs48_pres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s48.reg (BitVec.ofNat 5 r) = sFc.reg (BitVec.ofNat 5 r) := by
    intro r hr hr2
    have h1 := hPres46 r hr hr2
    rcases (by simpa [lp64dPreservedRegs] using hr :
      r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨
      r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hr2
    all_goals
      change ({ s47 with pc := _ }).reg (BitVec.ofNat 5 _) = _
      rw [ExecTrace.cpu_with_pc_reg]
      change (cpuPut (cpuAdvance s46 4) 6#5 _).reg (BitVec.ofNat 5 _) = _
      rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h1
  have hBal_nz_iff : (s47.reg 6#5 ≠ 0#64) ↔ (0 < u64At m a.balance) := by
    rw [hs47_t1]
    constructor
    · intro hne
      apply Classical.byContradiction
      intro hle
      have h0 : u64At m a.balance = 0 := by omega
      apply hne; rw [h0]
    · intro hpos heq
      have hnat := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (IsFullyWithdrawableValidator.u64At_lt m a.balance)] at hnat
      exact Nat.ne_of_gt hpos hnat
  by_cases hBal : 0 < u64At m a.balance
  · have hne : s47.reg 6#5 ≠ 0#64 := hBal_nz_iff.mpr hBal
    have hs48_pc : s48.pc = e.base + BitVec.ofNat 64 56 := by
      change (if s47.reg 6#5 ≠ 0#64 then s47.pc + (6#13 : BitVec 13).signExtend 64 else (cpuAdvance s47 4).pc) = _
      rw [ite_eq_left hne, hs47_pc, BitVec.add_assoc,
        show BitVec.ofNat 64 50 + (6#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 56 from by decide]
    have hs48_t0 : s48.reg 5#5 = if isFullyWithdrawableBool m a then 1#64 else 0#64 := by
      change ({ s47 with pc := _ }).reg 5#5 = _
      rw [ExecTrace.cpu_with_pc_reg, hs47_t0, isFullyWithdrawableBool_eq, show decide (0 < u64At m a.balance) = true from decide_eq_true hBal]
      cases credBool m a <;> cases decide (u64At m (a.validator + 120) ≤ u64At m a.epoch) <;> simp
    obtain ⟨fSail, fCpu, evs56, hw56, hLen56, hf_pc, hf_pres, hf_a0, hf_out, hf_unch,
        hR56, hW56, hC56, hSp56_⟩ :=
      eval_from_56 e m a hi lo sFc hText hCR hBaseWin hBase4 hImg hadmBase hEnt hCode hOutsideStk hSp hMem_ra hPres hSpRange hSp_nat hsub64_le hfit_out hOutWin hOutAlign hSlotStack48 hSlotMem_ra m48 s48 hB48 hA48 hs48_pc hs48_sp hs48_a3 hs48_t0 hs48_mem hs48_pres
    refine ⟨fSail, fCpu, mkEvent s46 i18 :: mkEvent s47 i19 :: evs56, ?_, ?_, hf_pc, hf_pres, hf_a0, hf_out, hf_unch, ?_, ?_, ?_, ?_⟩
    · apply SailDWalk.step (by rfl) (by rfl) hst18 rfl hA47
      exact SailDWalk.step (by rfl) (by rfl) hst19 rfl hA48 hw56
    · simp only [List.length_cons, hLen56, hBal, ↓reduceIte]
    · simp only [List.flatMap_cons, List.filter_append]
      rw [hR56]
      simp [mkEvent, dataAccessesAt, ExecTrace.dataAccessesAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt, hA1_46]
    · simp only [List.flatMap_cons, List.filter_append]
      rw [hW56]
      simp [mkEvent, dataAccessesAt, ExecTrace.dataAccessesAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt]
    · simp only [List.filterMap_cons]
      rw [hC56]
      simp [mkEvent, targetAt, ExecTrace.targetAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]
    · intro ev hev; simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | hev
      · dsimp only [mkEvent]; rw [hSp46]; exact hsub64_le
      · dsimp only [mkEvent]; rw [hs47_sp]; exact hsub64_le
      · exact hSp56_ ev hev
  · have heq0 : ¬(s47.reg 6#5 ≠ 0#64) := fun hne => hBal (hBal_nz_iff.mp hne)
    have hs48_pc : s48.pc = e.base + BitVec.ofNat 64 54 := by
      change (if s47.reg 6#5 ≠ 0#64 then s47.pc + (6#13 : BitVec 13).signExtend 64 else (cpuAdvance s47 4).pc) = _
      simp only [heq0, ↓reduceIte, cpuAdvance_pc, hs47_pc, BitVec.add_assoc]; rfl
    obtain ⟨m49, hst20, hB49, hA49⟩ :=
      step_li_t0 m48 s48 e.base 54 (by decide) (by decide)
        (by rw [hs48_pc, read16_linked s48 e.base hi lo 54 (by decide) (fun i hi_ => by rw [hs48_mem]; exact hCode i hi_)]; simp [linkedByte]; decide)
        hB48 hA48 hBaseWin hBase4 hImg hs48_pc
    let s49 := cpuStep s48 i20
    have hs49_mem : s49.mem = sFc.mem := by
      change (cpuPut (cpuAdvance s48 2) 5#5 _).mem = _; rw [cpuPut_mem, cpuAdvance_mem]; exact hs48_mem
    have hs49_sp : s49.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
      change (cpuPut (cpuAdvance s48 2) 5#5 _).reg 2#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs48_sp
    have hs49_pc : s49.pc = e.base + BitVec.ofNat 64 56 := by
      change (cpuAdvance s48 2).pc = _; rw [cpuAdvance_pc, hs48_pc, BitVec.add_assoc]; rfl
    have hs49_a3 : s49.reg 13#5 = addr a.out := by
      change (cpuPut (cpuAdvance s48 2) 5#5 0#64).reg 13#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs48_a3
    have hs49_t0 : s49.reg 5#5 = if isFullyWithdrawableBool m a then 1#64 else 0#64 := by
      change (cpuPut (cpuAdvance s48 2) 5#5 0#64).reg 5#5 = _; rw [cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
      rw [isFullyWithdrawableBool_eq, show decide (0 < u64At m a.balance) = false from decide_eq_false hBal, Bool.and_false]
      rfl
    have hs49_pres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s49.reg (BitVec.ofNat 5 r) = sFc.reg (BitVec.ofNat 5 r) := by
      intro r hr hr2
      have h1 := hs48_pres r hr hr2
      have hne5 : BitVec.ofNat 5 r ≠ 5#5 := preserved_ne hr (by decide)
      change (cpuPut (cpuAdvance s48 2) 5#5 0#64).reg (BitVec.ofNat 5 r) = _
      exact (reg_of_cpuPut_ne s48 2 5#5 0#64 r hr hne5).trans h1
    obtain ⟨fSail, fCpu, evs56, hw56, hLen56, hf_pc, hf_pres, hf_a0, hf_out, hf_unch,
        hR56, hW56, hC56, hSp56_⟩ :=
      eval_from_56 e m a hi lo sFc hText hCR hBaseWin hBase4 hImg hadmBase hEnt hCode hOutsideStk hSp hMem_ra hPres hSpRange hSp_nat hsub64_le hfit_out hOutWin hOutAlign hSlotStack48 hSlotMem_ra m49 s49 hB49 hA49 hs49_pc hs49_sp hs49_a3 hs49_t0 hs49_mem hs49_pres
    refine ⟨fSail, fCpu, mkEvent s46 i18 :: mkEvent s47 i19 :: mkEvent s48 i20 :: evs56, ?_, ?_,
      hf_pc, hf_pres, hf_a0, hf_out, hf_unch, ?_, ?_, ?_, ?_⟩
    · apply SailDWalk.step (by rfl) (by rfl) hst18 rfl hA47
      apply SailDWalk.step (by rfl) (by rfl) hst19 rfl hA48
      exact SailDWalk.step (by rfl) (by rfl) hst20 rfl hA49 hw56
    · simp only [List.length_cons, hLen56, hBal, ↓reduceIte]
    · simp only [List.flatMap_cons, List.filter_append]
      rw [hR56]
      simp [mkEvent, dataAccessesAt, ExecTrace.dataAccessesAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt, hA1_46]
    · simp only [List.flatMap_cons, List.filter_append]
      rw [hW56]
      simp [mkEvent, dataAccessesAt, ExecTrace.dataAccessesAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt]
    · simp only [List.filterMap_cons]
      rw [hC56]
      simp [mkEvent, targetAt, ExecTrace.targetAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]
    · intro ev hev; simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | hev
      · dsimp only [mkEvent]; rw [hSp46]; exact hsub64_le
      · dsimp only [mkEvent]; rw [hs47_sp]; exact hsub64_le
      · dsimp only [mkEvent]; rw [hs48_sp]; exact hsub64_le
      · exact hSp56_ ev hev

set_option maxHeartbeats 500000 in
private theorem eval_caller_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hi : BitVec 20) (lo : BitVec 12)
    (mFc : SailMachine) (sFc : CPU)
    (hText : e.textBytes = bytes0.size)
    (hCR : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hBaseWin : RAMWindow e.base 68) (hBase4 : e.base.toNat % 4 = 0)
    (hImg : ∀ p, Within e.base.toNat 68 p → e.canRead p 1 = true)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a)
    (hB : ScalarBoard mFc) (hA : StateAgrees e.canRead mFc sFc)
    (hPc : sFc.pc = e.base + 22#64)
    (hSp : sFc.reg 2#5 = e.cpu.reg 2#5 - 64#64)
    (hMem_val : ∀ j < 8, sFc.mem (sFc.reg 2#5 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8)
    (hMem_bal : ∀ j < 8, sFc.mem (sFc.reg 2#5 + 8#64 + BitVec.ofNat 64 j) = (addr a.balance).extractLsb' (8 * j) 8)
    (hMem_ep  : ∀ j < 8, sFc.mem (sFc.reg 2#5 + 16#64 + BitVec.ofNat 64 j) = (addr a.epoch).extractLsb' (8 * j) 8)
    (hMem_out : ∀ j < 8, sFc.mem (sFc.reg 2#5 + 24#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8)
    (hMem_cred : ∀ j < 8, sFc.mem (sFc.reg 2#5 + 32#64 + BitVec.ofNat 64 j) =
      (if credBool m a then 1#64 else 0#64).extractLsb' (8 * j) 8)
    (hMem_ra  : ∀ j < 8, sFc.mem (sFc.reg 2#5 + 48#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8)
    (hCode : ∀ i < 68, sFc.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi lo i)
    (hOutsideStk : ∀ p, ¬stack e p → sFc.mem p = m p)
    (hPres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → sFc.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) :
    ∃ (fSail : SailMachine) (fCpu : CPU) (evsTail : List Event),
      SailDWalk e.canRead 0 mFc sFc fSail fCpu evsTail ∧
      evsTail.length = 15 +
        (if u64At m (a.validator + 120) ≤ u64At m a.epoch then 0 else 1) +
        (if 0 < u64At m a.balance then 0 else 1) ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      fCpu.reg 10#5 = (Status.OK : Addr) ∧
      HoldsU64 fCpu.mem a.out (if isFullyWithdrawableBool m a then 1 else 0) ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → fCpu.mem p = m p) ∧
      (evsTail.flatMap Event.accesses).filter (fun da => !da.write) =
        [{ write := false, address := e.cpu.reg 2#5 - 64#64, bytes := 8 },
         { write := false, address := e.cpu.reg 2#5 - 56#64, bytes := 8 },
         { write := false, address := e.cpu.reg 2#5 - 48#64, bytes := 8 },
         { write := false, address := e.cpu.reg 2#5 - 40#64, bytes := 8 },
         { write := false, address := e.cpu.reg 2#5 - 32#64, bytes := 8 },
         { write := false, address := addr (a.validator + 120), bytes := 8 },
         { write := false, address := addr a.epoch, bytes := 8 },
         { write := false, address := addr a.balance, bytes := 8 },
         { write := false, address := e.cpu.reg 2#5 - 16#64, bytes := 8 }] ∧
      (evsTail.flatMap Event.accesses).filter (fun da => da.write) =
        [{ write := true, address := addr a.out, bytes := 8 }] ∧
      evsTail.filterMap (fun ev => ev.target.map e.calleeName) = [] ∧
      (∀ ev ∈ evsTail, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 64) := by
  have hSpRange : 0x80000000 + 64 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have hsr := hadmBase.stackRAM
    dsimp only [spec, IsFullyWithdrawableValidator.spec] at hsr
    have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    rw [hr2] at hsr
    cases hf : isElectraOrLater a.fork <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hsr <;>
      exact ⟨by omega, hsr.2⟩
  have hSpAlign : (e.cpu.reg 2#5).toNat % 16 = 0 := hadmBase.spAligned
  have h64le : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hSp_nat : (sFc.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 64 := by
    rw [hSp, BitVec.toNat_sub_of_le h64le]; rfl
  have hsub64_le : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 64#64)).toNat ≤ 64 := by
    have hle : e.cpu.reg 2#5 - 64#64 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_sub_of_le h64le]; omega)
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_sub_of_le h64le, show (64#64 : BitVec 64).toNat = 64 from rfl]; omega
  have hSlotStack (off : Nat) (hoff : off + 8 ≤ 64) (hoff8 : off % 8 = 0 := by omega) :
      RAMWindow (sFc.reg 2#5 + BitVec.ofNat 64 off) 8 ∧
      (sFc.reg 2#5 + BitVec.ofNat 64 off).toNat % 8 = 0 ∧
      canReadSpan e.canRead (sFc.reg 2#5 + BitVec.ofNat 64 off) 8 = true := by
    have hnat : (sFc.reg 2#5 + BitVec.ofNat 64 off).toNat = (e.cpu.reg 2#5).toNat - 64 + off := by
      rw [BitVec.toNat_add, hSp_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    refine ⟨by unfold RAMWindow; rw [hnat]; omega, by rw [hnat]; omega, ?_⟩
    apply ExecTrace.canReadSpan_of; intro j hj
    apply (hadmBase.stackPerm _ ?_).1
    unfold stack; have hsb := hadmBase.stackBound; simp only [spec, IsFullyWithdrawableValidator.spec] at hsb
    have hjn : (sFc.reg 2#5 + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 64 + off + j := by
      rw [BitVec.toNat_add, BitVec.toNat_add, hSp_nat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    rw [hr2, hsb, hjn]
    cases isElectraOrLater a.fork <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hSlotMem_eq (s : CPU) (hs_mem : s.mem = sFc.mem) :
      read64Mem s.mem (sFc.reg 2#5) = addr a.validator ∧
      read64Mem s.mem (sFc.reg 2#5 + 8#64) = addr a.balance ∧
      read64Mem s.mem (sFc.reg 2#5 + 16#64) = addr a.epoch ∧
      read64Mem s.mem (sFc.reg 2#5 + 24#64) = addr a.out ∧
      read64Mem s.mem (sFc.reg 2#5 + 32#64) = (if credBool m a then 1#64 else 0#64) ∧
      read64Mem s.mem (sFc.reg 2#5 + 48#64) = e.cpu.reg 1#5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply ExecTrace.read64Mem_of_bytes; intro j hj
      rw [hs_mem]; exact hMem_val j hj
    · apply ExecTrace.read64Mem_of_bytes; intro j hj
      rw [hs_mem]; exact hMem_bal j hj
    · apply ExecTrace.read64Mem_of_bytes; intro j hj
      rw [hs_mem]; exact hMem_ep j hj
    · apply ExecTrace.read64Mem_of_bytes; intro j hj
      rw [hs_mem]; exact hMem_out j hj
    · apply ExecTrace.read64Mem_of_bytes; intro j hj
      rw [hs_mem]; exact hMem_cred j hj
    · apply ExecTrace.read64Mem_of_bytes; intro j hj
      rw [hs_mem]; exact hMem_ra j hj
  -- Steps 9..13: c.ldsp a0..a3, t0
  obtain ⟨m10, hst9, hB10, hA10⟩ :=
    step_ldsp_gen mFc sFc e.base 22 (by decide) (by decide) 0x6502#16 i09 10#5 0#12
      (dec_i09 mFc hB) (by rw [hPc, read16_linked sFc e.base hi lo 22 (by decide) hCode]; simp [linkedByte]; decide)
      (by decide) rfl (by simp [cpuStep, ExecTrace.cpuStep, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero])
      hB hA hBaseWin hBase4 hImg hPc
      (by rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; simpa only [BitVec.add_zero] using (hSlotStack 0 (by omega)).1)
      (by rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; simpa only [BitVec.add_zero] using (hSlotStack 0 (by omega)).2.1)
      (by rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]; simpa only [BitVec.add_zero] using (hSlotStack 0 (by omega)).2.2)
  let s10 := cpuStep sFc i09
  have hs10_mem : s10.mem = sFc.mem := by
    change (cpuPut (cpuAdvance sFc 2) 10#5 _).mem = _; rw [cpuPut_mem, cpuAdvance_mem]
  have hs10_sp : s10.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance sFc 2) 10#5 _).reg 2#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 24 := by
    change (cpuAdvance sFc 2).pc = _; rw [cpuAdvance_pc, hPc, BitVec.add_assoc]; rfl
  have hs10_a0 : s10.reg 10#5 = addr a.validator := by
    change (cpuPut (cpuAdvance sFc 2) 10#5 _).reg 10#5 = _
    rw [cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    exact (hSlotMem_eq sFc rfl).1
  obtain ⟨m11, hst10, hB11, hA11⟩ :=
    step_ldsp_gen m10 s10 e.base 24 (by decide) (by decide) 0x65a2#16 i10 11#5 8#12
      (dec_i10 m10 hB10) (by rw [hs10_pc, read16_linked s10 e.base hi lo 24 (by decide) (fun i hi_ => by rw [hs10_mem]; exact hCode i hi_)]; simp [linkedByte]; decide)
      (by decide) rfl (by simp [cpuStep, ExecTrace.cpuStep, show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl])
      hB10 hA10 hBaseWin hBase4 hImg hs10_pc
      (by rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hs10_sp, ← hSp]; exact (hSlotStack 8 (by omega)).1)
      (by rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hs10_sp, ← hSp]; exact (hSlotStack 8 (by omega)).2.1)
      (by rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl, hs10_sp, ← hSp]; exact (hSlotStack 8 (by omega)).2.2)
  let s11 := cpuStep s10 i10
  have hs11_mem : s11.mem = sFc.mem := by
    change (cpuPut (cpuAdvance s10 2) 11#5 _).mem = _; rw [cpuPut_mem, cpuAdvance_mem]; exact hs10_mem
  have hs11_sp : s11.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s10 2) 11#5 _).reg 2#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs10_sp
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 26 := by
    change (cpuAdvance s10 2).pc = _; rw [cpuAdvance_pc, hs10_pc, BitVec.add_assoc]; rfl
  have hs11_a0 : s11.reg 10#5 = addr a.validator := by
    change (cpuPut (cpuAdvance s10 2) 11#5 _).reg 10#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs10_a0
  have hs11_a1 : s11.reg 11#5 = addr a.balance := by
    change (cpuPut (cpuAdvance s10 2) 11#5 _).reg 11#5 = _; rw [cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hs10_sp, ← hSp]; exact (hSlotMem_eq s10 hs10_mem).2.1
  obtain ⟨m12, hst11, hB12, hA12⟩ :=
    step_ldsp_gen m11 s11 e.base 26 (by decide) (by decide) 0x6642#16 i11 12#5 16#12
      (dec_i11 m11 hB11) (by rw [hs11_pc, read16_linked s11 e.base hi lo 26 (by decide) (fun i hi_ => by rw [hs11_mem]; exact hCode i hi_)]; simp [linkedByte]; decide)
      (by decide) rfl (by simp [cpuStep, show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl])
      hB11 hA11 hBaseWin hBase4 hImg hs11_pc
      (by rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hs11_sp, ← hSp]; exact (hSlotStack 16 (by omega)).1)
      (by rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hs11_sp, ← hSp]; exact (hSlotStack 16 (by omega)).2.1)
      (by rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl, hs11_sp, ← hSp]; exact (hSlotStack 16 (by omega)).2.2)
  let s12 := cpuStep s11 i11
  have hs12_mem : s12.mem = sFc.mem := by
    change (cpuPut (cpuAdvance s11 2) 12#5 _).mem = _; rw [cpuPut_mem, cpuAdvance_mem]; exact hs11_mem
  have hs12_sp : s12.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s11 2) 12#5 _).reg 2#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs11_sp
  have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 28 := by
    change (cpuAdvance s11 2).pc = _; rw [cpuAdvance_pc, hs11_pc, BitVec.add_assoc]; rfl
  have hs12_a0 : s12.reg 10#5 = addr a.validator := by
    change (cpuPut (cpuAdvance s11 2) 12#5 _).reg 10#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs11_a0
  have hs12_a1 : s12.reg 11#5 = addr a.balance := by
    change (cpuPut (cpuAdvance s11 2) 12#5 _).reg 11#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs11_a1
  have hs12_a2 : s12.reg 12#5 = addr a.epoch := by
    change (cpuPut (cpuAdvance s11 2) 12#5 _).reg 12#5 = _; rw [cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hs11_sp, ← hSp]; exact (hSlotMem_eq s11 hs11_mem).2.2.1
  obtain ⟨m13, hst12, hB13, hA13⟩ :=
    step_ldsp_gen m12 s12 e.base 28 (by decide) (by decide) 0x66e2#16 i12 13#5 24#12
      (dec_i12 m12 hB12) (by rw [hs12_pc, read16_linked s12 e.base hi lo 28 (by decide) (fun i hi_ => by rw [hs12_mem]; exact hCode i hi_)]; simp [linkedByte]; decide)
      (by decide) rfl (by simp [cpuStep, show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl])
      hB12 hA12 hBaseWin hBase4 hImg hs12_pc
      (by rw [show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl, hs12_sp, ← hSp]; exact (hSlotStack 24 (by omega)).1)
      (by rw [show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl, hs12_sp, ← hSp]; exact (hSlotStack 24 (by omega)).2.1)
      (by rw [show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl, hs12_sp, ← hSp]; exact (hSlotStack 24 (by omega)).2.2)
  let s13 := cpuStep s12 i12
  have hs13_mem : s13.mem = sFc.mem := by
    change (cpuPut (cpuAdvance s12 2) 13#5 _).mem = _; rw [cpuPut_mem, cpuAdvance_mem]; exact hs12_mem
  have hs13_sp : s13.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s12 2) 13#5 _).reg 2#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs12_sp
  have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 30 := by
    change (cpuAdvance s12 2).pc = _; rw [cpuAdvance_pc, hs12_pc, BitVec.add_assoc]; rfl
  have hs13_a0 : s13.reg 10#5 = addr a.validator := by
    change (cpuPut (cpuAdvance s12 2) 13#5 _).reg 10#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs12_a0
  have hs13_a1 : s13.reg 11#5 = addr a.balance := by
    change (cpuPut (cpuAdvance s12 2) 13#5 _).reg 11#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs12_a1
  have hs13_a2 : s13.reg 12#5 = addr a.epoch := by
    change (cpuPut (cpuAdvance s12 2) 13#5 _).reg 12#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs12_a2
  have hs13_a3 : s13.reg 13#5 = addr a.out := by
    change (cpuPut (cpuAdvance s12 2) 13#5 _).reg 13#5 = _; rw [cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hs12_sp, ← hSp]; exact (hSlotMem_eq s12 hs12_mem).2.2.2.1
  obtain ⟨m14, hst13, hB14, hA14⟩ :=
    step_ldsp_gen m13 s13 e.base 30 (by decide) (by decide) 0x7282#16 i13 5#5 32#12
      (dec_i13 m13 hB13) (by rw [hs13_pc, read16_linked s13 e.base hi lo 30 (by decide) (fun i hi_ => by rw [hs13_mem]; exact hCode i hi_)]; simp [linkedByte]; decide)
      (by decide) rfl (by simp [cpuStep, show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl])
      hB13 hA13 hBaseWin hBase4 hImg hs13_pc
      (by rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hs13_sp, ← hSp]; exact (hSlotStack 32 (by omega)).1)
      (by rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hs13_sp, ← hSp]; exact (hSlotStack 32 (by omega)).2.1)
      (by rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl, hs13_sp, ← hSp]; exact (hSlotStack 32 (by omega)).2.2)
  let s14 := cpuStep s13 i13
  have hs14_mem : s14.mem = sFc.mem := by
    change (cpuPut (cpuAdvance s13 2) 5#5 _).mem = _; rw [cpuPut_mem, cpuAdvance_mem]; exact hs13_mem
  have hs14_sp : s14.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s13 2) 5#5 _).reg 2#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs13_sp
  have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 32 := by
    change (cpuAdvance s13 2).pc = _; rw [cpuAdvance_pc, hs13_pc, BitVec.add_assoc]; rfl
  have hs14_a0 : s14.reg 10#5 = addr a.validator := by
    change (cpuPut (cpuAdvance s13 2) 5#5 _).reg 10#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs13_a0
  have hs14_a1 : s14.reg 11#5 = addr a.balance := by
    change (cpuPut (cpuAdvance s13 2) 5#5 _).reg 11#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs13_a1
  have hs14_a2 : s14.reg 12#5 = addr a.epoch := by
    change (cpuPut (cpuAdvance s13 2) 5#5 _).reg 12#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs13_a2
  have hs14_a3 : s14.reg 13#5 = addr a.out := by
    change (cpuPut (cpuAdvance s13 2) 5#5 _).reg 13#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs13_a3
  have hs14_t0 : s14.reg 5#5 = if credBool m a then 1#64 else 0#64 := by
    change (cpuPut (cpuAdvance s13 2) 5#5 _).reg 5#5 = _; rw [cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hs13_sp, ← hSp]
    exact (hSlotMem_eq s13 hs13_mem).2.2.2.2.1
  -- Helpers for reading validator+120, epoch, balance from sFc.mem (= m outside stack)
  have hfit_val : Fits a.validator 128 := hEnt.2.2.1
  have hfit_bal : Fits a.balance 8 := hEnt.2.2.2.2.1
  have hfit_ep  : Fits a.epoch 8 := hEnt.2.2.2.2.2.2.1
  have hfit_out : Fits a.out 8 := hEnt.2.2.2.2.2.2.2.2.1
  have hval120_addr : addr a.validator + 120#64 = addr (a.validator + 120) := by
    apply BitVec.eq_of_toNat_eq
    unfold Fits at hfit_val
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.validator + 120 < 2 ^ 64)]
  have hfc_notStk_wep : ∀ j < 8, ¬stack e (addr (a.validator + 120) + BitVec.ofNat 64 j) := fun j hj hst =>
    (hadmBase.stackApart _ hst).2.1 (Or.inl (addr_within_sub hfit_val (off := 120) (by omega) hj))
  have hfc_notStk_ep : ∀ j < 8, ¬stack e (addr a.epoch + BitVec.ofNat 64 j) := fun j hj hst =>
    (hadmBase.stackApart _ hst).2.1 (Or.inr (Or.inr (addr_within_sub hfit_ep (off := 0) (by omega) hj)))
  have hfc_notStk_bal : ∀ j < 8, ¬stack e (addr a.balance + BitVec.ofNat 64 j) := fun j hj hst =>
    (hadmBase.stackApart _ hst).2.1 (Or.inr (Or.inl (addr_within_sub hfit_bal (off := 0) (by omega) hj)))
  have hWepPerm : ∀ j < 8, e.canRead (addr (a.validator + 120) + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hadmBase.readPerm _ (Or.inl (addr_within_sub hfit_val (off := 120) (by omega) hj))
  have hEpPerm : ∀ j < 8, e.canRead (addr a.epoch + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hadmBase.readPerm _ (Or.inr (Or.inr (addr_within_sub hfit_ep (off := 0) (by omega) hj)))
  have hBalPerm : ∀ j < 8, e.canRead (addr a.balance + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    hadmBase.readPerm _ (Or.inr (Or.inl (addr_within_sub hfit_bal (off := 0) (by omega) hj)))
  have hOutPerm : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    (hadmBase.writePerm _ (addr_within_sub hfit_out (off := 0) (by omega) hj)).1
  have hWepWin : RAMWindow (addr (a.validator + 120)) 8 :=
    ExecTrace.ramWindow_of_canRead8 e.canRead hCR (by unfold Fits at hfit_val ⊢; omega) hWepPerm
  have hEpWin  : RAMWindow (addr a.epoch) 8 := ExecTrace.ramWindow_of_canRead8 e.canRead hCR hfit_ep hEpPerm
  have hBalWin : RAMWindow (addr a.balance) 8 := ExecTrace.ramWindow_of_canRead8 e.canRead hCR hfit_bal hBalPerm
  have hOutWin : RAMWindow (addr a.out) 8 := ExecTrace.ramWindow_of_canRead8 e.canRead hCR hfit_out hOutPerm
  have hWepAlign : (addr (a.validator + 120)).toNat % 8 = 0 := by
    unfold Fits at hfit_val
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]; have := hEnt.2.1; omega
  have hEpAlign  : (addr a.epoch).toNat % 8 = 0 := by
    unfold Fits at hfit_ep
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]; exact hEnt.2.2.2.2.2.1
  have hBalAlign : (addr a.balance).toNat % 8 = 0 := by
    unfold Fits at hfit_bal
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]; exact hEnt.2.2.2.1
  have hOutAlign : (addr a.out).toNat % 8 = 0 := by
    unfold Fits at hfit_out
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]; exact hEnt.2.2.2.2.2.2.2.1
  have hReadWep : read64Mem sFc.mem (addr (a.validator + 120)) = BitVec.ofNat 64 (u64At m (a.validator + 120)) := by
    have hm : read64Mem sFc.mem (addr (a.validator + 120)) = read64Mem m (addr (a.validator + 120)) := by
      dsimp only [read64Mem]
      rw [hOutsideStk _ (hfc_notStk_wep 7 (by omega)), hOutsideStk _ (hfc_notStk_wep 6 (by omega)),
        hOutsideStk _ (hfc_notStk_wep 5 (by omega)), hOutsideStk _ (hfc_notStk_wep 4 (by omega)),
        hOutsideStk _ (hfc_notStk_wep 3 (by omega)), hOutsideStk _ (hfc_notStk_wep 2 (by omega)),
        hOutsideStk _ (hfc_notStk_wep 1 (by omega)),
        hOutsideStk _ (by simpa only [BitVec.add_zero] using hfc_notStk_wep 0 (by omega))]
    rw [hm]; exact read64Mem_eq_ofNat_u64At m (a.validator + 120) (by unfold Fits at hfit_val ⊢; omega)
  have hReadEp : read64Mem sFc.mem (addr a.epoch) = BitVec.ofNat 64 (u64At m a.epoch) := by
    have hm : read64Mem sFc.mem (addr a.epoch) = read64Mem m (addr a.epoch) := by
      dsimp only [read64Mem]
      rw [hOutsideStk _ (hfc_notStk_ep 7 (by omega)), hOutsideStk _ (hfc_notStk_ep 6 (by omega)),
        hOutsideStk _ (hfc_notStk_ep 5 (by omega)), hOutsideStk _ (hfc_notStk_ep 4 (by omega)),
        hOutsideStk _ (hfc_notStk_ep 3 (by omega)), hOutsideStk _ (hfc_notStk_ep 2 (by omega)),
        hOutsideStk _ (hfc_notStk_ep 1 (by omega)),
        hOutsideStk _ (by simpa only [BitVec.add_zero] using hfc_notStk_ep 0 (by omega))]
    rw [hm]; exact read64Mem_eq_ofNat_u64At m a.epoch hfit_ep
  have hReadBal : read64Mem sFc.mem (addr a.balance) = BitVec.ofNat 64 (u64At m a.balance) := by
    have hm : read64Mem sFc.mem (addr a.balance) = read64Mem m (addr a.balance) := by
      dsimp only [read64Mem]
      rw [hOutsideStk _ (hfc_notStk_bal 7 (by omega)), hOutsideStk _ (hfc_notStk_bal 6 (by omega)),
        hOutsideStk _ (hfc_notStk_bal 5 (by omega)), hOutsideStk _ (hfc_notStk_bal 4 (by omega)),
        hOutsideStk _ (hfc_notStk_bal 3 (by omega)), hOutsideStk _ (hfc_notStk_bal 2 (by omega)),
        hOutsideStk _ (hfc_notStk_bal 1 (by omega)),
        hOutsideStk _ (by simpa only [BitVec.add_zero] using hfc_notStk_bal 0 (by omega))]
    rw [hm]; exact read64Mem_eq_ofNat_u64At m a.balance hfit_bal
  -- Step 14: i14 (ld t1, 120(a0))
  have ha120_12 : (0x078#12 : BitVec 12).signExtend 64 = 120#64 := rfl
  obtain ⟨m15, hst14, hB15, hA15⟩ :=
    step_load8_gen m14 s14 e.base 32 (by decide) (by decide) 0x07853303#32 i14 10#5 6#5 0x078#12
      rfl (dec_i14 m14 hB14)
      (by rw [hs14_pc, read32_linked s14 e.base hi lo 32 (by decide) (fun i hi_ => by rw [hs14_mem]; exact hCode i hi_)]; simp [linkedByte]; decide)
      (by rw [hs14_pc, read16_linked s14 e.base hi lo 32 (by decide) (fun i hi_ => by rw [hs14_mem]; exact hCode i hi_)]; simp [linkedByte]; decide)
      (by simp [cpuStep, ha120_12])
      hB14 hA14 hBaseWin hBase4 hImg hs14_pc
      (by rw [ha120_12, hs14_a0, hval120_addr]; exact hWepWin)
      (by rw [ha120_12, hs14_a0, hval120_addr]; exact hWepAlign)
      (by rw [ha120_12, hs14_a0, hval120_addr]; exact ExecTrace.canReadSpan_of hWepPerm)
  let s15 := cpuStep s14 i14
  have hs15_mem : s15.mem = sFc.mem := by
    change (cpuPut (cpuAdvance s14 4) 6#5 _).mem = _; rw [cpuPut_mem, cpuAdvance_mem]; exact hs14_mem
  have hs15_sp : s15.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s14 4) 6#5 _).reg 2#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs14_sp
  have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 36 := by
    change (cpuAdvance s14 4).pc = _; rw [cpuAdvance_pc, hs14_pc, BitVec.add_assoc]; rfl
  have hs15_a1 : s15.reg 11#5 = addr a.balance := by
    change (cpuPut (cpuAdvance s14 4) 6#5 _).reg 11#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs14_a1
  have hs15_a2 : s15.reg 12#5 = addr a.epoch := by
    change (cpuPut (cpuAdvance s14 4) 6#5 _).reg 12#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs14_a2
  have hs15_a3 : s15.reg 13#5 = addr a.out := by
    change (cpuPut (cpuAdvance s14 4) 6#5 _).reg 13#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs14_a3
  have hs15_t0 : s15.reg 5#5 = if credBool m a then 1#64 else 0#64 := by
    change (cpuPut (cpuAdvance s14 4) 6#5 _).reg 5#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs14_t0
  have hs15_t1 : s15.reg 6#5 = BitVec.ofNat 64 (u64At m (a.validator + 120)) := by
    change (cpuPut (cpuAdvance s14 4) 6#5 _).reg 6#5 = _; rw [cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hs14_mem, hs14_a0, hval120_addr]; exact hReadWep
  -- Step 15: i15 (ld t2, 0(a2))
  have ha0_12_ep : s15.reg 12#5 + (0x000#12 : BitVec 12).signExtend 64 = s15.reg 12#5 := by
    rw [show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m16, hst15, hB16, hA16⟩ :=
    step_load8_gen m15 s15 e.base 36 (by decide) (by decide) 0x00063383#32 i15 12#5 7#5 0x000#12
      rfl (dec_i15 m15 hB15)
      (by rw [hs15_pc, read32_linked s15 e.base hi lo 36 (by decide) (fun i hi_ => by rw [hs15_mem]; exact hCode i hi_)]; simp [linkedByte]; decide)
      (by rw [hs15_pc, read16_linked s15 e.base hi lo 36 (by decide) (fun i hi_ => by rw [hs15_mem]; exact hCode i hi_)]; simp [linkedByte]; decide)
      (by simp [cpuStep])
      hB15 hA15 hBaseWin hBase4 hImg hs15_pc
      (by rw [ha0_12_ep, hs15_a2]; exact hEpWin)
      (by rw [ha0_12_ep, hs15_a2]; exact hEpAlign)
      (by rw [ha0_12_ep, hs15_a2]; exact ExecTrace.canReadSpan_of hEpPerm)
  let s16 := cpuStep s15 i15
  have hs16_mem : s16.mem = sFc.mem := by
    change (cpuPut (cpuAdvance s15 4) 7#5 _).mem = _; rw [cpuPut_mem, cpuAdvance_mem]; exact hs15_mem
  have hs16_sp : s16.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change (cpuPut (cpuAdvance s15 4) 7#5 _).reg 2#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs15_sp
  have hs16_pc : s16.pc = e.base + BitVec.ofNat 64 40 := by
    change (cpuAdvance s15 4).pc = _; rw [cpuAdvance_pc, hs15_pc, BitVec.add_assoc]; rfl
  have hs16_a1 : s16.reg 11#5 = addr a.balance := by
    change (cpuPut (cpuAdvance s15 4) 7#5 _).reg 11#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs15_a1
  have hs16_a3 : s16.reg 13#5 = addr a.out := by
    change (cpuPut (cpuAdvance s15 4) 7#5 _).reg 13#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs15_a3
  have hs16_t0 : s16.reg 5#5 = if credBool m a then 1#64 else 0#64 := by
    change (cpuPut (cpuAdvance s15 4) 7#5 _).reg 5#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs15_t0
  have hs16_t1 : s16.reg 6#5 = BitVec.ofNat 64 (u64At m (a.validator + 120)) := by
    change (cpuPut (cpuAdvance s15 4) 7#5 _).reg 6#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs15_t1
  have hs16_t2 : s16.reg 7#5 = BitVec.ofNat 64 (u64At m a.epoch) := by
    change (cpuPut (cpuAdvance s15 4) 7#5 _).reg 7#5 = _; rw [cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
    rw [hs15_mem, hs15_a2]; exact hReadEp
  -- Step 16: i16 (bgeu t2, t1, +6)
  obtain ⟨m17, hst16, hB17, hA17⟩ :=
    step_i16 m16 s16 e.base hi lo hB16 hA16 hBaseWin hBase4 hImg (fun i hi_ => by rw [hs16_mem]; exact hCode i hi_) hs16_pc
  let s17 := cpuStep s16 i16
  have hs17_mem : s17.mem = sFc.mem := by
    change ({ s16 with pc := _ }).mem = _; exact hs16_mem
  have hs17_sp : s17.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    change ({ s16 with pc := _ }).reg 2#5 = _; rw [ExecTrace.cpu_with_pc_reg]; exact hs16_sp
  have hs17_a1 : s17.reg 11#5 = addr a.balance := by
    change ({ s16 with pc := _ }).reg 11#5 = _; rw [ExecTrace.cpu_with_pc_reg]; exact hs16_a1
  have hs17_a3 : s17.reg 13#5 = addr a.out := by
    change ({ s16 with pc := _ }).reg 13#5 = _; rw [ExecTrace.cpu_with_pc_reg]; exact hs16_a3
  have hs17_cmp : ((s16.reg 6#5).toNat ≤ (s16.reg 7#5).toNat) ↔ (u64At m (a.validator + 120) ≤ u64At m a.epoch) := by
    rw [hs16_t1, hs16_t2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (IsFullyWithdrawableValidator.u64At_lt m _), Nat.mod_eq_of_lt (IsFullyWithdrawableValidator.u64At_lt m _)]

  -- Combine steps 9..16 with eval_from_46 (branch on hEp)
  have hs17_pres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s17.reg (BitVec.ofNat 5 r) = sFc.reg (BitVec.ofNat 5 r) := by
    intro r hr _
    have h7  : BitVec.ofNat 5 r ≠ 7#5  := preserved_ne hr (by decide)
    have h6  : BitVec.ofNat 5 r ≠ 6#5  := preserved_ne hr (by decide)
    have h5  : BitVec.ofNat 5 r ≠ 5#5  := preserved_ne hr (by decide)
    have h13 : BitVec.ofNat 5 r ≠ 13#5 := preserved_ne hr (by decide)
    have h12 : BitVec.ofNat 5 r ≠ 12#5 := preserved_ne hr (by decide)
    have h11 : BitVec.ofNat 5 r ≠ 11#5 := preserved_ne hr (by decide)
    have h10 : BitVec.ofNat 5 r ≠ 10#5 := preserved_ne hr (by decide)
    calc s17.reg (BitVec.ofNat 5 r)
        = s16.reg (BitVec.ofNat 5 r) := by change ({ s16 with pc := _ }).reg _ = _; rw [ExecTrace.cpu_with_pc_reg]
      _ = s15.reg (BitVec.ofNat 5 r) := reg_of_cpuPut_ne s15 4 7#5 _ r hr h7
      _ = s14.reg (BitVec.ofNat 5 r) := reg_of_cpuPut_ne s14 4 6#5 _ r hr h6
      _ = s13.reg (BitVec.ofNat 5 r) := reg_of_cpuPut_ne s13 2 5#5 _ r hr h5
      _ = s12.reg (BitVec.ofNat 5 r) := reg_of_cpuPut_ne s12 2 13#5 _ r hr h13
      _ = s11.reg (BitVec.ofNat 5 r) := reg_of_cpuPut_ne s11 2 12#5 _ r hr h12
      _ = s10.reg (BitVec.ofNat 5 r) := reg_of_cpuPut_ne s10 2 11#5 _ r hr h11
      _ = sFc.reg (BitVec.ofNat 5 r) := reg_of_cpuPut_ne sFc 2 10#5 _ r hr h10
  let preEvs : List Event :=
    [mkEvent sFc i09, mkEvent s10 i10, mkEvent s11 i11, mkEvent s12 i12,
     mkEvent s13 i13, mkEvent s14 i14, mkEvent s15 i15, mkEvent s16 i16]
  have hPreR : (preEvs.flatMap Event.accesses).filter (fun da => !da.write) =
      [{ write := false, address := e.cpu.reg 2#5 - 64#64, bytes := 8 },
       { write := false, address := e.cpu.reg 2#5 - 56#64, bytes := 8 },
       { write := false, address := e.cpu.reg 2#5 - 48#64, bytes := 8 },
       { write := false, address := e.cpu.reg 2#5 - 40#64, bytes := 8 },
       { write := false, address := e.cpu.reg 2#5 - 32#64, bytes := 8 },
       { write := false, address := addr (a.validator + 120), bytes := 8 },
       { write := false, address := addr a.epoch, bytes := 8 }] := by
    dsimp only [preEvs]
    simp only [mkEvent, dataAccessesAt, ExecTrace.dataAccessesAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hSp, hs10_sp, hs11_sp, hs12_sp, hs13_sp, hs14_a0, hs15_a2, hval120_addr]
    rw [sub64_add8, sub64_add16, sub64_add24, sub64_add32]
    rfl
  have hPreW : (preEvs.flatMap Event.accesses).filter (fun da => da.write) = [] := by
    dsimp only [preEvs]
    simp [mkEvent, dataAccessesAt, ExecTrace.dataAccessesAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt]
  have hPreC : preEvs.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
    dsimp only [preEvs]
    simp [mkEvent, targetAt, ExecTrace.targetAt,
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]
  have hPreSp : ∀ ev ∈ preEvs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 64 := by
    intro ev hev; dsimp only [preEvs] at hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [mkEvent]; rw [hSp]; exact hsub64_le
    · dsimp only [mkEvent]; rw [hs10_sp]; exact hsub64_le
    · dsimp only [mkEvent]; rw [hs11_sp]; exact hsub64_le
    · dsimp only [mkEvent]; rw [hs12_sp]; exact hsub64_le
    · dsimp only [mkEvent]; rw [hs13_sp]; exact hsub64_le
    · dsimp only [mkEvent]; rw [hs14_sp]; exact hsub64_le
    · dsimp only [mkEvent]; rw [hs15_sp]; exact hsub64_le
    · dsimp only [mkEvent]; rw [hs16_sp]; exact hsub64_le
  by_cases hEp : u64At m (a.validator + 120) ≤ u64At m a.epoch
  · have hle : (s16.reg 6#5).toNat ≤ (s16.reg 7#5).toNat := hs17_cmp.mpr hEp
    have hs17_pc : s17.pc = e.base + BitVec.ofNat 64 46 := by
      change (if (s16.reg 6#5).toNat ≤ (s16.reg 7#5).toNat then s16.pc + (6#13 : BitVec 13).signExtend 64 else (cpuAdvance s16 4).pc) = _
      rw [ite_eq_left hle, hs16_pc, BitVec.add_assoc,
        show BitVec.ofNat 64 40 + (6#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 46 from by decide]
    have hs17_t0 : s17.reg 5#5 =
        (if credBool m a && decide (u64At m (a.validator + 120) ≤ u64At m a.epoch) then 1#64 else 0#64) := by
      change ({ s16 with pc := _ }).reg 5#5 = _; rw [ExecTrace.cpu_with_pc_reg, hs16_t0, decide_eq_true hEp, Bool.and_true]
    obtain ⟨fSail, fCpu, evs46, hw46, hLen46, hf_pc, hf_pres, hf_a0, hf_out, hf_unch,
        hR46, hW46, hC46, hSp46_⟩ :=
      eval_from_46 e m a hi lo sFc hText hCR hBaseWin hBase4 hImg hadmBase hEnt hCode hOutsideStk hSp hMem_ra hPres hSpRange hSp_nat hsub64_le hfit_out hBalWin hBalAlign hBalPerm hReadBal hOutWin hOutAlign (hSlotStack 48 (by omega)) (hSlotMem_eq sFc rfl).2.2.2.2.2 m17 s17 hB17 hA17 hs17_pc hs17_sp hs17_a1 hs17_a3 hs17_t0 hs17_mem hs17_pres
    refine ⟨fSail, fCpu, preEvs ++ evs46, ?_, ?_, hf_pc, hf_pres, hf_a0, hf_out, hf_unch, ?_, ?_, ?_, ?_⟩
    · apply SailDWalk.step (by rfl) (by rfl) hst9 rfl hA10
      apply SailDWalk.step (by rfl) (by rfl) hst10 rfl hA11
      apply SailDWalk.step (by rfl) (by rfl) hst11 rfl hA12
      apply SailDWalk.step (by rfl) (by rfl) hst12 rfl hA13
      apply SailDWalk.step (by rfl) (by rfl) hst13 rfl hA14
      apply SailDWalk.step (by rfl) (by rfl) hst14 rfl hA15
      apply SailDWalk.step (by rfl) (by rfl) hst15 rfl hA16
      exact SailDWalk.step (by rfl) (by rfl) hst16 rfl hA17 hw46
    · have hPreLen : preEvs.length = 8 := rfl
      rw [List.length_append, hPreLen, hLen46, ite_eq_left hEp]; omega
    · rw [List.flatMap_append, List.filter_append, hPreR, hR46]; rfl
    · rw [List.flatMap_append, List.filter_append, hPreW, hW46]; rfl
    · rw [List.filterMap_append, hPreC, hC46]; rfl
    · intro ev hev; rw [List.mem_append] at hev
      rcases hev with h1 | h2
      · exact hPreSp ev h1
      · exact hSp46_ ev h2
  · have hnle : ¬((s16.reg 6#5).toNat ≤ (s16.reg 7#5).toNat) := fun h => hEp (hs17_cmp.mp h)
    have hs17_pc : s17.pc = e.base + BitVec.ofNat 64 44 := by
      change (if (s16.reg 6#5).toNat ≤ (s16.reg 7#5).toNat then s16.pc + (6#13 : BitVec 13).signExtend 64 else (cpuAdvance s16 4).pc) = _
      rw [ite_eq_right hnle, cpuAdvance_pc, hs16_pc, BitVec.add_assoc]; rfl
    obtain ⟨m18, hst17, hB18, hA18⟩ :=
      step_li_t0 m17 s17 e.base 44 (by decide) (by decide)
        (by rw [hs17_pc, read16_linked s17 e.base hi lo 44 (by decide) (fun i hi_ => by rw [hs17_mem]; exact hCode i hi_)]; simp [linkedByte]; decide)
        hB17 hA17 hBaseWin hBase4 hImg hs17_pc
    let s18 := cpuStep s17 i17
    have hs18_mem : s18.mem = sFc.mem := by
      change (cpuPut (cpuAdvance s17 2) 5#5 _).mem = _; rw [cpuPut_mem, cpuAdvance_mem]; exact hs17_mem
    have hs18_sp : s18.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
      change (cpuPut (cpuAdvance s17 2) 5#5 _).reg 2#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs17_sp
    have hs18_pc : s18.pc = e.base + BitVec.ofNat 64 46 := by
      change (cpuAdvance s17 2).pc = _; rw [cpuAdvance_pc, hs17_pc, BitVec.add_assoc]; rfl
    have hs18_a1 : s18.reg 11#5 = addr a.balance := by
      change (cpuPut (cpuAdvance s17 2) 5#5 0#64).reg 11#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs17_a1
    have hs18_a3 : s18.reg 13#5 = addr a.out := by
      change (cpuPut (cpuAdvance s17 2) 5#5 0#64).reg 13#5 = _; rw [cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hs17_a3
    have hs18_t0 : s18.reg 5#5 =
        (if credBool m a && decide (u64At m (a.validator + 120) ≤ u64At m a.epoch) then 1#64 else 0#64) := by
      change (cpuPut (cpuAdvance s17 2) 5#5 0#64).reg 5#5 = _; rw [cpuPut_reg]; simp (config := {decide := true}) only [↓reduceIte]
      rw [decide_eq_false hEp, Bool.and_false]; rfl
    have hs18_pres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → s18.reg (BitVec.ofNat 5 r) = sFc.reg (BitVec.ofNat 5 r) := by
      intro r hr hr2
      have h1 := hs17_pres r hr hr2
      have hne5 : BitVec.ofNat 5 r ≠ 5#5 := preserved_ne hr (by decide)
      change (cpuPut (cpuAdvance s17 2) 5#5 0#64).reg (BitVec.ofNat 5 r) = _
      exact (reg_of_cpuPut_ne s17 2 5#5 0#64 r hr hne5).trans h1
    obtain ⟨fSail, fCpu, evs46, hw46, hLen46, hf_pc, hf_pres, hf_a0, hf_out, hf_unch,
        hR46, hW46, hC46, hSp46_⟩ :=
      eval_from_46 e m a hi lo sFc hText hCR hBaseWin hBase4 hImg hadmBase hEnt hCode hOutsideStk hSp hMem_ra hPres hSpRange hSp_nat hsub64_le hfit_out hBalWin hBalAlign hBalPerm hReadBal hOutWin hOutAlign (hSlotStack 48 (by omega)) (hSlotMem_eq sFc rfl).2.2.2.2.2 m18 s18 hB18 hA18 hs18_pc hs18_sp hs18_a1 hs18_a3 hs18_t0 hs18_mem hs18_pres
    refine ⟨fSail, fCpu, preEvs ++ (mkEvent s17 i17 :: evs46), ?_, ?_, hf_pc, hf_pres, hf_a0, hf_out, hf_unch, ?_, ?_, ?_, ?_⟩
    · apply SailDWalk.step (by rfl) (by rfl) hst9 rfl hA10
      apply SailDWalk.step (by rfl) (by rfl) hst10 rfl hA11
      apply SailDWalk.step (by rfl) (by rfl) hst11 rfl hA12
      apply SailDWalk.step (by rfl) (by rfl) hst12 rfl hA13
      apply SailDWalk.step (by rfl) (by rfl) hst13 rfl hA14
      apply SailDWalk.step (by rfl) (by rfl) hst14 rfl hA15
      apply SailDWalk.step (by rfl) (by rfl) hst15 rfl hA16
      apply SailDWalk.step (by rfl) (by rfl) hst16 rfl hA17
      exact SailDWalk.step (by rfl) (by rfl) hst17 rfl hA18 hw46
    · have hPreLen : preEvs.length = 8 := rfl
      rw [List.length_append, hPreLen, List.length_cons, hLen46, ite_eq_right hEp]; omega
    · rw [List.flatMap_append, List.filter_append, hPreR, List.flatMap_cons, List.filter_append, hR46]
      simp [mkEvent, dataAccessesAt, ExecTrace.dataAccessesAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt]
    · rw [List.flatMap_append, List.filter_append, hPreW, List.flatMap_cons, List.filter_append, hW46]
      simp [mkEvent, dataAccessesAt, ExecTrace.dataAccessesAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt]
    · rw [List.filterMap_append, hPreC, List.filterMap_cons]
      dsimp only [mkEvent]
      rw [show targetAt s17 i17 = none from rfl, Option.map_none, hC46]; rfl
    · intro ev hev; rw [List.mem_append] at hev
      rcases hev with h1 | h2
      · exact hPreSp ev h1
      · rw [List.mem_cons] at h2
        rcases h2 with rfl | h2
        · dsimp only [mkEvent]; rw [hs17_sp]; exact hsub64_le
        · exact hSp46_ ev h2

/-! ## Fork Evaluators (`eval_capella`, `eval_electra`, `eval_fn`) -/

private theorem tmpOut_props (sp : Addr) (hLo : 0x80000000 + 64 ≤ sp.toNat) (hHi : sp.toNat ≤ 0x100000000)
    (hAlign : sp.toNat % 16 = 0) :
    let tmpOut : Nat := (sp - 32#64).toNat
    addr tmpOut = sp - 32#64 ∧ Fits tmpOut 8 ∧ tmpOut % 8 = 0 ∧
    (∀ j < 8, Within (sp - 64#64).toNat 64 (addr tmpOut + BitVec.ofNat 64 j)) := by
  have h32 : (32#64 : BitVec 64) ≤ sp := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have h64 : (64#64 : BitVec 64) ≤ sp := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hsub32 : (sp - 32#64).toNat = sp.toNat - 32 := by rw [BitVec.toNat_sub_of_le h32]; rfl
  have hsub64 : (sp - 64#64).toNat = sp.toNat - 64 := by rw [BitVec.toNat_sub_of_le h64]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [addr, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  · unfold Fits; omega
  · omega
  · intro j hj; unfold Within
    have h1 : (addr (sp - 32#64).toNat + BitVec.ofNat 64 j).toNat = sp.toNat - 32 + j := by
      simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [hsub32, Nat.mod_eq_of_lt (by omega : sp.toNat - 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    rw [h1, hsub64]; omega

private theorem tmpOut_apart_validator (sp : Addr) (val : Nat) (hFit : Fits val 128)
    (hLo : 0x80000000 + 64 ≤ sp.toNat) (hHi : sp.toNat ≤ 0x100000000)
    (hApart : ∀ p, Within (sp.toNat - 64) 64 p → ¬Within val 128 p) :
    Apart (sp - 32#64).toNat 8 val 128 := by
  have h32 : (32#64 : BitVec 64) ≤ sp := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hsub32 : (sp - 32#64).toNat = sp.toNat - 32 := by rw [BitVec.toNat_sub_of_le h32]; rfl
  rw [hsub32]
  unfold Apart; apply Classical.byContradiction; intro hnot
  obtain ⟨h1, h2⟩ : (sp.toNat - 32) + 8 > val ∧ val + 128 > sp.toNat - 32 := by
    rw [not_or] at hnot; exact ⟨Nat.lt_of_not_le hnot.1, Nat.lt_of_not_le hnot.2⟩
  by_cases hcmp : sp.toNat - 32 < val
  · apply hApart (addr val)
    · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hFit; omega)]; omega
    · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hFit; omega)]; omega
  · apply hApart (addr (sp.toNat - 32))
    · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem stack_filter_64 (e : Env) (hLo : 0x80000000 + 64 ≤ (e.cpu.reg 2#5).toNat)
    (hHi : (e.cpu.reg 2#5).toNat ≤ 0x100000000)
    (hSub : ∀ p, Within (e.cpu.reg 2#5 - 64#64).toNat 64 p → stack e p)
    (off : Nat) (hoff : off + 8 ≤ 64) :
    ((List.range 8).map (fun j => (e.cpu.reg 2#5 - BitVec.ofNat 64 (64 - off)) + BitVec.ofNat 64 j)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
  rw [List.filter_eq_nil_iff]; intro p hp
  simp only [List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  have hst : stack e ((e.cpu.reg 2#5 - BitVec.ofNat 64 (64 - off)) + BitVec.ofNat 64 j) := by
    apply hSub; unfold Within
    have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    have hboff : BitVec.ofNat 64 (64 - off) ≤ e.cpu.reg 2#5 :=
      BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    have h1 : ((e.cpu.reg 2#5 - BitVec.ofNat 64 (64 - off)) + BitVec.ofNat 64 j).toNat =
        (e.cpu.reg 2#5).toNat - (64 - off) + j := by
      rw [BitVec.toNat_add, BitVec.toNat_sub_of_le hboff, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 64 - off < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
    rw [h1, BitVec.toNat_sub_of_le h64, show (64#64 : BitVec 64).toNat = 64 from rfl]; omega
  simp [hst]

private theorem holdsU64_bool_bytes (mem : Lantern.Reference.Memory) (p : Nat) (b : Bool)
    (hHold : HoldsU64 mem p (if b then 1 else 0)) :
    ∀ k < 8, mem (addr (p + k)) = (if b then 1#64 else 0#64).extractLsb' (8 * k) 8 := by
  rcases hHold with ⟨_, hU64⟩
  have hlt0 := (mem (addr (p + 0))).isLt
  have hlt1 := (mem (addr (p + 1))).isLt
  have hlt2 := (mem (addr (p + 2))).isLt
  have hlt3 := (mem (addr (p + 3))).isLt
  have hlt4 := (mem (addr (p + 4))).isLt
  have hlt5 := (mem (addr (p + 5))).isLt
  have hlt6 := (mem (addr (p + 6))).isLt
  have hlt7 := (mem (addr (p + 7))).isLt
  have hsum : (mem (addr (p + 0))).toNat +
      256 * ((mem (addr (p + 1))).toNat +
      256 * ((mem (addr (p + 2))).toNat +
      256 * ((mem (addr (p + 3))).toNat +
      256 * ((mem (addr (p + 4))).toNat +
      256 * ((mem (addr (p + 5))).toNat +
      256 * ((mem (addr (p + 6))).toNat +
      256 * (mem (addr (p + 7))).toNat)))))) = if b then 1 else 0 := by
    simpa [u64At, readLE, byteAt, Nat.add_assoc] using hU64
  intro k hk
  cases hb : b
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsum ⊢
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply BitVec.eq_of_toNat_eq; rw [show ((0#64 : BitVec 64).extractLsb' (8 * 0) 8).toNat = 0 from rfl]; omega
    · apply BitVec.eq_of_toNat_eq; rw [show ((0#64 : BitVec 64).extractLsb' (8 * 1) 8).toNat = 0 from rfl]; omega
    · apply BitVec.eq_of_toNat_eq; rw [show ((0#64 : BitVec 64).extractLsb' (8 * 2) 8).toNat = 0 from rfl]; omega
    · apply BitVec.eq_of_toNat_eq; rw [show ((0#64 : BitVec 64).extractLsb' (8 * 3) 8).toNat = 0 from rfl]; omega
    · apply BitVec.eq_of_toNat_eq; rw [show ((0#64 : BitVec 64).extractLsb' (8 * 4) 8).toNat = 0 from rfl]; omega
    · apply BitVec.eq_of_toNat_eq; rw [show ((0#64 : BitVec 64).extractLsb' (8 * 5) 8).toNat = 0 from rfl]; omega
    · apply BitVec.eq_of_toNat_eq; rw [show ((0#64 : BitVec 64).extractLsb' (8 * 6) 8).toNat = 0 from rfl]; omega
    · apply BitVec.eq_of_toNat_eq; rw [show ((0#64 : BitVec 64).extractLsb' (8 * 7) 8).toNat = 0 from rfl]; omega
  · simp only [hb, ↓reduceIte] at hsum ⊢
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply BitVec.eq_of_toNat_eq; rw [show ((1#64 : BitVec 64).extractLsb' (8 * 0) 8).toNat = 1 from rfl]; omega
    · apply BitVec.eq_of_toNat_eq; rw [show ((1#64 : BitVec 64).extractLsb' (8 * 1) 8).toNat = 0 from rfl]; omega
    · apply BitVec.eq_of_toNat_eq; rw [show ((1#64 : BitVec 64).extractLsb' (8 * 2) 8).toNat = 0 from rfl]; omega
    · apply BitVec.eq_of_toNat_eq; rw [show ((1#64 : BitVec 64).extractLsb' (8 * 3) 8).toNat = 0 from rfl]; omega
    · apply BitVec.eq_of_toNat_eq; rw [show ((1#64 : BitVec 64).extractLsb' (8 * 4) 8).toNat = 0 from rfl]; omega
    · apply BitVec.eq_of_toNat_eq; rw [show ((1#64 : BitVec 64).extractLsb' (8 * 5) 8).toNat = 0 from rfl]; omega
    · apply BitVec.eq_of_toNat_eq; rw [show ((1#64 : BitVec 64).extractLsb' (8 * 6) 8).toNat = 0 from rfl]; omega
    · apply BitVec.eq_of_toNat_eq; rw [show ((1#64 : BitVec 64).extractLsb' (8 * 7) 8).toNat = 0 from rfl]; omega

set_option maxHeartbeats 800000 in
private theorem and_not_one_eq_self (x : Addr) (hx : x.toNat % 2 = 0) :
    x &&& ~~~(1 : Addr) = x := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : x[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      exact decide_eq_false (Nat.mod_two_ne_one.mpr hx)
    simp [h0]
  · have h1 : (18446744073709551614#64 : BitVec 64)[i] = true := by
      clear hx; revert hi0 hi; revert i; decide
    rw [BitVec.getElem_and, show ~~~(1 : Addr) = (18446744073709551614#64 : BitVec 64) from rfl, h1, Bool.and_true]

private theorem sub64_add32_bv (x : BitVec 64) : x - 64#64 + 32#64 = x - 32#64 := by bv_omega

private theorem sub_eq_add_sub64 (x z : BitVec 64) : x - z = 64#64 + ((x - 64#64) - z) := by bv_omega

private theorem eval_capella (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hCap : isElectraOrLater a.fork = false)
    (hFork : HasForkEnv e a.fork)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ ms f evs,
      SailDWalk e.canRead 0 e.sail e.cpu ms f evs ∧
      evs.length = stepBound m a ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 64) ∧
      f.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      f.reg 10#5 = (Status.OK : Addr) ∧
      HoldsU64 f.mem a.out (if isFullyWithdrawableBool m a then 1 else 0) ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem p = m p) ∧
      dataBytes e false evs =
        ([addr (a.validator + 48)] ++
          ((List.range 8).map (fun j => addr (a.validator + 120) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr a.balance + BitVec.ofNat 64 j))).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs =
        (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ∧
      calls e evs = ["lantern_has_eth1_withdrawal_credential"] := by
  rcases hFork with ⟨hText, hEntry, hBoard, hView, hImgRead, hCR, _hExecEq, hForkRest⟩
  simp only [hCap, Bool.false_eq_true, ↓reduceIte] at hForkRest
  rcases hForkRest with ⟨c1Base, hi1, lo1, _hReloc0, hC1Name, hCallee1, hPlaced,
    hC1Win, hC1Align, hC1Props, hC1Bytes⟩
  have hB0 : ScalarBoard e.sail := hBoard ▸ hadmBase.board
  have hA0 : StateAgrees e.canRead e.sail e.cpu := hView ▸ hadmBase.view
  have hImg : ∀ p, Within e.base.toNat 68 p → e.canRead p 1 = true := fun p hp =>
    (hImgRead ▸ hadmBase.imageRead) p (by have hsz : bytes0.size = 68 := rfl; simpa [image, hText, hsz] using hp)
  have hPl : RAMWindow e.base 68 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 68, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 i := by
    have hsz : bytes0.size = 68 := rfl; simpa [hsz] using (hPlaced ▸ hadmBase.placed)
  rcases hPl with ⟨hBaseWin, hBase4, hCode0⟩
  have hBound : e.bound = 64 := by
    have hsb := hadmBase.stackBound; simp only [spec, IsFullyWithdrawableValidator.spec, hCap] at hsb; exact hsb
  have hSpRange : 0x80000000 + 64 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have hsr := hadmBase.stackRAM
    dsimp only [spec, IsFullyWithdrawableValidator.spec] at hsr
    have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    rw [hr2, hCap] at hsr; simpa using hsr
  have hSub64 : ∀ p, Within (e.cpu.reg 2#5 - 64#64).toNat 64 p → stack e p := fun p hp => by
    unfold stack; rw [hBound]; unfold Within at hp
    have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    rw [BitVec.toNat_sub_of_le h64, show (64#64 : BitVec 64).toNat = 64 from rfl] at hp
    have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    exact ⟨hp.1, by rw [hr2]; omega⟩
  obtain ⟨m9, s9, evsPre, hPreLen, hB9, hA9, hPc9, hRa9, hSp9, hA0_9, hA1_9,
      hMem9_val, hMem9_bal, hMem9_ep, hMem9_out, hMem9_ra, hCode9, hOutside9, hPres9,
      hPreLift, hReadsPre, hWritesPre, hCallsPre, hLowPre⟩ :=
    eval_caller_prefix e m a hi1 lo1 c1Base hText hEntry hBoard hView hImgRead hPlaced hCallee1 hC1Align hadmBase
  -- Execute lantern_has_eth1_withdrawal_credential on c1Args := ⟨a.validator, tmpOut⟩
  let tmpOut : Nat := (e.cpu.reg 2#5 - 32#64).toNat
  obtain ⟨htmpOut_addr, htmpOut_fit, htmpOut_mod8, htmpOut_inStack⟩ :=
    tmpOut_props (e.cpu.reg 2#5) hSpRange.1 hSpRange.2 hadmBase.spAligned
  have htmpOut_apart : Apart tmpOut 8 a.validator 128 :=
    tmpOut_apart_validator (e.cpu.reg 2#5) a.validator hEnt.2.2.1 hSpRange.1 hSpRange.2
      (fun p hp => (hadmBase.stackApart p (hSub64 p (by
        have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
        unfold Within at hp ⊢; rw [BitVec.toNat_sub_of_le h64, show (64#64 : BitVec 64).toNat = 64 from rfl]; exact hp))).2.1 ∘ Or.inl)
  let a1 : HasEth1WithdrawalCredential.Args := ⟨a.validator, tmpOut⟩
  have ha1Ent : HasEth1WithdrawalCredential.spec.entry s9.mem a1 :=
    ⟨hEnt.2.1, hEnt.2.2.1, htmpOut_mod8, htmpOut_fit, htmpOut_apart⟩
  have hC1Img : ∀ p, Within c1Base.toNat 16 p → e.canRead p 1 = true := fun p hp => (hC1Props p hp).1
  have hMem9_c1 : ∀ i < 16, s9.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec := fun i hi => by
    have hnot : ¬Within (s9.reg 2#5).toNat 64 (c1Base + BitVec.ofNat 64 i) := fun hw => by
      have hc1 : Within c1Base.toNat 16 (c1Base + BitVec.ofNat 64 i) := by
        unfold Within; have := hC1Win.noWrap
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]; omega
      apply (hC1Props _ hc1).2.1
      apply hSub64; rwa [← hSp9]
    rw [hOutside9 _ hnot, ← hadmBase.memory]; exact hC1Bytes i hi
  have hMem9_c1_2 : ∀ i < C1Bytes.size, s9.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec :=
    hMem9_c1
  have hRa9Even : (s9.reg 1#5).toNat % 2 = 0 := by
    have hbw := hBaseWin.noWrap
    rw [hRa9, BitVec.toNat_add, show (22#64 : BitVec 64).toNat = 22 from rfl,
      Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]; omega
  have hReadVal48 : e.canRead (s9.reg 10#5 + 48#64) 1 = true := by
    rw [hA0_9]
    have h48 : addr a.validator + 48#64 = addr (a.validator + 48) := by
      apply BitVec.eq_of_toNat_eq; have hv := hEnt.2.2.1; unfold Fits at hv
      simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.validator + 48 < 2 ^ 64)]
    rw [h48]; apply hadmBase.readPerm; left; change Within a.validator 128 _
    simpa only [BitVec.add_zero] using addr_within_sub hEnt.2.2.1 (off := 48) (j := 0) (by omega) (by omega)
  have hWin0 : RAMWindow (s9.reg 10#5 + 48#64) 1 := hCR _ hReadVal48
  obtain ⟨m10, he1_0, hB10, hA10⟩ :=
    ExecTrace.e1Step_0 m9 s9 c1Base hB9 hA9 hC1Win hC1Align hC1Img hMem9_c1 (by rw [hPc9, BitVec.add_zero]) hWin0
      (ExecTrace.canReadSpan_of fun j hj => by have hj0 : j = 0 := (by omega); subst hj0; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hReadVal48)
  let es1 := ExecTrace.cpuStep s9 ExecTrace.e1Inst0
  have hes1_def : es1 = cpuPut (cpuAdvance s9 4) 12#5 ((s9.mem (s9.reg 10#5 + 48#64)).zeroExtend 64) := rfl
  have hes1_pc : es1.pc = c1Base + BitVec.ofNat 64 4 := by
    rw [hes1_def, cpuPut_pc, cpuAdvance_pc, hPc9]
  have hes1_mem : ∀ i < 16, es1.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec := fun i hi => by
    rw [hes1_def, cpuPut_mem, cpuAdvance_mem]; exact hMem9_c1 i hi
  obtain ⟨m11, he1_1, hB11, hA11⟩ :=
    ExecTrace.e1Step_1 m10 es1 c1Base hB10 hA10 hC1Win hC1Align hC1Img hes1_mem hes1_pc
  let es2 := ExecTrace.cpuStep es1 ExecTrace.e1Inst1
  have hes2_def : es2 = cpuPut (cpuAdvance es1 2) 12#5 (es1.reg 12#5 + 0xffffffffffffffff#64) := rfl
  have hes2_pc : es2.pc = c1Base + BitVec.ofNat 64 6 := by
    rw [hes2_def, cpuPut_pc, cpuAdvance_pc, hes1_pc, BitVec.add_assoc]; rfl
  have hes2_mem : ∀ i < 16, es2.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec := fun i hi => by
    rw [hes2_def, cpuPut_mem, cpuAdvance_mem]; exact hes1_mem i hi
  obtain ⟨m12, he1_2, hB12, hA12⟩ :=
    ExecTrace.e1Step_2 m11 es2 c1Base hB11 hA11 hC1Win hC1Align hC1Img hes2_mem hes2_pc
  let es3 := ExecTrace.cpuStep es2 ExecTrace.e1Inst2
  have hes3_def : es3 = cpuPut (cpuAdvance es2 4) 12#5 (if (es2.reg 12#5).toNat < 1 then 1#64 else 0#64) := rfl
  have hes3_pc : es3.pc = c1Base + BitVec.ofNat 64 10 := by
    rw [hes3_def, cpuPut_pc, cpuAdvance_pc, hes2_pc, BitVec.add_assoc]; rfl
  have hes3_mem : ∀ i < 16, es3.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec := fun i hi => by
    rw [hes3_def, cpuPut_mem, cpuAdvance_mem]; exact hes2_mem i hi
  have hes3_a11 : es3.reg 11#5 = addr tmpOut := by
    rw [htmpOut_addr]
    have h1 : es1.reg 11#5 = e.cpu.reg 2#5 - 32#64 := by
      rw [hes1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hA1_9
    have h2 : es2.reg 11#5 = e.cpu.reg 2#5 - 32#64 := by
      rw [hes2_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h1
    rw [hes3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h2
  have hEWin3 : RAMWindow (es3.reg 11#5) 8 := by
    rw [hes3_a11]; exact ExecTrace.ramWindow_of_canRead8 e.canRead hCR htmpOut_fit
      (fun j hj => (hadmBase.stackPerm _ (hSub64 _ (htmpOut_inStack j hj))).1)
  have hEAlign3 : (es3.reg 11#5).toNat % 8 = 0 := by
    rw [hes3_a11, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by unfold Fits at htmpOut_fit; omega)]; exact htmpOut_mod8
  obtain ⟨m13, he1_3, hB13, hA13⟩ :=
    ExecTrace.e1Step_3 m12 es3 c1Base hB12 hA12 hC1Win hC1Align hC1Img hes3_mem hes3_pc hEWin3 hEAlign3
  let es4 := ExecTrace.cpuStep es3 ExecTrace.e1Inst3
  have hes4_def : es4 = { cpuAdvance es3 2 with mem := ExecTrace.store64Mem es3.mem (es3.reg 11#5) (es3.reg 12#5) } := rfl
  have hes4_pc : es4.pc = c1Base + BitVec.ofNat 64 12 := by
    rw [hes4_def, cpu_with_mem_pc, cpuAdvance_pc, hes3_pc, BitVec.add_assoc]; rfl
  have hes4_mem : ∀ i < 16, es4.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec := fun i hi => by
    rw [hes4_def]; dsimp only
    rw [ExecTrace.store64Mem_outside _ _ _ hEWin3.noWrap _ (fun hw => by
      have hc1 : Within c1Base.toNat 16 (c1Base + BitVec.ofNat 64 i) := by
        unfold Within; have := hC1Win.noWrap
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]; omega
      apply (hC1Props _ hc1).2.1
      rw [hes3_a11, htmpOut_addr] at hw; apply hSub64; unfold Within at hw ⊢
      have h32 : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
      have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
      rw [BitVec.toNat_sub_of_le h32, show (32#64 : BitVec 64).toNat = 32 from rfl] at hw
      rw [BitVec.toNat_sub_of_le h64, show (64#64 : BitVec 64).toNat = 64 from rfl]; omega)]
    exact hes3_mem i hi
  obtain ⟨m14, he1_4, hB14, hA14⟩ :=
    ExecTrace.e1Step_4 m13 es4 c1Base hB13 hA13 hC1Win hC1Align hC1Img hes4_mem hes4_pc
  let es5 := ExecTrace.cpuStep es4 ExecTrace.e1Inst4
  have hes5_def : es5 = cpuPut (cpuAdvance es4 2) 10#5 0#64 := rfl
  have hes5_pc : es5.pc = c1Base + BitVec.ofNat 64 14 := by
    rw [hes5_def, cpuPut_pc, cpuAdvance_pc, hes4_pc, BitVec.add_assoc]; rfl
  have hes5_ra : es5.reg 1#5 = e.base + 22#64 := by
    have h1 : es1.reg 1#5 = e.base + 22#64 := by
      rw [hes1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hRa9
    have h2 : es2.reg 1#5 = e.base + 22#64 := by
      rw [hes2_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h1
    have h3 : es3.reg 1#5 = e.base + 22#64 := by
      rw [hes3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h2
    have h4 : es4.reg 1#5 = e.base + 22#64 := by
      rw [hes4_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg]; exact h3
    rw [hes5_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact h4
  have hes5_mem : ∀ i < 16, es5.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec := fun i hi => by
    rw [hes5_def, cpuPut_mem, cpuAdvance_mem]; exact hes4_mem i hi
  obtain ⟨f1Sail, he1_5, hBF1, hAF1⟩ :=
    ExecTrace.e1Step_5 m14 es5 c1Base hB14 hA14 hC1Win hC1Align hC1Img hes5_mem hes5_pc hRa9Even
  let f1Cpu := ExecTrace.cpuStep es5 ExecTrace.e1Inst5
  have hf1_eq_e1 : Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep es5 ExecTrace.e1Inst5 = f1Cpu := by
    change { es5 with pc := es5.reg 1#5 &&& ~~~(1 : Addr) } = { es5 with pc := es5.reg 1#5 }
    rw [and_not_one_eq_self (es5.reg 1#5) (by rw [hes5_ra, ← hRa9]; exact hRa9Even)]
  let e1 : Contract.Env :=
    { sail := m9, cpu := s9, base := c1Base, textBytes := 16, entryOffset := 0, bound := 0,
      calleeName := e.calleeName,
      view := StateAgrees e.canRead m9 s9,
      board := ScalarBoard m9,
      placed := RAMWindow c1Base 16 ∧ c1Base.toNat % 4 = 0 ∧
        ∀ i < 16, s9.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec,
      imageRead := ∀ p, Within c1Base.toNat 16 p → e.canRead p 1 = true,
      canRead := e.canRead, canWrite := e.canWrite,
      execRun := Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.SailWalk e.canRead }
  have hc1HasIm : Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.HasImage e1 ⟨none, .mainnet, some .capella, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCR, rfl⟩
  have hc1Adm : Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.machine.admissible e1 s9.mem a1 := by
    refine ⟨⟨⟨none, .mainnet, some .capella, 0⟩, by decide, hc1HasIm⟩, ?_⟩
    exact
      { board := hB9, view := hA9, placed := ⟨hC1Win, hC1Align, hMem9_c1⟩,
        imageRead := fun p hp => hC1Img p (by simpa [image, e1] using hp),
        memory := fun _ => rfl, pc := by simpa [e1] using hPc9, argCount := by simp [HasEth1WithdrawalCredential.argsList],
        argRegs := fun i hi => by
          simp only [HasEth1WithdrawalCredential.argsList, List.length_cons, List.length_nil] at hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · simpa [e1, a1, HasEth1WithdrawalCredential.argsList] using hA0_9
          · rw [show BitVec.ofNat 5 (10 + 1) = 11#5 from rfl]
            dsimp only [e1, a1, HasEth1WithdrawalCredential.argsList, List.getElem_cons_succ, List.getElem_cons_zero]
            exact hA1_9.trans htmpOut_addr.symm,
        argFit := fun x hx => by
          simp only [HasEth1WithdrawalCredential.argsList, a1, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · have hfv : Fits a.validator 128 := hEnt.2.2.1; unfold Fits at *; omega
          · unfold Fits at *; omega,
        spAligned := by
          have h16 := hadmBase.spAligned
          have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
          rw [hr2] at h16
          have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
          change (s9.reg 2#5).toNat % 16 = 0
          rw [hSp9, BitVec.toNat_sub_of_le h64, show (64#64 : BitVec 64).toNat = 64 from rfl]; omega,
        stackBound := rfl,
        stackRAM := by
          have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
          change 0x80000000 + 0 ≤ (s9.reg 2#5).toNat ∧ (s9.reg 2#5).toNat ≤ 0x100000000
          rw [hSp9, BitVec.toNat_sub_of_le h64, show (64#64 : BitVec 64).toNat = 64 from rfl]; omega,
        raEven := hRa9Even,
        stackApart := fun p hp => by exfalso; simp only [stack, e1] at hp; omega,
        dataApart := fun p hp hc => by
          change Within tmpOut 8 p at hp
          have hst : stack e p := hSub64 p (by
            unfold Within at hp ⊢; dsimp only [tmpOut] at hp
            have h32 : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
            have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
            rw [BitVec.toNat_sub_of_le h32, show (32#64 : BitVec 64).toNat = 32 from rfl] at hp
            rw [BitVec.toNat_sub_of_le h64, show (64#64 : BitVec 64).toNat = 64 from rfl]; omega)
          exact (hC1Props p (by simpa [image, e1] using hc)).2.1 hst,
        stackPerm := fun p hp => by exfalso; simp only [stack, e1] at hp; omega,
        readPerm := fun p hp => by
          change Within a.validator 128 p at hp; exact hadmBase.readPerm p (Or.inl hp),
        writePerm := fun p hp => by
          change Within tmpOut 8 p at hp
          have hst : stack e p := hSub64 p (by
            unfold Within at hp ⊢; dsimp only [tmpOut] at hp
            have h32 : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
            have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
            rw [BitVec.toNat_sub_of_le h32, show (32#64 : BitVec 64).toNat = 32 from rfl] at hp
            rw [BitVec.toNat_sub_of_le h64, show (64#64 : BitVec 64).toNat = 64 from rfl]; omega)
          exact hadmBase.stackPerm p hst }
  obtain ⟨_, hUnique1⟩ :=
    Lantern.RISCV64.lantern_has_eth1_withdrawal_credential.equal e1 s9.mem a1 ha1Ent hc1Adm
  let evsE1 : List Event :=
    [⟨s9.pc, s9.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt s9 ExecTrace.e1Inst0, none⟩,
     ⟨es1.pc, es1.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt es1 ExecTrace.e1Inst1, none⟩,
     ⟨es2.pc, es2.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt es2 ExecTrace.e1Inst2, none⟩,
     ⟨es3.pc, es3.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt es3 ExecTrace.e1Inst3, none⟩,
     ⟨es4.pc, es4.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt es4 ExecTrace.e1Inst4, none⟩,
     ⟨es5.pc, es5.reg 2#5, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.dataAccessesAt es5 ExecTrace.e1Inst5, none⟩]
  have hf1_eq_e1' : Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep es5 ExecTrace.e1Inst5 = f1Cpu := by
    change { es5 with pc := es5.reg 1#5 &&& ~~~(1 : Addr) } = { es5 with pc := es5.reg 1#5 }
    rw [and_not_one_eq_self (es5.reg 1#5) (by rw [hes5_ra, ← hRa9]; exact hRa9Even)]
  have hAF1_e1 : StateAgrees e.canRead f1Sail (Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep es5 ExecTrace.e1Inst5) := by
    rwa [hf1_eq_e1']
  have hwE1 : Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.SailWalk e.canRead m9 s9 f1Sail
      (Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep es5 ExecTrace.e1Inst5) evsE1 :=
    .step (fun h => by cases h) he1_0 rfl hA10
      (.step (fun h => by cases h) he1_1 rfl hA11
        (.step (fun h => by cases h) he1_2 rfl hA12
          (.step (fun h => by cases h) he1_3 rfl hA13
            (.step (fun h => by cases h) he1_4 rfl hA14
              (.last rfl he1_5 rfl hAF1_e1)))))
  obtain ⟨hMatch1, hRet1⟩ := hUnique1 ⟨f1Sail, Lantern.Proofs.RISCV64.lantern_has_eth1_withdrawal_credential.cpuStep es5 ExecTrace.e1Inst5⟩ _ ⟨evsE1, hwE1, rfl⟩
  have hf1_pc : f1Cpu.pc = e.base + 22#64 := hes5_ra
  have hf1_sp : f1Cpu.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    have h2 := hRet1.2 2 (by simp [lp64dPreservedRegs])
    dsimp only at h2; rw [hf1_eq_e1'] at h2; change f1Cpu.reg 2#5 = s9.reg 2#5 at h2; exact h2.trans hSp9
  have hf1_pres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → f1Cpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := fun r hr hr2 => by
    have hr' := hRet1.2 r hr
    dsimp only at hr'; rw [hf1_eq_e1'] at hr'
    exact (hr' : f1Cpu.reg (BitVec.ofNat 5 r) = s9.reg (BitVec.ofNat 5 r)).trans (hPres9 r hr hr2)
  have hf1_unch : ∀ p, ¬Within tmpOut 8 p → f1Cpu.mem p = s9.mem p := fun p hnw => by
    have h := hMatch1.unchanged p hnw (by simp [HasEth1WithdrawalCredential.spec])
      (by intro hst; change stack e1 p at hst; unfold stack at hst; dsimp only [e1] at hst; omega)
    dsimp only [project] at h
    rwa [hf1_eq_e1'] at h
  have hf1_outsideStk : ∀ p, ¬stack e p → f1Cpu.mem p = m p := fun p hns => by
    have hnw : ¬Within tmpOut 8 p := fun hw => hns (hSub64 p (by
      unfold Within at hw ⊢; dsimp only [tmpOut] at hw
      have h32 : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
      have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
      rw [BitVec.toNat_sub_of_le h32, show (32#64 : BitVec 64).toNat = 32 from rfl] at hw
      rw [BitVec.toNat_sub_of_le h64, show (64#64 : BitVec 64).toNat = 64 from rfl]; omega))
    rw [hf1_unch p hnw]; exact hOutside9 p (fun hw => hns (hSub64 p (by rw [hSp9] at hw; exact hw)))
  have hf1_slot_unch (off : Nat) (hoff : off + 8 ≤ 64) (hDisj : off + 8 ≤ 32 ∨ 40 ≤ off) (j : Nat) (hj : j < 8) :
      f1Cpu.mem (f1Cpu.reg 2#5 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        s9.mem (s9.reg 2#5 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    rw [hf1_sp, ← hSp9]; apply hf1_unch; intro hw; unfold Within at hw
    have h32 : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    have hjn : (s9.reg 2#5 + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 64 + off + j := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, hSp9, BitVec.toNat_sub_of_le h64,
        show (64#64 : BitVec 64).toNat = 64 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hjn] at hw; dsimp only [tmpOut] at hw
    rw [BitVec.toNat_sub_of_le h32, show (32#64 : BitVec 64).toNat = 32 from rfl] at hw; omega
  have hf1_val : ∀ j < 8, f1Cpu.mem (f1Cpu.reg 2#5 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8 := fun j hj => by
    simpa only [BitVec.add_zero] using (hf1_slot_unch 0 (by omega) (Or.inl (by omega)) j hj).trans
      (by simpa only [BitVec.add_zero] using hMem9_val j hj)
  have hf1_bal : ∀ j < 8, f1Cpu.mem (f1Cpu.reg 2#5 + 8#64 + BitVec.ofNat 64 j) = (addr a.balance).extractLsb' (8 * j) 8 := fun j hj =>
    (hf1_slot_unch 8 (by omega) (Or.inl (by omega)) j hj).trans (hMem9_bal j hj)
  have hf1_ep : ∀ j < 8, f1Cpu.mem (f1Cpu.reg 2#5 + 16#64 + BitVec.ofNat 64 j) = (addr a.epoch).extractLsb' (8 * j) 8 := fun j hj =>
    (hf1_slot_unch 16 (by omega) (Or.inl (by omega)) j hj).trans (hMem9_ep j hj)
  have hf1_out : ∀ j < 8, f1Cpu.mem (f1Cpu.reg 2#5 + 24#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8 := fun j hj =>
    (hf1_slot_unch 24 (by omega) (Or.inl (by omega)) j hj).trans (hMem9_out j hj)
  have hf1_ra : ∀ j < 8, f1Cpu.mem (f1Cpu.reg 2#5 + 48#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := fun j hj =>
    (hf1_slot_unch 48 (by omega) (Or.inr (by omega)) j hj).trans (hMem9_ra j hj)
  have hf1_code : ∀ i < 68, f1Cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hi1 lo1 i := fun i hi => by
    have hstk_i : ¬stack e (e.base + BitVec.ofNat 64 i) := fun hst => (hadmBase.stackApart _ hst).1 (by
      unfold image Within; rw [hText]; have hsz : bytes0.size = 68 := rfl; have := hBaseWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    have hnot_tmp : ¬Within tmpOut 8 (e.base + BitVec.ofNat 64 i) := fun hw => hstk_i (hSub64 _ (by
      unfold Within at hw ⊢; dsimp only [tmpOut] at hw
      have h32 : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
      have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
      rw [BitVec.toNat_sub_of_le h32, show (32#64 : BitVec 64).toNat = 32 from rfl] at hw
      rw [BitVec.toNat_sub_of_le h64, show (64#64 : BitVec 64).toNat = 64 from rfl]; omega))
    rw [hf1_unch _ hnot_tmp]
    exact hCode9 i hi
  have hf1_cred : ∀ j < 8, f1Cpu.mem (f1Cpu.reg 2#5 + 32#64 + BitVec.ofNat 64 j) =
      (if credBool m a then 1#64 else 0#64).extractLsb' (8 * j) 8 := by
    have h48_s9 : s9.mem (addr (a.validator + 48)) = m (addr (a.validator + 48)) := by
      apply hOutside9; intro hw; refine (hadmBase.stackApart _ (hSub64 _ (by rwa [← hSp9]))).2.1 (Or.inl ?_)
      change Within a.validator 128 _
      simpa only [BitVec.add_zero] using addr_within_sub hEnt.2.2.1 (off := 48) (by omega : 48 + 8 ≤ 128) (by omega : 0 < 8)
    have hEq1 : HasEth1WithdrawalCredential.hasEth1Bool s9.mem a1 = credBool m a := by
      simp only [credBool, hCap, Bool.false_eq_true, ↓reduceIte,
        HasEth1WithdrawalCredential.hasEth1Bool_eq, a1, h48_s9]
    have hHold : HoldsU64 f1Cpu.mem tmpOut (if credBool m a then 1 else 0) := by
      have hu := hMatch1.result.2
      dsimp only [HasEth1WithdrawalCredential.spec, HasEth1WithdrawalCredential.result, project] at hu
      rw [hf1_eq_e1', hEq1] at hu; exact hu
    intro j hj
    have heq_addr : f1Cpu.reg 2#5 + 32#64 + BitVec.ofNat 64 j = addr (tmpOut + j) := by
      rw [hf1_sp, sub64_add32_bv]; apply BitVec.eq_of_toNat_eq
      have h32 : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
      unfold Fits at htmpOut_fit
      rw [addr, BitVec.toNat_add, BitVec.toNat_sub_of_le h32, show (32#64 : BitVec 64).toNat = 32 from rfl,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : tmpOut + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      dsimp only [tmpOut]
      first | rw [BitVec.toNat_sub_of_le h32] | rw [BitVec.toNat_sub_of_le h32le]
      rfl
    rw [heq_addr]
    exact holdsU64_bool_bytes f1Cpu.mem tmpOut (credBool m a) hHold j hj
  -- Step caller_tail from (f1Sail, f1Cpu)
  obtain ⟨fSail, fCpu, evsTail, hwTail, hTailLen, hf_pc, hf_pres, hf_a0, hf_out, hf_unch,
      hTailR, hTailW, hTailC, hTailSp⟩ :=
    eval_caller_tail e m a hi1 lo1 f1Sail f1Cpu hText hCR hBaseWin hBase4 hImg hadmBase hEnt
      hBF1 hAF1 hf1_pc hf1_sp hf1_val hf1_bal hf1_ep hf1_out hf1_cred hf1_ra hf1_code hf1_outsideStk hf1_pres
  let evsC1 : List Event :=
    [mkEvent s9 ExecTrace.e1Inst0, mkEvent es1 ExecTrace.e1Inst1, mkEvent es2 ExecTrace.e1Inst2,
     mkEvent es3 ExecTrace.e1Inst3, mkEvent es4 ExecTrace.e1Inst4, mkEvent es5 ExecTrace.e1Inst5]
  have hwC1 : SailDWalk e.canRead 1 m9 s9 fSail fCpu (evsC1 ++ evsTail) := by
    apply SailDWalk.step (by rfl) (by rfl) he1_0 rfl hA10
    apply SailDWalk.step (by rfl) (by rfl) he1_1 rfl hA11
    apply SailDWalk.step (by rfl) (by rfl) he1_2 rfl hA12
    apply SailDWalk.step (by rfl) (by rfl) he1_3 rfl hA13
    apply SailDWalk.step (by rfl) (by rfl) he1_4 rfl hA14
    exact SailDWalk.ret (by rfl) he1_5 rfl hAF1 hwTail
  have hw0 := hPreLift fSail fCpu (evsC1 ++ evsTail) hwC1
  let evs := evsPre ++ (evsC1 ++ evsTail)
  have hLen : evs.length = stepBound m a := by
    dsimp only [evs, stepBound]; simp only [hCap, Bool.false_eq_true, ↓reduceIte, List.length_append, hPreLen, hTailLen]
    dsimp only [evsC1]; simp; omega
  have hStkLe : ∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 64 := by
    intro ev hev; dsimp only [evs] at hev; simp only [List.mem_append] at hev
    rcases hev with h1 | h2 | h3
    · exact hLowPre ev h1
    · dsimp only [evsC1] at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      have hsub64 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 64#64)).toNat = 64 := by
        have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
        have hle : e.cpu.reg 2#5 - 64#64 ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_sub_of_le h64]; omega)
        rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_sub_of_le h64, show (64#64 : BitVec 64).toNat = 64 from rfl]; omega
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [mkEvent, hSp9, hsub64]
      · have hsp1 : es1.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hes1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp9
        simp [mkEvent, hsp1, hsub64]
      · have hsp1 : es1.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hes1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp9
        have hsp2 : es2.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hes2_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hsp1
        simp [mkEvent, hsp2, hsub64]
      · have hsp1 : es1.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hes1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp9
        have hsp2 : es2.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hes2_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hsp1
        have hsp3 : es3.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hes3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hsp2
        simp [mkEvent, hsp3, hsub64]
      · have hsp1 : es1.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hes1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp9
        have hsp2 : es2.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hes2_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hsp1
        have hsp3 : es3.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hes3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hsp2
        have hsp4 : es4.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hes4_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg]; exact hsp3
        simp [mkEvent, hsp4, hsub64]
      · have hsp1 : es1.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hes1_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hSp9
        have hsp2 : es2.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hes2_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hsp1
        have hsp3 : es3.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hes3_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hsp2
        have hsp4 : es4.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hes4_def, ExecTrace.cpu_with_mem_reg, cpuAdvance_reg]; exact hsp3
        have hsp5 : es5.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by rw [hes5_def, cpuPut_reg, cpuAdvance_reg]; simp (config := {decide := true}) only [↓reduceIte]; exact hsp4
        simp [mkEvent, hsp5, hsub64]
    · exact hTailSp ev h3
  have hf_unch_s : ∀ p, ¬Within a.out 8 p → ¬stack e p → fCpu.mem p = m p := hf_unch
  have hf0 := stack_filter_64 e hSpRange.1 hSpRange.2 hSub64 0 (by omega)
  have hf8 := stack_filter_64 e hSpRange.1 hSpRange.2 hSub64 8 (by omega)
  have hf16 := stack_filter_64 e hSpRange.1 hSpRange.2 hSub64 16 (by omega)
  have hf24 := stack_filter_64 e hSpRange.1 hSpRange.2 hSub64 24 (by omega)
  have hf32 := stack_filter_64 e hSpRange.1 hSpRange.2 hSub64 32 (by omega)
  have hf48 := stack_filter_64 e hSpRange.1 hSpRange.2 hSub64 48 (by omega)
  have hReads : dataBytes e false evs =
      ([addr (a.validator + 48)] ++
        ((List.range 8).map (fun j => addr (a.validator + 120) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr a.balance + BitVec.ofNat 64 j))).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    unfold dataBytes; dsimp only [evs]
    have hfnR : (fun a : DataAccess => a.write == false) = (fun da => !da.write) := by
      funext x; cases x.write <;> rfl
    rw [hfnR, List.flatMap_append, List.flatMap_append, List.filter_append, List.filter_append,
      List.flatMap_append, List.flatMap_append, List.filter_append, List.filter_append,
      hReadsPre, hTailR]
    have hRC1 : (evsC1.flatMap Event.accesses).filter (fun da => !da.write) =
        [{ write := false, address := addr (a.validator + 48), bytes := 1 }] := by
      dsimp only [evsC1]
      simp [mkEvent, dataAccessesAt, ExecTrace.dataAccessesAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt, hA0_9,
        show addr a.validator + 48#64 = addr (a.validator + 48) from by
          apply BitVec.eq_of_toNat_eq; have := hEnt.2.2.1; unfold Fits at this
          simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : a.validator + 48 < 2 ^ 64)]]
    rw [hRC1]
    simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
      List.filter_append, hf0, hf8, hf16, hf24, hf32, hf48, List.nil_append, List.append_nil,
      List.range_one, List.map_singleton, BitVec.add_zero]
    simp only [← List.filter_append, List.nil_append, List.append_assoc]
  have hWrites : dataBytes e true evs = (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) := by
    unfold dataBytes; dsimp only [evs]
    have hfnW : (fun a : DataAccess => a.write == true) = (fun da => da.write) := by
      funext x; cases x.write <;> rfl
    rw [hfnW, List.flatMap_append, List.flatMap_append, List.filter_append, List.filter_append,
      List.flatMap_append, List.flatMap_append, List.filter_append, List.filter_append,
      hWritesPre, hTailW]
    have hWC1 : (evsC1.flatMap Event.accesses).filter (fun da => da.write) =
        [{ write := true, address := e.cpu.reg 2#5 - 32#64, bytes := 8 }] := by
      dsimp only [evsC1]
      simp [mkEvent, dataAccessesAt, ExecTrace.dataAccessesAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.dataAccessesAt,
        show es3.reg 11#5 = e.cpu.reg 2#5 - 32#64 from by rw [hes3_a11, htmpOut_addr]]
    rw [hWC1]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
      List.filter_append, hf0, hf8, hf16, hf24, hf32, hf48, List.nil_append, List.append_nil]
    rw [List.filter_eq_self.mpr]
    intro p hp; simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    have hw : spec.writable m a (addr a.out + BitVec.ofNat 64 k) := by
      dsimp only [spec, IsFullyWithdrawableValidator.spec, writable]
      simpa only [Nat.add_zero] using addr_within_sub hEnt.2.2.2.2.2.2.2.2.1 (off := 0) (by omega) hk
    have hns : ¬stack e (addr a.out + BitVec.ofNat 64 k) := fun hst => (hadmBase.stackApart _ hst).2.2 hw
    have hni : ¬image e (addr a.out + BitVec.ofNat 64 k) := hadmBase.dataApart _ hw
    simp [hns, hni]
  have hCalls : calls e evs = ["lantern_has_eth1_withdrawal_credential"] := by
    unfold calls; dsimp only [evs]
    rw [List.filterMap_append, List.filterMap_append, hCallsPre, hTailC, hC1Name]
    have hCC1 : evsC1.filterMap (fun ev => ev.target.map e.calleeName) = [] := by
      dsimp only [evsC1]
      simp [mkEvent, targetAt, ExecTrace.targetAt,
        Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.targetAt]
    rw [hCC1]; rfl
  exact ⟨fSail, fCpu, evs, hw0, hLen, hStkLe, hf_pc, hf_pres, hf_a0, hf_out, hf_unch_s, hReads, hWrites, hCalls⟩

private theorem filter_subset_and {α : Type} (l : List α) (p q r : α → Bool)
    (hpq : ∀ x, p x = true → q x = true) :
    l.filter (fun x => !q x && !r x) = (l.filter (fun x => !p x)).filter (fun x => !q x && !r x) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases hx : p x = true
    · have hqx : q x = true := hpq x hx
      simp [hx, hqx, ih]
    · simp only [Bool.not_eq_true] at hx
      simp [hx]
      by_cases hq : q x = true <;> by_cases hr : r x = true <;> simp [hq, hr, ih]

set_option maxHeartbeats 800000 in
private theorem eval_electra (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hElec : isElectraOrLater a.fork = true)
    (hFork : HasForkEnv e a.fork)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) :
    ∃ ms f evs,
      SailDWalk e.canRead 0 e.sail e.cpu ms f evs ∧
      evs.length = stepBound m a ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128) ∧
      f.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      f.reg 10#5 = (Status.OK : Addr) ∧
      HoldsU64 f.mem a.out (if isFullyWithdrawableBool m a then 1 else 0) ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem p = m p) ∧
      dataBytes e false evs =
        ([addr (a.validator + 48)] ++
          (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then []
           else [addr (a.validator + 48)]) ++
          ((List.range 8).map (fun j => addr (a.validator + 120) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr a.balance + BitVec.ofNat 64 j))).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs = (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ∧
      calls e evs =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          ["lantern_has_execution_withdrawal_credential",
           "lantern_has_eth1_withdrawal_credential"]
        else
          ["lantern_has_execution_withdrawal_credential",
           "lantern_has_eth1_withdrawal_credential",
           "lantern_has_compounding_withdrawal_credential",
           "lantern_is_compounding_withdrawal_credential"]) := by
  rcases hFork with ⟨hText, hEntry, hBoard, hView, hImgRead, hCR, _hExecEq, hBody⟩
  simp only [hElec, ↓reduceIte] at hBody
  rcases hBody with ⟨cExecBase, c1Base, c2Base, c3Base, hiE, hi1, hi2, hi3, loE, lo1, lo2, lo3,
    _hReloc1, hNameExec, hName1, hName2, hName3, hTargetE, hTarget1, hTarget2, hTarget3,
    hPlaced, hCExecWin, hCExec4, hCExecProps, hCExecDisj, hCExecBytes,
    hC1Win, hC14, hC1Props, hC1Bytes,
    hC2Win, hC24, hC2Pad22, hC2Pad23, hC2Props, hC2Disj, hC13Disj, hC2Bytes,
    hC3Win, hC34, hC3Props, hC3Bytes⟩
  have hB0 : ScalarBoard e.sail := hBoard ▸ hadmBase.board
  have hA0 : StateAgrees e.canRead e.sail e.cpu := hView ▸ hadmBase.view
  have hImg : ∀ p, Within e.base.toNat 68 p → e.canRead p 1 = true := fun p hp =>
    (hImgRead ▸ hadmBase.imageRead) p (by have hsz : bytes0.size = 68 := rfl; simpa [image, hText, hsz] using hp)
  have hPl : RAMWindow e.base 68 ∧ e.base.toNat % 4 = 0 ∧
      ∀ i < 68, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hiE loE i := by
    have hsz : bytes0.size = 68 := rfl; simpa [hsz] using (hPlaced ▸ hadmBase.placed)
  rcases hPl with ⟨hBaseWin, hBase4, _hCode0⟩
  have hBound : e.bound = 128 := by
    have hsb := hadmBase.stackBound; simp only [spec, IsFullyWithdrawableValidator.spec, hElec] at hsb; exact hsb
  have hSpRange : 0x80000000 + 128 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
    have hsr := hadmBase.stackRAM
    dsimp only [spec, IsFullyWithdrawableValidator.spec] at hsr
    have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    rw [hr2, hElec] at hsr; simpa using hsr
  have hSub128 : ∀ p, Within (e.cpu.reg 2#5 - 128#64).toNat 128 p → stack e p := fun p hp => by
    unfold stack; rw [hBound]; unfold Within at hp
    have h128 : (128#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    rw [BitVec.toNat_sub_of_le h128, show (128#64 : BitVec 64).toNat = 128 from rfl] at hp
    have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    exact ⟨hp.1, by rw [hr2]; omega⟩
  have hSub64 : ∀ p, Within (e.cpu.reg 2#5 - 64#64).toNat 64 p → stack e p := fun p hp => by
    apply hSub128; unfold Within at hp ⊢
    have h64 : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    have h128 : (128#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
    rw [BitVec.toNat_sub_of_le h64, show (64#64 : BitVec 64).toNat = 64 from rfl] at hp
    rw [BitVec.toNat_sub_of_le h128, show (128#64 : BitVec 64).toNat = 128 from rfl]
    omega
  obtain ⟨m9, s9, evsPre, hPreLen, hB9, hA9, hPc9, hRa9, hSp9, hA0_9, hA1_9,
    hMem9_val, hMem9_bal, hMem9_ep, hMem9_out, hMem9_ra, hCode9, hOutside9, hPres9,
    hPreLift, hReadsPre, hWritesPre, hCallsPre, hPreSp⟩ :=
    eval_caller_prefix e m a hiE loE cExecBase hText hEntry hBoard hView hImgRead hPlaced hTargetE hCExec4 hadmBase
  have h64le : (64#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have h32le : (32#64 : BitVec 64) ≤ e.cpu.reg 2#5 := BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat]; omega)
  have hSp9_nat : (s9.reg 2#5).toNat = (e.cpu.reg 2#5).toNat - 64 := by
    rw [hSp9, BitVec.toNat_sub_of_le h64le]; rfl
  let tmpOut : Nat := (e.cpu.reg 2#5 - 32#64).toNat
  obtain ⟨htmpOut_addr, htmpOut_fit, htmpOut_mod8, htmpOut_in64⟩ :=
    tmpOut_props (e.cpu.reg 2#5) (by omega) hSpRange.2 hadmBase.spAligned
  have htmpOut_in64_nat : ∀ p, Within tmpOut 8 p → Within (s9.reg 2#5).toNat 64 p := fun p hp => by
    unfold Within at hp ⊢; rw [hSp9_nat]; dsimp only [tmpOut] at hp
    rw [BitVec.toNat_sub_of_le h32le, show (32#64 : BitVec 64).toNat = 32 from rfl] at hp; omega
  have htmpOut_apart : Apart tmpOut 8 a.validator 128 :=
    tmpOut_apart_validator (e.cpu.reg 2#5) a.validator hEnt.2.2.1 (by omega) hSpRange.2
      (fun p hp => (hadmBase.stackApart p (hSub64 p (by
        unfold Within at hp ⊢; rw [BitVec.toNat_sub_of_le h64le, show (64#64 : BitVec 64).toNat = 64 from rfl]; exact hp))).2.1 ∘ Or.inl)
  let cExecArgs : HasExecutionWithdrawalCredential.Args := ⟨a.validator, tmpOut⟩
  have hCExecEnt : HasExecutionWithdrawalCredential.spec.entry s9.mem cExecArgs :=
    ⟨hEnt.2.1, hEnt.2.2.1, htmpOut_mod8, htmpOut_fit, htmpOut_apart⟩
  let eCExec : Contract.Env :=
    { sail := m9
      cpu := s9
      base := cExecBase
      textBytes := CExecBytes.size
      entryOffset := 0
      bound := 64
      calleeName := e.calleeName
      view := StateAgrees e.canRead m9 s9
      board := ScalarBoard m9
      placed := RAMWindow cExecBase 56 ∧ cExecBase.toNat % 4 = 0 ∧
        ∀ i < CExecBytes.size, s9.mem (cExecBase + BitVec.ofNat 64 i) = ExecTrace.linkedByte hi1 lo1 hi2 lo2 i
      imageRead := ∀ p, Within cExecBase.toNat CExecBytes.size p → e.canRead p 1 = true
      canRead := e.canRead
      canWrite := e.canWrite
      execRun := Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.SailDWalk e.canRead 0 }
  let eCExec' : Contract.Env := { eCExec with execRun := ExecTrace.SailDWalk e.canRead 0 }
  have hCExecSubStk : ∀ p, stack eCExec' p → stack e p := by
    intro p hp; unfold stack at hp ⊢
    dsimp only [eCExec', eCExec] at hp
    have hsr2 : (s9.reg 2).toNat = (s9.reg 2#5).toNat := rfl
    rw [hsr2, hSp9_nat] at hp
    have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
    rw [hr2, hBound]; omega
  have hS9_c1 : ∀ i < C1Bytes.size, s9.mem (c1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec := fun i hi => by
    have hsz : C1Bytes.size = 16 := rfl
    have hwin : Within c1Base.toNat 16 (c1Base + BitVec.ofNat 64 i) := by
      unfold Within; have := hC1Win.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hns : ¬Within (s9.reg 2#5).toNat 64 (c1Base + BitVec.ofNat 64 i) := fun hw =>
      (hC1Props _ hwin).2.1 (hSub64 _ (by rwa [← hSp9]))
    rw [hOutside9 _ hns, ← hadmBase.memory]; exact hC1Bytes i hi
  have hS9_c2 : ∀ i < C2Bytes.size, s9.mem (c2Base + BitVec.ofNat 64 i) =
      Lantern.Proofs.RISCV64.lantern_has_compounding_withdrawal_credential.linkedByte hi3 lo3 i := fun i hi => by
    have hsz : C2Bytes.size = 22 := rfl
    have hwin : Within c2Base.toNat 22 (c2Base + BitVec.ofNat 64 i) := by
      unfold Within; have := hC2Win.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hns : ¬Within (s9.reg 2#5).toNat 64 (c2Base + BitVec.ofNat 64 i) := fun hw =>
      (hC2Props _ hwin).2.1 (hSub64 _ (by rwa [← hSp9]))
    rw [hOutside9 _ hns, ← hadmBase.memory]; exact hC2Bytes i hi
  have hS9_c3 : ∀ i < C3Bytes.size, s9.mem (c3Base + BitVec.ofNat 64 i) = C3Bytes[i]!.toBitVec := fun i hi => by
    have hsz : C3Bytes.size = 16 := rfl
    have hwin : Within c3Base.toNat 16 (c3Base + BitVec.ofNat 64 i) := by
      unfold Within; have := hC3Win.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hns : ¬Within (s9.reg 2#5).toNat 64 (c3Base + BitVec.ofNat 64 i) := fun hw =>
      (hC3Props _ hwin).2.1 (hSub64 _ (by rwa [← hSp9]))
    rw [hOutside9 _ hns, ← hadmBase.memory]; exact hC3Bytes i hi
  have hS9_exec : ∀ i < CExecBytes.size, s9.mem (cExecBase + BitVec.ofNat 64 i) = ExecTrace.linkedByte hi1 lo1 hi2 lo2 i := fun i hi => by
    have hsz : CExecBytes.size = 56 := rfl
    have hwin : Within cExecBase.toNat 56 (cExecBase + BitVec.ofNat 64 i) := by
      unfold Within; have := hCExecWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hns : ¬Within (s9.reg 2#5).toNat 64 (cExecBase + BitVec.ofNat 64 i) := fun hw =>
      (hCExecProps _ hwin).2.1 (hSub64 _ (by rwa [← hSp9]))
    rw [hOutside9 _ hns, ← hadmBase.memory]; exact hCExecBytes i hi
  have hCExecFix' : ExecTrace.fixEnv eCExec' := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, hCR, rfl,
      c1Base, c2Base, c3Base, hi1, hi2, hi3, lo1, lo2, lo3,
      rfl, hName1, hName2, hName3, hTarget1, hTarget2, hTarget3, rfl,
      hC1Win, hC14,
      fun p hp => ⟨(hC1Props p hp).1, fun hst => (hC1Props p hp).2.1 (hCExecSubStk p hst),
        fun him => by
          unfold image at him; have hsz : eCExec'.textBytes = 56 := rfl; rw [hsz] at him
          exact (hCExecDisj p him).1 hp,
        (hC1Props p hp).2.2.2⟩,
      hS9_c1,
      hC2Win, hC24, hC2Pad22, hC2Pad23,
      fun p hp => ⟨(hC2Props p hp).1, fun hst => (hC2Props p hp).2.1 (hCExecSubStk p hst),
        fun him => by
          unfold image at him; have hsz : eCExec'.textBytes = 56 := rfl; rw [hsz] at him
          exact (hCExecDisj p him).2.1 (by unfold Within at hp ⊢; omega),
        (hC2Props p hp).2.2.2⟩,
      hC2Disj, hC13Disj, hS9_c2,
      hC3Win, hC34,
      fun p hp => ⟨(hC3Props p hp).1, fun hst => (hC3Props p hp).2.1 (hCExecSubStk p hst),
        fun him => by
          unfold image at him; have hsz : eCExec'.textBytes = 56 := rfl; rw [hsz] at him
          exact (hCExecDisj p him).2.2 hp,
        (hC3Props p hp).2.2.2⟩,
      hS9_c3⟩
  have hCExecAdm' : Admissible (ExecTrace.argsList cExecArgs)
      (HasExecutionWithdrawalCredential.spec.stackBound .riscv64 s9.mem cExecArgs)
      (HasExecutionWithdrawalCredential.spec.readable s9.mem cExecArgs)
      (HasExecutionWithdrawalCredential.spec.writable s9.mem cExecArgs) eCExec' s9.mem := by
    refine ⟨hB9, hA9, ⟨hCExecWin, hCExec4, hS9_exec⟩,
      fun p hp => (hCExecProps p hp).1, fun _ => rfl,
      (by rw [hPc9]; dsimp only [eCExec', eCExec]; simp),
      by simp [ExecTrace.argsList], ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [ExecTrace.argsList, List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simpa [ExecTrace.argsList, cExecArgs] using hA0_9
      · rw [show BitVec.ofNat 5 (10 + 1) = 11#5 from rfl]
        dsimp only [eCExec', eCExec, ExecTrace.argsList, List.getElem_cons_succ, List.getElem_cons_zero, cExecArgs]
        exact hA1_9.trans htmpOut_addr.symm
    · intro x hx
      simp only [ExecTrace.argsList, cExecArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · have := hEnt.2.2.1; unfold Fits at this; omega
      · unfold Fits at htmpOut_fit; omega
    · have h16 := hadmBase.spAligned
      have hr2 : (e.cpu.reg 2).toNat = (e.cpu.reg 2#5).toNat := rfl
      rw [hr2] at h16
      have hsr2 : (s9.reg 2).toNat = (s9.reg 2#5).toNat := rfl
      change (s9.reg 2).toNat % 16 = 0
      rw [hsr2, hSp9_nat]; omega
    · dsimp only [HasExecutionWithdrawalCredential.spec]
      have hsr2 : (s9.reg 2).toNat = (s9.reg 2#5).toNat := rfl
      change 0x80000000 + 64 ≤ (s9.reg 2).toNat ∧ (s9.reg 2).toNat ≤ 0x100000000
      rw [hsr2, hSp9_nat]; omega
    · have ha22 : (e.base + 22#64).toNat % 2 = 0 := by
        have hbw := hBaseWin.noWrap
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show 22 % 2 ^ 64 = 22 from rfl,
          Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]; omega
      change (s9.reg 1).toNat % 2 = 0
      rwa [show s9.reg 1 = s9.reg 1#5 from rfl, hRa9]
    · intro p hst
      have hst_e : stack e p := hCExecSubStk p hst
      have hns9 : ¬Within (s9.reg 2#5).toNat 64 p := by
        unfold stack at hst; dsimp only [eCExec', eCExec] at hst
        have hsr2 : (s9.reg 2).toNat = (s9.reg 2#5).toNat := rfl
        unfold Within; rw [hsr2, hSp9_nat] at hst; omega
      refine ⟨fun him => (hCExecProps p (by have hsz : CExecBytes.size = 56 := rfl; simpa [image, eCExec', eCExec, hsz] using him)).2.1 hst_e, ?_, ?_⟩
      · intro hr; exact (hadmBase.stackApart p hst_e).2.1 (Or.inl hr)
      · intro hw; exact hns9 (htmpOut_in64_nat p hw)
    · intro p hw
      have hw_e : stack e p := hSub64 p (by rw [← hSp9]; exact htmpOut_in64_nat p hw)
      intro him; exact (hCExecProps p (by have hsz : CExecBytes.size = 56 := rfl; simpa [image, eCExec', eCExec, hsz] using him)).2.1 hw_e
    · intro p hst; exact hadmBase.stackPerm p (hCExecSubStk p hst)
    · intro p hr; exact hadmBase.readPerm p (Or.inl hr)
    · intro p hw; exact hadmBase.stackPerm p (hSub64 p (by rw [← hSp9]; exact htmpOut_in64_nat p hw))
  obtain ⟨fcSail, fcCpu, evsC, hTaggedC, hLenC', hStkLeC', hPcC', hPresC', hA0C', hOutC', hUnchC',
      _hReadsC', _hWritesC', hCallsC', hBC_board, hAC_agree, hAccRC', hAccWC'⟩ :=
    ExecTrace.eval_fn eCExec' s9.mem cExecArgs hCExecFix' hCExecAdm' hCExecEnt
  have hCExecFix_pub : Lantern.Proofs.RISCV64.lantern_has_execution_withdrawal_credential.fixEnv eCExec :=
    ⟨rfl, rfl, rfl, rfl, rfl, hCR, rfl, hCExecFix'.2.2.2.2.2.2.2⟩
  have hCExecAdm_pub : Lantern.RISCV64.lantern_has_execution_withdrawal_credential.machine.admissible
      eCExec s9.mem cExecArgs :=
    ⟨hCExecFix_pub, { hCExecAdm' with }⟩
  obtain ⟨_, hUniqueC⟩ := Lantern.RISCV64.lantern_has_execution_withdrawal_credential.equal
    eCExec s9.mem cExecArgs hCExecEnt hCExecAdm_pub
  have hMatchC := hUniqueC ⟨fcSail, fcCpu⟩ _ ⟨evsC, hTaggedC.toOrigSailDWalk, rfl⟩
  have h48_s9 : s9.mem (addr (a.validator + 48)) = m (addr (a.validator + 48)) := by
    apply hOutside9; intro hw; refine (hadmBase.stackApart _ (hSub64 _ (by rwa [← hSp9]))).2.1 (Or.inl ?_)
    change Within a.validator 128 _
    simpa only [BitVec.add_zero] using addr_within_sub hEnt.2.2.1 (off := 48) (j := 0) (by omega) (by omega)
  have hEqCred : HasExecutionWithdrawalCredential.hasExecutionBool s9.mem cExecArgs = credBool m a := by
    simp only [credBool, hElec, ↓reduceIte,
      HasExecutionWithdrawalCredential.hasExecutionBool_eq, cExecArgs, h48_s9]
  have hEth1Eq_s9 : HasEth1WithdrawalCredential.hasEth1Bool s9.mem ⟨a.validator, tmpOut⟩ =
      HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ := by
    simp only [HasEth1WithdrawalCredential.hasEth1Bool_eq, h48_s9]
  have hHoldC : HoldsU64 fcCpu.mem tmpOut (if credBool m a then 1 else 0) := by
    have hu := hMatchC.1.result.2
    dsimp only [HasExecutionWithdrawalCredential.spec, HasExecutionWithdrawalCredential.result, project] at hu
    rw [hEqCred] at hu; exact hu
  have hfc_pc : fcCpu.pc = e.base + 22#64 := by rw [hPcC']; exact hRa9
  have hfc_sp : fcCpu.reg 2#5 = e.cpu.reg 2#5 - 64#64 := by
    have hsp := hPresC' 2 (by simp [lp64dPreservedRegs])
    change fcCpu.reg 2#5 = s9.reg 2#5 at hsp
    rw [hsp, hSp9]
  have hfc_pres : ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → fcCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr hne2
    exact (hPresC' r hr).trans (hPres9 r hr hne2)
  have hfc_unch_s9 : ∀ p, ¬Within tmpOut 8 p → ¬stack eCExec' p → fcCpu.mem p = s9.mem p :=
    hUnchC'
  have hfc_slot_unch (off : Nat) (hoff : off + 8 ≤ 64) (hDisj : off + 8 ≤ 32 ∨ 40 ≤ off) (j : Nat) (hj : j < 8) :
      fcCpu.mem (fcCpu.reg 2#5 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        s9.mem (s9.reg 2#5 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    rw [hfc_sp, ← hSp9]; apply hfc_unch_s9
    · intro hw; unfold Within at hw
      have hjn : (s9.reg 2#5 + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 64 + off + j := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, hSp9_nat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hjn] at hw; dsimp only [tmpOut] at hw
      rw [BitVec.toNat_sub_of_le h32le, show (32#64 : BitVec 64).toNat = 32 from rfl] at hw; omega
    · intro hw; unfold stack at hw; dsimp only [eCExec', eCExec] at hw
      have hsr2 : (s9.reg 2).toNat = (s9.reg 2#5).toNat := rfl
      rw [hsr2] at hw
      have hjn : (s9.reg 2#5 + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat = (e.cpu.reg 2#5).toNat - 64 + off + j := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, hSp9_nat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hjn, hSp9_nat] at hw; omega
  have hfc_val : ∀ j < 8, fcCpu.mem (fcCpu.reg 2#5 + BitVec.ofNat 64 j) = (addr a.validator).extractLsb' (8 * j) 8 := fun j hj => by
    simpa only [BitVec.add_zero] using (hfc_slot_unch 0 (by omega) (Or.inl (by omega)) j hj).trans
      (by simpa only [BitVec.add_zero] using hMem9_val j hj)
  have hfc_bal : ∀ j < 8, fcCpu.mem (fcCpu.reg 2#5 + 8#64 + BitVec.ofNat 64 j) = (addr a.balance).extractLsb' (8 * j) 8 := fun j hj =>
    (hfc_slot_unch 8 (by omega) (Or.inl (by omega)) j hj).trans (hMem9_bal j hj)
  have hfc_ep : ∀ j < 8, fcCpu.mem (fcCpu.reg 2#5 + 16#64 + BitVec.ofNat 64 j) = (addr a.epoch).extractLsb' (8 * j) 8 := fun j hj =>
    (hfc_slot_unch 16 (by omega) (Or.inl (by omega)) j hj).trans (hMem9_ep j hj)
  have hfc_out : ∀ j < 8, fcCpu.mem (fcCpu.reg 2#5 + 24#64 + BitVec.ofNat 64 j) = (addr a.out).extractLsb' (8 * j) 8 := fun j hj =>
    (hfc_slot_unch 24 (by omega) (Or.inl (by omega)) j hj).trans (hMem9_out j hj)
  have hfc_ra : ∀ j < 8, fcCpu.mem (fcCpu.reg 2#5 + 48#64 + BitVec.ofNat 64 j) = (e.cpu.reg 1#5).extractLsb' (8 * j) 8 := fun j hj =>
    (hfc_slot_unch 48 (by omega) (Or.inr (by omega)) j hj).trans (hMem9_ra j hj)
  have hfc_code : ∀ i < 68, fcCpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte hiE loE i := fun i hi => by
    have hstk_i : ¬stack e (e.base + BitVec.ofNat 64 i) := fun hst => (hadmBase.stackApart _ hst).1 (by
      unfold image Within; rw [hText]; have hsz : bytes0.size = 68 := rfl; have := hBaseWin.noWrap
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hfc_unch_s9 _ (fun hw => hstk_i (hSub64 _ (by have h := htmpOut_in64_nat _ hw; rw [hSp9] at h; exact h)))
      (fun hw => hstk_i (hCExecSubStk _ hw))]
    exact hCode9 i hi
  have hfc_outsideStk : ∀ p, ¬stack e p → fcCpu.mem p = m p := fun p hns => by
    rw [hfc_unch_s9 p (fun hw => hns (hSub64 p (by have h := htmpOut_in64_nat p hw; rw [hSp9] at h; exact h)))
      (fun hw => hns (hCExecSubStk p hw))]
    exact hOutside9 p (fun hw => hns (hSub64 p (by rw [hSp9] at hw; exact hw)))
  have hfc_cred : ∀ j < 8, fcCpu.mem (fcCpu.reg 2#5 + 32#64 + BitVec.ofNat 64 j) =
      (if credBool m a then 1#64 else 0#64).extractLsb' (8 * j) 8 := fun j hj => by
    have heq_addr : fcCpu.reg 2#5 + 32#64 + BitVec.ofNat 64 j = addr (tmpOut + j) := by
      rw [hfc_sp, sub64_add32_bv]; apply BitVec.eq_of_toNat_eq
      unfold Fits at htmpOut_fit
      rw [addr, BitVec.toNat_add, BitVec.toNat_sub_of_le h32le, show (32#64 : BitVec 64).toNat = 32 from rfl,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : tmpOut + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      dsimp only [tmpOut]
      first | rw [BitVec.toNat_sub_of_le h32] | rw [BitVec.toNat_sub_of_le h32le]
      rfl
    rw [heq_addr]
    exact holdsU64_bool_bytes fcCpu.mem tmpOut (credBool m a) hHoldC j hj
  obtain ⟨fSail, fCpu, evsTail, hwTail, hTailLen, hf_pc, hf_pres, hf_a0, hf_out, hf_unch,
      hTailR, hTailW, hTailC, hTailSp⟩ :=
    eval_caller_tail e m a hiE loE fcSail fcCpu hText hCR hBaseWin hBase4 hImg hadmBase hEnt
      hBC_board hAC_agree hfc_pc hfc_sp hfc_val hfc_bal hfc_ep hfc_out hfc_cred hfc_ra hfc_code hfc_outsideStk hfc_pres
  have hwC : SailDWalk e.canRead 1 m9 s9 fSail fCpu (evsC ++ evsTail) :=
    dwalk_exec_compose hTaggedC hwTail
  have hw0 := hPreLift fSail fCpu (evsC ++ evsTail) hwC
  let evs := evsPre ++ (evsC ++ evsTail)
  have hLen : evs.length = stepBound m a := by
    dsimp only [evs, stepBound]
    rw [List.length_append, List.length_append, hPreLen, hLenC', hTailLen]
    dsimp only [ExecTrace.stepBound]
    rw [hEth1Eq_s9, hElec]; simp only [↓reduceIte]
    cases HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> omega
  have hStkLe : ∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 128 := by
    intro ev hev; dsimp only [evs] at hev
    rw [List.mem_append, List.mem_append] at hev
    rcases hev with h1 | h2 | h3
    · have := hPreSp ev h1; omega
    · have h2' := hStkLeC' ev h2
      have hs9_ev : (s9.reg 2#5 - ev.sp).toNat ≤ 64 := h2'
      have hsp_sub : e.cpu.reg 2#5 - ev.sp = 64#64 + (s9.reg 2#5 - ev.sp) := by rw [hSp9]; exact sub_eq_add_sub64 _ _
      have h64n : (64#64 : BitVec 64).toNat = 64 := rfl
      have hs9n : (s9.reg 2#5 - ev.sp).toNat < 2 ^ 64 := (s9.reg 2#5 - ev.sp).isLt
      rw [hsp_sub, BitVec.toNat_add, h64n, Nat.mod_eq_of_lt (by omega)]; omega
    · have := hTailSp ev h3; omega
  have hf0 := stack_filter_64 e (by omega) hSpRange.2 hSub64 0 (by omega)
  have hf8 := stack_filter_64 e (by omega) hSpRange.2 hSub64 8 (by omega)
  have hf16 := stack_filter_64 e (by omega) hSpRange.2 hSub64 16 (by omega)
  have hf24 := stack_filter_64 e (by omega) hSpRange.2 hSub64 24 (by omega)
  have hf32 := stack_filter_64 e (by omega) hSpRange.2 hSub64 32 (by omega)
  have hf48 := stack_filter_64 e (by omega) hSpRange.2 hSub64 48 (by omega)
  have hReads : dataBytes e false evs =
      ([addr (a.validator + 48)] ++
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then []
         else [addr (a.validator + 48)]) ++
        ((List.range 8).map (fun j => addr (a.validator + 120) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr a.balance + BitVec.ofNat 64 j))).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    unfold dataBytes; dsimp only [evs]
    have hfnR : (fun a : DataAccess => a.write == false) = (fun da => !da.write) := by
      funext x; cases x.write <;> rfl
    rw [hfnR, List.flatMap_append, List.flatMap_append, List.filter_append, List.filter_append,
      List.flatMap_append, List.flatMap_append, List.filter_append, List.filter_append,
      hReadsPre, hTailR]
    have hRC_filt : (List.flatMap DataAccess.addresses (List.filter (fun da => !da.write) (List.flatMap Event.accesses evsC))).filter
        (fun p => !decide (stack e p) && !decide (image e p)) =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then [addr (a.validator + 48)]
         else [addr (a.validator + 48), addr (a.validator + 48)]).filter
          (fun p => !decide (stack e p) && !decide (image e p)) := by
      rw [filter_subset_and _ (fun p => decide (stack eCExec' p)) (fun p => decide (stack e p)) (fun p => decide (image e p))
        (fun x hx => decide_eq_true (hCExecSubStk x (of_decide_eq_true hx)))]
      rw [hAccRC', hEth1Eq_s9]
    change (List.flatMap DataAccess.addresses _).filter _ ++
        ((List.flatMap DataAccess.addresses (List.filter (fun da => !da.write) (List.flatMap Event.accesses evsC))).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ++ _) = _
    rw [hRC_filt]
    simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
      List.filter_append, hf0, hf8, hf16, hf24, hf32, hf48]
    cases HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, ← List.filter_append, List.append_assoc]
      rfl
    · simp only [↓reduceIte, List.nil_append, ← List.filter_append, List.append_assoc]
  have hWrites : dataBytes e true evs = (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) := by
    unfold dataBytes; dsimp only [evs]
    have hfnW : (fun a : DataAccess => a.write == true) = (fun da => da.write) := by
      funext x; cases x.write <;> rfl
    rw [hfnW, List.flatMap_append, List.flatMap_append, List.filter_append, List.filter_append,
      List.flatMap_append, List.flatMap_append, List.filter_append, List.filter_append,
      hWritesPre, hTailW]
    have htmp_filt : ((List.range 8).map (fun k => addr tmpOut + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      rw [List.filter_eq_nil_iff]; intro p hp
      simp only [List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩
      have hst : stack e (addr tmpOut + BitVec.ofNat 64 k) := hSub64 _ (htmpOut_in64 k hk)
      simp [hst]
    have hWC_filt : (List.flatMap DataAccess.addresses (List.filter (fun da => da.write) (List.flatMap Event.accesses evsC))).filter
        (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
      rw [filter_subset_and _ (fun p => decide (stack eCExec' p)) (fun p => decide (stack e p)) (fun p => decide (image e p))
        (fun x hx => decide_eq_true (hCExecSubStk x (of_decide_eq_true hx)))]
      rw [hAccWC']
      exact htmp_filt
    rw [hWC_filt]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
      List.filter_append, hf0, hf8, hf16, hf24, hf48, List.nil_append, List.append_nil]
    rw [List.filter_eq_self.mpr]
    intro p hp; simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    have hw : spec.writable m a (addr a.out + BitVec.ofNat 64 k) := by
      dsimp only [spec, IsFullyWithdrawableValidator.spec, writable]
      simpa only [Nat.add_zero] using addr_within_sub hEnt.2.2.2.2.2.2.2.2.1 (off := 0) (by omega) hk
    have hns : ¬stack e (addr a.out + BitVec.ofNat 64 k) := fun hst => (hadmBase.stackApart _ hst).2.2 hw
    have hni : ¬image e (addr a.out + BitVec.ofNat 64 k) := hadmBase.dataApart _ hw
    simp [hns, hni]
  have hCalls : calls e evs =
      (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
        ["lantern_has_execution_withdrawal_credential",
         "lantern_has_eth1_withdrawal_credential"]
      else
        ["lantern_has_execution_withdrawal_credential",
         "lantern_has_eth1_withdrawal_credential",
         "lantern_has_compounding_withdrawal_credential",
         "lantern_is_compounding_withdrawal_credential"]) := by
    unfold calls; dsimp only [evs]
    rw [List.filterMap_append, List.filterMap_append, hCallsPre, hTailC, hNameExec]
    have hCC : evsC.filterMap (fun ev => ev.target.map e.calleeName) =
        (if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
          ["lantern_has_eth1_withdrawal_credential"]
        else
          ["lantern_has_eth1_withdrawal_credential",
           "lantern_has_compounding_withdrawal_credential",
           "lantern_is_compounding_withdrawal_credential"]) := by
      dsimp only [calls, eCExec', eCExec] at hCallsC'
      rw [hEth1Eq_s9] at hCallsC'
      exact hCallsC'
    rw [hCC]
    cases HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ <;> rfl
  exact ⟨fSail, fCpu, evs, hw0, hLen, hStkLe, hf_pc, hf_pres, hf_a0, hf_out, hf_unch, hReads, hWrites, hCalls⟩

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (_hfix : fixEnv e)
    (hadmBase : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hEnt : spec.entry m a) (hFork : HasForkEnv e a.fork) :
    ∃ ms f evs,
      SailDWalk e.canRead 0 e.sail e.cpu ms f evs ∧
      evs.length = stepBound m a ∧
      (∀ ev ∈ evs, (e.cpu.reg 2#5 - ev.sp).toNat ≤ spec.stackBound .riscv64 m a) ∧
      f.pc = e.cpu.reg 1#5 ∧
      (∀ r ∈ lp64dPreservedRegs, f.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      f.reg 10#5 = (Status.OK : Addr) ∧
      HoldsU64 f.mem a.out (if isFullyWithdrawableBool m a then 1 else 0) ∧
      (∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem p = m p) ∧
      dataBytes e false evs =
        ([addr (a.validator + 48)] ++
          (if isElectraOrLater a.fork then
            if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then []
            else [addr (a.validator + 48)]
           else []) ++
          ((List.range 8).map (fun j => addr (a.validator + 120) + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr a.epoch + BitVec.ofNat 64 j) ++
           (List.range 8).map (fun j => addr a.balance + BitVec.ofNat 64 j))).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
      dataBytes e true evs = (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ∧
      calls e evs =
        (if isElectraOrLater a.fork then
          if HasEth1WithdrawalCredential.hasEth1Bool m ⟨a.validator, a.out⟩ then
            ["lantern_has_execution_withdrawal_credential",
             "lantern_has_eth1_withdrawal_credential"]
          else
            ["lantern_has_execution_withdrawal_credential",
             "lantern_has_eth1_withdrawal_credential",
             "lantern_has_compounding_withdrawal_credential",
             "lantern_is_compounding_withdrawal_credential"]
        else
          ["lantern_has_eth1_withdrawal_credential"]) := by
  cases hfk : isElectraOrLater a.fork
  · simp only [spec, IsFullyWithdrawableValidator.spec, hfk, Bool.false_eq_true, ↓reduceIte]
    exact eval_capella e m a hfk hFork hadmBase hEnt
  · simp only [spec, IsFullyWithdrawableValidator.spec, hfk, ↓reduceIte]
    exact eval_electra e m a hfk hFork hadmBase hEnt

private theorem foldl_max_le (l : List Nat) (acc bound : Nat) (hacc : acc ≤ bound)
    (hl : ∀ x ∈ l, x ≤ bound) : l.foldl max acc ≤ bound := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    exact ih (max acc x) (Nat.max_le.mpr ⟨hacc, hl x (by simp)⟩) (fun y hy => hl y (by simp [hy]))

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hEnt hadm
  change Lantern.Proofs.RISCV64.Contract.Env at e
  rcases hadm with ⟨⟨hfix, hadmBase⟩, hFork⟩
  obtain ⟨ms, f, evs, hw, hLen, hStkLe, hPc, hPres, hA0, hOut, hMemUnch, hReads, hWrites, hCalls⟩ :=
    eval_fn e m a hfix hadmBase hEnt hFork
  refine ⟨⟨⟨ms, f⟩, project e f evs, ⟨evs, by rw [hFork.2.2.2.2.2.2.1]; exact hw, rfl⟩⟩, ?_⟩
  intro res tr hex
  rcases hex with ⟨evs', hw', rfl⟩
  have hExecEq : e.execRun = SailDWalk e.canRead 0 := hFork.2.2.2.2.2.2.1
  rw [hExecEq] at hw'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw' hw
  refine ⟨?_, ⟨hPc, hPres⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, hOut⟩
    have hA0Nat := congrArg BitVec.toNat hA0
    change (res.cpu.reg 10).toNat = Status.OK
    change (res.cpu.reg 10#5).toNat = (0 : Nat) at hA0Nat
    simpa [Status.OK] using hA0Nat
  · simp only [project, hWrites]
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    left; dsimp only [spec, IsFullyWithdrawableValidator.spec, writable]
    simpa only [Nat.add_zero] using addr_within_sub hEnt.2.2.2.2.2.2.2.2.1 (off := 0) (by omega) hk
  · simp only [project, hReads]
    intro p hp
    have hmem := (List.mem_filter.mp hp).1
    simp only [List.mem_append] at hmem
    left; dsimp only [spec, IsFullyWithdrawableValidator.spec, readable]
    rcases hmem with (h48 | h48b) | htail
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h48; subst h48
      left; simpa only [BitVec.add_zero] using addr_within_sub hEnt.2.2.1 (off := 48) (j := 0) (by omega) (by omega)
    · have h48eq : p = addr (a.validator + 48) := by
        split at h48b
        · split at h48b
          · simp at h48b
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h48b; exact h48b
        · simp at h48b
      subst h48eq; left
      simpa only [BitVec.add_zero] using addr_within_sub hEnt.2.2.1 (off := 48) (j := 0) (by omega) (by omega)
    · rcases htail with (hwep | hep) | hbal
      · simp only [List.mem_map, List.mem_range] at hwep; rcases hwep with ⟨j, hj, rfl⟩
        left; exact addr_within_sub hEnt.2.2.1 (off := 120) (by omega) hj
      · simp only [List.mem_map, List.mem_range] at hep; rcases hep with ⟨j, hj, rfl⟩
        right; right; simpa only [Nat.add_zero] using addr_within_sub hEnt.2.2.2.2.2.2.1 (off := 0) (by omega) hj
      · simp only [List.mem_map, List.mem_range] at hbal; rcases hbal with ⟨j, hj, rfl⟩
        right; left; simpa only [Nat.add_zero] using addr_within_sub hEnt.2.2.2.2.1 (off := 0) (by omega) hj
  · intro p hnw _ hns
    simp only [project]; exact hMemUnch p hnw hns
  · intro _ p hst; cases hst
  · intro _; rfl
  · simp only [project, hCalls, spec, IsFullyWithdrawableValidator.spec]
    cases isElectraOrLater a.fork <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; simp
    · split
      · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp
      · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> simp
  · simp only [project, stackUse, spec]
    apply foldl_max_le _ 0 (spec.stackBound .riscv64 m a) (by omega)
    intro x hx; simp only [List.mem_map] at hx
    rcases hx with ⟨ev, hev, rfl⟩
    exact hStkLe ev hev
  · simp only [project, hLen, stepBound]; exact Nat.le_refl _
  · simp only [project]; trivial

set_option maxHeartbeats 500000 in
theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he1 he2 hadm1 hadm2 hpub hmemPub hex1 hex2
  change Lantern.Proofs.RISCV64.Contract.Env at e₁ e₂
  rcases hadm1 with ⟨⟨hfix1, hadm1_base⟩, hFork1⟩
  rcases hadm2 with ⟨⟨hfix2, hadm2_base⟩, hFork2⟩
  obtain ⟨ms1, f1', evs1, hw1, hlen1, _, _, _, _, _, _, hreads1, hwrites1, hcalls1⟩ :=
    eval_fn e₁ m₁ a hfix1 hadm1_base he1 hFork1
  obtain ⟨ms2, f2', evs2, hw2, hlen2, _, _, _, _, _, _, hreads2, hwrites2, hcalls2⟩ :=
    eval_fn e₂ m₂ a hfix2 hadm2_base he2 hFork2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  have hExecEq1 : e₁.execRun = SailDWalk e₁.canRead 0 := hFork1.2.2.2.2.2.2.1
  have hExecEq2 : e₂.execRun = SailDWalk e₂.canRead 0 := hFork2.2.2.2.2.2.2.1
  rw [hExecEq1] at hw1'
  rw [hExecEq2] at hw2'
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw1' hw1
  obtain ⟨rfl, rfl, rfl⟩ := SailDWalk.unique hw2' hw2
  rcases hpub with ⟨hbase, htext, _, hbound, _, _, hsp, _⟩
  have him : ∀ p, image e₁ p ↔ image e₂ p := fun p => by simp [image, hbase, htext]
  have hstk : ∀ p, stack e₁ p ↔ stack e₂ p := fun p => by
    have hsp5 : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hsp
    simp [stack, hsp5, hbound]
  have hm48 : m₁ (addr (a.validator + 48)) = m₂ (addr (a.validator + 48)) := by
    apply hmemPub
    · left; simpa only [BitVec.add_zero] using addr_within_sub he1.2.2.1 (off := 48) (by omega : 48 + 8 ≤ 128) (by omega : 0 < 8)
    · intro h; cases h
  have hEth1Eq : HasEth1WithdrawalCredential.hasEth1Bool m₁ ⟨a.validator, a.out⟩ =
      HasEth1WithdrawalCredential.hasEth1Bool m₂ ⟨a.validator, a.out⟩ := by
    simp only [HasEth1WithdrawalCredential.hasEth1Bool_eq, hm48]
  have hU64Eq (base : Nat) (hfit : Fits base 8) (hread : ∀ j < 8, spec.readable m₁ a (addr base + BitVec.ofNat 64 j)) :
      u64At m₁ base = u64At m₂ base := by
    have hrec : ∀ n off, (∀ j < n, m₁ (addr (off + j)) = m₂ (addr (off + j))) →
        readLE m₁ off n = readLE m₂ off n := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ n' ih =>
        intro off hmem
        unfold readLE
        have h0 : byteAt m₁ off = byteAt m₂ off := by
          unfold byteAt; exact congrArg UInt8.ofBitVec (by simpa using hmem 0 (by omega))
        have hrest : readLE m₁ (off + 1) n' = readLE m₂ (off + 1) n' :=
          ih (off + 1) (fun j hj => by simpa [Nat.add_assoc] using hmem (1 + j) (by omega))
        rw [h0, hrest]
    refine hrec 8 base (fun j hj => ?_)
    have ha : addr (base + j) = addr base + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq; unfold Fits at hfit
      rw [addr, addr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base + j < 2 ^ 64)]
    rw [ha]
    exact hmemPub _ (hread j hj) (fun h => by cases h)
  have hWepEq : u64At m₁ (a.validator + 120) = u64At m₂ (a.validator + 120) :=
    hU64Eq (a.validator + 120) (by have := he1.2.2.1; unfold Fits at *; omega)
      (fun j hj => Or.inl (addr_within_sub he1.2.2.1 (off := 120) (by omega) hj))
  have hEpEq : u64At m₁ a.epoch = u64At m₂ a.epoch :=
    hU64Eq a.epoch he1.2.2.2.2.2.2.1
      (fun j hj => Or.inr (Or.inr (by simpa only [Nat.add_zero] using addr_within_sub he1.2.2.2.2.2.2.1 (off := 0) (by omega) hj)))
  have hBalEq : u64At m₁ a.balance = u64At m₂ a.balance :=
    hU64Eq a.balance he1.2.2.2.2.1
      (fun j hj => Or.inr (Or.inl (by simpa only [Nat.add_zero] using addr_within_sub he1.2.2.2.2.1 (off := 0) (by omega) hj)))
  have hfilt : ∀ l : List Addr,
      l.filter (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      l.filter (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := fun l => by
    apply List.filter_congr; intro p _
    simp [decide_eq_decide.mpr (hstk p), decide_eq_decide.mpr (him p)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [project, hreads1, hreads2, hEth1Eq]
    exact hfilt _
  · simp only [project, hwrites1, hwrites2]
  · simp only [project, hcalls1, hcalls2, hEth1Eq]
  · rfl
  · simp only [project, hlen1, hlen2, stepBound, hEth1Eq, hWepEq, hEpEq, hBalEq]

section Witness

private def fillZeros (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => acc
  | n + 1 => (fillZeros acc base n).insert (base + n) 0#8

private theorem fillZeros_get? (acc : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat)
    (hk : base ≤ k ∧ k < base + n) :
    (fillZeros acc base n).get? k = some 0#8 := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n' = k
    · simp [heq]
    · simp [heq]; exact ih (by omega)

private def fillBytes (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    List (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  | [] => acc
  | b :: rest => (fillBytes acc (base + 1) rest).insert base b

private theorem fillBytes_get?_hit (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (fillBytes acc base bs).get? (base + i) = some (bs[i]'hi) := by
  induction bs generalizing base i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp [fillBytes, Std.ExtHashMap.get?_eq_getElem?]
    | succ i' =>
      simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      simp
      rw [show base + (i' + 1) = (base + 1) + i' by omega]
      exact ih (base + 1) i' (by simp at hi; omega)

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : base ≠ k := by simp at hk; omega
    simp [hne]
    exact ih (base + 1) (by simp at hk; omega)

private theorem list_getElem!_eq (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by
  simp [hi]

private def nvBase : Addr := 0x80000000#64
private def nvC1Base : Addr := 0x80000100#64
private def nvHi1 : BitVec 20 := 0#20
private def nvLo1 : BitVec 12 := 0xf2#12
private def nvRa : Addr := 0x80000400#64
private def nvVal : Nat := 0x80001000
private def nvBal : Nat := 0x80001100
private def nvEp : Nat := 0x80001200
private def nvOut : Nat := 0x80001300
private def nvSp : Addr := 0x80002000#64
private def nvArgs : Args := ⟨.capella, nvVal, nvBal, nvEp, nvOut⟩

private def nvCallerBytes : List (BitVec 8) :=
  (List.range 68).map (linkedByte nvHi1 nvLo1)

private theorem nvCallerBytes_length : nvCallerBytes.length = 68 := by simp [nvCallerBytes]

private theorem nvCallerBytes_eq (i : Nat) (hi : i < 68) :
    nvCallerBytes[i]' (by rw [nvCallerBytes_length]; exact hi) = linkedByte nvHi1 nvLo1 i := by
  simp [nvCallerBytes]

private def nvC1Bytes : List (BitVec 8) :=
  (List.range 16).map (fun i => C1Bytes[i]!.toBitVec)

private theorem nvC1Bytes_length : nvC1Bytes.length = 16 := by simp [nvC1Bytes]

private theorem nvC1Bytes_eq (i : Nat) (hi : i < 16) :
    nvC1Bytes[i]' (by rw [nvC1Bytes_length]; exact hi) = C1Bytes[i]!.toBitVec := by
  simp [nvC1Bytes]

private def nvMem : Lantern.Reference.Memory := fun p =>
  let n := p.toNat
  if 0x80000000 ≤ n ∧ n < 0x80000000 + 68 then nvCallerBytes[n - 0x80000000]!
  else if 0x80000100 ≤ n ∧ n < 0x80000100 + 16 then nvC1Bytes[n - 0x80000100]!
  else 0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  fillBytes (fillBytes (fillZeros ∅ 0x80000000 0x2000) 0x80000000 nvCallerBytes)
    0x80000100 nvC1Bytes

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then addr nvVal
      else if r = 11#5 then addr nvBal
      else if r = 12#5 then addr nvEp
      else if r = 13#5 then addr nvOut
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private def canReadPred (a : Addr) (w : Nat) : Bool :=
  decide (0x80000000 ≤ a.toNat ∧ a.toNat + w ≤ 0x80002000)

private def canWritePred (a : Addr) (w : Nat) : Bool :=
  decide (0x80000000 ≤ a.toNat ∧ a.toNat + w ≤ 0x80002000 ∧ ∀ k < w,
    ¬Within nvBase.toNat 68 (a + BitVec.ofNat 64 k) ∧
    ¬Within nvC1Base.toNat 16 (a + BitVec.ofNat 64 k))

private def nvCalleeName (p : Addr) : String :=
  if p = nvC1Base then "lantern_has_eth1_withdrawal_credential" else ""

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_view : StateAgrees canReadPred nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  have hwin : 0x80000000 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80002000 := of_decide_eq_true hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  by_cases h1' : 0x80000100 ≤ p.toNat ∧ p.toNat < 0x80000100 + 16
  · have hlen : p.toNat - 0x80000100 < nvC1Bytes.length := by rw [nvC1Bytes_length]; omega
    have hit := fillBytes_get?_hit
      (fillBytes (fillZeros ∅ 0x80000000 0x2000) 0x80000000 nvCallerBytes)
      0x80000100 nvC1Bytes (p.toNat - 0x80000100) hlen
    rw [show 0x80000100 + (p.toNat - 0x80000100) = p.toNat by omega] at hit
    rw [hit]
    dsimp only [nvMem]
    have h0 : ¬(0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 68) := by omega
    simp only [h0, h1', and_self, ↓reduceIte]
    exact congrArg some (list_getElem!_eq nvC1Bytes (p.toNat - 0x80000100) hlen).symm
  · rw [fillBytes_get?_miss _ 0x80000100 nvC1Bytes p.toNat (by rw [nvC1Bytes_length]; omega)]
    by_cases h0 : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 68
    · have hlen : p.toNat - 0x80000000 < nvCallerBytes.length := by rw [nvCallerBytes_length]; omega
      have hit := fillBytes_get?_hit
        (fillZeros ∅ 0x80000000 0x2000)
        0x80000000 nvCallerBytes (p.toNat - 0x80000000) hlen
      rw [show 0x80000000 + (p.toNat - 0x80000000) = p.toNat by omega] at hit
      rw [hit]
      dsimp only [nvMem]
      simp only [h0, and_self, ↓reduceIte]
      exact congrArg some (list_getElem!_eq nvCallerBytes (p.toNat - 0x80000000) hlen).symm
    · rw [fillBytes_get?_miss _ 0x80000000 nvCallerBytes p.toNat (by rw [nvCallerBytes_length]; omega)]
      rw [fillZeros_get? ∅ 0x80000000 0x2000 p.toNat (by omega)]
      simp [nvMem, h0, h1']

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hBytesLen : bytes0.size = 68 := rfl
  have hC1Len : C1Bytes.size = 16 := rfl
  have hnvBase : nvBase.toNat = 0x80000000 := rfl
  have hnvC1 : nvC1Base.toNat = 0x80000100 := rfl
  have hnvSp : nvSp.toNat = 0x80002000 := rfl
  have hnvReg2 : nvCpu.reg 2 = nvSp := rfl
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 64
      calleeName := nvCalleeName
      view := StateAgrees canReadPred nvSail nvCpu
      board := ScalarBoard nvSail
      placed := RAMWindow nvBase 68 ∧ nvBase.toNat % 4 = 0 ∧
        ∀ i < bytes0.size, nvCpu.mem (nvBase + BitVec.ofNat 64 i) = linkedByte nvHi1 nvLo1 i
      imageRead := ∀ p, Within nvBase.toNat bytes0.size p → canReadPred p 1 = true
      canRead := canReadPred
      canWrite := canWritePred
      execRun := SailDWalk canReadPred 0 }
  have hentry : spec.entry nvMem nvArgs := by
    change entry nvMem nvArgs
    unfold entry Fits Apart nvArgs nvVal nvBal nvEp nvOut
    decide
  have hForkWit : HasForkEnv e .capella := by
    refine ⟨rfl, rfl, rfl, rfl, rfl,
      fun _ ha => by have h := of_decide_eq_true ha; unfold RAMWindow; omega, rfl, ?_⟩
    simp only [show isElectraOrLater .capella = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine ⟨nvC1Base, nvHi1, nvLo1, rfl, by simp [e, nvCalleeName], by decide, rfl,
      by unfold RAMWindow; rw [hnvC1]; omega, by decide,
      fun p hp => by
        unfold Within at hp; rw [hnvC1] at hp
        refine ⟨decide_eq_true (by omega), ?_, ?_, ?_⟩
        · simp only [e, stack, hnvReg2]; rw [hnvSp]; omega
        · simp only [e, image, Within, hBytesLen]; rw [hnvBase]; omega
        · simp only [e, canWritePred, decide_eq_true_eq]
          intro ⟨_, _, h⟩
          have h0 := h 0 (by omega); simp only [BitVec.add_zero] at h0
          apply h0.2; unfold Within; rw [hnvC1]; exact hp,
      fun i hi => by
        have hi' : i < 16 := by simpa [hC1Len] using hi
        change nvMem (nvC1Base + BitVec.ofNat 64 i) = C1Bytes[i]!.toBitVec
        have hnat : (nvC1Base + BitVec.ofNat 64 i).toNat = 0x80000100 + i := by simp [nvC1Base]; omega
        dsimp only [nvMem]; rw [hnat]
        have h0 : ¬(0x80000000 ≤ 0x80000100 + i ∧ 0x80000100 + i < 0x80000000 + 68) := by omega
        have h1 : 0x80000100 ≤ 0x80000100 + i ∧ 0x80000100 + i < 0x80000100 + 16 := by omega
        simp only [h0, h1, and_self, ↓reduceIte]
        rw [show 0x80000100 + i - 0x80000100 = i by omega, list_getElem!_eq nvC1Bytes i (by rw [nvC1Bytes_length]; exact hi')]
        exact nvC1Bytes_eq i hi'⟩
  refine ⟨e, nvMem, nvArgs, hentry, ⟨⟨⟨.capella, hForkWit⟩, ?_⟩, hForkWit⟩⟩
  refine ⟨nvSail_board, nvSail_view,
    ⟨by unfold RAMWindow; rw [hnvBase]; omega, by decide, ?_⟩,
    ?_, fun _ => rfl, by simp [e, nvCpu, nvBase], by decide, ?_, ?_, by decide, rfl, ?_,
    by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < 68 := by simpa [hBytesLen] using hi
    change nvMem (nvBase + BitVec.ofNat 64 i) = linkedByte nvHi1 nvLo1 i
    have hnat : (nvBase + BitVec.ofNat 64 i).toNat = 0x80000000 + i := by simp [nvBase]; omega
    have h0 : 0x80000000 ≤ 0x80000000 + i ∧ 0x80000000 + i < 0x80000000 + 68 := by omega
    dsimp only [nvMem]; rw [hnat]; simp only [h0, and_self, ↓reduceIte]
    rw [show 0x80000000 + i - 0x80000000 = i by omega, list_getElem!_eq nvCallerBytes i (by rw [nvCallerBytes_length]; exact hi')]
    exact nvCallerBytes_eq i hi'
  · intro p hp
    simp only [Within, hBytesLen] at hp
    rw [hnvBase] at hp
    exact decide_eq_true (by omega)
  · intro i hi
    simp [argsList] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  · intro x hx
    simp [argsList, nvArgs, nvVal, nvBal, nvEp, nvOut] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  · simp only [spec, IsFullyWithdrawableValidator.spec, nvArgs]
    change 0x80000000 + 64 ≤ (nvCpu.reg 2).toNat ∧ (nvCpu.reg 2).toNat ≤ 0x100000000
    rw [hnvReg2, hnvSp]; omega
  · intro p hst
    dsimp only [spec, IsFullyWithdrawableValidator.spec, IsFullyWithdrawableValidator.readable, IsFullyWithdrawableValidator.writable] at ⊢
    simp only [e, stack, hnvReg2, nvArgs, nvVal, nvBal, nvEp, nvOut, Within, image, hBytesLen] at hst ⊢
    rw [hnvBase, hnvSp] at *; omega
  · intro p hw
    dsimp only [spec, IsFullyWithdrawableValidator.spec, IsFullyWithdrawableValidator.writable] at hw
    simp only [Within, nvArgs, nvOut, image, e, hBytesLen] at hw ⊢
    rw [hnvBase]; omega
  · intro p hst
    simp only [e, stack, hnvReg2] at hst; rw [hnvSp] at hst
    refine ⟨decide_eq_true (by omega), ?_⟩
    simp only [e, canWritePred, decide_eq_true_eq]
    refine ⟨by omega, by omega, ?_⟩
    intro k hk
    unfold Within
    have hpk : (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hpk, hnvBase, hnvC1]; omega
  · intro p hr
    dsimp only [spec, IsFullyWithdrawableValidator.spec, IsFullyWithdrawableValidator.readable] at hr
    simp only [Within, nvArgs, nvVal, nvBal, nvEp] at hr
    exact decide_eq_true (by omega)
  · intro p hw
    dsimp only [spec, IsFullyWithdrawableValidator.spec, IsFullyWithdrawableValidator.writable] at hw
    simp only [Within, nvArgs, nvOut] at hw
    refine ⟨decide_eq_true (by omega), ?_⟩
    simp only [e, canWritePred, decide_eq_true_eq]
    refine ⟨by omega, by omega, ?_⟩
    intro k hk
    unfold Within
    have hpk : (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hpk, hnvBase, hnvC1]; omega
end Witness
end Lantern.Proofs.RISCV64.lantern_is_fully_withdrawable_validator

namespace Lantern.RISCV64.lantern_is_fully_withdrawable_validator

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsFullyWithdrawableValidator.Args :=
  Lantern.Proofs.RISCV64.lantern_is_fully_withdrawable_validator.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.IsFullyWithdrawableValidator.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_is_fully_withdrawable_validator.stepBound

theorem equal :
    Lantern.Reference.IsFullyWithdrawableValidator.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_is_fully_withdrawable_validator.equal

theorem publicTrace :
    Lantern.Reference.IsFullyWithdrawableValidator.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_is_fully_withdrawable_validator.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.IsFullyWithdrawableValidator.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_is_fully_withdrawable_validator.nonVacuity

end Lantern.RISCV64.lantern_is_fully_withdrawable_validator
end
