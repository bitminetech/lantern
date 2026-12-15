import LanternProofs.RISCV64.BalanceChurn.Program

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BalanceChurn

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.BalanceChurn
theorem step_ld160 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 76 p → canRead p 1 = true)
    (hCode : ∀ i < 74, s.mem (base + BitVec.ofNat 64 i) = linkedByte .balance hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 28)
    (hWin : RAMWindow (s.reg 11#5 + 160#64) 8) (hAlign : (s.reg 11#5 + 160#64).toNat % 8 = 0)
    (hSpanData : canReadSpan canRead (s.reg 11#5 + 160#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLd160) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLd160) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = 0x0a05b303#32 := by
    rw [hPc, read32_linked s base .balance hi lo 28 (by decide) hCode]
    simp [linkedByte,body] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base .balance hi lo 28 (by decide) hCode]
    simp [linkedByte,body] <;> decide
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
  have ha160 : (0x0a0#12 : BitVec 12).signExtend 64 = 160#64 := rfl
  have hex := execute_LOAD8_RAM (canRead := canRead) (setNextPC m (cpuAdvance s 4).pc) s
    11#5 6#5 0x0a0#12 hboardNext (hAgree.regs.next _) hramNext
    (by rwa [ha160]) (by rwa [ha160]) (by rwa [ha160])
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 iLd160 6#5 (read64Mem s.mem (s.reg 11#5 + (0x0a0#12 : BitVec 12).signExtend 64)) hex
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4
    hSpan4 hSpan2 hSpan2b
    0x0a05b303#32 hw32 hnrvc iLd160 (dec_ld160 m hBoard) hret, hboard', hagree'⟩

theorem step_ld1368 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 76 p → canRead p 1 = true)
    (hCode : ∀ i < 74, s.mem (base + BitVec.ofNat 64 i) = linkedByte .exit hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 26)
    (hWin : RAMWindow (s.reg 11#5 + 1368#64) 8) (hAlign : (s.reg 11#5 + 1368#64).toNat % 8 = 0)
    (hSpanData : canReadSpan canRead (s.reg 11#5 + 1368#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLd1368) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLd1368) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = 0x5585b303#32 := by
    rw [hPc, read32_linked s base .exit hi lo 26 (by decide) hCode]
    simp [linkedByte,body] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base .exit hi lo 26 (by decide) hCode]
    simp [linkedByte,body] <;> decide
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
  have ha1368 : (0x558#12 : BitVec 12).signExtend 64 = 1368#64 := rfl
  have hex := execute_LOAD8_RAM (canRead := canRead) (setNextPC m (cpuAdvance s 4).pc) s
    11#5 6#5 0x558#12 hboardNext (hAgree.regs.next _) hramNext
    (by rwa [ha1368]) (by rwa [ha1368]) (by rwa [ha1368])
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 iLd1368 6#5 (read64Mem s.mem (s.reg 11#5 + (0x558#12 : BitVec 12).signExtend 64)) hex
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4
    hSpan4 hSpan2 hSpan2b
    0x5585b303#32 hw32 hnrvc iLd1368 (dec_ld1368 m hBoard) hret, hboard', hagree'⟩

theorem step_ld176 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 76 p → canRead p 1 = true)
    (hCode : ∀ i < 74, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 (body k + 10))
    (hWin : RAMWindow (s.reg 11#5 + 176#64) 8) (hAlign : (s.reg 11#5 + 176#64).toNat % 8 = 0)
    (hSpanData : canReadSpan canRead (s.reg 11#5 + 176#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLd176) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLd176) := by
  obtain ⟨hm2,hWin4,hSpan4,hSpan2,hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc
    (by cases k <;> decide) (by cases k <;> decide)
  have hw32 : readValue s.mem s.pc 4 = 0x0b05b303#32 := by
    rw [hPc, read32_linked s base k hi lo (body k + 10) (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte,body] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base k hi lo (body k + 10) (by cases k <;> decide) hCode]
    cases k <;> simp [linkedByte,body] <;> decide
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
  have ha176 : (0x0b0#12 : BitVec 12).signExtend 64 = 176#64 := rfl
  have hex := execute_LOAD8_RAM (canRead := canRead) (setNextPC m (cpuAdvance s 4).pc) s
    11#5 6#5 0x0b0#12 hboardNext (hAgree.regs.next _) hramNext
    (by rwa [ha176]) (by rwa [ha176]) (by rwa [ha176])
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr m s hAgree hBoard 4 iLd176 6#5 (read64Mem s.mem (s.reg 11#5 + (0x0b0#12 : BitVec 12).signExtend 64)) hex
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4
    hSpan4 hSpan2 hSpan2b
    0x0b05b303#32 hw32 hnrvc iLd176 (dec_ld176 m hBoard) hret, hboard', hagree'⟩

theorem step_sd {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 76 p → canRead p 1 = true)
    (hCode : ∀ i < 74, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 62)
    (hWin : RAMWindow (s.reg 13#5) 8) (hAlign : (s.reg 13#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSd) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSd) := by
  obtain ⟨hm2, hWin4, hSpan4, hSpan2, hSpan2b⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw32 : readValue s.mem s.pc 4 = 0x0056b023#32 := by
    rw [hPc, read32_linked s base k hi lo 62 (by decide) hCode]; cases k <;> simp [linkedByte,body] <;> decide
  have hnrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc, read16_linked s base k hi lo 62 (by decide) hCode]; cases k <;> simp [linkedByte,body] <;> decide
  have ha0 : s.reg 13#5 + (0#12 : BitVec 12).signExtend 64 = s.reg 13#5 := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8 m s hAgree hBoard 5#5 13#5 0#12 (by rwa [ha0]) (by rwa [ha0])
  have hagree'' : StateAgrees canRead m' (cpuStep s iSd) := by
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; rw [ha0]; rfl
  exact ⟨m', stepScalar_base m m' s hAgree hBoard hm2 hWin4
    hSpan4 hSpan2 hSpan2b
    0x0056b023#32 hw32 hnrvc iSd (dec_sd m hBoard) hret, hboard', hagree''⟩

theorem step_auipc {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 76 p → canRead p 1 = true)
    (hCode : ∀ i < 74, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 12) :
    ∃ m', stepScalar.run m = .ok (some (iAuipc hi)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iAuipc hi)) := by
  obtain ⟨_,_,h4,ha,hb⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have win : RAMWindow base 74 := ⟨hPlaced.1,by have := hPlaced.2; omega⟩
  obtain ⟨m',st,b,a⟩ := _root_.Lantern.RISCV64.lantern_get_total_active_balance.step_base_auipc m s hBoard hAgree base 74 (linkedByte k hi lo)
    12 (by decide) win hBase4 (by decide) h4 ha hb hCode hPc hi rfl rfl rfl rfl
  exact ⟨m',st,b,a⟩

theorem step_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 76) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 76 p → canRead p 1 = true)
    (hCode : ∀ i < 74, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 16)
    (even : (s.reg 1#5 + lo.signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (iJalr lo)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (iJalr lo)) := by
  obtain ⟨_,_,h4,ha,hb⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have win : RAMWindow base 74 := ⟨hPlaced.1,by have := hPlaced.2; omega⟩
  obtain ⟨m',st,b,a⟩ := _root_.Lantern.RISCV64.lantern_get_total_active_balance.step_base_jalr m s hBoard hAgree base 74 (linkedByte k hi lo)
    16 (by decide) win hBase4 (by decide) h4 ha hb hCode hPc lo rfl rfl rfl rfl even
  refine ⟨m',st,b,?_⟩
  change StateAgrees canRead m' { cpuPut s 1#5 (cpuAdvance s 4).pc with
    pc := Sail.BitVec.update (s.reg 1#5 + lo.signExtend 64) 0 0#1 }
  rw [sail_update_even _ even]
  exact a

end Lantern.Proofs.RISCV64.BalanceChurn
