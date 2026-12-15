import LanternProofs.RISCV64.ActivationChurn.Program

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.ActivationChurn

open Lantern.Proofs.RISCV64.BalanceChurn (cpuStep dec_addi16sp_add dec_addi16sp_sub dec_cli10_0 dec_cmv5_6 dec_jr_ra dec_ldsp0_11 dec_ldsp1_13 dec_ldsp2_5 dec_ldsp4_1 dec_sdsp0_11 dec_sdsp1_13 dec_sdsp4_1 iAddi16spAdd iAddi16spSub iCli10_0 iCmv5_6 iJrRa iLdsp0_11 iLdsp1_13 iLdsp2_5 iLdsp4_1 iSdsp0_11 iSdsp1_13 iSdsp4_1 mask1_eq_of_even retire_store_8_expanded)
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

open Lantern.Reference.ActivationChurn

theorem step_sdsp_gen {canRead : Addr → Nat → Bool}
    (k : Kind) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ (length k)) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (src : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (off12, .Regidx src, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + off12.signExtend 64) (s.reg src) })
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent k)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent k) p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 2#5 + off12.signExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc hoff hoff2
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_store_8_expanded m s hAgree hBoard 2 inst src 2#5 off12 hWin hAlign hexpand
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; rfl
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4 hw16val hw16 hrvc inst hdec hret, hboard', hagree''⟩

theorem step_ldsp_gen {canRead : Addr → Nat → Bool}
    (k : Kind) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ (length k)) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (rd : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (off12, .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64)))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent k)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent k) p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 2#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 2#5 + off12.signExtend 64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + off12.signExtend 64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc hoff hoff2
  let exp : instruction := .Make_instruction_L (.LOAD (off12, .Regidx 2#5, .Regidx rd, false, 8))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := next) rfl
  have hex := execute_LOAD8_RAM (canRead := canRead) next s 2#5 rd off12 hboardNext (hAgree.regs.next _) hramNext hWin hAlign hSpanSp
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst exp rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64)) hexpand hex
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]; exact hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4 hw16val hw16 hrvc inst hdec hret, hboard', hagree''⟩

theorem step_addi16sp_sub {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent k)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent k) p → canRead p 1 = true)
    (hCode : ∀ i < (length k), s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m', stepScalar.run m = .ok (some iAddi16spSub) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddi16spSub) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by first | decide | cases k <;> decide) (by first | decide | cases k <;> decide)
  have hw16 : readValue s.mem s.pc 2 = 0x7179#16 := by
    rw [hPc, read16_linked s base k hi lo 0 (by first | decide | cases k <;> decide) hCode]; cases k <;> simp [linkedByte,body] <;> decide
  let exp0 : instruction := .Make_instruction_I (.ITYPE ((61#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported iAddi16spSub).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp0) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((61#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 iAddi16spSub exp0 2#5
      (s.reg 2#5 + (((61#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x7179#16 hw16 (by first | decide | cases k <;> decide) iAddi16spSub (dec_addi16sp_sub m hBoard) hret, hboard', hagree'⟩

theorem step_sdsp4_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent k)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent k) p → canRead p 1 = true)
    (hCode : ∀ i < (length k), s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 2)
    (hWin : RAMWindow (s.reg 2#5 + 32#64) 8) (hAlign : (s.reg 2#5 + 32#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp4_1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp4_1) := by
  have hw16 : readValue s.mem s.pc 2 = 0xf006#16 := by
    rw [hPc, read16_linked s base k hi lo 2 (by first | decide | cases k <;> decide) hCode]; cases k <;> simp [linkedByte,body] <;> decide
  have ha32 : (32#12 : BitVec 12).signExtend 64 = 32#64 := rfl
  exact step_sdsp_gen k m s base 2 (by first | decide | cases k <;> decide) (by first | decide | cases k <;> decide) 0xf006#16 iSdsp4_1 1#5 32#12
    (dec_sdsp4_1 m hBoard) hw16 (by first | decide | cases k <;> decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha32]) (by rwa [ha32])

theorem step_sdsp0_11 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent .exit)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent .exit) p → canRead p 1 = true)
    (hCode : ∀ i < (length .exit), s.mem (base + BitVec.ofNat 64 i) = linkedByte .exit hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 4)
    (hWin : RAMWindow (s.reg 2#5) 8) (hAlign : (s.reg 2#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp0_11) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp0_11) := by
  have hw16 : readValue s.mem s.pc 2 = 0xe02e#16 := by
    rw [hPc, read16_linked s base .exit hi lo 4 (by decide) hCode]; simp [linkedByte,body] <;> decide
  have ha0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  exact step_sdsp_gen .exit m s base 4 (by decide) (by decide) 0xe02e#16 iSdsp0_11 11#5 0#12
    (dec_sdsp0_11 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by simpa [ha0] using hWin) (by simpa [ha0] using hAlign)

theorem step_sdsp1_13 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent .exit)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent .exit) p → canRead p 1 = true)
    (hCode : ∀ i < (length .exit), s.mem (base + BitVec.ofNat 64 i) = linkedByte .exit hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 6)
    (hWin : RAMWindow (s.reg 2#5 + 8#64) 8) (hAlign : (s.reg 2#5 + 8#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp1_13) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp1_13) := by
  have hw16 : readValue s.mem s.pc 2 = 0xe436#16 := by
    rw [hPc, read16_linked s base .exit hi lo 6 (by decide) hCode]; simp [linkedByte,body] <;> decide
  have ha8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  exact step_sdsp_gen .exit m s base 6 (by decide) (by decide) 0xe436#16 iSdsp1_13 13#5 8#12
    (dec_sdsp1_13 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha8]) (by rwa [ha8])

theorem step_ldsp0_11 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent .exit)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent .exit) p → canRead p 1 = true)
    (hCode : ∀ i < (length .exit), s.mem (base + BitVec.ofNat 64 i) = linkedByte .exit hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 20)
    (hWin : RAMWindow (s.reg 2#5) 8) (hAlign : (s.reg 2#5).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp0_11) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp0_11) := by
  have hw16 : readValue s.mem s.pc 2 = 0x6582#16 := by
    rw [hPc, read16_linked s base .exit hi lo 20 (by decide) hCode]; simp [linkedByte,body] <;> decide
  have ha0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  exact step_ldsp_gen .exit m s base 20 (by decide) (by decide) 0x6582#16 iLdsp0_11 11#5 0#12
    (dec_ldsp0_11 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by simpa [ha0] using hWin) (by simpa [ha0] using hAlign) (by simpa [ha0] using hSpanSp)

theorem step_ldsp2_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent .exit)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent .exit) p → canRead p 1 = true)
    (hCode : ∀ i < (length .exit), s.mem (base + BitVec.ofNat 64 i) = linkedByte .exit hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 22)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 16#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp2_5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp2_5) := by
  have hw16 : readValue s.mem s.pc 2 = 0x62c2#16 := by
    rw [hPc, read16_linked s base .exit hi lo 22 (by decide) hCode]; simp [linkedByte,body] <;> decide
  have ha16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  exact step_ldsp_gen .exit m s base 22 (by decide) (by decide) 0x62c2#16 iLdsp2_5 5#5 16#12
    (dec_ldsp2_5 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha16]) (by rwa [ha16]) (by rwa [ha16])

theorem step_ldsp1_13 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent .exit)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent .exit) p → canRead p 1 = true)
    (hCode : ∀ i < (length .exit), s.mem (base + BitVec.ofNat 64 i) = linkedByte .exit hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 34)
    (hWin : RAMWindow (s.reg 2#5 + 8#64) 8) (hAlign : (s.reg 2#5 + 8#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 8#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp1_13) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp1_13) := by
  have hw16 : readValue s.mem s.pc 2 = 0x66a2#16 := by
    rw [hPc, read16_linked s base .exit hi lo 34 (by decide) hCode]; simp [linkedByte,body] <;> decide
  have ha8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  exact step_ldsp_gen .exit m s base 34 (by decide) (by decide) 0x66a2#16 iLdsp1_13 13#5 8#12
    (dec_ldsp1_13 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha8]) (by rwa [ha8]) (by rwa [ha8])

theorem step_sdsp0_10 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent .balance)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent .balance) p → canRead p 1 = true)
    (hCode : ∀ i < (length .balance), s.mem (base + BitVec.ofNat 64 i) = linkedByte .balance hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 4)
    (hWin : RAMWindow (s.reg 2#5) 8) (hAlign : (s.reg 2#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp0_10) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp0_10) := by
  have hw16 : readValue s.mem s.pc 2 = 0xe02a#16 := by
    rw [hPc, read16_linked s base .balance hi lo 4 (by decide) hCode]; simp [linkedByte,body] <;> decide
  have ha0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  exact step_sdsp_gen .balance m s base 4 (by decide) (by decide) 0xe02a#16 iSdsp0_10 10#5 0#12
    (dec_sdsp0_10 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by simpa [ha0] using hWin) (by simpa [ha0] using hAlign)

theorem step_sdsp1_11 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent .balance)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent .balance) p → canRead p 1 = true)
    (hCode : ∀ i < (length .balance), s.mem (base + BitVec.ofNat 64 i) = linkedByte .balance hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 6)
    (hWin : RAMWindow (s.reg 2#5 + 8#64) 8) (hAlign : (s.reg 2#5 + 8#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp1_11) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp1_11) := by
  have hw16 : readValue s.mem s.pc 2 = 0xe42e#16 := by
    rw [hPc, read16_linked s base .balance hi lo 6 (by decide) hCode]; simp [linkedByte,body] <;> decide
  have ha8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  exact step_sdsp_gen .balance m s base 6 (by decide) (by decide) 0xe42e#16 iSdsp1_11 11#5 8#12
    (dec_sdsp1_11 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha8]) (by rwa [ha8])

theorem step_sdsp2_13 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent .balance)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent .balance) p → canRead p 1 = true)
    (hCode : ∀ i < (length .balance), s.mem (base + BitVec.ofNat 64 i) = linkedByte .balance hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 8)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp2_13) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp2_13) := by
  have hw16 : readValue s.mem s.pc 2 = 0xe836#16 := by
    rw [hPc, read16_linked s base .balance hi lo 8 (by decide) hCode]; simp [linkedByte,body] <;> decide
  have ha8 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  exact step_sdsp_gen .balance m s base 8 (by decide) (by decide) 0xe836#16 iSdsp2_13 13#5 16#12
    (dec_sdsp2_13 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha8]) (by rwa [ha8])

theorem step_ldsp1_11 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent .balance)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent .balance) p → canRead p 1 = true)
    (hCode : ∀ i < (length .balance), s.mem (base + BitVec.ofNat 64 i) = linkedByte .balance hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 22)
    (hWin : RAMWindow (s.reg 2#5 + 8#64) 8) (hAlign : (s.reg 2#5 + 8#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 8#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp1_11) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp1_11) := by
  have hw16 : readValue s.mem s.pc 2 = 0x65a2#16 := by
    rw [hPc, read16_linked s base .balance hi lo 22 (by decide) hCode]; simp [linkedByte,body] <;> decide
  have ha8 : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  exact step_ldsp_gen .balance m s base 22 (by decide) (by decide) 0x65a2#16 iLdsp1_11 11#5 8#12
    (dec_ldsp1_11 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha8]) (by rwa [ha8]) (by rwa [ha8])

theorem step_ldsp3_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent .balance)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent .balance) p → canRead p 1 = true)
    (hCode : ∀ i < (length .balance), s.mem (base + BitVec.ofNat 64 i) = linkedByte .balance hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 24)
    (hWin : RAMWindow (s.reg 2#5 + 24#64) 8) (hAlign : (s.reg 2#5 + 24#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 24#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp3_5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp3_5) := by
  have hw16 : readValue s.mem s.pc 2 = 0x62e2#16 := by
    rw [hPc, read16_linked s base .balance hi lo 24 (by decide) hCode]; simp [linkedByte,body] <;> decide
  have ha16 : (24#12 : BitVec 12).signExtend 64 = 24#64 := rfl
  exact step_ldsp_gen .balance m s base 24 (by decide) (by decide) 0x62e2#16 iLdsp3_5 5#5 24#12
    (dec_ldsp3_5 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha16]) (by rwa [ha16]) (by rwa [ha16])

theorem step_ldsp2_13 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent .balance)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent .balance) p → canRead p 1 = true)
    (hCode : ∀ i < (length .balance), s.mem (base + BitVec.ofNat 64 i) = linkedByte .balance hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 36)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 16#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp2_13) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp2_13) := by
  have hw16 : readValue s.mem s.pc 2 = 0x66c2#16 := by
    rw [hPc, read16_linked s base .balance hi lo 36 (by decide) hCode]; simp [linkedByte,body] <;> decide
  have ha16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  exact step_ldsp_gen .balance m s base 36 (by decide) (by decide) 0x66c2#16 iLdsp2_13 13#5 16#12
    (dec_ldsp2_13 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha16]) (by rwa [ha16]) (by rwa [ha16])

theorem step_addi4spn13_6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent .balance)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent .balance) p → canRead p 1 = true)
    (hCode : ∀ i < (length .balance), s.mem (base + BitVec.ofNat 64 i) = linkedByte .balance hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 10) :
    ∃ m', stepScalar.run m = .ok (some iAddi4spn13_6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddi4spn13_6) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by first | decide | decide) (by first | decide | decide)
  have hw16 : readValue s.mem s.pc 2 = 0x0834#16 := by
    rw [hPc, read16_linked s base .balance hi lo 10 (by decide) hCode]; simp [linkedByte,body] <;> decide
  let exp : instruction := .Make_instruction_I (.ITYPE (24#12, .Regidx 2#5, .Regidx 13#5, .ADDI))
  have hexpand : (executeSupported iAddi4spn13_6).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 24#12 2#5 13#5 .ADDI
  dsimp only at hexec
  have ha16 : (24#12 : BitVec 12).signExtend 64 = 24#64 := rfl
  rw [ha16] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 iAddi4spn13_6 exp 13#5 (s.reg 2#5 + 24#64) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x0834#16 hw16 (by decide) iAddi4spn13_6 (dec_addi4spn13_6 m hBoard) hret, hboard', hagree'⟩

theorem step_addi4spn13_4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent .exit)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent .exit) p → canRead p 1 = true)
    (hCode : ∀ i < (length .exit), s.mem (base + BitVec.ofNat 64 i) = linkedByte .exit hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 8) :
    ∃ m', stepScalar.run m = .ok (some iAddi4spn13_4) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddi4spn13_4) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by first | decide | decide) (by first | decide | decide)
  have hw16 : readValue s.mem s.pc 2 = 0x0814#16 := by
    rw [hPc, read16_linked s base .exit hi lo 8 (by decide) hCode]; simp [linkedByte,body] <;> decide
  let exp : instruction := .Make_instruction_I (.ITYPE (16#12, .Regidx 2#5, .Regidx 13#5, .ADDI))
  have hexpand : (executeSupported iAddi4spn13_4).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 16#12 2#5 13#5 .ADDI
  dsimp only at hexec
  have ha16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  rw [ha16] at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 iAddi4spn13_4 exp 13#5 (s.reg 2#5 + 16#64) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x0814#16 hw16 (by decide) iAddi4spn13_4 (dec_addi4spn13_4 m hBoard) hret, hboard', hagree'⟩

theorem step_cmv5_6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent k)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent k) p → canRead p 1 = true)
    (hCode : ∀ i < (length k), s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 (body k + 22)) :
    ∃ m', stepScalar.run m = .ok (some iCmv5_6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCmv5_6) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by first | decide | cases k <;> decide) (by first | decide | cases k <;> decide)
  have hw16 : readValue s.mem s.pc 2 = 0x829a#16 := by
    rw [hPc, read16_linked s base k hi lo (body k + 22) (by cases k <;> decide) hCode]; cases k <;> simp [linkedByte,body] <;> decide
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 6#5, zreg, .Regidx 5#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCmv5_6).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 5#5 (s.reg 6#5)) := by
    have he := exec_RTYPE next s (hAgree.regs.next pc') 6#5 0#5 5#5 .ADD
    have hz : s.reg 0#5 = 0#64 := rfl
    have h0 : zreg = .Regidx 0#5 := rfl
    dsimp only at he; rw [hz, BitVec.zero_add] at he; simpa [exp, h0] using he
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 iCmv5_6 exp 5#5 (s.reg 6#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x829a#16 hw16 (by first | decide | cases k <;> decide) iCmv5_6 (dec_cmv5_6 m hBoard) hret, hboard', hagree'⟩

theorem step_cli10_0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent k)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent k) p → canRead p 1 = true)
    (hCode : ∀ i < (length k), s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 (body k + 30)) :
    ∃ m', stepScalar.run m = .ok (some iCli10_0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCli10_0) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by first | decide | cases k <;> decide) (by first | decide | cases k <;> decide)
  have hw16 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hPc, read16_linked s base k hi lo (body k + 30) (by first | decide | cases k <;> decide) hCode]; cases k <;> simp [linkedByte,body] <;> decide
  let exp : instruction := .Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI))
  have hexpand : (executeSupported iCli10_0).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 0#12 0#5 10#5 .ADDI
  have hz : s.reg 0#5 = 0#64 := rfl
  have h0 : zreg = .Regidx 0#5 := rfl
  dsimp only at hexec; rw [hz, BitVec.zero_add, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl] at hexec
  have hexec' : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) 10#5 0#64) := by
    simpa [exp, h0] using hexec
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 iCli10_0 exp 10#5 0#64 hexpand hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x4501#16 hw16 (by first | decide | cases k <;> decide) iCli10_0 (dec_cli10_0 m hBoard) hret, hboard', hagree'⟩

theorem step_ldsp4_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent k)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent k) p → canRead p 1 = true)
    (hCode : ∀ i < (length k), s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 (body k + 32))
    (hWin : RAMWindow (s.reg 2#5 + 32#64) 8) (hAlign : (s.reg 2#5 + 32#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 32#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp4_1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp4_1) := by
  have hw16 : readValue s.mem s.pc 2 = 0x7082#16 := by
    rw [hPc, read16_linked s base k hi lo (body k + 32) (by first | decide | cases k <;> decide) hCode]; cases k <;> simp [linkedByte,body] <;> decide
  have ha32 : (32#12 : BitVec 12).signExtend 64 = 32#64 := rfl
  exact step_ldsp_gen k m s base (body k + 32) (by first | decide | cases k <;> decide) (by first | decide | cases k <;> decide) 0x7082#16 iLdsp4_1 1#5 32#12
    (dec_ldsp4_1 m hBoard) hw16 (by first | decide | cases k <;> decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha32]) (by rwa [ha32]) (by rwa [ha32])

theorem step_addi16sp_add {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent k)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent k) p → canRead p 1 = true)
    (hCode : ∀ i < (length k), s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 (body k + 34)) :
    ∃ m', stepScalar.run m = .ok (some iAddi16spAdd) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddi16spAdd) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by first | decide | cases k <;> decide) (by first | decide | cases k <;> decide)
  have hw16 : readValue s.mem s.pc 2 = 0x6145#16 := by
    rw [hPc, read16_linked s base k hi lo (body k + 34) (by first | decide | cases k <;> decide) hCode]; cases k <;> simp [linkedByte,body] <;> decide
  let exp : instruction := .Make_instruction_I (.ITYPE ((3#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported iAddi16spAdd).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((3#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 iAddi16spAdd exp 2#5
      (s.reg 2#5 + (((3#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x6145#16 hw16 (by first | decide | cases k <;> decide) iAddi16spAdd (dec_addi16sp_add m hBoard) hret, hboard', hagree'⟩

theorem step_jr_ra {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (extent k)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (extent k) p → canRead p 1 = true)
    (hCode : ∀ i < (length k), s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 (body k + 36))
    (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iJrRa) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iJrRa) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by first | decide | cases k <;> decide) (by first | decide | cases k <;> decide)
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, read16_linked s base k hi lo (body k + 36) (by first | decide | cases k <;> decide) hCode]; cases k <;> simp [linkedByte,body] <;> decide
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iJrRa).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (hAgree.regs.next pc')
    (hBoard.of_system (SystemRegistersAgree.setNextPC m pc')) 1#5 0#5 pc' (lookup_setNextPC m pc') hRa2
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jump_expanded m s hAgree hBoard 2 iJrRa exp (s.reg 1#5) hexp hexec
  have hcpu : { s with pc := s.reg 1#5 } = cpuStep s iJrRa := by
    simp only [cpuStep, _root_.Lantern.RISCV64.lantern_get_total_active_balance.cpuStep, mask1_eq_of_even _ hRa2]
  rw [hcpu] at hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x8082#16 hw16 (by first | decide | cases k <;> decide) iJrRa (dec_jr_ra m hBoard) hret, hboard', hagree'⟩


end Lantern.Proofs.RISCV64.ActivationChurn
