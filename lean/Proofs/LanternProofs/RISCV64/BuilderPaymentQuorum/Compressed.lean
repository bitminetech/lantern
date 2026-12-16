import LanternProofs.RISCV64.BuilderPaymentQuorum.Program

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BuilderPaymentQuorum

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

open Lantern.Reference.BuilderPaymentQuorum
theorem step_addi16sp_sub {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m', stepScalar.run m = .ok (some iAddi16spSub) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddi16spSub) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by first | decide | cases k <;> decide) (by first | decide | cases k <;> decide)
  have hw16 : readValue s.mem s.pc 2 = 0x7159#16 := by
    rw [hPc, read16_linked s base k hi lo 0 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  let exp0 : instruction := .Make_instruction_I (.ITYPE ((57#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported iAddi16spSub).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp0) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((57#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 iAddi16spSub exp0 2#5
      (s.reg 2#5 + (((57#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x7159#16 hw16 (by decide) iAddi16spSub (dec_addi16sp_sub m hBoard) hret, hboard', hagree'⟩

theorem step_sdsp_gen {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 124) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (src : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (off12, .Regidx src, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + off12.signExtend 64) (s.reg src) })
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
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
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 124) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (rd : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (off12, .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + off12.signExtend 64)))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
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

theorem step_sdsp2_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 2)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp2_1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp2_1) := by
  have hw16 : readValue s.mem s.pc 2 = 0xe806#16 := by
    rw [hPc, read16_linked s base k hi lo 2 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  exact step_sdsp_gen m s base 2 (by decide) (by decide) 0xe806#16 iSdsp2_1 1#5 16#12
    (dec_sdsp2_1 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha16]) (by rwa [ha16])

theorem step_sdsp3_9 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 4)
    (hWin : RAMWindow (s.reg 2#5 + 24#64) 8) (hAlign : (s.reg 2#5 + 24#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp3_9) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp3_9) := by
  have hw16 : readValue s.mem s.pc 2 = 0xec26#16 := by
    rw [hPc, read16_linked s base k hi lo 4 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha24 : (24#12 : BitVec 12).signExtend 64 = 24#64 := rfl
  exact step_sdsp_gen m s base 4 (by decide) (by decide) 0xec26#16 iSdsp3_9 9#5 24#12
    (dec_sdsp3_9 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha24]) (by rwa [ha24])

theorem step_sdsp4_18 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 6)
    (hWin : RAMWindow (s.reg 2#5 + 32#64) 8) (hAlign : (s.reg 2#5 + 32#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp4_18) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp4_18) := by
  have hw16 : readValue s.mem s.pc 2 = 0xf04a#16 := by
    rw [hPc, read16_linked s base k hi lo 6 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha32 : (32#12 : BitVec 12).signExtend 64 = 32#64 := rfl
  exact step_sdsp_gen m s base 6 (by decide) (by decide) 0xf04a#16 iSdsp4_18 18#5 32#12
    (dec_sdsp4_18 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha32]) (by rwa [ha32])

theorem step_sdsp5_19 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 8)
    (hWin : RAMWindow (s.reg 2#5 + 40#64) 8) (hAlign : (s.reg 2#5 + 40#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp5_19) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp5_19) := by
  have hw16 : readValue s.mem s.pc 2 = 0xf44e#16 := by
    rw [hPc, read16_linked s base k hi lo 8 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha40 : (40#12 : BitVec 12).signExtend 64 = 40#64 := rfl
  exact step_sdsp_gen m s base 8 (by decide) (by decide) 0xf44e#16 iSdsp5_19 19#5 40#12
    (dec_sdsp5_19 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha40]) (by rwa [ha40])

theorem step_sdsp6_20 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 10)
    (hWin : RAMWindow (s.reg 2#5 + 48#64) 8) (hAlign : (s.reg 2#5 + 48#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp6_20) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp6_20) := by
  have hw16 : readValue s.mem s.pc 2 = 0xf852#16 := by
    rw [hPc, read16_linked s base k hi lo 10 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha48 : (48#12 : BitVec 12).signExtend 64 = 48#64 := rfl
  exact step_sdsp_gen m s base 10 (by decide) (by decide) 0xf852#16 iSdsp6_20 20#5 48#12
    (dec_sdsp6_20 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha48]) (by rwa [ha48])

theorem step_sdsp7_21 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 12)
    (hWin : RAMWindow (s.reg 2#5 + 56#64) 8) (hAlign : (s.reg 2#5 + 56#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp7_21) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp7_21) := by
  have hw16 : readValue s.mem s.pc 2 = 0xfc56#16 := by
    rw [hPc, read16_linked s base k hi lo 12 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha56 : (56#12 : BitVec 12).signExtend 64 = 56#64 := rfl
  exact step_sdsp_gen m s base 12 (by decide) (by decide) 0xfc56#16 iSdsp7_21 21#5 56#12
    (dec_sdsp7_21 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha56]) (by rwa [ha56])

theorem step_sdsp8_22 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 14)
    (hWin : RAMWindow (s.reg 2#5 + 64#64) 8) (hAlign : (s.reg 2#5 + 64#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp8_22) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp8_22) := by
  have hw16 : readValue s.mem s.pc 2 = 0xe0da#16 := by
    rw [hPc, read16_linked s base k hi lo 14 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha64 : (64#12 : BitVec 12).signExtend 64 = 64#64 := rfl
  exact step_sdsp_gen m s base 14 (by decide) (by decide) 0xe0da#16 iSdsp8_22 22#5 64#12
    (dec_sdsp8_22 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha64]) (by rwa [ha64])

theorem step_sdsp9_23 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 16)
    (hWin : RAMWindow (s.reg 2#5 + 72#64) 8) (hAlign : (s.reg 2#5 + 72#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp9_23) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp9_23) := by
  have hw16 : readValue s.mem s.pc 2 = 0xe4de#16 := by
    rw [hPc, read16_linked s base k hi lo 16 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha72 : (72#12 : BitVec 12).signExtend 64 = 72#64 := rfl
  exact step_sdsp_gen m s base 16 (by decide) (by decide) 0xe4de#16 iSdsp9_23 23#5 72#12
    (dec_sdsp9_23 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha72]) (by rwa [ha72])

theorem step_sdsp10_24 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 18)
    (hWin : RAMWindow (s.reg 2#5 + 80#64) 8) (hAlign : (s.reg 2#5 + 80#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp10_24) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp10_24) := by
  have hw16 : readValue s.mem s.pc 2 = 0xe8e2#16 := by
    rw [hPc, read16_linked s base k hi lo 18 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha80 : (80#12 : BitVec 12).signExtend 64 = 80#64 := rfl
  exact step_sdsp_gen m s base 18 (by decide) (by decide) 0xe8e2#16 iSdsp10_24 24#5 80#12
    (dec_sdsp10_24 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha80]) (by rwa [ha80])

theorem step_sdsp11_25 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 20)
    (hWin : RAMWindow (s.reg 2#5 + 88#64) 8) (hAlign : (s.reg 2#5 + 88#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp11_25) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp11_25) := by
  have hw16 : readValue s.mem s.pc 2 = 0xece6#16 := by
    rw [hPc, read16_linked s base k hi lo 20 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha88 : (88#12 : BitVec 12).signExtend 64 = 88#64 := rfl
  exact step_sdsp_gen m s base 20 (by decide) (by decide) 0xece6#16 iSdsp11_25 25#5 88#12
    (dec_sdsp11_25 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha88]) (by rwa [ha88])

theorem step_sdsp12_26 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 22)
    (hWin : RAMWindow (s.reg 2#5 + 96#64) 8) (hAlign : (s.reg 2#5 + 96#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some iSdsp12_26) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iSdsp12_26) := by
  have hw16 : readValue s.mem s.pc 2 = 0xf0ea#16 := by
    rw [hPc, read16_linked s base k hi lo 22 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha96 : (96#12 : BitVec 12).signExtend 64 = 96#64 := rfl
  exact step_sdsp_gen m s base 22 (by decide) (by decide) 0xf0ea#16 iSdsp12_26 26#5 96#12
    (dec_sdsp12_26 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha96]) (by rwa [ha96])

theorem step_ldsp2_1 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 70)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 16#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp2_1) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp2_1) := by
  have hw16 : readValue s.mem s.pc 2 = 0x60c2#16 := by
    rw [hPc, read16_linked s base k hi lo 70 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha16 : (16#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  exact step_ldsp_gen m s base 70 (by decide) (by decide) 0x60c2#16 iLdsp2_1 1#5 16#12
    (dec_ldsp2_1 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha16]) (by rwa [ha16]) (by rwa [ha16])

theorem step_ldsp3_9 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 72)
    (hWin : RAMWindow (s.reg 2#5 + 24#64) 8) (hAlign : (s.reg 2#5 + 24#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 24#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp3_9) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp3_9) := by
  have hw16 : readValue s.mem s.pc 2 = 0x64e2#16 := by
    rw [hPc, read16_linked s base k hi lo 72 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha24 : (24#12 : BitVec 12).signExtend 64 = 24#64 := rfl
  exact step_ldsp_gen m s base 72 (by decide) (by decide) 0x64e2#16 iLdsp3_9 9#5 24#12
    (dec_ldsp3_9 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha24]) (by rwa [ha24]) (by rwa [ha24])

theorem step_ldsp4_18 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 74)
    (hWin : RAMWindow (s.reg 2#5 + 32#64) 8) (hAlign : (s.reg 2#5 + 32#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 32#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp4_18) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp4_18) := by
  have hw16 : readValue s.mem s.pc 2 = 0x7902#16 := by
    rw [hPc, read16_linked s base k hi lo 74 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha32 : (32#12 : BitVec 12).signExtend 64 = 32#64 := rfl
  exact step_ldsp_gen m s base 74 (by decide) (by decide) 0x7902#16 iLdsp4_18 18#5 32#12
    (dec_ldsp4_18 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha32]) (by rwa [ha32]) (by rwa [ha32])

theorem step_ldsp5_19 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 76)
    (hWin : RAMWindow (s.reg 2#5 + 40#64) 8) (hAlign : (s.reg 2#5 + 40#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 40#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp5_19) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp5_19) := by
  have hw16 : readValue s.mem s.pc 2 = 0x79a2#16 := by
    rw [hPc, read16_linked s base k hi lo 76 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha40 : (40#12 : BitVec 12).signExtend 64 = 40#64 := rfl
  exact step_ldsp_gen m s base 76 (by decide) (by decide) 0x79a2#16 iLdsp5_19 19#5 40#12
    (dec_ldsp5_19 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha40]) (by rwa [ha40]) (by rwa [ha40])

theorem step_ldsp6_20 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 78)
    (hWin : RAMWindow (s.reg 2#5 + 48#64) 8) (hAlign : (s.reg 2#5 + 48#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 48#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp6_20) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp6_20) := by
  have hw16 : readValue s.mem s.pc 2 = 0x7a42#16 := by
    rw [hPc, read16_linked s base k hi lo 78 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha48 : (48#12 : BitVec 12).signExtend 64 = 48#64 := rfl
  exact step_ldsp_gen m s base 78 (by decide) (by decide) 0x7a42#16 iLdsp6_20 20#5 48#12
    (dec_ldsp6_20 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha48]) (by rwa [ha48]) (by rwa [ha48])

theorem step_ldsp7_21 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 80)
    (hWin : RAMWindow (s.reg 2#5 + 56#64) 8) (hAlign : (s.reg 2#5 + 56#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 56#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp7_21) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp7_21) := by
  have hw16 : readValue s.mem s.pc 2 = 0x7ae2#16 := by
    rw [hPc, read16_linked s base k hi lo 80 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha56 : (56#12 : BitVec 12).signExtend 64 = 56#64 := rfl
  exact step_ldsp_gen m s base 80 (by decide) (by decide) 0x7ae2#16 iLdsp7_21 21#5 56#12
    (dec_ldsp7_21 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha56]) (by rwa [ha56]) (by rwa [ha56])

theorem step_ldsp8_22 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 82)
    (hWin : RAMWindow (s.reg 2#5 + 64#64) 8) (hAlign : (s.reg 2#5 + 64#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 64#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp8_22) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp8_22) := by
  have hw16 : readValue s.mem s.pc 2 = 0x6b06#16 := by
    rw [hPc, read16_linked s base k hi lo 82 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha64 : (64#12 : BitVec 12).signExtend 64 = 64#64 := rfl
  exact step_ldsp_gen m s base 82 (by decide) (by decide) 0x6b06#16 iLdsp8_22 22#5 64#12
    (dec_ldsp8_22 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha64]) (by rwa [ha64]) (by rwa [ha64])

theorem step_ldsp9_23 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 84)
    (hWin : RAMWindow (s.reg 2#5 + 72#64) 8) (hAlign : (s.reg 2#5 + 72#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 72#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp9_23) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp9_23) := by
  have hw16 : readValue s.mem s.pc 2 = 0x6ba6#16 := by
    rw [hPc, read16_linked s base k hi lo 84 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha72 : (72#12 : BitVec 12).signExtend 64 = 72#64 := rfl
  exact step_ldsp_gen m s base 84 (by decide) (by decide) 0x6ba6#16 iLdsp9_23 23#5 72#12
    (dec_ldsp9_23 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha72]) (by rwa [ha72]) (by rwa [ha72])

theorem step_ldsp10_24 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 86)
    (hWin : RAMWindow (s.reg 2#5 + 80#64) 8) (hAlign : (s.reg 2#5 + 80#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 80#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp10_24) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp10_24) := by
  have hw16 : readValue s.mem s.pc 2 = 0x6c46#16 := by
    rw [hPc, read16_linked s base k hi lo 86 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha80 : (80#12 : BitVec 12).signExtend 64 = 80#64 := rfl
  exact step_ldsp_gen m s base 86 (by decide) (by decide) 0x6c46#16 iLdsp10_24 24#5 80#12
    (dec_ldsp10_24 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha80]) (by rwa [ha80]) (by rwa [ha80])

theorem step_ldsp11_25 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 88)
    (hWin : RAMWindow (s.reg 2#5 + 88#64) 8) (hAlign : (s.reg 2#5 + 88#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 88#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp11_25) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp11_25) := by
  have hw16 : readValue s.mem s.pc 2 = 0x6ce6#16 := by
    rw [hPc, read16_linked s base k hi lo 88 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha88 : (88#12 : BitVec 12).signExtend 64 = 88#64 := rfl
  exact step_ldsp_gen m s base 88 (by decide) (by decide) 0x6ce6#16 iLdsp11_25 25#5 88#12
    (dec_ldsp11_25 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha88]) (by rwa [ha88]) (by rwa [ha88])

theorem step_ldsp12_26 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 90)
    (hWin : RAMWindow (s.reg 2#5 + 96#64) 8) (hAlign : (s.reg 2#5 + 96#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 96#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp12_26) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp12_26) := by
  have hw16 : readValue s.mem s.pc 2 = 0x7d06#16 := by
    rw [hPc, read16_linked s base k hi lo 90 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha96 : (96#12 : BitVec 12).signExtend 64 = 96#64 := rfl
  exact step_ldsp_gen m s base 90 (by decide) (by decide) 0x7d06#16 iLdsp12_26 26#5 96#12
    (dec_ldsp12_26 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by rwa [ha96]) (by rwa [ha96]) (by rwa [ha96])

theorem step_ldsp0_5 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 38)
    (hWin : RAMWindow (s.reg 2#5) 8) (hAlign : (s.reg 2#5).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some iLdsp0_5) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iLdsp0_5) := by
  have hw16 : readValue s.mem s.pc 2 = 0x6282#16 := by
    rw [hPc, read16_linked s base k hi lo 38 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  have ha0 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  exact step_ldsp_gen m s base 38 (by decide) (by decide) 0x6282#16 iLdsp0_5 5#5 0#12
    (dec_ldsp0_5 m hBoard) hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc (by simpa [ha0] using hWin) (by simpa [ha0] using hAlign) (by simpa [ha0] using hSpanSp)

theorem step_cmv9_12 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 24) :
    ∃ m', stepScalar.run m = .ok (some iCmv9_12) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCmv9_12) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by first | decide | cases k <;> decide) (by first | decide | cases k <;> decide)
  have hw16 : readValue s.mem s.pc 2 = 0x84b2#16 := by
    rw [hPc, read16_linked s base k hi lo 24 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 12#5, zreg, .Regidx 9#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCmv9_12).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 9#5 (s.reg 12#5)) := by
    have he := exec_RTYPE next s (hAgree.regs.next pc') 12#5 0#5 9#5 .ADD
    have hz : s.reg 0#5 = 0#64 := rfl
    have h0 : zreg = .Regidx 0#5 := rfl
    dsimp only at he; rw [hz, BitVec.zero_add] at he; simpa [exp, h0] using he
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 iCmv9_12 exp 9#5 (s.reg 12#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x84b2#16 hw16 (by decide) iCmv9_12 (dec_cmv9_12 m hBoard) hret, hboard', hagree'⟩

theorem step_cmv12_2 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 26) :
    ∃ m', stepScalar.run m = .ok (some iCmv12_2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iCmv12_2) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by first | decide | cases k <;> decide) (by first | decide | cases k <;> decide)
  have hw16 : readValue s.mem s.pc 2 = 0x860a#16 := by
    rw [hPc, read16_linked s base k hi lo 26 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 2#5, zreg, .Regidx 12#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported iCmv12_2).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 12#5 (s.reg 2#5)) := by
    have he := exec_RTYPE next s (hAgree.regs.next pc') 2#5 0#5 12#5 .ADD
    have hz : s.reg 0#5 = 0#64 := rfl
    have h0 : zreg = .Regidx 0#5 := rfl
    dsimp only at he; rw [hz, BitVec.zero_add] at he; simpa [exp, h0] using he
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 iCmv12_2 exp 12#5 (s.reg 2#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x860a#16 hw16 (by decide) iCmv12_2 (dec_cmv12_2 m hBoard) hret, hboard', hagree'⟩

theorem step_addi16sp_add {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 92) :
    ∃ m', stepScalar.run m = .ok (some iAddi16spAdd) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iAddi16spAdd) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by first | decide | cases k <;> decide) (by first | decide | cases k <;> decide)
  have hw16 : readValue s.mem s.pc 2 = 0x6165#16 := by
    rw [hPc, read16_linked s base k hi lo 92 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
  let exp : instruction := .Make_instruction_I (.ITYPE ((7#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexpand : (executeSupported iAddi16spAdd).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((7#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 iAddi16spAdd exp 2#5
      (s.reg 2#5 + (((7#6 : BitVec 6).signExtend 12 <<< 4).signExtend 64)) hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x6165#16 hw16 (by decide) iAddi16spAdd (dec_addi16sp_add m hBoard) hret, hboard', hagree'⟩

theorem step_jr_ra {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (k : Preset) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base 126) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat 126 p → canRead p 1 = true)
    (hCode : ∀ i < 124, s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i)
    (hPc : s.pc = base + BitVec.ofNat 64 94)
    (hRa2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some iJrRa) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s iJrRa) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc (by first | decide | cases k <;> decide) (by first | decide | cases k <;> decide)
  have hw16 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, read16_linked s base k hi lo 94 (by decide) hCode]; cases k <;> simp [linkedByte] <;> decide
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
    0x8082#16 hw16 (by decide) iJrRa (dec_jr_ra m hBoard) hret, hboard', hagree'⟩

end Lantern.Proofs.RISCV64.BuilderPaymentQuorum
