import LanternProofs.RISCV64.GetAncestor.Arithmetic


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GetAncestor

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

open Lantern.Reference.GetAncestor

open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
open Lantern.Reference.Ancestor (index target)
set_option maxRecDepth 120000

theorem step_ldsp6 {k : Bool} {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ len k) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (rd : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (off12, .Regidx 11#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 11#5 + off12.signExtend 64)))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len k+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len k+2) p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 11#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 11#5 + off12.signExtend 64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 11#5 + off12.signExtend 64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc hoff hoff2
  let exp : instruction := .Make_instruction_L (.LOAD (off12, .Regidx 11#5, .Regidx rd, false, 8))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := next) rfl
  have hex := execute_LOAD8_RAM (canRead := canRead) next s 11#5 rd off12 hboardNext (hAgree.regs.next _) hramNext hWin hAlign hSpanSp
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst exp rd (read64Mem s.mem (s.reg 11#5 + off12.signExtend 64)) hexpand hex
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]; exact hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4 hw16val hw16 hrvc inst hdec hret, hboard', hagree''⟩

theorem stepf6 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 6)
    (hWin : RAMWindow (s.reg 11#5 + 0#64) 8) (hAlign : (s.reg 11#5 + 0#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 11#5 + 0#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some f6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f6) := by
  have code : halfAt (linkedByte false hi lo) 6 = 0x618c#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x618c#16 := by
    rw [hPc,read16_linked s base false hi lo 6 (by decide) hCode]
    exact code
  have dec := decf6 m hBoard hi lo
  rw [code] at dec
  exact step_ldsp6 (k := false) m s base 6 (by decide) (by decide) 0x618c#16 f6 11#5 0#12
    dec hw16 (by decide) rfl (by rw [show (0#12).signExtend 64 = 0#64 by rfl,BitVec.add_zero];rfl)
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign hSpanSp
theorem step_ldsp8 {k : Bool} {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ len k) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (rd : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (off12, .Regidx 12#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 12#5 + off12.signExtend 64)))
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len k+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len k+2) p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 12#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 12#5 + off12.signExtend 64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 12#5 + off12.signExtend 64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc hoff hoff2
  let exp : instruction := .Make_instruction_L (.LOAD (off12, .Regidx 12#5, .Regidx rd, false, 8))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hboardNext := hBoard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hramNext := hAgree.ram.of_mem_eq (after := next) rfl
  have hex := execute_LOAD8_RAM (canRead := canRead) next s 12#5 rd off12 hboardNext (hAgree.regs.next _) hramNext hWin hAlign hSpanSp
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst exp rd (read64Mem s.mem (s.reg 12#5 + off12.signExtend 64)) hexpand hex
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]; exact hagree'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4 hw16val hw16 hrvc inst hdec hret, hboard', hagree''⟩

theorem stepf8 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 8)
    (hWin : RAMWindow (s.reg 12#5 + 0#64) 8) (hAlign : (s.reg 12#5 + 0#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 12#5 + 0#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some f8) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f8) := by
  have code : halfAt (linkedByte false hi lo) 8 = 0x6210#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x6210#16 := by
    rw [hPc,read16_linked s base false hi lo 8 (by decide) hCode]
    exact code
  have dec := decf8 m hBoard hi lo
  rw [code] at dec
  exact step_ldsp8 (k := false) m s base 8 (by decide) (by decide) 0x6210#16 f8 12#5 0#12
    dec hw16 (by decide) rfl (by rw [show (0#12).signExtend 64 = 0#64 by rfl,BitVec.add_zero];rfl)
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign hSpanSp
theorem step_sdsp42 {k : Bool} {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ len k) (hoff2 : off % 2 = 0)
    (hw16val : BitVec 16) (inst : instruction) (src : Reg) (off12 : BitVec 12)
    (hdec : (ext_decode_compressed hw16val).run m = .ok inst m)
    (hw16 : readValue s.mem s.pc 2 = hw16val)
    (hrvc : isRVC hw16val = true)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (off12, .Regidx src, .Regidx 13#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc))
    (hCpuStep : cpuStep s inst = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 13#5 + off12.signExtend 64) (s.reg src) })
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len k+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len k+2) p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hWin : RAMWindow (s.reg 13#5 + off12.signExtend 64) 8)
    (hAlign : (s.reg 13#5 + off12.signExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s inst) := by
  obtain ⟨hm2, hWin2, hWin4, hSpan2, hSpan4⟩ := caller_rvc_pre hPlaced hBase4 hImgRead hPc hoff hoff2
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum.retire_store_8_expanded m s hAgree hBoard 2 inst src 13#5 off12 hWin hAlign hexpand
  have hagree'' : StateAgrees canRead m' (cpuStep s inst) := by
    rw [hCpuStep]
    refine ⟨⟨hagree'.regs.pc, hagree'.regs.gprs⟩, ?_⟩
    intro p hp; rw [hagree'.ram p hp]; rfl
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4 hw16val hw16 hrvc inst hdec hret, hboard', hagree''⟩

theorem stepf42 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 42)
    (hWin : RAMWindow (s.reg 13#5 + 0#64) 8) (hAlign : (s.reg 13#5 + 0#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some f42) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f42) := by
  have code : halfAt (linkedByte false hi lo) 42 = 0xe28c#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0xe28c#16 := by
    rw [hPc,read16_linked s base false hi lo 42 (by decide) hCode]
    exact code
  have dec := decf42 m hBoard hi lo
  rw [code] at dec
  exact step_sdsp42 (k := false) m s base 42 (by decide) (by decide) 0xe28c#16 f42 11#5 0#12
    dec hw16 (by decide) rfl (by rw [show (0#12).signExtend 64 = 0#64 by rfl,BitVec.add_zero];rfl)
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign

end Lantern.Proofs.RISCV64.GetAncestor
