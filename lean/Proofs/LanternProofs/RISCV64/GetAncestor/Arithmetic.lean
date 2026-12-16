import LanternProofs.RISCV64.GetAncestor.Control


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


theorem stepf0 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 0) :
    ∃ m', stepScalar.run m = .ok (some f0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f0) := by
  have code : halfAt (linkedByte false hi lo) 0 = 0x7139#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x7139#16 := by
    rw [hPc,read16_linked s base false hi lo 0 (by decide) hCode]
    exact code
  have dec := decf0 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((60#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexp : (executeSupported f0).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((60#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 f0 exp 2#5
      (s.reg 2#5 + (((60#6 : BitVec 6).signExtend 12 <<< 4 : BitVec 12).signExtend 64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x7139#16 hw16 (by decide) f0 dec hret, hboard', hagree'⟩

theorem stepf46 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 46) :
    ∃ m', stepScalar.run m = .ok (some f46) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f46) := by
  have code : halfAt (linkedByte false hi lo) 46 = 0x6121#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x6121#16 := by
    rw [hPc,read16_linked s base false hi lo 46 (by decide) hCode]
    exact code
  have dec := decf46 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((4#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexp : (executeSupported f46).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((4#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 f46 exp 2#5
      (s.reg 2#5 + (((4#6 : BitVec 6).signExtend 12 <<< 4 : BitVec 12).signExtend 64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x6121#16 hw16 (by decide) f46 dec hret, hboard', hagree'⟩

theorem stept0 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 0) :
    ∃ m', stepScalar.run m = .ok (some t0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t0) := by
  have code : halfAt (linkedByte true hi lo) 0 = 0x1141#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x1141#16 := by
    rw [hPc,read16_linked s base true hi lo 0 (by decide) hCode]
    exact code
  have dec := dect0 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := true) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((-16#12), .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexp : (executeSupported t0).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((-16#12)) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 t0 exp 2#5
      (s.reg 2#5 + (((-16#12) : BitVec 12).signExtend 64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x1141#16 hw16 (by decide) t0 dec hret, hboard', hagree'⟩

theorem stept14 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 14) :
    ∃ m', stepScalar.run m = .ok (some t14) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t14) := by
  have code : halfAt (linkedByte true hi lo) 14 = 0x0141#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x0141#16 := by
    rw [hPc,read16_linked s base true hi lo 14 (by decide) hCode]
    exact code
  have dec := dect14 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := true) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE (16#12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexp : (executeSupported t14).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    (16#12) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 t14 exp 2#5
      (s.reg 2#5 + ((16#12 : BitVec 12).signExtend 64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x0141#16 hw16 (by decide) t14 dec hret, hboard', hagree'⟩

theorem stepf20 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 20) :
    ∃ m', stepScalar.run m = .ok (some f20) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f20) := by
  have code : halfAt (linkedByte false hi lo) 20 = 0x0810#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x0810#16 := by
    rw [hPc,read16_linked s base false hi lo 20 (by decide) hCode]
    exact code
  have dec := decf20 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE (16#12, .Regidx 2#5, .Regidx 12#5, .ADDI))
  have hexp : (executeSupported f20).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    (16#12) 2#5 12#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 f20 exp 12#5
      (s.reg 2#5 + ((16#12 : BitVec 12).signExtend 64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x0810#16 hw16 (by decide) f20 dec hret, hboard', hagree'⟩

theorem stepf22 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 22) :
    ∃ m', stepScalar.run m = .ok (some f22) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f22) := by
  have code : halfAt (linkedByte false hi lo) 22 = 0x0834#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x0834#16 := by
    rw [hPc,read16_linked s base false hi lo 22 (by decide) hCode]
    exact code
  have dec := decf22 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE (24#12, .Regidx 2#5, .Regidx 13#5, .ADDI))
  have hexp : (executeSupported f22).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    (24#12) 2#5 13#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 f22 exp 13#5
      (s.reg 2#5 + ((24#12 : BitVec 12).signExtend 64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x0834#16 hw16 (by decide) f22 dec hret, hboard', hagree'⟩

theorem stepf18 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 18) :
    ∃ m', stepScalar.run m = .ok (some f18) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f18) := by
  have code : halfAt (linkedByte false hi lo) 18 = 0x858a#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x858a#16 := by
    rw [hPc,read16_linked s base false hi lo 18 (by decide) hCode]
    exact code
  have dec := decf18 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 2#5, zreg, .Regidx 11#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported f18).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 11#5 (s.reg 2#5)) := by
    have he := exec_RTYPE next s (hAgree.regs.next pc') 2#5 0#5 11#5 .ADD
    have hz : s.reg 0#5 = 0#64 := rfl
    have h0 : zreg = .Regidx 0#5 := rfl
    dsimp only at he; rw [hz, BitVec.zero_add] at he; simpa [exp, h0] using he
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 f18 exp 11#5 (s.reg 2#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x858a#16 hw16 (by decide) f18 dec hret, hboard', hagree'⟩

theorem stepf12 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 12) :
    ∃ m', stepScalar.run m = .ok (some f12) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f12) := by
  have code : halfAt (linkedByte false hi lo) 12 = 0x4389#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x4389#16 := by
    rw [hPc,read16_linked s base false hi lo 12 (by decide) hCode]
    exact code
  have dec := decf12 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE (2#12, zreg, .Regidx 7#5, .ADDI))
  have hexpand : (executeSupported f12).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 2#12 0#5 7#5 .ADDI
  have hz : s.reg 0#5 = 0#64 := rfl
  have h0 : zreg = .Regidx 0#5 := rfl
  dsimp only at hexec; rw [hz, BitVec.zero_add, show (2#12 : BitVec 12).signExtend 64 = 2#64 from rfl] at hexec
  have hexec' : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) 7#5 2#64) := by
    simpa [exp, h0] using hexec
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 f12 exp 7#5 2#64 hexpand hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x4389#16 hw16 (by decide) f12 dec hret, hboard', hagree'⟩

end Lantern.Proofs.RISCV64.GetAncestor
