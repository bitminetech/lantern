import LanternProofs.RISCV64.CheckpointBlock.Control


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.CheckpointBlock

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

open Lantern.Reference.CheckpointBlock

open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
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
  have code : halfAt (linkedByte false hi lo) 0 = 0x1101#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x1101#16 := by
    rw [hPc,read16_linked s base false hi lo 0 (by decide) hCode]
    exact code
  have dec := decf0 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((-32#12), .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexp : (executeSupported f0).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((-32#12)) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 f0 exp 2#5
      (s.reg 2#5 + (((-32#12) : BitVec 12).signExtend 64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x1101#16 hw16 (by decide) f0 dec hret, hboard', hagree'⟩

theorem stept0 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 0) :
    ∃ m', stepScalar.run m = .ok (some t0) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t0) := by
  have code : halfAt (linkedByte true hi lo) 0 = 0x1101#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x1101#16 := by
    rw [hPc,read16_linked s base true hi lo 0 (by decide) hCode]
    exact code
  have dec := dect0 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := true) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((-32#12), .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexp : (executeSupported t0).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((-32#12)) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 t0 exp 2#5
      (s.reg 2#5 + (((-32#12) : BitVec 12).signExtend 64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x1101#16 hw16 (by decide) t0 dec hret, hboard', hagree'⟩

theorem stepf28 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 28) :
    ∃ m', stepScalar.run m = .ok (some f28) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f28) := by
  have code : halfAt (linkedByte false hi lo) 28 = 0x6105#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x6105#16 := by
    rw [hPc,read16_linked s base false hi lo 28 (by decide) hCode]
    exact code
  have dec := decf28 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((2#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexp : (executeSupported f28).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((2#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 f28 exp 2#5
      (s.reg 2#5 + (((2#6 : BitVec 6).signExtend 12 <<< 4 : BitVec 12).signExtend 64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x6105#16 hw16 (by decide) f28 dec hret, hboard', hagree'⟩

theorem stepf36 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 36) :
    ∃ m', stepScalar.run m = .ok (some f36) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f36) := by
  have code : halfAt (linkedByte false hi lo) 36 = 0x6105#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x6105#16 := by
    rw [hPc,read16_linked s base false hi lo 36 (by decide) hCode]
    exact code
  have dec := decf36 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((2#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexp : (executeSupported f36).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((2#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 f36 exp 2#5
      (s.reg 2#5 + (((2#6 : BitVec 6).signExtend 12 <<< 4 : BitVec 12).signExtend 64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x6105#16 hw16 (by decide) f36 dec hret, hboard', hagree'⟩

theorem stept28 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 28) :
    ∃ m', stepScalar.run m = .ok (some t28) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t28) := by
  have code : halfAt (linkedByte true hi lo) 28 = 0x6105#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x6105#16 := by
    rw [hPc,read16_linked s base true hi lo 28 (by decide) hCode]
    exact code
  have dec := dect28 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := true) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((2#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexp : (executeSupported t28).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((2#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 t28 exp 2#5
      (s.reg 2#5 + (((2#6 : BitVec 6).signExtend 12 <<< 4 : BitVec 12).signExtend 64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x6105#16 hw16 (by decide) t28 dec hret, hboard', hagree'⟩

theorem stept36 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 36) :
    ∃ m', stepScalar.run m = .ok (some t36) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t36) := by
  have code : halfAt (linkedByte true hi lo) 36 = 0x6105#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x6105#16 := by
    rw [hPc,read16_linked s base true hi lo 36 (by decide) hCode]
    exact code
  have dec := dect36 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := true) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE ((2#6 : BitVec 6).signExtend 12 <<< 4, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hexp : (executeSupported t36).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _)
    ((2#6 : BitVec 6).signExtend 12 <<< 4) 2#5 2#5 .ADDI
  dsimp only at hexec
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 t36 exp 2#5
      (s.reg 2#5 + (((2#6 : BitVec 6).signExtend 12 <<< 4 : BitVec 12).signExtend 64)) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x6105#16 hw16 (by decide) t36 dec hret, hboard', hagree'⟩

theorem stepf16 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 16) :
    ∃ m', stepScalar.run m = .ok (some f16) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f16) := by
  have code : halfAt (linkedByte false hi lo) 16 = 0x860a#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x860a#16 := by
    rw [hPc,read16_linked s base false hi lo 16 (by decide) hCode]
    exact code
  have dec := decf16 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 2#5, zreg, .Regidx 12#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported f16).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 12#5 (s.reg 2#5)) := by
    have he := exec_RTYPE next s (hAgree.regs.next pc') 2#5 0#5 12#5 .ADD
    have hz : s.reg 0#5 = 0#64 := rfl
    have h0 : zreg = .Regidx 0#5 := rfl
    dsimp only at he; rw [hz, BitVec.zero_add] at he; simpa [exp, h0] using he
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 f16 exp 12#5 (s.reg 2#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x860a#16 hw16 (by decide) f16 dec hret, hboard', hagree'⟩

theorem stepf32 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 32) :
    ∃ m', stepScalar.run m = .ok (some f32) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f32) := by
  have code : halfAt (linkedByte false hi lo) 32 = 0x4511#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x4511#16 := by
    rw [hPc,read16_linked s base false hi lo 32 (by decide) hCode]
    exact code
  have dec := decf32 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE (4#12, zreg, .Regidx 10#5, .ADDI))
  have hexpand : (executeSupported f32).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 4#12 0#5 10#5 .ADDI
  have hz : s.reg 0#5 = 0#64 := rfl
  have h0 : zreg = .Regidx 0#5 := rfl
  dsimp only at hexec; rw [hz, BitVec.zero_add, show (4#12 : BitVec 12).signExtend 64 = 4#64 from rfl] at hexec
  have hexec' : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) 10#5 4#64) := by
    simpa [exp, h0] using hexec
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 f32 exp 10#5 4#64 hexpand hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x4511#16 hw16 (by decide) f32 dec hret, hboard', hagree'⟩

theorem stepf12 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 12) :
    ∃ m', stepScalar.run m = .ok (some f12) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f12) := by
  have code : halfAt (linkedByte false hi lo) 12 = 0x0616#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x0616#16 := by
    rw [hPc,read16_linked s base false hi lo 12 (by decide) hCode]
    exact code
  have dec := decf12 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := false) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (5#6, .Regidx 12#5, .Regidx 12#5, .SLLI))
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 f12 exp 12#5
    (s.reg 12#5 <<< (5 : Nat)) (by simp [executeSupported, executeScalar, exp])
    (exec_SHIFTIOP (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 5#6 12#5 12#5 .SLLI)
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x0616#16 hw16 (by decide) f12 dec hret, hboard', hagree'⟩

theorem stept16 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 16) :
    ∃ m', stepScalar.run m = .ok (some t16) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t16) := by
  have code : halfAt (linkedByte true hi lo) 16 = 0x860a#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x860a#16 := by
    rw [hPc,read16_linked s base true hi lo 16 (by decide) hCode]
    exact code
  have dec := dect16 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := true) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx 2#5, zreg, .Regidx 12#5, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported t16).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ()) (writeGpr next 12#5 (s.reg 2#5)) := by
    have he := exec_RTYPE next s (hAgree.regs.next pc') 2#5 0#5 12#5 .ADD
    have hz : s.reg 0#5 = 0#64 := rfl
    have h0 : zreg = .Regidx 0#5 := rfl
    dsimp only at he; rw [hz, BitVec.zero_add] at he; simpa [exp, h0] using he
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 t16 exp 12#5 (s.reg 2#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x860a#16 hw16 (by decide) t16 dec hret, hboard', hagree'⟩

theorem stept32 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 32) :
    ∃ m', stepScalar.run m = .ok (some t32) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t32) := by
  have code : halfAt (linkedByte true hi lo) 32 = 0x4511#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x4511#16 := by
    rw [hPc,read16_linked s base true hi lo 32 (by decide) hCode]
    exact code
  have dec := dect32 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := true) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_I (.ITYPE (4#12, zreg, .Regidx 10#5, .ADDI))
  have hexpand : (executeSupported t32).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := rfl
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 4#12 0#5 10#5 .ADDI
  have hz : s.reg 0#5 = 0#64 := rfl
  have h0 : zreg = .Regidx 0#5 := rfl
  dsimp only at hexec; rw [hz, BitVec.zero_add, show (4#12 : BitVec 12).signExtend 64 = 4#64 from rfl] at hexec
  have hexec' : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) 10#5 4#64) := by
    simpa [exp, h0] using hexec
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 t32 exp 10#5 4#64 hexpand hexec'
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x4511#16 hw16 (by decide) t32 dec hret, hboard', hagree'⟩

theorem stept12 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 12) :
    ∃ m', stepScalar.run m = .ok (some t12) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t12) := by
  have code : halfAt (linkedByte true hi lo) 12 = 0x060e#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x060e#16 := by
    rw [hPc,read16_linked s base true hi lo 12 (by decide) hCode]
    exact code
  have dec := dect12 m hBoard hi lo
  rw [code] at dec
  obtain ⟨hm2,hWin2,hWin4,hSpan2,hSpan4⟩ := caller_rvc_pre (k := true) hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (3#6, .Regidx 12#5, .Regidx 12#5, .SLLI))
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hAgree hBoard 2 t12 exp 12#5
    (s.reg 12#5 <<< (3 : Nat)) (by simp [executeSupported, executeScalar, exp])
    (exec_SHIFTIOP (setNextPC m (cpuAdvance s 2).pc) s (hAgree.regs.next _) 3#6 12#5 12#5 .SLLI)
  exact ⟨m', stepScalar_rvc m m' s hAgree hBoard hm2 hWin2 hWin4 hSpan2 hSpan4
    0x060e#16 hw16 (by decide) t12 dec hret, hboard', hagree'⟩

end Lantern.Proofs.RISCV64.CheckpointBlock
