import LanternProofs.RISCV64.CheckpointBlock.Fetch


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


theorem stepf2 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 2)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some f2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f2) := by
  have code : halfAt (linkedByte false hi lo) 2 = 0xe806#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0xe806#16 := by
    rw [hPc,read16_linked s base false hi lo 2 (by decide) hCode]
    exact code
  have dec := decf2 m hBoard hi lo
  rw [code] at dec
  exact step_sdsp_gen (k := false) m s base 2 (by decide) (by decide) 0xe806#16 f2 1#5 16#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign

theorem stepf14 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 14)
    (hWin : RAMWindow (s.reg 2#5 + 0#64) 8) (hAlign : (s.reg 2#5 + 0#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some f14) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f14) := by
  have code : halfAt (linkedByte false hi lo) 14 = 0xe032#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0xe032#16 := by
    rw [hPc,read16_linked s base false hi lo 14 (by decide) hCode]
    exact code
  have dec := decf14 m hBoard hi lo
  rw [code] at dec
  exact step_sdsp_gen (k := false) m s base 14 (by decide) (by decide) 0xe032#16 f14 12#5 0#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign

theorem stepf26 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 26)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 16#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some f26) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f26) := by
  have code : halfAt (linkedByte false hi lo) 26 = 0x60c2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x60c2#16 := by
    rw [hPc,read16_linked s base false hi lo 26 (by decide) hCode]
    exact code
  have dec := decf26 m hBoard hi lo
  rw [code] at dec
  exact step_ldsp_gen (k := false) m s base 26 (by decide) (by decide) 0x60c2#16 f26 1#5 16#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign hSpanSp

theorem stepf34 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 34)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 16#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some f34) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f34) := by
  have code : halfAt (linkedByte false hi lo) 34 = 0x60c2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x60c2#16 := by
    rw [hPc,read16_linked s base false hi lo 34 (by decide) hCode]
    exact code
  have dec := decf34 m hBoard hi lo
  rw [code] at dec
  exact step_ldsp_gen (k := false) m s base 34 (by decide) (by decide) 0x60c2#16 f34 1#5 16#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign hSpanSp

theorem stept2 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 2)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some t2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t2) := by
  have code : halfAt (linkedByte true hi lo) 2 = 0xe806#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0xe806#16 := by
    rw [hPc,read16_linked s base true hi lo 2 (by decide) hCode]
    exact code
  have dec := dect2 m hBoard hi lo
  rw [code] at dec
  exact step_sdsp_gen (k := true) m s base 2 (by decide) (by decide) 0xe806#16 t2 1#5 16#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign

theorem stept14 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 14)
    (hWin : RAMWindow (s.reg 2#5 + 0#64) 8) (hAlign : (s.reg 2#5 + 0#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some t14) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t14) := by
  have code : halfAt (linkedByte true hi lo) 14 = 0xe032#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0xe032#16 := by
    rw [hPc,read16_linked s base true hi lo 14 (by decide) hCode]
    exact code
  have dec := dect14 m hBoard hi lo
  rw [code] at dec
  exact step_sdsp_gen (k := true) m s base 14 (by decide) (by decide) 0xe032#16 t14 12#5 0#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign

theorem stept26 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 26)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 16#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some t26) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t26) := by
  have code : halfAt (linkedByte true hi lo) 26 = 0x60c2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x60c2#16 := by
    rw [hPc,read16_linked s base true hi lo 26 (by decide) hCode]
    exact code
  have dec := dect26 m hBoard hi lo
  rw [code] at dec
  exact step_ldsp_gen (k := true) m s base 26 (by decide) (by decide) 0x60c2#16 t26 1#5 16#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign hSpanSp

theorem stept34 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 34)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 16#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some t34) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t34) := by
  have code : halfAt (linkedByte true hi lo) 34 = 0x60c2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x60c2#16 := by
    rw [hPc,read16_linked s base true hi lo 34 (by decide) hCode]
    exact code
  have dec := dect34 m hBoard hi lo
  rw [code] at dec
  exact step_ldsp_gen (k := true) m s base 34 (by decide) (by decide) 0x60c2#16 t34 1#5 16#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign hSpanSp

end Lantern.Proofs.RISCV64.CheckpointBlock
