import LanternProofs.RISCV64.GetAncestor.Fetch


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


theorem stepf2 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 2)
    (hWin : RAMWindow (s.reg 2#5 + 48#64) 8) (hAlign : (s.reg 2#5 + 48#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some f2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f2) := by
  have code : halfAt (linkedByte false hi lo) 2 = 0xf806#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0xf806#16 := by
    rw [hPc,read16_linked s base false hi lo 2 (by decide) hCode]
    exact code
  have dec := decf2 m hBoard hi lo
  rw [code] at dec
  exact step_sdsp_gen (k := false) m s base 2 (by decide) (by decide) 0xf806#16 f2 1#5 48#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign

theorem stepf4 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 4)
    (hWin : RAMWindow (s.reg 2#5 + 40#64) 8) (hAlign : (s.reg 2#5 + 40#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some f4) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f4) := by
  have code : halfAt (linkedByte false hi lo) 4 = 0xf436#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0xf436#16 := by
    rw [hPc,read16_linked s base false hi lo 4 (by decide) hCode]
    exact code
  have dec := decf4 m hBoard hi lo
  rw [code] at dec
  exact step_sdsp_gen (k := false) m s base 4 (by decide) (by decide) 0xf436#16 f4 13#5 40#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign

theorem stepf10 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 10)
    (hWin : RAMWindow (s.reg 2#5 + 0#64) 8) (hAlign : (s.reg 2#5 + 0#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some f10) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f10) := by
  have code : halfAt (linkedByte false hi lo) 10 = 0xe02e#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0xe02e#16 := by
    rw [hPc,read16_linked s base false hi lo 10 (by decide) hCode]
    exact code
  have dec := decf10 m hBoard hi lo
  rw [code] at dec
  exact step_sdsp_gen (k := false) m s base 10 (by decide) (by decide) 0xe02e#16 f10 11#5 0#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign

theorem stepf14 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 14)
    (hWin : RAMWindow (s.reg 2#5 + 8#64) 8) (hAlign : (s.reg 2#5 + 8#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some f14) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f14) := by
  have code : halfAt (linkedByte false hi lo) 14 = 0xe41e#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0xe41e#16 := by
    rw [hPc,read16_linked s base false hi lo 14 (by decide) hCode]
    exact code
  have dec := decf14 m hBoard hi lo
  rw [code] at dec
  exact step_sdsp_gen (k := false) m s base 14 (by decide) (by decide) 0xe41e#16 f14 7#5 8#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign

theorem stepf16 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 16)
    (hWin : RAMWindow (s.reg 2#5 + 16#64) 8) (hAlign : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some f16) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f16) := by
  have code : halfAt (linkedByte false hi lo) 16 = 0xe832#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0xe832#16 := by
    rw [hPc,read16_linked s base false hi lo 16 (by decide) hCode]
    exact code
  have dec := decf16 m hBoard hi lo
  rw [code] at dec
  exact step_sdsp_gen (k := false) m s base 16 (by decide) (by decide) 0xe832#16 f16 12#5 16#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign

theorem stepf34 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 34)
    (hWin : RAMWindow (s.reg 2#5 + 24#64) 8) (hAlign : (s.reg 2#5 + 24#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 24#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some f34) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f34) := by
  have code : halfAt (linkedByte false hi lo) 34 = 0x65e2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x65e2#16 := by
    rw [hPc,read16_linked s base false hi lo 34 (by decide) hCode]
    exact code
  have dec := decf34 m hBoard hi lo
  rw [code] at dec
  exact step_ldsp_gen (k := false) m s base 34 (by decide) (by decide) 0x65e2#16 f34 11#5 24#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign hSpanSp

theorem stepf36 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 36)
    (hWin : RAMWindow (s.reg 2#5 + 32#64) 8) (hAlign : (s.reg 2#5 + 32#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 32#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some f36) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f36) := by
  have code : halfAt (linkedByte false hi lo) 36 = 0x7382#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x7382#16 := by
    rw [hPc,read16_linked s base false hi lo 36 (by decide) hCode]
    exact code
  have dec := decf36 m hBoard hi lo
  rw [code] at dec
  exact step_ldsp_gen (k := false) m s base 36 (by decide) (by decide) 0x7382#16 f36 7#5 32#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign hSpanSp

theorem stepf40 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 40)
    (hWin : RAMWindow (s.reg 2#5 + 40#64) 8) (hAlign : (s.reg 2#5 + 40#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 40#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some f40) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f40) := by
  have code : halfAt (linkedByte false hi lo) 40 = 0x76a2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x76a2#16 := by
    rw [hPc,read16_linked s base false hi lo 40 (by decide) hCode]
    exact code
  have dec := decf40 m hBoard hi lo
  rw [code] at dec
  exact step_ldsp_gen (k := false) m s base 40 (by decide) (by decide) 0x76a2#16 f40 13#5 40#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign hSpanSp

theorem stepf44 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 44)
    (hWin : RAMWindow (s.reg 2#5 + 48#64) 8) (hAlign : (s.reg 2#5 + 48#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 48#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some f44) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f44) := by
  have code : halfAt (linkedByte false hi lo) 44 = 0x70c2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x70c2#16 := by
    rw [hPc,read16_linked s base false hi lo 44 (by decide) hCode]
    exact code
  have dec := decf44 m hBoard hi lo
  rw [code] at dec
  exact step_ldsp_gen (k := false) m s base 44 (by decide) (by decide) 0x70c2#16 f44 1#5 48#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign hSpanSp

theorem stept2 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 2)
    (hWin : RAMWindow (s.reg 2#5 + 0#64) 8) (hAlign : (s.reg 2#5 + 0#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some t2) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t2) := by
  have code : halfAt (linkedByte true hi lo) 2 = 0xe006#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0xe006#16 := by
    rw [hPc,read16_linked s base true hi lo 2 (by decide) hCode]
    exact code
  have dec := dect2 m hBoard hi lo
  rw [code] at dec
  exact step_sdsp_gen (k := true) m s base 2 (by decide) (by decide) 0xe006#16 t2 1#5 0#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign

theorem stept12 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 12)
    (hWin : RAMWindow (s.reg 2#5 + 0#64) 8) (hAlign : (s.reg 2#5 + 0#64).toNat % 8 = 0)
    (hSpanSp : canReadSpan canRead (s.reg 2#5 + 0#64) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some t12) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t12) := by
  have code : halfAt (linkedByte true hi lo) 12 = 0x6082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have hw16 : readValue s.mem s.pc 2 = 0x6082#16 := by
    rw [hPc,read16_linked s base true hi lo 12 (by decide) hCode]
    exact code
  have dec := dect12 m hBoard hi lo
  rw [code] at dec
  exact step_ldsp_gen (k := true) m s base 12 (by decide) (by decide) 0x6082#16 t12 1#5 0#12
    dec hw16 (by decide) rfl rfl
    hBoard hAgree hPlaced hBase4 hImgRead hPc hWin hAlign hSpanSp

end Lantern.Proofs.RISCV64.GetAncestor
