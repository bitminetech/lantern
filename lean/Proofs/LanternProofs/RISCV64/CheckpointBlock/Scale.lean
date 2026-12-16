import LanternProofs.RISCV64.CheckpointBlock.Data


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

abbrev f6 : instruction := .Make_instruction_S (.SHIFTIOP (59#6,.Regidx 12#5,.Regidx 14#5,.SRLI))

theorem decf6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x3b65713#32).run m = .ok f6 m := by
  unfold ext_decode encdec_backwards f6
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl


theorem stepf6 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len false+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len false+2) p → canRead p 1 = true)
    (hCode : ∀ i < len false, s.mem (base + addr i) = linkedByte false hi lo i)
    (hPc : s.pc = base + addr 6) :
    ∃ m', stepScalar.run m = .ok (some f6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s f6) := by
  obtain ⟨ev,win,h4,ha,hb⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw : readValue s.mem s.pc 4 = 0x3b65713#32 := by
    rw [hPc,read32_linked s base false hi lo 6 (by decide) hCode]
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have wide : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc,read16_linked s base false hi lo 6 (by decide) hCode]
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  obtain ⟨m',ret,board,agree⟩ := retire_gpr m s hAgree hBoard 4 f6 14#5 (s.reg 12#5 >>> (59 : Nat))
    (exec_SHIFTIOP (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 59#6 12#5 14#5 .SRLI)
  exact ⟨m',stepScalar_base m m' s hAgree hBoard ev win h4 ha hb _ hw wide f6 (decf6 m hBoard) ret,board,agree⟩
abbrev t6 : instruction := .Make_instruction_S (.SHIFTIOP (61#6,.Regidx 12#5,.Regidx 14#5,.SRLI))

theorem dect6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x3d65713#32).run m = .ok t6 m := by
  unfold ext_decode encdec_backwards t6
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl


theorem stept6 {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base : Addr) (hi : BitVec 20) (lo : BitVec 12)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees canRead m s)
    (hPlaced : RAMWindow base (len true+2)) (hBase4 : base.toNat % 4 = 0)
    (hImgRead : ∀ p, Within base.toNat (len true+2) p → canRead p 1 = true)
    (hCode : ∀ i < len true, s.mem (base + addr i) = linkedByte true hi lo i)
    (hPc : s.pc = base + addr 6) :
    ∃ m', stepScalar.run m = .ok (some t6) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s t6) := by
  obtain ⟨ev,win,h4,ha,hb⟩ := caller_base_pre hPlaced hBase4 hImgRead hPc (by decide) (by decide)
  have hw : readValue s.mem s.pc 4 = 0x3d65713#32 := by
    rw [hPc,read32_linked s base true hi lo 6 (by decide) hCode]
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  have wide : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hPc,read16_linked s base true hi lo 6 (by decide) hCode]
    simp (config := {decide := true}) only [halfAt,linkedByte,site,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  obtain ⟨m',ret,board,agree⟩ := retire_gpr m s hAgree hBoard 4 t6 14#5 (s.reg 12#5 >>> (61 : Nat))
    (exec_SHIFTIOP (setNextPC m (cpuAdvance s 4).pc) s (hAgree.regs.next _) 61#6 12#5 14#5 .SRLI)
  exact ⟨m',stepScalar_base m m' s hAgree hBoard ev win h4 ha hb _ hw wide t6 (dect6 m hBoard) ret,board,agree⟩

end Lantern.Proofs.RISCV64.CheckpointBlock
