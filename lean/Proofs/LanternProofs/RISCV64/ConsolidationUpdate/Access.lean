import LanternProofs.RISCV64.ConsolidationUpdate.Memory
import LanternProofs.RISCV64.ConsolidationUpdate.Decode0
import LanternProofs.RISCV64.ConsolidationUpdate.Decode1
import LanternProofs.RISCV64.ConsolidationUpdate.Decode2
import LanternProofs.RISCV64.ConsolidationUpdate.Decode3
import LanternProofs.RISCV64.ConsolidationUpdate.Decode4
import LanternProofs.RISCV64.ConsolidationUpdate.Decode5
import LanternProofs.RISCV64.ConsolidationUpdate.Decode6
import LanternProofs.RISCV64.ConsolidationUpdate.Decode7
import LanternProofs.RISCV64.ConsolidationUpdate.Decode8
import LanternProofs.RISCV64.ConsolidationUpdate.Decode9

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}
open Lantern.Reference.ForkDataRoot (Wrote)
open ForkDataRoot (Put)

theorem save (ha : admitted e m a)
    (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 < 236 ∧ i+4 ≠ 232 ∧ i ≠ 232) (lt : 0 < i)
    (d : Reg) (off : BitVec 12) (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i (publish d 2 off))
    (j : Nat) (hi : j+8 ≤ 64) (al : j%8 = 0) (ptr : s.reg 2 + off.signExtend 64 = addr (low e+j)) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i true (low e+j) 8] ∧
      (∀ d, t.reg d = s.reg d) ∧ Wrote s.mem t.mem (low e+j) 8 (s.reg d).toNat := by
  have fit := localFit ha hi
  have can (q : Addr) (z : Within (low e+j) 8 q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read];exact (ha.2.stackPerm q (localByte ha hi z)).1
  obtain ⟨win,align,_⟩ := span fit can (by decide) (by have := lowAligned ha;omega) ptr
  have rt : Retired u s (publish d 2 off) :=
    lantern_validator_room.retire_store_8 u s h.agree h.board 4 d 2 off win align
  let b := store64Mem s.mem (addr (low e+j)) (s.reg d)
  have eq : effect s (publish d 2 off) = {cpuAdvance s 4 with mem := b} := by
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 2 + off.signExtend 64) (s.reg d)} = _
    rw [ptr]
  apply putWord ha h even lim lt _ wide dec rt rfl eq (fun q z => (ha.2.stackApart q (localByte ha hi z)).1) _
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 8]) ptr,rfl⟩
  · exact ⟨u64At_store64Mem _ _ _ fit,store64Mem_outside _ _ _ fit⟩

theorem load8 (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 < 236 ∧ i+4 ≠ 232 ∧ i ≠ 232) (lt : 0 < i)
    (d : Reg) (hd : d ≠ 0 ∧ d ≠ 2) (rs : Reg) (imm : BitVec 12)
    (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i (readAt d rs imm))
    (p : Nat) (fit : Fits p 8) (al : p%8 = 0) (can : ∀ q, Within p 8 q → ramWindowPred q 1 = true)
    (ptr : s.reg rs + imm.signExtend 64 = addr p) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i false p 8] ∧
      Put s t d (addr (readLE s.mem p 8)) := by
  obtain ⟨win,aligned,perm⟩ := span fit can (by decide) al ptr
  have rt : Retired u s (readAt d rs imm) :=
    lantern_node_aggregate.retire_load_8 u s h.agree h.board 4 rs d imm win aligned perm
  apply writeReg h even (by omega) _ wide dec rt rfl d hd.1 _ _
  · rw [ite_eq_right hd.2];exact keepSP lt lim
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 8]) ptr,rfl⟩

  · change cpuPut (cpuAdvance s 4) d (read64Mem s.mem (s.reg rs + imm.signExtend 64)) = _
    rw [ptr,read64Mem_eq_ofNat_u64At _ _ fit];rfl


theorem wordEq (fit : Fits p 8) (same : ∀ q, Within p 8 q → b q = m q) :
    u64At b p = u64At m p := copy64 fit same
def Held (e : Env) (s : CPU) := ∀ r ∈ lp64dPreservedRegs, r ≠ 2 →
  s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
def Guard (d : Reg) := ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → BitVec.ofNat 5 r ≠ d
theorem Held.put {d : Reg} {x : Addr} (h : Held e s) (z : ForkDataRoot.Put s t d x)
    (ne : Guard d) : Held e t :=
  fun j hj nj => (z.other _ (ne j hj nj)).trans (h j hj nj)
def Original (e : Env) (m b : Reference.Memory) :=
  ∀ q, ¬stack e q → b q = m q

theorem readRam (ha : admitted e m a) {q : Addr} (h : readable a q) : ramWindowPred q 1 = true := by
  rw [← ha.1.read]; exact ha.2.readPerm q h

theorem Original.input (ha : admitted e m a) {b : Reference.Memory} (h : Original e m b)
    (fit : Fits p 8) (rd : ∀ q, Within p 8 q → readable a q) : u64At b p = u64At m p :=
  wordEq fit fun q hq => h q fun stack => (ha.2.stackApart q stack).2.1 (rd q hq)



end Lantern.Proofs.RISCV64.ConsolidationUpdate
