import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Restore


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

def returnEvent (e : Setup) (bad : Bool) : Event :=
  ⟨start e + addr (restorePC e bad 24),e.cpu.reg 2,[],none⟩

theorem finish (ha : Admitted e m a) (bad : Bool)
    (h : Ready e (restorePC e bad 24) u s) (keep : Restored e s) :
    ∃ f : Final, Walk e.layout u s f.sail f.cpu [returnEvent e bad] ∧
      Returned e.env f ∧ f.cpu.mem = s.mem ∧ f.cpu.reg 10 = s.reg 10 := by
  have even : (s.reg 1).toNat % 2 = 0 := by rw [keep.k1];exact ha.entry.raEven
  have rt : Retired u s 2 returnInst := lantern_store_size.retireReturn _ _ h.agree h.board even
  obtain ⟨fin,ret,_,ag,_⟩ := rt
  have dec : Dec16 e.pr (deltas e.layout e.pr) u (restorePC e bad 24) returnInst := by
    unfold restorePC shortPC finalPos
    cases bad
    · cases e.pr <;> exact decode452 _ _ _ h.board
    · cases e.pr <;> exact decode480 _ _ _ h.board
  have wide : isRVC (half e.pr (deltas e.layout e.pr) (restorePC e bad 24)) = true := by
    unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;>
      simp (config := {decide := true}) only [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]
  have lim : restorePC e bad 24+2 ≤ length e.pr := by
    unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide
  have step := step16 h.agree h.board h.code _ (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
    lim h.pc (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide) _ wide dec ret
  have run : Walk e.layout u s fin (cpuStep s returnInst) [returnEvent e bad] := by
    have obs : record s returnInst = returnEvent e bad :=
      Event.mk.injEq .. |>.mpr ⟨h.pc,keep.sp,rfl,rfl⟩
    rw [← obs]
    exact .last (internal ha h.pc (by omega)) step rfl ag
  refine ⟨⟨fin,cpuStep s returnInst⟩,run,⟨(lantern_store_size.evenMask _ even).trans keep.k1,?_⟩,rfl,rfl⟩
  intro j hj
  simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact keep.sp
  · exact keep.k3
  · exact keep.k4
  · exact keep.k8
  · exact keep.k9
  · exact keep.k18
  · exact keep.k19
  · exact keep.k20
  · exact keep.k21
  · exact keep.k22
  · exact keep.k23
  · exact keep.k24
  · exact keep.k25
  · exact keep.k26
  · exact keep.k27

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
