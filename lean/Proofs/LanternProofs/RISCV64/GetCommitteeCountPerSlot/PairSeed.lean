import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Correspond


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

variable {d : Setup} {b : Lantern.Reference.Memory} {l k : List Event}

structure Paired (e d : Setup) (l k : List Event) : Prop where
  pc : l.map Event.pc = k.map Event.pc
  data : ∀ w, dataBytes e.env w l = dataBytes d.env w k
  names : calls e.env l = calls d.env k

theorem Related.filter (h : Related e d) (p : Lantern.Reference.Address) :
    (!decide (stack e.env p) && !decide (image e.env p)) =
      (!decide (stack d.env p) && !decide (image d.env p)) := by
  have ss : stack e.env p ↔ stack d.env p := by
    unfold stack;dsimp only [Setup.env];rw [h.sp]
  have cs : image e.env p ↔ image d.env p := by
    unfold image;dsimp only [Setup.env];rw [h.base]
  rw [decide_eq_decide.mpr ss,decide_eq_decide.mpr cs]

theorem Related.same (h : Related e d) (logs : l = k) : Paired e d l k := by
  subst k
  refine ⟨rfl,fun w => ?_,?_⟩
  · unfold dataBytes
    exact congrArg (fun u => List.filter u _) (funext h.filter)
  · unfold calls;dsimp only [Setup.env];rw [h.base]

theorem Paired.append {l' k' : List Event} (x : Paired e d l k) (y : Paired e d l' k') :
    Paired e d (l ++ l') (k ++ k') := by
  refine ⟨by rw [List.map_append,List.map_append,x.pc,y.pc],fun w => ?_,?_⟩
  · have h := x.data w
    have h' := y.data w
    simp only [dataBytes,List.flatMap_append,List.filter_append] at h h' ⊢
    rw [h,h']
  · have h := x.names
    have h' := y.names
    simp only [calls,List.filterMap_append] at h h' ⊢
    rw [h,h']

theorem relatedSeed (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a)
    {u1 u2 v1 v2 : SailMachine} {s1 s2 f1 f2 : CPU}
    (x : SeedVisit e m a u1 s1 v1 f1 l) (y : SeedVisit d b a u2 s2 v2 f2 k) :
    Paired e d l k := by
  have in1 := seedEntry (b := s1.mem) he (room ha he)
  have in2 := seedEntry (b := s2.mem) hf (room hb hf)
  have ad2 := y.receipt.admitted
  rw [← eq.areaEq] at in2 ad2
  have sp := x.receipt.child.sp.trans (by rw [eq.frameEq];exact y.receipt.child.sp.symm : _ = s2.reg 2)
  have eph : SameBytes s2.mem s1.mem a.epoch 8 := by
    intro j hj
    rw [x.before.epoch (space ha) he j hj,y.before.epoch (space hb) hf j hj,data.epoch j hj]

  apply eq.same
  exact Lantern.RISCV64.lantern_get_seed.pairedEvents in1 in2 x.receipt.admitted ad2
    (by change seedLayout e.layout = seedLayout d.layout;rw [eq.base])
    sp (sameRead eph) x.receipt.execution y.receipt.execution

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
