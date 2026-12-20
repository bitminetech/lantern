import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Correspond

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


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

theorem refilter (ha : Admitted e m a) (s : State) (sp : s.sp = addr (frame e))
    (l : List Event) (w : Bool) :
    dataBytes e.env w l =
      (dataBytes (seedEnv e.layout e.pr s).toEnv w l).filter
        (fun p => !decide (stack e.env p) && !decide (image e.env p)) := by
  let c := (seedEnv e.layout e.pr s).toEnv
  have sub := (childStack ha c sp (by change 640 ≤ _;exact Nat.le_refl _)).inside
  have eq : (fun p => !decide (stack e.env p) && !decide (image e.env p)) =
      (fun p => (!decide (stack e.env p) && !decide (image e.env p)) &&
        (!decide (stack c p) && !decide (image c p))) := by
    funext p
    by_cases h : stack e.env p
    · simp [h]
    have u : ¬stack c p := fun v => h (sub _ v)
    have g : image c p ↔ image e.env p := Iff.rfl
    simp [u,h,g]
  unfold dataBytes
  rw [List.filter_filter]
  exact congrArg (fun f => List.filter f _) eq

theorem relatedSeed (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a)
    {s1 s2 f1 f2 : State}
    (x : SeedVisit e m a s1 f1 l) (y : SeedVisit d b a s2 f2 k) :
    Paired e d l k := by
  have in1 := seedEntry (b := s1.mem.read8) he (room ha he)
  have in2 := seedEntry (b := s2.mem.read8) hf (room hb hf)
  have ad2 := y.receipt.admitted
  rw [← eq.areaEq] at in2 ad2
  have sp := x.receipt.child.sp.trans (by rw [eq.frameEq];exact y.receipt.child.sp.symm : _ = s2.sp)
  have eph : SameBytes s2.mem.read8 s1.mem.read8 a.epoch 8 := by
    intro j hj
    rw [x.before.epoch (space ha) he j hj,y.before.epoch (space hb) hf j hj,data.epoch j hj]

  obtain ⟨pc,rd₀,wr,cl⟩ := lantern_get_seed.pairedTrace in1 in2 x.receipt.admitted ad2
    (by change e.layout.base = d.layout.base;rw [eq.base])
    (by change e.layout.size = d.layout.size;rw [eq.base])
    (by change e.layout.seedOffset = d.layout.seedOffset;rw [eq.base]) rfl sp
    (by change e.layout.shortOffset = d.layout.shortOffset;rw [eq.base])
    (by change e.layout.names .arm64 = d.layout.names .arm64;rw [eq.base]) (sameRead eph)
    x.receipt.execution y.receipt.execution
  refine ⟨pc,fun w => ?_,cl⟩
  rw [refilter ha s1 x.receipt.child.sp,refilter hb s2 y.receipt.child.sp]
  have filters := funext eq.filter
  rw [filters]
  cases w
  · exact congrArg (List.filter _) rd₀
  · exact congrArg (List.filter _) wr

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
