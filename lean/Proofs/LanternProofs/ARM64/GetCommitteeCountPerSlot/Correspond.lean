import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Equal
import LanternProofs.GetCommitteeCountPerSlot.Shared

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

structure Related (e d : Setup) : Prop where
  base : e.layout = d.layout
  preset : e.pr = d.pr
  sp : e.state.sp = d.state.sp

variable {d : Setup} {b : Lantern.Reference.Memory} {l k : List Event}

theorem Related.topEq (h : Related e d) : top e = top d := by unfold top;rw [h.sp]
theorem Related.frameEq (h : Related e d) : frame e = frame d := by unfold frame;rw [h.topEq]
theorem Related.areaEq (h : Related e d) : area e = area d := by unfold area;rw [h.frameEq]

theorem relatedKey (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a)
    {s1 s2 f1 f2 : State}
    (x : KeyVisit e m a s1 f1 l) (y : KeyVisit d b a s2 f2 k) :
    l = k := by

  have in1 := keyEntry he (room ha he) (x.before.state (space ha) he) (x.before.epoch (space ha) he)
  have in2 := keyEntry hf (room hb hf) (y.before.state (space hb) hf) (y.before.epoch (space hb) hf)
  have ad2 := y.receipt.admitted
  rw [← eq.areaEq,data.argsEq he] at in2 ad2
  have same := Lantern.Proofs.ARM64.lantern_committee_key.sameFootprintAt
    (e₁ := (keyEnv e.layout e.pr s1)) (e₂ := (keyEnv d.layout d.pr s2))
    (a := keyArgs m a (area e))
    (by change e.layout.key = d.layout.key;rw [eq.base])
    (x.receipt.child.sp.trans (by rw [eq.frameEq];exact y.receipt.child.sp.symm))
  obtain ⟨_,h1,_⟩ := Lantern.Proofs.ARM64.lantern_committee_key.execution _ _ _ in1 x.receipt.admitted
  obtain ⟨_,h2,_⟩ := Lantern.Proofs.ARM64.lantern_committee_key.execution _ _ _ in2 ad2
  exact (DWalk.unique x.receipt.execution h1).2.trans (same.trans (DWalk.unique y.receipt.execution h2).2.symm)

theorem relatedFind (ha : Admitted e m a) (hb : Admitted d b a) (he : Entry m a) (hf : Entry b a)
    (eq : Related e d) (data : Shared m b a) (present : a.cache ≠ 0)
    {s1 s2 f1 f2 : State}
    (x : FindVisit e m a s1 f1 l) (y : FindVisit d b a s2 f2 k) :
    l = k ∧ CommitteeFind.ref s1.mem.read8 (probe a (area e+96)) =
      CommitteeFind.ref s2.mem.read8 (probe a (area d+96)) := by

  have c := he.cache
  have c' := hf.cache
  rw [ite_eq_right present] at c c'
  have in1 := probeEntry c (room ha he) x.input
  have in2 := probeEntry c' (room hb hf) y.input
  have input := y.input
  rw [← eq.areaEq] at input
  have agree := fun (j : Nat) (lt : j < (probe a (area e+96)).count) =>
    data.hit he c (x.before.cache (space ha) c) (y.before.cache (space hb) c') x.input input (i := j) lt
  refine ⟨?_,by rw [← eq.areaEq];exact resultOfHits agree⟩
  have ad2 := y.receipt.admitted
  rw [← eq.areaEq] at in2 ad2
  have same := Lantern.ARM64.CommitteeFind.sameFootprintAt
    (e₁ := (findEnv e.layout s1)) (e₂ := (findEnv d.layout s2))
    (a := probe a (area e+96)) (m₁ := s1.mem.read8) (m₂ := s2.mem.read8)
    (by change e.layout.find = d.layout.find;rw [eq.base])
    (x.receipt.child.sp.trans (by rw [eq.frameEq];exact y.receipt.child.sp.symm)) agree
  obtain ⟨_,h1,_⟩ := Lantern.ARM64.CommitteeFind.execution _ _ _ in1 x.receipt.admitted
  obtain ⟨_,h2,_⟩ := Lantern.ARM64.CommitteeFind.execution _ _ _ in2 ad2
  exact (DWalk.unique x.receipt.execution h1).2.trans (same.trans (DWalk.unique y.receipt.execution h2).2.symm)

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
