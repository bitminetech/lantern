import LanternProofs.ARM64.StorePrune.Body
import LanternProofs.StorePrune.Exit

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : State} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem returnedSafe (e : Setup) (a : Args) (x : Exit) : Safe e a [returnEvent e x] := by
  apply localSafe
  · intro y hy
    obtain rfl := List.mem_singleton.mp hy
    simp [depth,returnEvent]
  · simp [All,returnEvent]
  · simp [calls,returnEvent]

def events (e : Setup) (m : Lantern.Reference.Memory) (a : Args) :=
  let x := restoreExit (outcome m a)
  ((saveLog e ++ tapeLog e a (path m a)) ++ restoreLog e x) ++ [returnEvent e x]

theorem executed (ha : Admitted e m a) (he : Entry m a) :
    ∃ f : State, DWalk e.env.prog e.env.mkEvent 0 e.state f (events e m a) ∧
      Safe e a (events e m a) ∧
      (events e m a).length ≤ budget a ∧ Returned e.env f ∧
      result m a (get f 0).toNat (bytes f) ∧
      (∀ q, ¬Writable a q → ¬stack e.env q → bytes f q = m q) ∧
      ((get f 0).toNat ≠ 0 → Unchanged m (bytes f) a) := by
  obtain ⟨s0,h0,l0,snap,sp,keep⟩ := saveFrame ha
  have arg0 : get e.state 0 = addr a.store :=
    ha.entry.argRegs 0 (by change 0 < 2;decide)
  have arg1 : get e.state 1 = addr a.scratch :=
    ha.entry.argRegs 1 (by change 1 < 2;decide)
  have initial : Unchanged m (bytes s0) a := by
    intro q hq
    apply snap.before
    rcases hq with hs | hs
    · exact fun bad => (ha.entry.stackApart q bad).2.1 (.inl hs)
    · exact (ha.scratch q hs).1
  have beginBody : (backend e m a).start s0 := by
    exact ⟨⟨h0,sp,fun _ hj => snap.word _ (Nat.zero_le _) hj,keep 18 (by decide) (by decide)⟩,
      (keep 0 (by decide) (by decide)).trans arg0,
      (keep 1 (by decide) (by decide)).trans arg1,initial⟩

  obtain ⟨s1,exit,h1,l1,res,undo⟩ := (steps ha he).execute he beginBody
  change result m a exit.status (bytes s1) at res
  have choose := outcomeOf res
  subst exit
  obtain ⟨here,value⟩ := h1
  change Block e a _ _ _ _ at l1
  let route := restoreExit (outcome m a)
  obtain ⟨s2,h2,l2,m2,r2,saved⟩ := restore ha route here.ready here.sp here.saved here.k18
  obtain ⟨f,ret,returned,mf,vf⟩ := finish ha route h2 saved
  have same : bytes f = bytes s1 := by unfold bytes;rw [mf,m2]
  have status : (get f 0).toNat = (outcome m a).status := by
    rw [vf,r2,value,statusNat]
  have cost := l1.cost

  have chain := (l0.join l1.run).join l2
  have safe := (((saveSafe ha).join l1.valid).join (restoreSafe ha route)).join (returnedSafe e a route)
  refine ⟨f,chain ret,safe,?_,returned,?_,?_,?_⟩

  · simp only [events,List.length_append,saveLog,restoreLog,List.length_cons,List.length_nil]
    unfold budget at *;omega
  · rw [status,same];exact res
  · intro q nw ns;rw [same,l1.unchanged q nw];exact snap.before q ns
  · rw [status,same];exact undo

end Lantern.Proofs.ARM64.StorePrune
