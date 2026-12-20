import LanternProofs.X86_64.StorePrune.Body
import LanternProofs.StorePrune.Exit

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Cpu} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

theorem closePrefix (l r : List (Val × Instr))
    (hl : ∀ p ∈ l, isReturn p.2 = false ∧ isCall p.2 = false) (hr : closes 0 r = true) :
    closes 0 (l ++ r) = true := by
  induction l with
  | nil => exact hr
  | cons hd tl ih =>
    have hhd := hl hd (by simp)
    simp [closes, hhd.1, hhd.2]
    exact ih (fun p hp => hl p (by simp [hp]))
def accesses (e : Setup) (m : Lantern.Reference.Memory) (a : Args) :=
  ((saveAccess e ++ tapeData a (path m a)) ++ restoreAccess e) ++ returnAccess e

def events (e : Setup) (m : Lantern.Reference.Memory) (a : Args) :=
  let x := restoreExit (outcome m a)
  ((saveLog e ++ tapeLog e a (path m a)) ++ restoreLog e x) ++ returnLog e x

theorem executed (ha : Admitted e m a) (he : Entry m a) :
    ∃ f : Cpu, Run (fetch e) e.cpu (events e m a) f ∧ closes 0 (events e m a) = true ∧
      Safe e a (obs e.cpu (events e m a)) ∧
      fnAccessList (obs e.cpu (events e m a)) = accesses e m a ∧
      (events e m a).length ≤ budget a ∧ Returned e.env f ∧
      result m a (f.regs.get .rax).toNat (bytes f) ∧
      (∀ q, ¬Writable a q → ¬stack e.env q → bytes f q = m q) ∧
      ((f.regs.get .rax).toNat ≠ 0 → Unchanged m (bytes f) a) := by
  obtain ⟨s0,h0,l0,snap,sp,keep⟩ := saveFrame ha
  have arg0 : e.cpu.regs.get .rdi = addr a.store :=
    ha.entry.argValues 0 (by change 0 < 2;decide)
  have arg1 : e.cpu.regs.get .rsi = addr a.scratch :=
    ha.entry.argValues 1 (by change 1 < 2;decide)
  have initial : Unchanged m (bytes s0) a := by
    intro q hq
    apply snap.before
    rcases hq with hs | hs
    · exact fun bad => (ha.entry.stackApart q bad).2.1 (.inl hs)
    · exact (ha.scratch q hs).1
  have beginBody : (backend e m a).start s0 := by
    exact ⟨⟨h0,sp,fun _ hj => snap.word _ (Nat.zero_le _) hj⟩,
      (keep .rdi (by decide)).trans arg0,
      (keep .rsi (by decide)).trans arg1,initial⟩

  obtain ⟨s1,exit,h1,l1,res,undo⟩ := (steps ha he).execute he beginBody
  change result m a exit.status (bytes s1) at res
  have choose := outcomeOf res
  subst exit
  obtain ⟨here,value⟩ := h1
  change Block e a _ _ _ _ at l1
  let route := restoreExit (outcome m a)
  obtain ⟨s2,h2,l2,m2,r2,saved⟩ := restore ha route here.ready here.sp here.saved
  obtain ⟨f,ret,cl,returned,mf,vf,acc,names,dep⟩ := finish ha route h2 saved
  have same : bytes f = bytes s1 := by unfold bytes;rw [mf,m2]
  have status : (f.regs.get .rax).toNat = (outcome m a).status := by
    rw [vf,r2,value,statusNat]
  have cost := l1.cost

  have chain := (l0.join l1.run).join l2
  have safe := chain.good (((saveSafe ha).app l1.valid).app (restoreSafe ha))
  have tail : Safe e a (obs s2 (returnLog e route)) := by
    apply localSafe dep acc
    · intro x hx
      obtain rfl := List.mem_singleton.mp hx
      rw [show e.cpu.regs.get .rsp = addr (slot e 6) from returnTop ha]
      exact framePermitted ha false (by unfold slot;omega) (by unfold slot;omega)
    · rw [names];simp
  refine ⟨f,chain.run.append ret,closePrefix _ _ (fun x hx => (chain.flat x hx).symm) cl,?_,?_,?_,returned,?_,?_,?_⟩
  · unfold events
    rw [chain.observed]
    exact safe.join tail
  · unfold events
    rw [chain.observed,fnAccessList,List.flatMap_append,← fnAccessList,chain.accesses]
    change _ ++ fnAccessList (obs s2 (returnLog e route)) = _
    rw [acc];rfl

  · simp only [events,List.length_append,saveLog,restoreLog,returnLog,List.length_cons,List.length_nil]
    unfold budget at *;omega
  · rw [status,same];exact res
  · intro q nw ns;rw [same,l1.unchanged q nw];exact snap.before q ns
  · rw [status,same];exact undo

end Lantern.Proofs.X86_64.StorePrune
