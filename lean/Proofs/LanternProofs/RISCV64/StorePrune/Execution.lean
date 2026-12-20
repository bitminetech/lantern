import LanternProofs.RISCV64.StorePrune.Body
import LanternProofs.StorePrune.Exit

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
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
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Final} {p i j k n : Nat}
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
    ∃ f : Final, Walk e.sail e.cpu f.sail f.cpu (events e m a) ∧
      Safe e a (events e m a) ∧
      (events e m a).length ≤ budget a ∧ Returned e.env f ∧
      result m a (f.cpu.reg 10).toNat (bytes f) ∧
      (∀ q, ¬Writable a q → ¬stack e.env q → bytes f q = m q) ∧
      ((f.cpu.reg 10).toNat ≠ 0 → Unchanged m (bytes f) a) := by
  obtain ⟨v0,s0,h0,l0,snap,sp,keep⟩ := saveFrame ha
  have arg0 : e.cpu.reg 10 = addr a.store :=
    ha.entry.argRegs 0 (by change 0 < 2;decide)
  have arg1 : e.cpu.reg 11 = addr a.scratch :=
    ha.entry.argRegs 1 (by change 1 < 2;decide)
  have initial : Unchanged m (bytes (⟨v0,s0⟩ : Final)) a := by
    intro q hq
    apply snap.before
    rcases hq with hs | hs
    · exact fun bad => (ha.entry.stackApart q bad).2.1 (.inl hs)
    · exact (ha.scratch q hs)
  have beginBody : (backend e m a).start (⟨v0,s0⟩ : Final) := by
    exact ⟨⟨h0,sp,fun _ hj => snap.word _ (Nat.zero_le _) hj,keep 3 (by decide),keep 4 (by decide),keep 8 (by decide),keep 27 (by decide)⟩,
      (keep 10 (by decide)).trans arg0,
      (keep 11 (by decide)).trans arg1,initial⟩

  obtain ⟨s1,exit,h1,l1,res,undo⟩ := (steps ha he).execute he beginBody
  change result m a exit.status (bytes s1) at res
  have choose := outcomeOf res
  subst exit
  obtain ⟨here,value⟩ := h1
  change Block e a _ _ _ _ at l1
  let route := restoreExit (outcome m a)
  obtain ⟨v2,s2,h2,l2,m2,r2,saved⟩ := restore ha route here.ready here.sp here.saved here.k3 here.k4 here.k8 here.k27
  obtain ⟨f,ret,returned,mf,vf⟩ := finish ha route h2 saved
  have same : bytes f = bytes s1 := by unfold bytes;rw [mf,m2]
  have status : (f.cpu.reg 10).toNat = (outcome m a).status := by
    rw [vf,r2,value,statusNat]
  have cost := l1.cost

  have chain := (l0.join l1.run).join l2
  have safe := (((saveSafe ha).join l1.valid).join (restoreSafe ha route)).join (returnedSafe e a route)
  refine ⟨f,chain.1 ret,safe,?_,returned,?_,?_,?_⟩

  · simp only [events,List.length_append,saveLog,restoreLog,List.length_cons,List.length_nil]
    unfold budget at *;omega
  · rw [status,same];exact res
  · intro q nw ns;rw [same,l1.unchanged q nw];exact snap.before q ns
  · rw [status,same];exact undo

end Lantern.Proofs.RISCV64.StorePrune
