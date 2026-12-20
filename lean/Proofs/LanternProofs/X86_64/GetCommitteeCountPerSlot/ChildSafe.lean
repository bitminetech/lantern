import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Lift

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

open lantern_get_seed (fnDataBytes)

theorem named (e : Setup) (p : Lantern.Reference.Address)
    (known : p = e.layout.seed ∨ p = e.layout.key ∨ p = e.layout.find ∨
      p = e.layout.mix ∨ p = e.layout.short ∨ p = e.layout.crypto .x86_64) :
    e.env.calleeName p ∈ spec.callees := by
  change e.layout.names .x86_64 p ∈ _
  unfold Layout.names
  split_ifs <;> first | decide | tauto

theorem SeedReceipt.safe (ha : Admitted e m a)
    {l : Log} (h : SeedReceipt e a s t l) : Safe e a (obs s l) := by
  have g := h.guarantees
  refine liftSafety ha (seedEnv e.layout e.pr s e.authority).toEnv _ h.child.sp
    (by change 736 ≤ 736;decide) ?_ (seedAccess a (area e) s.mem.read) ?_ ?_ ?_ ?_
  · exact fun _ hp => hp
  · exact g.reads
  · exact g.writes
  · exact g.stack
  · intro c hc'
    have hmem : c ∈ GetSeed.spec.callees := g.calls c hc'
    simp only [GetSeed.spec,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl <;> decide

theorem KeyReceipt.safe (ha : Admitted e m a) (he : Entry m a)
    {l : Log} (h : KeyReceipt e m a s t l) : Safe e a (obs s l) := by
  have g := h.guarantees
  refine liftSafety ha (keyEnv e.layout e.pr s e.authority) _ h.child.sp
    (by change 8 ≤ 736;decide) ?_ (keyAccess he (area e)) ?_ ?_ ?_ ?_
  · exact fun _ hp => (keyExtent ha).2 _ ((span_iff (keyExtent ha).1).mp hp)
  · rw [keyData (e := e) h.execution];exact g.reads
  · rw [keyData (e := e) h.execution];exact g.writes
  · exact Nat.le_trans g.stack (by change 8 ≤ 736;decide)
  · intro c hc'
    have hmem : c ∈ ([] : List String) := g.calls c hc'
    exact (List.not_mem_nil hmem).elim

theorem FindReceipt.safe (ha : Admitted e m a) (hc : Cache m a)
    {l : Log} (h : FindReceipt e a s t l) : Safe e a (obs s l) := by
  have g := h.guarantees
  refine liftSafety ha (findEnv e.layout s e.authority) _ h.child.sp
    (by change 8 ≤ 736;decide) ?_ (findAccess hc (area e)) ?_ ?_ ?_ ?_
  · exact fun _ hp => (findExtent ha).2 _ ((span_iff (findExtent ha).1).mp hp)
  · rw [findData (e := e) h.execution];exact g.reads
  · rw [findData (e := e) h.execution];exact g.writes
  · exact Nat.le_trans g.stack (by change 8 ≤ 736;decide)
  · intro c hc'
    have hmem : c ∈ ([] : List String) := g.calls c hc'
    exact (List.not_mem_nil hmem).elim

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
