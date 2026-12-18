import LanternProofs.ARM64.ShuffledIndex.Exit

namespace Lantern.ARM64.ShuffledIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)


def shortGuard (e : Env) (a : Args) := initial e a ++ [ev e 10,ev e 11]
def longGuard (e : Env) (a : Args) := shortGuard e a ++ [ev e 12,ev e 13,ev e 14]
def ending (e : Env) (a : Args) := [ev e 21,ev e 22] ++ outputLog e a
def trace (e : Env) (a : Args) (x n : Nat) (v : Seed) (l : List Event) : Prop :=
  if x < n then
    if n ≤ 2^40 then
      ∃ tail, History e v n x (rounds a.preset) tail ∧
        l = (longGuard e a ++ seedCopy e a) ++ tail ++ ending e a
    else l = longGuard e a ++ closing true e
  else l = shortGuard e a ++ closing true e

theorem execute (he : Entry m a) (ha : admitted e m a) :
    ∃ f l, Walk e e.state f l ∧ Completed e m a f ∧
      trace e a (u64At m a.index) (u64At m a.count) (seedAt m a.seed) l := by
  obtain ⟨s,h,seed,w⟩ := beginWalk he ha
  obtain ⟨u,hu,first,src⟩ := firstCheck ha h
  have w1 : Segment e e.state u (shortGuard e a) := w.join first
  by_cases lt : u64At m a.index < u64At m a.count
  · rw [ite_eq_left lt] at hu
    obtain ⟨v,hv,second,src'⟩ := secondCheck ha hu rfl lt
    have w2 : Segment e e.state v (longGuard e a) := w1.join second
    by_cases small : u64At m a.count ≤ 2^40
    · rw [ite_eq_left small] at hv
      have ok : Accepted m a := ⟨lt,small⟩
      obtain ⟨z,hz,path⟩ := toRound he ha hv (src'.trans (src.trans seed))
      obtain ⟨t,l,ht,body,hist⟩ := repeatRounds ha ok hz (Nat.le_refl _)
      obtain ⟨out,hout,last⟩ := testRounds ha ht (Nat.le_refl _)
      rw [ite_eq_right (Nat.lt_irrefl _)] at hout
      obtain ⟨f,fin,post⟩ := publish he ha hout.toBase ok
      refine ⟨f,_,((w2.join path).join body) (last fin),post,?_⟩
      rw [trace,ite_eq_left lt,ite_eq_left small]
      exact ⟨l,hist,rfl⟩
    · rw [ite_eq_right small] at hv
      obtain ⟨f,fin,post⟩ := reject he ha hv (fun ok => small ok.2)
      refine ⟨f,_,w2 fin,post,?_⟩
      rw [trace,ite_eq_left lt,ite_eq_right small]
  · rw [ite_eq_right lt] at hu
    obtain ⟨f,fin,post⟩ := reject he ha hu (fun ok => lt ok.1)
    refine ⟨f,_,w1 fin,post,?_⟩
    rw [trace,ite_eq_right lt]

end Lantern.ARM64.ShuffledIndex
