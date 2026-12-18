import LanternProofs.X86_64.ConsolidationUpdate.Exit

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

abbrev allowed (a : Args) (w : Bool) (q : Val) :=
  if w then writable .consolidation a q else readable a q ∨ writable .consolidation a q
def Safe (e : Env) (a : Args) (x : DataAccess) :=
  ∀ q ∈ x.addresses, ¬stack e q → allowed a x.write q


abbrev Events := List (Cpu × Instr)
structure SafeLog (e : Env) (a : Args) (xs : Events) : Prop where
  access : ∀ w q, q ∈ dataBytes e w xs → allowed a w q
  low : ∀ x ∈ xs, shallow e x.1
  names : ∀ c ∈ calls e xs, c ∈ (spec .consolidation).callees

variable {xs ys : Events} {l : Log}

theorem SafeLog.join (h : SafeLog e a xs) (k : SafeLog e a ys) : SafeLog e a (xs++ys) := by
  constructor
  · intro w q hq
    rw [dataBytes_append,List.mem_append] at hq
    exact hq.elim (h.access w q) (k.access w q)
  · exact fun x hx => (List.mem_append.mp hx).elim (h.low x) (k.low x)
  · intro c hc
    rw [calls_append,List.mem_append] at hc
    exact hc.elim (h.names c) (k.names c)

theorem localSafeLog {ds : List DataAccess} (low : ∀ x ∈ xs, shallow e x.1)
    (acc : accessList xs = ds) (ok : ∀ x ∈ ds, Safe e a x) (names : ∀ c ∈ calls e xs, c ∈ (spec .consolidation).callees) :
    SafeLog e a xs := by
  refine ⟨?_,low,names⟩
  intro w q hq
  obtain ⟨raw,filt⟩ := List.mem_filter.mp hq
  have ns : ¬stack e q := by intro sk;simp [sk] at filt
  obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp raw
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  exact ok x (acc ▸ hx) q inside ns

theorem Segment.good {ds : List DataAccess} (h : Segment e s t l ds) (ok : ∀ x ∈ ds, Safe e a x) :
    SafeLog e a (obs s l) := by
  apply localSafeLog h.sp h.accesses ok
  rw [h.silent];simp

theorem sk (ha : admitted e m a) (w : Bool) (i : Nat) (hi : i+8 ≤ 72) :
    Safe e a ⟨w,addr (low e+i),8⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have z := within_of_add (lowFit ha hi) (List.mem_range.mp hj)
  have small := room ha
  apply False.elim
  apply ns
  rw [stackWithin ha]
  change Within _ 280 (addr (low e+i) + BitVec.ofNat 64 j)
  unfold Within low at *
  omega

theorem readPerm (fit : Fits p 8) (read : ∀ q, Within p 8 q → readable a q) :
    Safe e a (rd p 8) := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (within_of_add fit (List.mem_range.mp hj)))


theorem Call.good (ha : admitted e m a) (h : Call e m a s) : SafeLog e a (obs e.cpu (before e a)) := by
  apply localSafeLog h.bound h.accesses
  · intro x hx
    simp only [prepData,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact sk ha true 8 (by decide)
    · exact sk ha true 16 (by decide)
    · exact sk ha true 24 (by decide)
    · exact sk ha true 32 (by decide)
    · exact sk ha true 0 (by decide)
  · rw [h.calls]
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    unfold label
    split <;> exact .head _

theorem returnSafe (ha : admitted e m a) : Safe e a ⟨false,e.cpu.regs.get .rsp,8⟩ := by
  have top : e.cpu.regs.get .rsp = addr (low e+64) := by rw [lowAddr ha];exact (BitVec.ofNat_add _ _).symm
  rw [top];exact sk ha false 64 (by decide)


theorem writePerm (fit : Fits p 8) (dest : ∀ q, Within p 8 q → writable .consolidation a q) :
    Safe e a ⟨true,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact dest _ (within_of_add fit (List.mem_range.mp hj))


def All (e : Env) (a : Args) (ds : List DataAccess) := ∀ d ∈ ds, Safe e a d
theorem All.app {ds us : List DataAccess} (h : All e a ds) (g : All e a us) : All e a (ds++us) :=
  fun _ hx => (List.mem_append.mp hx).elim (h _) (g _)

theorem readSafe (ha : admitted e m a) (he : Entry .consolidation m a) : All e a (readData e a) := by
  have hf := stateFit he
  have hs := slotInside he
  have hq := queueFit he
  unfold Fits at hf hq
  intro d hd
  simp only [readData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sk ha false 8 (by decide)
  · exact sk ha false 16 (by decide)
  · exact readPerm he.amountFit fun _ h => .inr (.inr (.inr h))
  · exact sk ha false 40 (by decide)
  · exact readPerm (by unfold Fits;omega) (fun _ => slotRead he)
  · exact readPerm (by unfold Fits;omega) (fun _ h => .inl (queueIn he (by unfold Within at *;omega)))
  · exact readPerm (by unfold Fits;omega) (fun _ h => .inl (queueIn he (by unfold Within at *;omega)))

theorem okSafe (ha : admitted e m a) (he : Entry .consolidation m a) : All e a (okData e a) := by
  have hq := queueFit he
  unfold Fits at hq
  intro d hd
  simp only [okData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl
  · exact sk ha false 24 (by decide)
  · exact writePerm (by unfold Fits;omega) (fun _ h => .inl (by unfold Within at *;omega))
  · exact writePerm (by unfold Fits;omega) (fun _ h => .inl (by unfold Within at *;omega))
  · exact writePerm (outFit he) (fun _ h => .inr (.inl h))
  · exact writePerm he.verdictFit (fun _ h => .inr (.inr h))

theorem badSafe (he : Entry .consolidation m a) : All e a (badData a) := by
  intro d hd
  obtain rfl := List.mem_singleton.mp hd
  exact writePerm he.verdictFit (fun _ h => .inr (.inr h))

end Lantern.Proofs.X86_64.ConsolidationUpdate
