import LanternProofs.GetBuilderWithdrawals
import LanternProofs.X86_64.GetBuilderWithdrawals.Logs

namespace Lantern.Proofs.X86_64.GetBuilderWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuilderWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

abbrev allowed (a : Args) (w : Bool) (q : Val) :=
  if w then Writable a q else Readable a q ∨ Writable a q
def Safe (e : Env) (a : Args) (x : DataAccess) :=
  ∀ q ∈ x.addresses, ¬stack e q → allowed a x.write q


abbrev Events := List (Cpu × Instr)
structure SafeLog (e : Env) (a : Args) (xs : Events) : Prop where
  access : ∀ w q, q ∈ dataBytes e w xs → allowed a w q
  low : ∀ x ∈ xs, shallow e x.1
  names : ∀ c ∈ calls e xs, c ∈ spec.callees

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
    (acc : accessList xs = ds) (ok : ∀ x ∈ ds, Safe e a x) (names : ∀ c ∈ calls e xs, c ∈ spec.callees) :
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

theorem readPerm (fit : Fits p n) (read : ∀ q, Within p n q → Readable a q) :
    Safe e a (rd p n) := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (within_of_add fit (List.mem_range.mp hj)))


theorem writePerm (fit : Fits p n) (dest : ∀ q, Within p n q → Writable a q) :
    Safe e a ⟨true,addr p,n⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact dest _ (within_of_add fit (List.mem_range.mp hj))


def All (e : Env) (a : Args) (ds : List DataAccess) := ∀ d ∈ ds, Safe e a d
theorem All.app {ds us : List DataAccess} (h : All e a ds) (g : All e a us) : All e a (ds++us) :=
  fun _ hx => (List.mem_append.mp hx).elim (h _) (g _)


theorem safeGate (_ha : admitted e m a) (he : Entry m a) : All e a (gateData e a) := by
  intro d hd
  simp only [gateData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (priorSpan he).fit (priorSpan he).rd
theorem safeQueue (_ha : admitted e m a) (he : Entry m a) : All e a (queueData e a) := by
  intro d hd
  simp only [queueData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (fieldSpan he 8 (.inr rfl)).fit (fieldSpan he 8 (.inr rfl)).rd
theorem safeTrim (_ha : admitted e m a) (_he : Entry m a) : All e a (trimData e a) := by
  intro d hd
  simp only [trimData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeCheck (_ha : admitted e m a) (he : Entry m a) : All e a (checkData e a) := by
  intro d hd
  simp only [checkData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (indexSpan he).fit (indexSpan he).rd
theorem safeStart (_ha : admitted e m a) (he : Entry m a) : All e a (startData e a) := by
  intro d hd
  simp only [startData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · exact readPerm (fieldSpan he 0 (.inl rfl)).fit (fieldSpan he 0 (.inl rfl)).rd
  · exact writePerm (outSpan he (off:=0) (by decide) (by decide)).fit (outSpan he (off:=0) (by decide) (by decide)).wr
  · exact writePerm (outSpan he (off:=8) (by decide) (by decide)).fit (outSpan he (off:=8) (by decide) (by decide)).wr
  · exact writePerm (outSpan he (off:=16) (by decide) (by decide)).fit (outSpan he (off:=16) (by decide) (by decide)).wr
  · exact writePerm (outSpan he (off:=24) (by decide) (by decide)).fit (outSpan he (off:=24) (by decide) (by decide)).wr
  · exact writePerm (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr
theorem safeTest (_ha : admitted e m a) (_he : Entry m a) : All e a (testData e a) := by
  intro d hd
  simp only [testData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safePair (_ha : admitted e m a) (he : Entry m a) (hi : idx < count a) : All e a (pairData e a idx) := by
  intro d hd
  simp only [pairData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact writePerm (destSpan he hi (off:=40) (by decide) (by decide)).fit (destSpan he hi (off:=40) (by decide) (by decide)).wr
  · exact readPerm (itemSpan he hi (n:=8) (off:=32) (by decide) (by decide)).fit (itemSpan he hi (n:=8) (off:=32) (by decide) (by decide)).rd
  · exact writePerm (destSpan he hi (off:=48) (by decide) (by decide)).fit (destSpan he hi (off:=48) (by decide) (by decide)).wr
theorem safeBytes (_ha : admitted e m a) (he : Entry m a) (hi : idx < count a) : All e a (bytesData e a idx) := by
  intro d hd
  simp only [bytesData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact readPerm (itemSpan he hi (n:=8) (off:=0) (by decide) (by decide)).fit (itemSpan he hi (n:=8) (off:=0) (by decide) (by decide)).rd
  · exact writePerm (destSpan he hi (off:=56) (by decide) (by decide)).fit (destSpan he hi (off:=56) (by decide) (by decide)).wr
  · exact readPerm (itemSpan he hi (n:=8) (off:=8) (by decide) (by decide)).fit (itemSpan he hi (n:=8) (off:=8) (by decide) (by decide)).rd
  · exact writePerm (destSpan he hi (off:=64) (by decide) (by decide)).fit (destSpan he hi (off:=64) (by decide) (by decide)).wr
  · exact readPerm (itemSpan he hi (n:=4) (off:=16) (by decide) (by decide)).fit (itemSpan he hi (n:=4) (off:=16) (by decide) (by decide)).rd
  · exact writePerm (destSpan he hi (off:=72) (by decide) (by decide)).fit (destSpan he hi (off:=72) (by decide) (by decide)).wr
  · exact readPerm (itemSpan he hi (n:=8) (off:=24) (by decide) (by decide)).fit (itemSpan he hi (n:=8) (off:=24) (by decide) (by decide)).rd
  · exact writePerm (destSpan he hi (off:=80) (by decide) (by decide)).fit (destSpan he hi (off:=80) (by decide) (by decide)).wr
theorem safeNext (_ha : admitted e m a) (_he : Entry m a) : All e a (nextData e a) := by
  intro d hd
  simp only [nextData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeDone (_ha : admitted e m a) (_he : Entry m a) : All e a (doneData e a) := by
  intro d hd
  simp only [doneData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeInvalid (_ha : admitted e m a) (_he : Entry m a) : All e a (invalidData e a) := by
  intro d hd
  simp only [invalidData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeOverflow (_ha : admitted e m a) (_he : Entry m a) : All e a (overflowData e a) := by
  intro d hd
  simp only [overflowData,List.mem_cons,List.not_mem_nil,or_false] at hd


theorem safeLoop (ha : admitted e m a) (he : Entry m a) (idx n : Nat)
    (bd : idx+n = count a) : All e a (loopData e a idx n) := by
  induction n generalizing idx with
  | zero =>
    rw [loopData]
    exact (safeTest ha he).app (safeDone ha he)
  | succ n ih =>
    have hi : idx < count a := by omega
    rw [loopData]
    apply (safeTest ha he).app
    apply (safePair ha he hi).app
    apply (safeBytes ha he hi).app
    exact (safeNext ha he).app (ih (idx+1) (by omega))

theorem safeRoute (ha : admitted e m a) (he : Entry m a) :
    All e a (routeData e a) := by
  have checked : All e a (checkedData e a) := by
    apply (safeCheck ha he).app
    split
    · exact safeOverflow ha he
    exact (safeStart ha he).app (safeLoop ha he 0 _ (Nat.zero_add _))
  apply (safeGate ha he).app
  split
  · exact safeInvalid ha he
  apply (safeQueue ha he).app
  split
  · exact checked
  exact (safeTrim ha he).app checked

end Lantern.Proofs.X86_64.GetBuilderWithdrawals
