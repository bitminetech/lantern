import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Logs

namespace Lantern.Proofs.X86_64.ProcessPendingConsolidations

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessPendingConsolidations
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
variable {j : Nat}

variable {path : Tape}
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


theorem safeInit (_ha : admitted e m a) (he : Entry m a) : All e a (initData e a) := by
  intro d hd
  simp only [initData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact readPerm (slotSpan he).fit (slotSpan he).rd
  · exact readPerm (queueSpan he (off:=0) (by decide)).fit (queueSpan he (off:=0) (by decide)).rd
  · exact readPerm (queueSpan he (off:=8) (by decide)).fit (queueSpan he (off:=8) (by decide)).rd

theorem safeTest (_ha : admitted e m a) (_he : Entry m a) : All e a (testData e a) := by
  intro d hd
  simp only [testData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeSlashed (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : All e a (slashedData e a idx) := by
  intro d hd
  simp only [slashedData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact readPerm (ticketSpan he hi (off:=0) (by decide)).fit (ticketSpan he hi (off:=0) (by decide)).rd
  · exact readPerm (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).rd
  · exact readPerm (itemSpan he hi (off:=88) (n:=1) (by decide)).fit (itemSpan he hi (off:=88) (n:=1) (by decide)).rd

theorem safeFuture (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : All e a (futureData e a idx) := by
  intro d hd
  simp only [futureData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (itemAligned he hi (off:=120) (by decide) (by decide)).fit (itemAligned he hi (off:=120) (by decide) (by decide)).rd

theorem safeAlias (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : All e a (aliasData e a idx) := by
  intro d hd
  simp only [aliasData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (ticketSpan he hi (off:=8) (by decide)).fit (ticketSpan he hi (off:=8) (by decide)).rd

theorem safeAmount (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : All e a (amountData e a idx) := by
  intro d hd
  simp only [amountData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact readPerm (itemAligned he hi (off:=80) (by decide) (by decide)).fit (itemAligned he hi (off:=80) (by decide) (by decide)).rd
  · exact readPerm (fieldSpan he (off:=16) (by decide)).fit (fieldSpan he (off:=16) (by decide)).rd
  · exact readPerm (cellSpan he (he.indices idx hi).1).fit (cellSpan he (he.indices idx hi).1).rd

theorem safeLower (_ha : admitted e m a) (_he : Entry m a) : All e a (lowerData e a) := by
  intro d hd
  simp only [lowerData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeAdd (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : All e a (addData e a idx) := by
  intro d hd
  simp only [addData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (cellSpan he (he.indices idx hi).2).fit (cellSpan he (he.indices idx hi).2).rd

theorem safeCredit (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : All e a (creditData e a idx) := by
  intro d hd
  simp only [creditData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (cellSpan he (he.indices idx hi).2).fit (cellSpan he (he.indices idx hi).2).wr

theorem safeReload (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : All e a (reloadData e a idx) := by
  intro d hd
  simp only [reloadData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (cellSpan he (he.indices idx hi).1).fit (cellSpan he (he.indices idx hi).1).rd

theorem safeDebit (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : All e a (debitData e a idx) := by
  intro d hd
  simp only [debitData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (cellSpan he (he.indices idx hi).1).fit (cellSpan he (he.indices idx hi).1).wr

theorem safeNext (_ha : admitted e m a) (_he : Entry m a) : All e a (nextData e a) := by
  intro d hd
  simp only [nextData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeFinish (_ha : admitted e m a) (he : Entry m a) : All e a (finishData e a) := by
  intro d hd
  simp only [finishData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (queueSpan he (off:=8) (by decide)).fit (queueSpan he (off:=8) (by decide)).rd

theorem safeCount (_ha : admitted e m a) (he : Entry m a) : All e a (countData e a) := by
  intro d hd
  simp only [countData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (countSpan he).fit (countSpan he).wr

theorem safeCompact (_ha : admitted e m a) (he : Entry m a) : All e a (compactData e a) := by
  intro d hd
  simp only [compactData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (queueSpan he (off:=0) (by decide)).fit (queueSpan he (off:=0) (by decide)).rd

theorem safeCopyTest (_ha : admitted e m a) (_he : Entry m a) : All e a (copytestData e a) := by
  intro d hd
  simp only [copytestData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeReadSource (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : All e a (readsourceData e a idx) := by
  intro d hd
  simp only [readsourceData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (ticketSpan he hi (off:=0) (by decide)).fit (ticketSpan he hi (off:=0) (by decide)).rd

theorem safePutSource (_ha : admitted e m a) (he : Entry m a) (hj : j < a.count) : All e a (putsourceData e a j) := by
  intro d hd
  simp only [putsourceData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (copySpan he hj (off:=0) (by decide)).fit (copySpan he hj (off:=0) (by decide)).wr

theorem safeReadTarget (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : All e a (readtargetData e a idx) := by
  intro d hd
  simp only [readtargetData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (ticketSpan he hi (off:=8) (by decide)).fit (ticketSpan he hi (off:=8) (by decide)).rd

theorem safePutTarget (_ha : admitted e m a) (he : Entry m a) (hj : j < a.count) : All e a (puttargetData e a j) := by
  intro d hd
  simp only [puttargetData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (copySpan he hj (off:=8) (by decide)).fit (copySpan he hj (off:=8) (by decide)).wr

theorem safeBump (_ha : admitted e m a) (_he : Entry m a) : All e a (bumpData e a) := by
  intro d hd
  simp only [bumpData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeDone (_ha : admitted e m a) (he : Entry m a) : All e a (doneData e a) := by
  intro d hd
  simp only [doneData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (outSpan he).fit (outSpan he).wr

theorem safeInvalid (_ha : admitted e m a) (he : Entry m a) : All e a (invalidData e a) := by
  intro d hd
  simp only [invalidData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (outSpan he).fit (outSpan he).wr


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted a x) :
    All e a (blockData e a x) := by
  cases x with
  | init => exact safeInit ha he
  | test => exact safeTest ha he
  | slashed idx => exact safeSlashed ha he ok
  | future idx => exact safeFuture ha he ok
  | «alias» idx => exact safeAlias ha he ok
  | amount idx => exact safeAmount ha he ok
  | lower => exact safeLower ha he
  | add idx => exact safeAdd ha he ok
  | credit idx => exact safeCredit ha he ok
  | reload idx => exact safeReload ha he ok
  | debit idx => exact safeDebit ha he ok
  | next => exact safeNext ha he
  | finish => exact safeFinish ha he
  | count => exact safeCount ha he
  | compact => exact safeCompact ha he
  | copyTest => exact safeCopyTest ha he
  | readSource idx => exact safeReadSource ha he ok
  | putSource j => exact safePutSource ha he ok
  | readTarget idx => exact safeReadTarget ha he ok
  | putTarget j => exact safePutTarget ha he ok
  | bump => exact safeBump ha he
  | done => exact safeDone ha he
  | invalid => exact safeInvalid ha he

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (ok : Allowed a path) :
    All e a (eventsData e a path) := by
  induction path with
  | nil => intro d hd;cases hd
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).app (ih rest)

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
