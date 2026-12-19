import LanternProofs.StoreResizeSchedule
import LanternProofs.X86_64.StoreCopy.Logs

namespace Lantern.Proofs.X86_64.StoreCopy

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.StoreCopy
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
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


theorem safeBlocks (_ha : admitted e m a) (he : Entry m a) : All e a (blocksData e a) := by
  intro d hd
  simp only [blocksData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact readPerm ((roomSpan he).1).fit ((roomSpan he).1).rd
  · exact readPerm ((roomSpan he).2).fit ((roomSpan he).2).rd
  · exact readPerm (storeSpan he (off:=272) (by decide) (by decide)).fit (storeSpan he (off:=272) (by decide) (by decide)).rd

theorem safeCount (_ha : admitted e m a) (he : Entry m a) : All e a (countData e a) := by
  intro d hd
  simp only [countData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (storeSpan he (off:=288) (by decide) (by decide)).fit (storeSpan he (off:=288) (by decide) (by decide)).rd

theorem safeMultiply (_ha : admitted e m a) (_he : Entry m a) : All e a (multiplyData e a) := by
  intro d hd
  simp only [multiplyData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeOffset (_ha : admitted e m a) (_he : Entry m a) : All e a (offsetData e a) := by
  intro d hd
  simp only [offsetData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeHeader (_ha : admitted e m a) (he : Entry m a) : All e a (headerData e a) := by
  intro d hd
  simp only [headerData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (headerSpan he).fit (headerSpan he).rd

theorem safeCapacity (_ha : admitted e m a) (_he : Entry m a) : All e a (capacityData e a) := by
  intro d hd
  simp only [capacityData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeSetup (_ha : admitted e m a) (_he : Entry m a) : All e a (setupData e a) := by
  intro d hd
  simp only [setupData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeFixFirst (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) : All e a (fixfirstData e a) := by
  intro d hd
  simp only [fixfirstData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (outSpan he en (off:=264) (by decide) (by decide) (by decide)).fit (outSpan he en (off:=264) (by decide) (by decide) (by decide)).wr

theorem safeFixSecond (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) : All e a (fixsecondData e a) := by
  intro d hd
  simp only [fixsecondData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (outSpan he en (off:=280) (by decide) (by decide) (by decide)).fit (outSpan he en (off:=280) (by decide) (by decide) (by decide)).wr

theorem safeFixThird (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) : All e a (fixthirdData e a) := by
  intro d hd
  simp only [fixthirdData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (outSpan he en (off:=288) (by decide) (by decide) (by decide)).fit (outSpan he en (off:=288) (by decide) (by decide) (by decide)).wr

theorem safeNodeSetup (_ha : admitted e m a) (he : Entry m a) : All e a (nodesetupData e a) := by
  intro d hd
  simp only [nodesetupData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (storeSpan he (off:=264) (by decide) (by decide)).fit (storeSpan he (off:=264) (by decide) (by decide)).rd
  · exact readPerm (storeSpan he (off:=272) (by decide) (by decide)).fit (storeSpan he (off:=272) (by decide) (by decide)).rd

theorem safeVoteSetup (_ha : admitted e m a) (he : Entry m a) : All e a (votesetupData e a) := by
  intro d hd
  simp only [votesetupData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (storeSpan he (off:=280) (by decide) (by decide)).fit (storeSpan he (off:=280) (by decide) (by decide)).rd
  · exact readPerm (storeSpan he (off:=288) (by decide) (by decide)).fit (storeSpan he (off:=288) (by decide) (by decide)).rd

theorem safeCheck (_ha : admitted e m a) (_he : Entry m a) : All e a (checkData e a) := by
  intro d hd
  simp only [checkData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeInit (_ha : admitted e m a) (_he : Entry m a) : All e a (initData e a) := by
  intro d hd
  simp only [initData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeBlank0 (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hi : idx < a.validators) : All e a (blank0Data e a idx) := by
  intro d hd
  simp only [blank0Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (cellSpan he en hi (off:=0) (by decide) (by decide)).fit (cellSpan he en hi (off:=0) (by decide) (by decide)).wr

theorem safeBlank1 (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hi : idx < a.validators) : All e a (blank1Data e a idx) := by
  intro d hd
  simp only [blank1Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (cellSpan he en hi (off:=8) (by decide) (by decide)).fit (cellSpan he en hi (off:=8) (by decide) (by decide)).wr

theorem safeBlank2 (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hi : idx < a.validators) : All e a (blank2Data e a idx) := by
  intro d hd
  simp only [blank2Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (cellSpan he en hi (off:=16) (by decide) (by decide)).fit (cellSpan he en hi (off:=16) (by decide) (by decide)).wr

theorem safeBlank3 (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hi : idx < a.validators) : All e a (blank3Data e a idx) := by
  intro d hd
  simp only [blank3Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (cellSpan he en hi (off:=24) (by decide) (by decide)).fit (cellSpan he en hi (off:=24) (by decide) (by decide)).wr

theorem safeNext (_ha : admitted e m a) (_he : Entry m a) : All e a (nextData e a idx) := by
  intro d hd
  simp only [nextData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeGood (_ha : admitted e m a) (_he : Entry m a) : All e a (goodData e a) := by
  intro d hd
  simp only [goodData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeBad (_ha : admitted e m a) (_he : Entry m a) : All e a (badData e a) := by
  intro d hd
  simp only [badData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeGate (_ha : admitted e m a) (_he : Entry m a) (site : Site) : All e a (gateData e a site) := by
  intro d hd
  simp only [gateData,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeBulk (_ha : admitted e m a) (he : Entry m a) (site : Site) (idx : Nat) (ok : permitted 1 a (.bulk site idx)) : All e a (bulkData e a site idx) := by
  have v := validRegion he ok.1 site
  have hi : idx+1 ≤ (region a site).len := ok.2
  intro d hd
  simp only [bulkData,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (v.source he (i:=idx) (n:=1) (by omega)).1 (v.source he (i:=idx) (n:=1) (by omega)).2
  · exact writePerm (v.destRange he (i:=idx) (n:=1) (by omega)).1 (v.destRange he (i:=idx) (n:=1) (by omega)).2

theorem safeTail (_ha : admitted e m a) (_he : Entry m a) (site : Site) : All e a (tailData e a site) := by
  intro d hd
  simp only [tailData,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeWord (_ha : admitted e m a) (_he : Entry m a) (site : Site) (idx : Nat) : All e a (wordData e a site idx) := by
  intro d hd
  simp only [wordData,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted 1 a x) :
    All e a (blockData e a x) := by
  cases x with
  | «blocks» => exact safeBlocks ha he
  | «count» => exact safeCount ha he
  | «multiply» => exact safeMultiply ha he
  | «offset» => exact safeOffset ha he
  | «header» => exact safeHeader ha he
  | «capacity» => exact safeCapacity ha he
  | «setup» => exact safeSetup ha he
  | «fixfirst» => exact safeFixFirst ha he ok
  | «fixsecond» => exact safeFixSecond ha he ok
  | «fixthird» => exact safeFixThird ha he ok
  | «nodesetup» => exact safeNodeSetup ha he
  | «votesetup» => exact safeVoteSetup ha he
  | «check» => exact safeCheck ha he
  | «init» => exact safeInit ha he
  | «blank0» idx => exact safeBlank0 (idx:=idx) ha he ok.1 ok.2
  | «blank1» idx => exact safeBlank1 (idx:=idx) ha he ok.1 ok.2
  | «blank2» idx => exact safeBlank2 (idx:=idx) ha he ok.1 ok.2
  | «blank3» idx => exact safeBlank3 (idx:=idx) ha he ok.1 ok.2
  | «next» idx => exact safeNext (idx:=idx) ha he
  | «good» => exact safeGood ha he
  | «bad» => exact safeBad ha he
  | «gate» site => exact safeGate ha he site
  | «bulk» site idx => exact safeBulk ha he site idx ok
  | «tail» site => exact safeTail ha he site
  | «word» site idx => exact safeWord ha he site idx

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (ok : Allowed 1 a path) :
    All e a (eventsData e a path) := by
  induction path with
  | nil => intro d hd;cases hd
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).app (ih rest)

end Lantern.Proofs.X86_64.StoreCopy
