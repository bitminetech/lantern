import LanternProofs.SlashingPenaltySchedule
import LanternProofs.X86_64.ProcessSlashings.Logs

namespace Lantern.Proofs.X86_64.ProcessSlashings

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessSlashings
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}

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


theorem safeScratch (_ha : admitted e m a) (he : Entry m a) : All e a (scratchData e a) := by
  intro d hd
  simp only [scratchData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (fieldSpan he (off:=8) (by decide)).fit (fieldSpan he (off:=8) (by decide)).rd
  · exact readPerm (scratchSpan he).fit (scratchSpan he).rd

theorem safeInit (_ha : admitted e m a) (he : Entry m a) : All e a (initData e a) := by
  intro d hd
  simp only [initData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).rd
  · exact readPerm (slotSpan he).fit (slotSpan he).rd

theorem safeTest (_ha : admitted e m a) (_he : Entry m a) : All e a (testData e a) := by
  intro d hd
  simp only [testData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeActivation (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (activationData e a idx) := by
  intro d hd
  simp only [activationData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (itemSpan he hi (off:=104) (by decide) (by decide)).fit (itemSpan he hi (off:=104) (by decide) (by decide)).rd

theorem safeExit (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (exitData e a idx) := by
  intro d hd
  simp only [exitData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (itemSpan he hi (off:=112) (by decide) (by decide)).fit (itemSpan he hi (off:=112) (by decide) (by decide)).rd

theorem safeSum (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (sumData e a idx) := by
  intro d hd
  simp only [sumData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (itemSpan he hi (off:=80) (by decide) (by decide)).fit (itemSpan he hi (off:=80) (by decide) (by decide)).rd

theorem safeNext (_ha : admitted e m a) (_he : Entry m a) : All e a (nextData e a) := by
  intro d hd
  simp only [nextData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeFloor (_ha : admitted e m a) (_he : Entry m a) : All e a (floorData e a) := by
  intro d hd
  simp only [floorData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeRaise (_ha : admitted e m a) (_he : Entry m a) : All e a (raiseData e a) := by
  intro d hd
  simp only [raiseData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeSetup (_ha : admitted e m a) (_he : Entry m a) : All e a (setupData e a) := by
  intro d hd
  simp only [setupData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeRecent (_ha : admitted e m a) (he : Entry m a) (hi : idx+4 ≤ window a.preset) : All e a (recentData e a idx) := by
  intro d hd
  simp only [recentData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (slashSpan he (i:=idx) (by omega)).fit (slashSpan he (i:=idx) (by omega)).rd

theorem safeBump (_ha : admitted e m a) (_he : Entry m a) : All e a (bumpData e a) := by
  intro d hd
  simp only [bumpData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeMultiply (_ha : admitted e m a) (_he : Entry m a) : All e a (multiplyData e a) := by
  intro d hd
  simp only [multiplyData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeCap (_ha : admitted e m a) (_he : Entry m a) : All e a (capData e a) := by
  intro d hd
  simp only [capData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeLimit (_ha : admitted e m a) (_he : Entry m a) : All e a (limitData e a) := by
  intro d hd
  simp only [limitData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeFork (_ha : admitted e m a) (_he : Entry m a) : All e a (forkData e a) := by
  intro d hd
  simp only [forkData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeRate (_ha : admitted e m a) (_he : Entry m a) : All e a (rateData e a) := by
  intro d hd
  simp only [rateData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeEnter (_ha : admitted e m a) (he : Entry m a) : All e a (enterData e a) := by
  intro d hd
  simp only [enterData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact readPerm (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).rd
  · exact readPerm (fieldSpan he (off:=8) (by decide)).fit (fieldSpan he (off:=8) (by decide)).rd
  · exact readPerm (fieldSpan he (off:=16) (by decide)).fit (fieldSpan he (off:=16) (by decide)).rd
  · exact readPerm (slotSpan he).fit (slotSpan he).rd

theorem safeScan (_ha : admitted e m a) (_he : Entry m a) : All e a (scanData e a) := by
  intro d hd
  simp only [scanData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeFlag (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (flagData e a idx) := by
  intro d hd
  simp only [flagData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (itemSpan he hi (off:=88) (by decide) (by decide)).fit (itemSpan he hi (off:=88) (by decide) (by decide)).rd

theorem safeDue (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (dueData e a idx) := by
  intro d hd
  simp only [dueData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (itemSpan he hi (off:=120) (by decide) (by decide)).fit (itemSpan he hi (off:=120) (by decide) (by decide)).rd

theorem safeProduct (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (productData e a idx) := by
  intro d hd
  simp only [productData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (itemSpan he hi (off:=80) (by decide) (by decide)).fit (itemSpan he hi (off:=80) (by decide) (by decide)).rd

theorem safeForked (_ha : admitted e m a) (_he : Entry m a) : All e a (forkedData e a) := by
  intro d hd
  simp only [forkedData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeOlder (_ha : admitted e m a) (_he : Entry m a) : All e a (olderData e a) := by
  intro d hd
  simp only [olderData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeExtra (_ha : admitted e m a) (_he : Entry m a) : All e a (extraData e a) := by
  intro d hd
  simp only [extraData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeBalance (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (balanceData e a idx) := by
  intro d hd
  simp only [balanceData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (cellSpan he hi).fit (cellSpan he hi).rd

theorem safeClip (_ha : admitted e m a) (_he : Entry m a) : All e a (clipData e a) := by
  intro d hd
  simp only [clipData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeWrite (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (writeData e a idx) := by
  intro d hd
  simp only [writeData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (cellSpan he hi).fit (cellSpan he hi).wr

theorem safeAdvance (_ha : admitted e m a) (_he : Entry m a) : All e a (advanceData e a) := by
  intro d hd
  simp only [advanceData,List.mem_cons,List.not_mem_nil,or_false] at hd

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

theorem safeShort (_ha : admitted e m a) (_he : Entry m a) : All e a (shortData e a) := by
  intro d hd
  simp only [shortData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeCommit (_ha : admitted e m a) (_he : Entry m a) : All e a (commitData e a) := by
  intro d hd
  simp only [commitData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeStoreSum (_ha : admitted e m a) (_he : Entry m a) : All e a (storesumData e a) := by
  intro d hd
  simp only [storesumData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeBump0 (_ha : admitted e m a) (_he : Entry m a) : All e a (bump0Data e a) := by
  intro d hd
  simp only [bump0Data,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeRecent1 (_ha : admitted e m a) (he : Entry m a) (hi : idx+4 ≤ window a.preset) : All e a (recent1Data e a idx) := by
  intro d hd
  simp only [recent1Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (slashSpan he (i:=(idx+1)) (by omega)).fit (slashSpan he (i:=(idx+1)) (by omega)).rd

theorem safeRecent2 (_ha : admitted e m a) (he : Entry m a) (hi : idx+4 ≤ window a.preset) : All e a (recent2Data e a idx) := by
  intro d hd
  simp only [recent2Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (slashSpan he (i:=(idx+2)) (by omega)).fit (slashSpan he (i:=(idx+2)) (by omega)).rd

theorem safeRecent3 (_ha : admitted e m a) (he : Entry m a) (hi : idx+4 ≤ window a.preset) : All e a (recent3Data e a idx) := by
  intro d hd
  simp only [recent3Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (slashSpan he (i:=(idx+3)) (by omega)).fit (slashSpan he (i:=(idx+3)) (by omega)).rd


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted a x) :
    All e a (blockData e a x) := by
  cases x with
  | scratch => exact safeScratch ha he
  | «init» => exact safeInit ha he
  | test => exact safeTest ha he
  | activation idx => exact safeActivation ha he ok
  | «exit» idx => exact safeExit ha he ok
  | «sum» idx => exact safeSum ha he ok
  | «next» => exact safeNext ha he
  | «floor» => exact safeFloor ha he
  | «raise» => exact safeRaise ha he
  | «setup» => exact safeSetup ha he
  | «recent» idx => exact safeRecent ha he ok
  | «bump» => exact safeBump ha he
  | «multiply» => exact safeMultiply ha he
  | «cap» => exact safeCap ha he
  | «limit» => exact safeLimit ha he
  | «fork» => exact safeFork ha he
  | «rate» => exact safeRate ha he
  | «enter» => exact safeEnter ha he
  | «scan» => exact safeScan ha he
  | «flag» idx => exact safeFlag ha he ok
  | «due» idx => exact safeDue ha he ok
  | «product» idx => exact safeProduct ha he ok
  | «forked» => exact safeForked ha he
  | «older» => exact safeOlder ha he
  | «extra» => exact safeExtra ha he
  | «balance» idx => exact safeBalance ha he ok
  | «clip» => exact safeClip ha he
  | «write» idx => exact safeWrite ha he ok
  | «advance» => exact safeAdvance ha he
  | done => exact safeDone ha he
  | invalid => exact safeInvalid ha he
  | short => exact safeShort ha he
  | «commit» => exact safeCommit ha he
  | «storeSum» => exact safeStoreSum ha he
  | «bump0» => exact safeBump0 ha he
  | «recent1» idx => exact safeRecent1 ha he ok
  | «recent2» idx => exact safeRecent2 ha he ok
  | «recent3» idx => exact safeRecent3 ha he ok

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (ok : Allowed a path) :
    All e a (eventsData e a path) := by
  induction path with
  | nil => intro d hd;cases hd
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).app (ih rest)

end Lantern.Proofs.X86_64.ProcessSlashings
