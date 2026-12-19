import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Logs

namespace Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderPendingPayments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}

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


theorem safeRoom (_ha : admitted e m a) (he : Entry m a) : All e a (roomData e a) := by
  intro d hd
  simp only [roomData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact readPerm (headerSpan he (off:=0) (by decide)).fit (headerSpan he (off:=0) (by decide)).rd
  · exact readPerm (headerSpan he (off:=8) (by decide)).fit (headerSpan he (off:=8) (by decide)).rd
  · exact readPerm (headerSpan he (off:=16) (by decide)).fit (headerSpan he (off:=16) (by decide)).rd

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

theorem safeScale (_ha : admitted e m a) (_he : Entry m a) : All e a (scaleData e a) := by
  intro d hd
  simp only [scaleData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeDivide (_ha : admitted e m a) (_he : Entry m a) : All e a (divideData e a) := by
  intro d hd
  simp only [divideData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeWindow (_ha : admitted e m a) (_he : Entry m a) : All e a (windowData e a) := by
  intro d hd
  simp only [windowData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeWeight (_ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : All e a (weightData e a idx) := by
  intro d hd
  simp only [weightData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (paySpan he (i:=7 * idx) (by omega)).fit (paySpan he (i:=7 * idx) (by omega)).rd

theorem safeTake0 (_ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : All e a (take0Data e a idx) := by
  intro d hd
  simp only [take0Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (paySpan he (i:=7 * idx+1+0) (by omega)).fit (paySpan he (i:=7 * idx+1+0) (by omega)).rd

theorem safePut0 (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hk : k < slots a) : All e a (put0Data e a k) := by
  intro d hd
  simp only [put0Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (dstSpan he en hk (j:=0) (by decide)).fit (dstSpan he en hk (j:=0) (by decide)).wr

theorem safeTake1 (_ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : All e a (take1Data e a idx) := by
  intro d hd
  simp only [take1Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (paySpan he (i:=7 * idx+1+1) (by omega)).fit (paySpan he (i:=7 * idx+1+1) (by omega)).rd

theorem safePut1 (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hk : k < slots a) : All e a (put1Data e a k) := by
  intro d hd
  simp only [put1Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (dstSpan he en hk (j:=1) (by decide)).fit (dstSpan he en hk (j:=1) (by decide)).wr

theorem safeTake2 (_ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : All e a (take2Data e a idx) := by
  intro d hd
  simp only [take2Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (paySpan he (i:=7 * idx+1+2) (by omega)).fit (paySpan he (i:=7 * idx+1+2) (by omega)).rd

theorem safePut2 (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hk : k < slots a) : All e a (put2Data e a k) := by
  intro d hd
  simp only [put2Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (dstSpan he en hk (j:=2) (by decide)).fit (dstSpan he en hk (j:=2) (by decide)).wr

theorem safeTake3 (_ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : All e a (take3Data e a idx) := by
  intro d hd
  simp only [take3Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (paySpan he (i:=7 * idx+1+3) (by omega)).fit (paySpan he (i:=7 * idx+1+3) (by omega)).rd

theorem safePut3 (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hk : k < slots a) : All e a (put3Data e a k) := by
  intro d hd
  simp only [put3Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (dstSpan he en hk (j:=3) (by decide)).fit (dstSpan he en hk (j:=3) (by decide)).wr

theorem safeTake4 (_ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : All e a (take4Data e a idx) := by
  intro d hd
  simp only [take4Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (paySpan he (i:=7 * idx+1+4) (by omega)).fit (paySpan he (i:=7 * idx+1+4) (by omega)).rd

theorem safePut4 (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hk : k < slots a) : All e a (put4Data e a k) := by
  intro d hd
  simp only [put4Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (dstSpan he en hk (j:=4) (by decide)).fit (dstSpan he en hk (j:=4) (by decide)).wr

theorem safeAdvance (_ha : admitted e m a) (_he : Entry m a) : All e a (advanceData e a) := by
  intro d hd
  simp only [advanceData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeBump (_ha : admitted e m a) (_he : Entry m a) : All e a (bumpData e a) := by
  intro d hd
  simp only [bumpData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeCount (_ha : admitted e m a) (he : Entry m a) (_en : sufficient a) : All e a (countData e a) := by
  intro d hd
  simp only [countData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (countSpan he).fit (countSpan he).wr

theorem safePrepare (_ha : admitted e m a) (_he : Entry m a) : All e a (prepareData e a) := by
  intro d hd
  simp only [prepareData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeRead (_ha : admitted e m a) (he : Entry m a) (hi : idx < 7*slots a) : All e a (readData e a idx) := by
  intro d hd
  simp only [readData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (paySpan he (i:=(7*slots a + idx)) (by omega)).fit (paySpan he (i:=(7*slots a + idx)) (by omega)).rd

theorem safeWrite (_ha : admitted e m a) (he : Entry m a) (hi : idx < 7*slots a) : All e a (writeData e a idx) := by
  intro d hd
  simp only [writeData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (paySpan he (i:=idx) (by omega)).fit (paySpan he (i:=idx) (by omega)).wr

theorem safeClear (_ha : admitted e m a) (he : Entry m a) (hi : idx < 7*slots a) : All e a (clearData e a idx) := by
  intro d hd
  simp only [clearData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (paySpan he (i:=(7*slots a + idx)) (by omega)).fit (paySpan he (i:=(7*slots a + idx)) (by omega)).wr

theorem safeRotate (_ha : admitted e m a) (_he : Entry m a) : All e a (rotateData e a) := by
  intro d hd
  simp only [rotateData,List.mem_cons,List.not_mem_nil,or_false] at hd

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


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted a x) :
    All e a (blockData e a x) := by
  cases x with
  | room => exact safeRoom ha he
  | scratch => exact safeScratch ha he
  | «init» => exact safeInit ha he
  | test => exact safeTest ha he
  | activation idx => exact safeActivation ha he ok
  | «exit» idx => exact safeExit ha he ok
  | «sum» idx => exact safeSum ha he ok
  | «next» => exact safeNext ha he
  | «floor» => exact safeFloor ha he
  | «raise» => exact safeRaise ha he
  | scale => exact safeScale ha he
  | divide => exact safeDivide ha he
  | window => exact safeWindow ha he
  | weight idx => exact safeWeight ha he ok
  | take0 idx => exact safeTake0 ha he ok
  | put0 k => exact safePut0 ha he ok.1 ok.2
  | take1 idx => exact safeTake1 ha he ok
  | put1 k => exact safePut1 ha he ok.1 ok.2
  | take2 idx => exact safeTake2 ha he ok
  | put2 k => exact safePut2 ha he ok.1 ok.2
  | take3 idx => exact safeTake3 ha he ok
  | put3 k => exact safePut3 ha he ok.1 ok.2
  | take4 idx => exact safeTake4 ha he ok
  | put4 k => exact safePut4 ha he ok.1 ok.2
  | advance => exact safeAdvance ha he
  | bump => exact safeBump ha he
  | «count» => exact safeCount ha he ok
  | «prepare» => exact safePrepare ha he
  | «read» idx => exact safeRead ha he ok
  | «write» idx => exact safeWrite ha he ok
  | «clear» idx => exact safeClear ha he ok
  | «rotate» => exact safeRotate ha he
  | done => exact safeDone ha he
  | invalid => exact safeInvalid ha he
  | short => exact safeShort ha he
  | «commit» => exact safeCommit ha he

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (ok : Allowed a path) :
    All e a (eventsData e a path) := by
  induction path with
  | nil => intro d hd;cases hd
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).app (ih rest)

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
