import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.X86_64.ProcessInactivityUpdates.Logs

namespace Lantern.Proofs.X86_64.ProcessInactivityUpdates

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessInactivityUpdates
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)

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
  rcases hd with rfl|rfl
  · exact readPerm (fieldSpan he (off:=8) (by decide)).fit (fieldSpan he (off:=8) (by decide)).rd
  · exact readPerm (scratchSpan he).fit (scratchSpan he).rd

theorem safeGenesis (_ha : admitted e m a) (he : Entry m a) : All e a (genesisData e a) := by
  intro d hd
  simp only [genesisData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (slotSpan he).fit (slotSpan he).rd

theorem safeFinal (_ha : admitted e m a) (he : Entry m a) : All e a (finalData e a) := by
  intro d hd
  simp only [finalData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (flagsSpan he (off:=120) (by decide)).fit (flagsSpan he (off:=120) (by decide)).rd

theorem safeInvalidTime (_ha : admitted e m a) (_he : Entry m a) : All e a (invalidtimeData e a) := by
  intro d hd
  simp only [invalidtimeData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeDelay (_ha : admitted e m a) (_he : Entry m a) : All e a (delayData e a) := by
  intro d hd
  simp only [delayData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeRate (_ha : admitted e m a) (he : Entry m a) : All e a (rateData e a) := by
  intro d hd
  simp only [rateData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (configSpan he (off:=200) (by decide)).fit (configSpan he (off:=200) (by decide)).rd

theorem safeInit (_ha : admitted e m a) (he : Entry m a) : All e a (initData e a) := by
  intro d hd
  simp only [initData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact readPerm (flagsSpan he (off:=0) (by decide)).fit (flagsSpan he (off:=0) (by decide)).rd
  · exact readPerm (flagsSpan he (off:=160) (by decide)).fit (flagsSpan he (off:=160) (by decide)).rd
  · exact readPerm (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).rd

theorem safeTest (_ha : admitted e m a) (_he : Entry m a) : All e a (testData e a) := by
  intro d hd
  simp only [testData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeActivation (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (activationData e a idx) := by
  intro d hd
  simp only [activationData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (itemAligned he hi (off:=104) (by decide) (by decide)).fit (itemAligned he hi (off:=104) (by decide) (by decide)).rd

theorem safeExitCheck (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (exitcheckData e a idx) := by
  intro d hd
  simp only [exitcheckData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (itemAligned he hi (off:=112) (by decide) (by decide)).fit (itemAligned he hi (off:=112) (by decide) (by decide)).rd

theorem safeSlashed (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (slashedData e a idx) := by
  intro d hd
  simp only [slashedData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (itemSpan he hi (off:=88) (n:=1) (by decide)).fit (itemSpan he hi (off:=88) (n:=1) (by decide)).rd

theorem safeFlag (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (flagData e a idx) := by
  intro d hd
  simp only [flagData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (flagSpan he hi).fit (flagSpan he hi).rd

theorem safeHit (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (hitData e a idx) := by
  intro d hd
  simp only [hitData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (destSpan he hi).fit (destSpan he hi).rd

theorem safeDec (_ha : admitted e m a) (_he : Entry m a) : All e a (decData e a) := by
  intro d hd
  simp only [decData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeInactive (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (inactiveData e a idx) := by
  intro d hd
  simp only [inactiveData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (itemSpan he hi (off:=88) (n:=1) (by decide)).fit (itemSpan he hi (off:=88) (n:=1) (by decide)).rd

theorem safeWithdraw (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (withdrawData e a idx) := by
  intro d hd
  simp only [withdrawData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (itemAligned he hi (off:=120) (by decide) (by decide)).fit (itemAligned he hi (off:=120) (by decide) (by decide)).rd

theorem safeMiss (_ha : admitted e m a) (_he : Entry m a) : All e a (missData e a) := by
  intro d hd
  simp only [missData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeAdd (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (addData e a idx) := by
  intro d hd
  simp only [addData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (destSpan he hi).fit (destSpan he hi).rd
  · exact readPerm (configSpan he (off:=192) (by decide)).fit (configSpan he (off:=192) (by decide)).rd

theorem safeAdvance (_ha : admitted e m a) (_he : Entry m a) : All e a (advanceData e a) := by
  intro d hd
  simp only [advanceData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeCheckHit (_ha : admitted e m a) (_he : Entry m a) : All e a (checkhitData e a) := by
  intro d hd
  simp only [checkhitData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeRecover (_ha : admitted e m a) (_he : Entry m a) : All e a (recoverData e a) := by
  intro d hd
  simp only [recoverData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeClamp (_ha : admitted e m a) (_he : Entry m a) : All e a (clampData e a) := by
  intro d hd
  simp only [clampData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeSub (_ha : admitted e m a) (_he : Entry m a) : All e a (subData e a) := by
  intro d hd
  simp only [subData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeStore (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (storeData e a idx) := by
  intro d hd
  simp only [storeData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (destSpan he hi).fit (destSpan he hi).wr

theorem safeNext (_ha : admitted e m a) (_he : Entry m a) : All e a (nextData e a) := by
  intro d hd
  simp only [nextData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeDone (_ha : admitted e m a) (he : Entry m a) : All e a (doneData e a) := by
  intro d hd
  simp only [doneData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (outSpan he).fit (outSpan he).wr

theorem safeShort (_ha : admitted e m a) (_he : Entry m a) : All e a (shortData e a) := by
  intro d hd
  simp only [shortData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeInvalid (_ha : admitted e m a) (he : Entry m a) : All e a (invalidData e a) := by
  intro d hd
  simp only [invalidData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (outSpan he).fit (outSpan he).wr


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted a x) :
    All e a (blockData e a x) := by
  cases x with
  | room => exact safeRoom ha he
  | genesis => exact safeGenesis ha he
  | final => exact safeFinal ha he
  | invalidTime => exact safeInvalidTime ha he
  | delay => exact safeDelay ha he
  | rate => exact safeRate ha he
  | init => exact safeInit ha he
  | test => exact safeTest ha he
  | activation idx => exact safeActivation ha he ok
  | exitCheck idx => exact safeExitCheck ha he ok
  | slashed idx => exact safeSlashed ha he ok
  | flag idx => exact safeFlag ha he ok
  | hit idx => exact safeHit ha he ok
  | dec => exact safeDec ha he
  | inactive idx => exact safeInactive ha he ok
  | withdraw idx => exact safeWithdraw ha he ok
  | miss => exact safeMiss ha he
  | add idx => exact safeAdd ha he ok
  | advance => exact safeAdvance ha he
  | checkHit => exact safeCheckHit ha he
  | recover => exact safeRecover ha he
  | clamp => exact safeClamp ha he
  | sub => exact safeSub ha he
  | store idx => exact safeStore ha he ok
  | next => exact safeNext ha he
  | done => exact safeDone ha he
  | short => exact safeShort ha he
  | invalid => exact safeInvalid ha he

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (ok : Allowed a path) :
    All e a (eventsData e a path) := by
  induction path with
  | nil => intro d hd;cases hd
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).app (ih rest)

end Lantern.Proofs.X86_64.ProcessInactivityUpdates
