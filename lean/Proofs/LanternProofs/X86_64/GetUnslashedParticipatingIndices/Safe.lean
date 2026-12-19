import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Logs

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetUnslashedParticipatingIndices
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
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


theorem safeRoom (_ha : admitted e m a) (he : Entry m a) : All e a (roomData e a) := by
  intro d hd
  simp only [roomData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (fieldSpan he (off:=8) (by decide) (by decide)).fit (fieldSpan he (off:=8) (by decide) (by decide)).rd
  · exact readPerm (roomSpan he).fit (roomSpan he).rd

theorem safeScratch (_ha : admitted e m a) (he : Entry m a) : All e a (scratchData e a) := by
  intro d hd
  simp only [scratchData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (scratchSpan he).fit (scratchSpan he).rd

theorem safeEpoch (_ha : admitted e m a) (he : Entry m a) : All e a (epochData e a) := by
  intro d hd
  simp only [epochData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact readPerm (bitSpan he).fit (bitSpan he).rd
  · exact readPerm (epochSpan he).fit (epochSpan he).rd
  · exact readPerm (slotSpan he).fit (slotSpan he).rd

theorem safeZero (_ha : admitted e m a) (_he : Entry m a) : All e a (zeroData e a) := by
  intro d hd
  simp only [zeroData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safePrevious (_ha : admitted e m a) (_he : Entry m a) : All e a (previousData e a) := by
  intro d hd
  simp only [previousData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safePrev (_ha : admitted e m a) (he : Entry m a) : All e a (prevData e a) := by
  intro d hd
  simp only [prevData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (flagsSpan he (off:=0) (by decide) (by decide)).fit (flagsSpan he (off:=0) (by decide) (by decide)).rd

theorem safeCur (_ha : admitted e m a) (he : Entry m a) : All e a (curData e a) := by
  intro d hd
  simp only [curData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (flagsSpan he (off:=16) (by decide) (by decide)).fit (flagsSpan he (off:=16) (by decide) (by decide)).rd

theorem safeInit (_ha : admitted e m a) (he : Entry m a) (room : extent a ≤ a.room) : All e a (initData e a) := by
  intro d hd
  simp only [initData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (fieldSpan he (off:=0) (by decide) (by decide)).fit (fieldSpan he (off:=0) (by decide) (by decide)).rd
  · exact writePerm (outSpan he room (off:=8) (by decide)).fit (outSpan he room (off:=8) (by decide)).wr

theorem safeBeginScan (_ha : admitted e m a) (_he : Entry m a) : All e a (beginscanData e a) := by
  intro d hd
  simp only [beginscanData,List.mem_cons,List.not_mem_nil,or_false] at hd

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

theorem safeEmit (_ha : admitted e m a) (he : Entry m a) (room : extent a ≤ a.room) (hj : j < a.validators) : All e a (emitData e a j) := by
  intro d hd
  simp only [emitData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (destSpan he room hj).fit (destSpan he room hj).wr

theorem safeBump (_ha : admitted e m a) (_he : Entry m a) : All e a (bumpData e a) := by
  intro d hd
  simp only [bumpData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeNext (_ha : admitted e m a) (_he : Entry m a) : All e a (nextData e a) := by
  intro d hd
  simp only [nextData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeFinish (_ha : admitted e m a) (he : Entry m a) (room : extent a ≤ a.room) : All e a (finishData e a) := by
  intro d hd
  simp only [finishData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (outSpan he room (off:=16) (by decide)).fit (outSpan he room (off:=16) (by decide)).wr

theorem safeDone (_ha : admitted e m a) (_he : Entry m a) : All e a (doneData e a) := by
  intro d hd
  simp only [doneData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeShort (_ha : admitted e m a) (_he : Entry m a) : All e a (shortData e a) := by
  intro d hd
  simp only [shortData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeInvalid (_ha : admitted e m a) (_he : Entry m a) : All e a (invalidData e a) := by
  intro d hd
  simp only [invalidData,List.mem_cons,List.not_mem_nil,or_false] at hd


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted a x) :
    All e a (blockData e a x) := by
  cases x with
  | room => exact safeRoom ha he
  | scratch => exact safeScratch ha he
  | epoch => exact safeEpoch ha he
  | zero => exact safeZero ha he
  | previous => exact safePrevious ha he
  | prev => exact safePrev ha he
  | cur => exact safeCur ha he
  | init => exact safeInit ha he ok
  | beginScan => exact safeBeginScan ha he
  | test => exact safeTest ha he
  | activation idx => exact safeActivation ha he ok
  | exitCheck idx => exact safeExitCheck ha he ok
  | slashed idx => exact safeSlashed ha he ok
  | flag idx => exact safeFlag ha he ok
  | emit j => exact safeEmit ha he ok.1 ok.2
  | bump => exact safeBump ha he
  | next => exact safeNext ha he
  | finish => exact safeFinish ha he ok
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

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices
