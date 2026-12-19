import LanternProofs.PayloadIndexSchedule
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Logs

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetIndexedPayloadAttestation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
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
  rcases hd with rfl
  · exact readPerm (headerSpan he).fit (headerSpan he).rd

theorem safeFork (_ha : admitted e m a) (he : Entry m a) : All e a (forkData e a) := by
  intro d hd
  simp only [forkData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact readPerm (payloadSpan he (i:=4) (by decide)).fit (payloadSpan he (i:=4) (by decide)).rd
  · exact readPerm (currentSpan he).fit (currentSpan he).rd
  · exact readPerm (forkSpan he).fit (forkSpan he).rd

theorem safeWindow (_ha : admitted e m a) (_he : Entry m a) : All e a (windowData e a) := by
  intro d hd
  simp only [windowData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeSetup (_ha : admitted e m a) (_he : Entry m a) : All e a (setupData e a) := by
  intro d hd
  simp only [setupData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeLoad (_ha : admitted e m a) (he : Entry m a) (hj : j < groups a.preset) : All e a (loadData e a j) := by
  intro d hd
  simp only [loadData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (maskSpan he hj).fit (maskSpan he hj).rd

theorem safeTest (_ha : admitted e m a) (_he : Entry m a) : All e a (testData e a j k) := by
  intro d hd
  simp only [testData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeAppend (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) (hj : j < groups a.preset) (hk : k < bits a.preset) (yes : chosen a (pos a j k) = true) : All e a (appendData e a j k) := by
  intro d hd
  simp only [appendData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (seatSpan he hit (posLt hj hk)).fit (seatSpan he hit (posLt hj hk)).rd
  · exact writePerm (cellSpan he en hit (posLt hj hk) yes).fit (cellSpan he en hit (posLt hj hk) yes).wr

theorem safeNext (_ha : admitted e m a) (_he : Entry m a) : All e a (nextData e a j k) := by
  intro d hd
  simp only [nextData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeBump (_ha : admitted e m a) (_he : Entry m a) : All e a (bumpData e a j) := by
  intro d hd
  simp only [bumpData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeHeader (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) : All e a (headerData e a) := by
  intro d hd
  simp only [headerData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (fixedSpan he en hit (off:=8) (by decide)).fit (fixedSpan he en hit (off:=8) (by decide)).wr

theorem safeLength (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) : All e a (lengthData e a) := by
  intro d hd
  simp only [lengthData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (fixedSpan he en hit (off:=16) (by decide)).fit (fixedSpan he en hit (off:=16) (by decide)).wr

theorem safeFirst (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) (hi : idx < 6) : All e a (firstData e a idx) := by
  intro d hd
  simp only [firstData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact readPerm (payloadSpan he (i:=(3 * idx)) (by omega)).fit (payloadSpan he (i:=(3 * idx)) (by omega)).rd
  · exact readPerm (payloadSpan he (i:=(3 * idx+1)) (by omega)).fit (payloadSpan he (i:=(3 * idx+1)) (by omega)).rd
  · exact readPerm (payloadSpan he (i:=(3 * idx+2)) (by omega)).fit (payloadSpan he (i:=(3 * idx+2)) (by omega)).rd
  · exact writePerm (destSpan he en hit (i:=(3 * idx)) (by omega)).fit (destSpan he en hit (i:=(3 * idx)) (by omega)).wr

theorem safeSecond (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) (hi : idx < 6) : All e a (secondData e a idx) := by
  intro d hd
  simp only [secondData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (destSpan he en hit (i:=(3 * idx+1)) (by omega)).fit (destSpan he en hit (i:=(3 * idx+1)) (by omega)).wr

theorem safeThird (_ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) (hi : idx < 6) : All e a (thirdData e a idx) := by
  intro d hd
  simp only [thirdData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (destSpan he en hit (i:=(3 * idx+2)) (by omega)).fit (destSpan he en hit (i:=(3 * idx+2)) (by omega)).wr

theorem safeRotate (_ha : admitted e m a) (_he : Entry m a) : All e a (rotateData e a idx) := by
  intro d hd
  simp only [rotateData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeTail (_ha : admitted e m a) (_he : Entry m a) : All e a (tailData e a) := by
  intro d hd
  simp only [tailData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeShort (_ha : admitted e m a) (_he : Entry m a) : All e a (shortData e a) := by
  intro d hd
  simp only [shortData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeInvalid (_ha : admitted e m a) (_he : Entry m a) : All e a (invalidData e a) := by
  intro d hd
  simp only [invalidData,List.mem_cons,List.not_mem_nil,or_false] at hd


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted a x) :
    All e a (blockData e a x) := by
  cases x with
  | «room» => exact safeRoom ha he
  | «fork» => exact safeFork ha he
  | «window» => exact safeWindow ha he
  | «setup» => exact safeSetup ha he
  | «load» j => exact safeLoad (j:=j) ha he ok
  | «test» j k => exact safeTest (j:=j) (k:=k) ha he
  | «append» j k => exact safeAppend (j:=j) (k:=k) ha he ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2
  | «next» j k => exact safeNext (j:=j) (k:=k) ha he
  | «bump» j => exact safeBump (j:=j) ha he
  | «header» => exact safeHeader ha he ok.1 ok.2
  | «length» => exact safeLength ha he ok.1 ok.2
  | «first» idx => exact safeFirst (idx:=idx) ha he ok.1 ok.2.1 ok.2.2
  | «second» idx => exact safeSecond (idx:=idx) ha he ok.1 ok.2.1 ok.2.2
  | «third» idx => exact safeThird (idx:=idx) ha he ok.1 ok.2.1 ok.2.2
  | «rotate» idx => exact safeRotate (idx:=idx) ha he
  | «tail» => exact safeTail ha he
  | «short» => exact safeShort ha he
  | «invalid» => exact safeInvalid ha he

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (ok : Allowed a path) :
    All e a (eventsData e a path) := by
  induction path with
  | nil => intro d hd;cases hd
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).app (ih rest)

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
