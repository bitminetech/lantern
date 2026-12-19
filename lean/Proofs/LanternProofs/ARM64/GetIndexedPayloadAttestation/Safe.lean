import LanternProofs.PayloadIndexSchedule
import LanternProofs.ARM64.GetIndexedPayloadAttestation.Logs

namespace Lantern.Proofs.ARM64.GetIndexedPayloadAttestation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.GetIndexedPayloadAttestation
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}
abbrev allowed (a : Args) (w : Bool) (q : Reference.Address) :=
  if w then Writable a q else Readable a q ∨ Writable a q

structure Safe (e : Env) (a : Args) (l : List Event) : Prop where
  access : ∀ w q, q ∈ dataBytes e w l → allowed a w q
  low : ∀ x ∈ l, (e.state.sp-x.low).toNat ≤ 0
  names : ∀ c ∈ calls e l, c ∈ ([] : List String)

variable {l r : List Event}

theorem callsApp (e : Env) (x y : List Event) : calls e (x++y) = calls e x ++ calls e y :=
  List.filterMap_append

theorem Safe.join (h : Safe e a l) (k : Safe e a r) : Safe e a (l++r) := by
  constructor
  · intro w q hq
    rw [ForkDataRoot.bytesAppend,List.mem_append] at hq
    exact hq.elim (h.access w q) (k.access w q)
  · exact fun x hx => (List.mem_append.mp hx).elim (h.low x) (k.low x)
  · intro c hc
    rw [callsApp,List.mem_append] at hc
    exact hc.elim (h.names c) (k.names c)

def Permitted (e : Env) (a : Args) (x : DataAccess) :=
  ∀ q ∈ x.addresses, ¬stack e q → allowed a x.write q

theorem localSafe (_ha : admitted e m a)
    (whereSP : ∀ x ∈ l, x.low = e.state.sp)
    (rw : ∀ x ∈ l.flatMap Event.accesses, Permitted e a x)
    (names : ∀ c ∈ calls e l, c ∈ ([] : List String)) : Safe e a l := by
  refine ⟨?_,?_,names⟩
  · intro w q hq
    obtain ⟨raw,filt⟩ := List.mem_filter.mp hq
    have ns : ¬stack e q := by intro sk;simp [sk] at filt
    obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp raw
    obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
    rw [← beq_iff_eq.mp hw]
    exact rw x hx q inside ns
  · intro x hx
    rw [whereSP x hx,BitVec.sub_self];decide

theorem readPerm (fit : Fits p n) (read : ∀ q, Within p n q → Readable a q) :
    Permitted e a ⟨false,addr p,n⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj)))



theorem writePerm (fit : Fits p n) (dest : ∀ q, Within p n q → Writable a q) :
    Permitted e a ⟨true,addr p,n⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact dest _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj))



theorem safeRoom (ha : admitted e m a) (he : Entry m a) : Safe e a (roomLog e a) := by
  apply localSafe ha
  · simp [roomLog,ev,rd,wr]
  · intro d hd
    simp only [roomLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (headerSpan he).fit (headerSpan he).rd
  · simp [roomLog,ev,rd,wr,calls]

theorem safeFork (ha : admitted e m a) (he : Entry m a) : Safe e a (forkLog e a) := by
  apply localSafe ha
  · simp [forkLog,ev,rd,wr]
  · intro d hd
    simp only [forkLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact readPerm (payloadSpan he (i:=4) (by decide)).fit (payloadSpan he (i:=4) (by decide)).rd
    · exact readPerm (currentSpan he).fit (currentSpan he).rd
    · exact readPerm (forkSpan he).fit (forkSpan he).rd
  · simp [forkLog,ev,rd,wr,calls]

theorem safeWindow (ha : admitted e m a) (_he : Entry m a) : Safe e a (windowLog e a) := by
  apply localSafe ha
  · simp [windowLog,ev,rd,wr]
  · intro d hd
    simp only [windowLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [windowLog,ev,rd,wr,calls]

theorem safeSetup (ha : admitted e m a) (_he : Entry m a) : Safe e a (setupLog e a) := by
  apply localSafe ha
  · simp [setupLog,ev,rd,wr]
  · intro d hd
    simp only [setupLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [setupLog,ev,rd,wr,calls]

theorem safeLoad (ha : admitted e m a) (he : Entry m a) (hj : j < groups a.preset) : Safe e a (loadLog e a j) := by
  apply localSafe ha
  · simp [loadLog,ev,rd,wr]
  · intro d hd
    simp only [loadLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (maskSpan he hj).fit (maskSpan he hj).rd
  · simp [loadLog,ev,rd,wr,calls]

theorem safeTest (ha : admitted e m a) (_he : Entry m a) : Safe e a (testLog e a j k) := by
  apply localSafe ha
  · simp [testLog,ev,rd,wr]
  · intro d hd
    simp only [testLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [testLog,ev,rd,wr,calls]

theorem safeAppend (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) (hj : j < groups a.preset) (hk : k < bits a.preset) (yes : chosen a (pos a j k) = true) : Safe e a (appendLog e a j k) := by
  apply localSafe ha
  · simp [appendLog,ev,rd,wr]
  · intro d hd
    simp only [appendLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (seatSpan he hit (posLt hj hk)).fit (seatSpan he hit (posLt hj hk)).rd
    · exact writePerm (cellSpan he en hit (posLt hj hk) yes).fit (cellSpan he en hit (posLt hj hk) yes).wr
  · simp [appendLog,ev,rd,wr,calls]

theorem safeNext (ha : admitted e m a) (_he : Entry m a) : Safe e a (nextLog e a j k) := by
  apply localSafe ha
  · simp [nextLog,ev,rd,wr]
  · intro d hd
    simp only [nextLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [nextLog,ev,rd,wr,calls]

theorem safeBump (ha : admitted e m a) (_he : Entry m a) : Safe e a (bumpLog e a j) := by
  apply localSafe ha
  · simp [bumpLog,ev,rd,wr]
  · intro d hd
    simp only [bumpLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [bumpLog,ev,rd,wr,calls]

theorem safeHeader (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) : Safe e a (headerLog e a) := by
  apply localSafe ha
  · simp [headerLog,ev,rd,wr]
  · intro d hd
    simp only [headerLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (fixedSpan he en hit (off:=8) (by decide)).fit (fixedSpan he en hit (off:=8) (by decide)).wr
  · simp [headerLog,ev,rd,wr,calls]

theorem safeLength (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) : Safe e a (lengthLog e a) := by
  apply localSafe ha
  · simp [lengthLog,ev,rd,wr]
  · intro d hd
    simp only [lengthLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (fixedSpan he en hit (off:=16) (by decide)).fit (fixedSpan he en hit (off:=16) (by decide)).wr
  · simp [lengthLog,ev,rd,wr,calls]

theorem safeFirst (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) (hi : idx < 6) : Safe e a (firstLog e a idx) := by
  apply localSafe ha
  · simp [firstLog,ev,rd,wr]
  · intro d hd
    simp only [firstLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact readPerm (payloadSpan he (i:=(3 * idx)) (by omega)).fit (payloadSpan he (i:=(3 * idx)) (by omega)).rd
    · exact readPerm (payloadSpan he (i:=(3 * idx+1)) (by omega)).fit (payloadSpan he (i:=(3 * idx+1)) (by omega)).rd
    · exact readPerm (payloadSpan he (i:=(3 * idx+2)) (by omega)).fit (payloadSpan he (i:=(3 * idx+2)) (by omega)).rd
    · exact writePerm (destSpan he en hit (i:=(3 * idx)) (by omega)).fit (destSpan he en hit (i:=(3 * idx)) (by omega)).wr
  · simp [firstLog,ev,rd,wr,calls]

theorem safeSecond (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) (hi : idx < 6) : Safe e a (secondLog e a idx) := by
  apply localSafe ha
  · simp [secondLog,ev,rd,wr]
  · intro d hd
    simp only [secondLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (destSpan he en hit (i:=(3 * idx+1)) (by omega)).fit (destSpan he en hit (i:=(3 * idx+1)) (by omega)).wr
  · simp [secondLog,ev,rd,wr,calls]

theorem safeThird (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a) (hi : idx < 6) : Safe e a (thirdLog e a idx) := by
  apply localSafe ha
  · simp [thirdLog,ev,rd,wr]
  · intro d hd
    simp only [thirdLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (destSpan he en hit (i:=(3 * idx+2)) (by omega)).fit (destSpan he en hit (i:=(3 * idx+2)) (by omega)).wr
  · simp [thirdLog,ev,rd,wr,calls]

theorem safeRotate (ha : admitted e m a) (_he : Entry m a) : Safe e a (rotateLog e a idx) := by
  apply localSafe ha
  · simp [rotateLog,ev,rd,wr]
  · intro d hd
    simp only [rotateLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [rotateLog,ev,rd,wr,calls]

theorem safeTail (ha : admitted e m a) (_he : Entry m a) : Safe e a (tailLog e a) := by
  apply localSafe ha
  · simp [tailLog,ev,rd,wr]
  · intro d hd
    simp only [tailLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [tailLog,ev,rd,wr,calls]

theorem safeShort (ha : admitted e m a) (_he : Entry m a) : Safe e a (shortLog e a) := by
  apply localSafe ha
  · simp [shortLog,ev,rd,wr]
  · intro d hd
    simp only [shortLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [shortLog,ev,rd,wr,calls]

theorem safeInvalid (ha : admitted e m a) (_he : Entry m a) : Safe e a (invalidLog e a) := by
  apply localSafe ha
  · simp [invalidLog,ev,rd,wr]
  · intro d hd
    simp only [invalidLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [invalidLog,ev,rd,wr,calls]


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted a x) :
    Safe e a (blockLog e a x) := by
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
    Safe e a (eventsLog e a path) := by
  induction path with
  | nil => apply localSafe ha <;> simp [eventsLog,calls]
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).join (ih rest)

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
