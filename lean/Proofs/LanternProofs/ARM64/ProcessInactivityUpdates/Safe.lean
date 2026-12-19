import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Logs

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)

variable {path : Tape}
abbrev allowed (a : Args) (w : Bool) (q : Reference.Address) :=
  if w then Writable a q else Readable a q ∨ Writable a q

structure Safe (e : Env) (a : Args) (l : List Event) : Prop where
  access : ∀ w q, q ∈ dataBytes e w l → allowed a w q
  low : ∀ x ∈ l, (e.state.sp-x.low).toNat ≤ 0
  names : ∀ c ∈ calls e l, c ∈ spec.callees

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
    (names : ∀ c ∈ calls e l, c ∈ spec.callees) : Safe e a l := by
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
    rcases hd with rfl|rfl
    · exact readPerm (fieldSpan he (off:=8) (by decide)).fit (fieldSpan he (off:=8) (by decide)).rd
    · exact readPerm (scratchSpan he).fit (scratchSpan he).rd
  · simp [roomLog,ev,rd,wr,calls]

theorem safeGenesis (ha : admitted e m a) (he : Entry m a) : Safe e a (genesisLog e a) := by
  apply localSafe ha
  · simp [genesisLog,ev,rd,wr]
  · intro d hd
    simp only [genesisLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (slotSpan he).fit (slotSpan he).rd
  · simp [genesisLog,ev,rd,wr,calls]

theorem safeFinal (ha : admitted e m a) (he : Entry m a) : Safe e a (finalLog e a) := by
  apply localSafe ha
  · simp [finalLog,ev,rd,wr]
  · intro d hd
    simp only [finalLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (flagsSpan he (off:=120) (by decide)).fit (flagsSpan he (off:=120) (by decide)).rd
  · simp [finalLog,ev,rd,wr,calls]

theorem safeInvalidTime (ha : admitted e m a) (_he : Entry m a) : Safe e a (invalidtimeLog e a) := by
  apply localSafe ha
  · simp [invalidtimeLog,ev,rd,wr]
  · intro d hd
    simp only [invalidtimeLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [invalidtimeLog,ev,rd,wr,calls]

theorem safeDelay (ha : admitted e m a) (_he : Entry m a) : Safe e a (delayLog e a) := by
  apply localSafe ha
  · simp [delayLog,ev,rd,wr]
  · intro d hd
    simp only [delayLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [delayLog,ev,rd,wr,calls]

theorem safeRate (ha : admitted e m a) (he : Entry m a) : Safe e a (rateLog e a) := by
  apply localSafe ha
  · simp [rateLog,ev,rd,wr]
  · intro d hd
    simp only [rateLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (configSpan he (off:=200) (by decide)).fit (configSpan he (off:=200) (by decide)).rd
  · simp [rateLog,ev,rd,wr,calls]

theorem safeInit (ha : admitted e m a) (he : Entry m a) : Safe e a (initLog e a) := by
  apply localSafe ha
  · simp [initLog,ev,rd,wr]
  · intro d hd
    simp only [initLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact readPerm (flagsSpan he (off:=0) (by decide)).fit (flagsSpan he (off:=0) (by decide)).rd
    · exact readPerm (flagsSpan he (off:=160) (by decide)).fit (flagsSpan he (off:=160) (by decide)).rd
    · exact readPerm (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).rd
  · simp [initLog,ev,rd,wr,calls]

theorem safeTest (ha : admitted e m a) (_he : Entry m a) : Safe e a (testLog e a) := by
  apply localSafe ha
  · simp [testLog,ev,rd,wr]
  · intro d hd
    simp only [testLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [testLog,ev,rd,wr,calls]

theorem safeActivation (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (activationLog e a idx) := by
  apply localSafe ha
  · simp [activationLog,ev,rd,wr]
  · intro d hd
    simp only [activationLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemAligned he hi (off:=104) (by decide) (by decide)).fit (itemAligned he hi (off:=104) (by decide) (by decide)).rd
  · simp [activationLog,ev,rd,wr,calls]

theorem safeExitCheck (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (exitcheckLog e a idx) := by
  apply localSafe ha
  · simp [exitcheckLog,ev,rd,wr]
  · intro d hd
    simp only [exitcheckLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemAligned he hi (off:=112) (by decide) (by decide)).fit (itemAligned he hi (off:=112) (by decide) (by decide)).rd
  · simp [exitcheckLog,ev,rd,wr,calls]

theorem safeSlashed (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (slashedLog e a idx) := by
  apply localSafe ha
  · simp [slashedLog,ev,rd,wr]
  · intro d hd
    simp only [slashedLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=88) (n:=1) (by decide)).fit (itemSpan he hi (off:=88) (n:=1) (by decide)).rd
  · simp [slashedLog,ev,rd,wr,calls]

theorem safeFlag (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (flagLog e a idx) := by
  apply localSafe ha
  · simp [flagLog,ev,rd,wr]
  · intro d hd
    simp only [flagLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (flagSpan he hi).fit (flagSpan he hi).rd
  · simp [flagLog,ev,rd,wr,calls]

theorem safeHit (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (hitLog e a idx) := by
  apply localSafe ha
  · simp [hitLog,ev,rd,wr]
  · intro d hd
    simp only [hitLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (destSpan he hi).fit (destSpan he hi).rd
  · simp [hitLog,ev,rd,wr,calls]

theorem safeDec (ha : admitted e m a) (_he : Entry m a) : Safe e a (decLog e a) := by
  apply localSafe ha
  · simp [decLog,ev,rd,wr]
  · intro d hd
    simp only [decLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [decLog,ev,rd,wr,calls]

theorem safeInactive (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (inactiveLog e a idx) := by
  apply localSafe ha
  · simp [inactiveLog,ev,rd,wr]
  · intro d hd
    simp only [inactiveLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=88) (n:=1) (by decide)).fit (itemSpan he hi (off:=88) (n:=1) (by decide)).rd
  · simp [inactiveLog,ev,rd,wr,calls]

theorem safeWithdraw (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (withdrawLog e a idx) := by
  apply localSafe ha
  · simp [withdrawLog,ev,rd,wr]
  · intro d hd
    simp only [withdrawLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemAligned he hi (off:=120) (by decide) (by decide)).fit (itemAligned he hi (off:=120) (by decide) (by decide)).rd
  · simp [withdrawLog,ev,rd,wr,calls]

theorem safeMiss (ha : admitted e m a) (_he : Entry m a) : Safe e a (missLog e a) := by
  apply localSafe ha
  · simp [missLog,ev,rd,wr]
  · intro d hd
    simp only [missLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [missLog,ev,rd,wr,calls]

theorem safeAdd (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (addLog e a idx) := by
  apply localSafe ha
  · simp [addLog,ev,rd,wr]
  · intro d hd
    simp only [addLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (destSpan he hi).fit (destSpan he hi).rd
    · exact readPerm (configSpan he (off:=192) (by decide)).fit (configSpan he (off:=192) (by decide)).rd
  · simp [addLog,ev,rd,wr,calls]

theorem safeAdvance (ha : admitted e m a) (_he : Entry m a) : Safe e a (advanceLog e a) := by
  apply localSafe ha
  · simp [advanceLog,ev,rd,wr]
  · intro d hd
    simp only [advanceLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [advanceLog,ev,rd,wr,calls]

theorem safeCheckHit (ha : admitted e m a) (_he : Entry m a) : Safe e a (checkhitLog e a) := by
  apply localSafe ha
  · simp [checkhitLog,ev,rd,wr]
  · intro d hd
    simp only [checkhitLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [checkhitLog,ev,rd,wr,calls]

theorem safeRecover (ha : admitted e m a) (_he : Entry m a) : Safe e a (recoverLog e a) := by
  apply localSafe ha
  · simp [recoverLog,ev,rd,wr]
  · intro d hd
    simp only [recoverLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [recoverLog,ev,rd,wr,calls]

theorem safeClamp (ha : admitted e m a) (_he : Entry m a) : Safe e a (clampLog e a) := by
  apply localSafe ha
  · simp [clampLog,ev,rd,wr]
  · intro d hd
    simp only [clampLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [clampLog,ev,rd,wr,calls]

theorem safeSub (ha : admitted e m a) (_he : Entry m a) : Safe e a (subLog e a) := by
  apply localSafe ha
  · simp [subLog,ev,rd,wr]
  · intro d hd
    simp only [subLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [subLog,ev,rd,wr,calls]

theorem safeStore (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (storeLog e a idx) := by
  apply localSafe ha
  · simp [storeLog,ev,rd,wr]
  · intro d hd
    simp only [storeLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (destSpan he hi).fit (destSpan he hi).wr
  · simp [storeLog,ev,rd,wr,calls]

theorem safeNext (ha : admitted e m a) (_he : Entry m a) : Safe e a (nextLog e a) := by
  apply localSafe ha
  · simp [nextLog,ev,rd,wr]
  · intro d hd
    simp only [nextLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [nextLog,ev,rd,wr,calls]

theorem safeDone (ha : admitted e m a) (he : Entry m a) : Safe e a (doneLog e a) := by
  apply localSafe ha
  · simp [doneLog,ev,rd,wr]
  · intro d hd
    simp only [doneLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he).fit (outSpan he).wr
  · simp [doneLog,ev,rd,wr,calls]

theorem safeShort (ha : admitted e m a) (_he : Entry m a) : Safe e a (shortLog e a) := by
  apply localSafe ha
  · simp [shortLog,ev,rd,wr]
  · intro d hd
    simp only [shortLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [shortLog,ev,rd,wr,calls]

theorem safeInvalid (ha : admitted e m a) (he : Entry m a) : Safe e a (invalidLog e a) := by
  apply localSafe ha
  · simp [invalidLog,ev,rd,wr]
  · intro d hd
    simp only [invalidLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he).fit (outSpan he).wr
  · simp [invalidLog,ev,rd,wr,calls]


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted a x) :
    Safe e a (blockLog e a x) := by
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
    Safe e a (eventsLog e a path) := by
  induction path with
  | nil => apply localSafe ha <;> simp [eventsLog,calls]
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).join (ih rest)

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
