import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Logs

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.ProcessBuilderPendingPayments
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

variable {acc : Nat}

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
    rcases hd with rfl|rfl|rfl
    · exact readPerm (headerSpan he (off:=0) (by decide)).fit (headerSpan he (off:=0) (by decide)).rd
    · exact readPerm (headerSpan he (off:=8) (by decide)).fit (headerSpan he (off:=8) (by decide)).rd
    · exact readPerm (headerSpan he (off:=16) (by decide)).fit (headerSpan he (off:=16) (by decide)).rd
  · simp [roomLog,ev,rd,wr,calls]

theorem safeScratch (ha : admitted e m a) (he : Entry m a) : Safe e a (scratchLog e a) := by
  apply localSafe ha
  · simp [scratchLog,ev,rd,wr]
  · intro d hd
    simp only [scratchLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (fieldSpan he (off:=8) (by decide)).fit (fieldSpan he (off:=8) (by decide)).rd
    · exact readPerm (scratchSpan he).fit (scratchSpan he).rd
  · simp [scratchLog,ev,rd,wr,calls]

theorem safeInit (ha : admitted e m a) (he : Entry m a) : Safe e a (initLog e a) := by
  apply localSafe ha
  · simp [initLog,ev,rd,wr]
  · intro d hd
    simp only [initLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).rd
    · exact readPerm (slotSpan he).fit (slotSpan he).rd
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
    · exact readPerm (itemSpan he hi (off:=104) (by decide) (by decide)).fit (itemSpan he hi (off:=104) (by decide) (by decide)).rd
  · simp [activationLog,ev,rd,wr,calls]

theorem safeExit (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (exitLog e a idx) := by
  apply localSafe ha
  · simp [exitLog,ev,rd,wr]
  · intro d hd
    simp only [exitLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=112) (by decide) (by decide)).fit (itemSpan he hi (off:=112) (by decide) (by decide)).rd
  · simp [exitLog,ev,rd,wr,calls]

theorem safeSum (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (sumLog e a idx) := by
  apply localSafe ha
  · simp [sumLog,ev,rd,wr]
  · intro d hd
    simp only [sumLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=80) (by decide) (by decide)).fit (itemSpan he hi (off:=80) (by decide) (by decide)).rd
  · simp [sumLog,ev,rd,wr,calls]

theorem safeNext (ha : admitted e m a) (_he : Entry m a) : Safe e a (nextLog e a) := by
  apply localSafe ha
  · simp [nextLog,ev,rd,wr]
  · intro d hd
    simp only [nextLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [nextLog,ev,rd,wr,calls]

theorem safeFloor (ha : admitted e m a) (_he : Entry m a) : Safe e a (floorLog e a) := by
  apply localSafe ha
  · simp [floorLog,ev,rd,wr]
  · intro d hd
    simp only [floorLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [floorLog,ev,rd,wr,calls]

theorem safeRaise (ha : admitted e m a) (_he : Entry m a) : Safe e a (raiseLog e a) := by
  apply localSafe ha
  · simp [raiseLog,ev,rd,wr]
  · intro d hd
    simp only [raiseLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [raiseLog,ev,rd,wr,calls]

theorem safeScale (ha : admitted e m a) (_he : Entry m a) : Safe e a (scaleLog e a) := by
  apply localSafe ha
  · simp [scaleLog,ev,rd,wr]
  · intro d hd
    simp only [scaleLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [scaleLog,ev,rd,wr,calls]

theorem safeDivide (ha : admitted e m a) (_he : Entry m a) : Safe e a (divideLog e a) := by
  apply localSafe ha
  · simp [divideLog,ev,rd,wr]
  · intro d hd
    simp only [divideLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [divideLog,ev,rd,wr,calls]

theorem safeWindow (ha : admitted e m a) (_he : Entry m a) : Safe e a (windowLog e a) := by
  apply localSafe ha
  · simp [windowLog,ev,rd,wr]
  · intro d hd
    simp only [windowLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [windowLog,ev,rd,wr,calls]

theorem safeWeight (ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : Safe e a (weightLog e a idx) := by
  apply localSafe ha
  · simp [weightLog,ev,rd,wr]
  · intro d hd
    simp only [weightLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (paySpan he (i:=7 * idx) (by omega)).fit (paySpan he (i:=7 * idx) (by omega)).rd
  · simp [weightLog,ev,rd,wr,calls]

theorem safeTake0 (ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : Safe e a (take0Log e a idx) := by
  apply localSafe ha
  · simp [take0Log,ev,rd,wr]
  · intro d hd
    simp only [take0Log,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (paySpan he (i:=7 * idx+1+0) (by omega)).fit (paySpan he (i:=7 * idx+1+0) (by omega)).rd
  · simp [take0Log,ev,rd,wr,calls]

theorem safePut0 (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hk : k < slots a) : Safe e a (put0Log e a k) := by
  apply localSafe ha
  · simp [put0Log,ev,rd,wr]
  · intro d hd
    simp only [put0Log,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (dstSpan he en hk (j:=0) (by decide)).fit (dstSpan he en hk (j:=0) (by decide)).wr
  · simp [put0Log,ev,rd,wr,calls]

theorem safeTake1 (ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : Safe e a (take1Log e a idx) := by
  apply localSafe ha
  · simp [take1Log,ev,rd,wr]
  · intro d hd
    simp only [take1Log,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (paySpan he (i:=7 * idx+1+1) (by omega)).fit (paySpan he (i:=7 * idx+1+1) (by omega)).rd
  · simp [take1Log,ev,rd,wr,calls]

theorem safePut1 (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hk : k < slots a) : Safe e a (put1Log e a k) := by
  apply localSafe ha
  · simp [put1Log,ev,rd,wr]
  · intro d hd
    simp only [put1Log,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (dstSpan he en hk (j:=1) (by decide)).fit (dstSpan he en hk (j:=1) (by decide)).wr
  · simp [put1Log,ev,rd,wr,calls]

theorem safeTake2 (ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : Safe e a (take2Log e a idx) := by
  apply localSafe ha
  · simp [take2Log,ev,rd,wr]
  · intro d hd
    simp only [take2Log,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (paySpan he (i:=7 * idx+1+2) (by omega)).fit (paySpan he (i:=7 * idx+1+2) (by omega)).rd
  · simp [take2Log,ev,rd,wr,calls]

theorem safePut2 (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hk : k < slots a) : Safe e a (put2Log e a k) := by
  apply localSafe ha
  · simp [put2Log,ev,rd,wr]
  · intro d hd
    simp only [put2Log,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (dstSpan he en hk (j:=2) (by decide)).fit (dstSpan he en hk (j:=2) (by decide)).wr
  · simp [put2Log,ev,rd,wr,calls]

theorem safeTake3 (ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : Safe e a (take3Log e a idx) := by
  apply localSafe ha
  · simp [take3Log,ev,rd,wr]
  · intro d hd
    simp only [take3Log,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (paySpan he (i:=7 * idx+1+3) (by omega)).fit (paySpan he (i:=7 * idx+1+3) (by omega)).rd
  · simp [take3Log,ev,rd,wr,calls]

theorem safePut3 (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hk : k < slots a) : Safe e a (put3Log e a k) := by
  apply localSafe ha
  · simp [put3Log,ev,rd,wr]
  · intro d hd
    simp only [put3Log,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (dstSpan he en hk (j:=3) (by decide)).fit (dstSpan he en hk (j:=3) (by decide)).wr
  · simp [put3Log,ev,rd,wr,calls]

theorem safeTake4 (ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : Safe e a (take4Log e a idx) := by
  apply localSafe ha
  · simp [take4Log,ev,rd,wr]
  · intro d hd
    simp only [take4Log,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (paySpan he (i:=7 * idx+1+4) (by omega)).fit (paySpan he (i:=7 * idx+1+4) (by omega)).rd
  · simp [take4Log,ev,rd,wr,calls]

theorem safePut4 (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hk : k < slots a) : Safe e a (put4Log e a k) := by
  apply localSafe ha
  · simp [put4Log,ev,rd,wr]
  · intro d hd
    simp only [put4Log,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (dstSpan he en hk (j:=4) (by decide)).fit (dstSpan he en hk (j:=4) (by decide)).wr
  · simp [put4Log,ev,rd,wr,calls]

theorem safeAdvance (ha : admitted e m a) (_he : Entry m a) : Safe e a (advanceLog e a) := by
  apply localSafe ha
  · simp [advanceLog,ev,rd,wr]
  · intro d hd
    simp only [advanceLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [advanceLog,ev,rd,wr,calls]

theorem safeBump (ha : admitted e m a) (_he : Entry m a) : Safe e a (bumpLog e a) := by
  apply localSafe ha
  · simp [bumpLog,ev,rd,wr]
  · intro d hd
    simp only [bumpLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [bumpLog,ev,rd,wr,calls]

theorem safeCount (ha : admitted e m a) (he : Entry m a) (_en : sufficient a) : Safe e a (countLog e a) := by
  apply localSafe ha
  · simp [countLog,ev,rd,wr]
  · intro d hd
    simp only [countLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (countSpan he).fit (countSpan he).wr
  · simp [countLog,ev,rd,wr,calls]

theorem safePrepare (ha : admitted e m a) (_he : Entry m a) : Safe e a (prepareLog e a) := by
  apply localSafe ha
  · simp [prepareLog,ev,rd,wr]
  · intro d hd
    simp only [prepareLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [prepareLog,ev,rd,wr,calls]

theorem safeRead (ha : admitted e m a) (he : Entry m a) (hi : idx < 7*slots a) : Safe e a (readLog e a idx) := by
  apply localSafe ha
  · simp [readLog,ev,rd,wr]
  · intro d hd
    simp only [readLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (paySpan he (i:=(7*slots a + idx)) (by omega)).fit (paySpan he (i:=(7*slots a + idx)) (by omega)).rd
  · simp [readLog,ev,rd,wr,calls]

theorem safeWrite (ha : admitted e m a) (he : Entry m a) (hi : idx < 7*slots a) : Safe e a (writeLog e a idx) := by
  apply localSafe ha
  · simp [writeLog,ev,rd,wr]
  · intro d hd
    simp only [writeLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (paySpan he (i:=idx) (by omega)).fit (paySpan he (i:=idx) (by omega)).wr
  · simp [writeLog,ev,rd,wr,calls]

theorem safeClear (ha : admitted e m a) (he : Entry m a) (hi : idx < 7*slots a) : Safe e a (clearLog e a idx) := by
  apply localSafe ha
  · simp [clearLog,ev,rd,wr]
  · intro d hd
    simp only [clearLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (paySpan he (i:=(7*slots a + idx)) (by omega)).fit (paySpan he (i:=(7*slots a + idx)) (by omega)).wr
  · simp [clearLog,ev,rd,wr,calls]

theorem safeRotate (ha : admitted e m a) (_he : Entry m a) : Safe e a (rotateLog e a) := by
  apply localSafe ha
  · simp [rotateLog,ev,rd,wr]
  · intro d hd
    simp only [rotateLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [rotateLog,ev,rd,wr,calls]

theorem safeDone (ha : admitted e m a) (he : Entry m a) : Safe e a (doneLog e a) := by
  apply localSafe ha
  · simp [doneLog,ev,rd,wr]
  · intro d hd
    simp only [doneLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he).fit (outSpan he).wr
  · simp [doneLog,ev,rd,wr,calls]

theorem safeInvalid (ha : admitted e m a) (he : Entry m a) : Safe e a (invalidLog e a) := by
  apply localSafe ha
  · simp [invalidLog,ev,rd,wr]
  · intro d hd
    simp only [invalidLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he).fit (outSpan he).wr
  · simp [invalidLog,ev,rd,wr,calls]

theorem safeShort (ha : admitted e m a) (_he : Entry m a) : Safe e a (shortLog e a) := by
  apply localSafe ha
  · simp [shortLog,ev,rd,wr]
  · intro d hd
    simp only [shortLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [shortLog,ev,rd,wr,calls]

theorem safeCommit (ha : admitted e m a) (_he : Entry m a) : Safe e a (commitLog e a) := by
  apply localSafe ha
  · simp [commitLog,ev,rd,wr]
  · intro d hd
    simp only [commitLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [commitLog,ev,rd,wr,calls]


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted a x) :
    Safe e a (blockLog e a x) := by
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
    Safe e a (eventsLog e a path) := by
  induction path with
  | nil => apply localSafe ha <;> simp [eventsLog,calls]
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).join (ih rest)

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
