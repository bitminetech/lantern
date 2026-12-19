import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}

variable {path : Tape}
abbrev allowed (a : Args) (w : Bool) (q : Reference.Address) :=
  if w then Writable a q else Readable a q ∨ Writable a q

structure Safe (e : Env) (a : Args) (l : List Event) : Prop where
  access : ∀ w q, q ∈ dataBytes e w l → allowed a w q
  low : ∀ x ∈ l, (e.cpu.reg 2-x.sp).toNat ≤ 0
  names : ∀ c ∈ calls e l, c ∈ spec.callees

variable {l r : List Event}

theorem callsApp (e : Env) (x y : List Event) : calls e (x++y) = calls e x ++ calls e y :=
  List.filterMap_append

theorem Safe.join (h : Safe e a l) (k : Safe e a r) : Safe e a (l++r) := by
  constructor
  · intro w q hq
    rw [Lantern.Proofs.RISCV64.ActivationChurn.dataAppend,List.mem_append] at hq
    exact hq.elim (h.access w q) (k.access w q)
  · exact fun x hx => (List.mem_append.mp hx).elim (h.low x) (k.low x)
  · intro c hc
    rw [callsApp,List.mem_append] at hc
    exact hc.elim (h.names c) (k.names c)

def Permitted (e : Env) (a : Args) (x : DataAccess) :=
  ∀ q ∈ x.addresses, ¬stack e q → allowed a x.write q

theorem localSafe (_ha : admitted e m a)
    (whereSP : ∀ x ∈ l, x.sp = e.cpu.reg 2)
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
  · simp [roomLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [roomLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact readPerm (headerSpan he (off:=0) (by decide)).fit (headerSpan he (off:=0) (by decide)).rd
    · exact readPerm (headerSpan he (off:=8) (by decide)).fit (headerSpan he (off:=8) (by decide)).rd
    · exact readPerm (headerSpan he (off:=16) (by decide)).fit (headerSpan he (off:=16) (by decide)).rd
  · simp [roomLog,quiet,rwEvent,row,atSP,calls]

theorem safeScratch (ha : admitted e m a) (he : Entry m a) : Safe e a (scratchLog e a) := by
  apply localSafe ha
  · simp [scratchLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [scratchLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (fieldSpan he (off:=8) (by decide)).fit (fieldSpan he (off:=8) (by decide)).rd
    · exact readPerm (scratchSpan he).fit (scratchSpan he).rd
  · simp [scratchLog,quiet,rwEvent,row,atSP,calls]

theorem safeInit (ha : admitted e m a) (he : Entry m a) : Safe e a (initLog e a) := by
  apply localSafe ha
  · simp [initLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [initLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).rd
    · exact readPerm (slotSpan he).fit (slotSpan he).rd
  · simp [initLog,quiet,rwEvent,row,atSP,calls]

theorem safeTest (ha : admitted e m a) (_he : Entry m a) : Safe e a (testLog e a) := by
  apply localSafe ha
  · simp [testLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [testLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [testLog,quiet,rwEvent,row,atSP,calls]

theorem safeActivation (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (activationLog e a idx) := by
  apply localSafe ha
  · simp [activationLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [activationLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=104) (by decide) (by decide)).fit (itemSpan he hi (off:=104) (by decide) (by decide)).rd
  · simp [activationLog,quiet,rwEvent,row,atSP,calls]

theorem safeExit (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (exitLog e a idx) := by
  apply localSafe ha
  · simp [exitLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [exitLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=112) (by decide) (by decide)).fit (itemSpan he hi (off:=112) (by decide) (by decide)).rd
  · simp [exitLog,quiet,rwEvent,row,atSP,calls]

theorem safeSum (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (sumLog e a idx) := by
  apply localSafe ha
  · simp [sumLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [sumLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=80) (by decide) (by decide)).fit (itemSpan he hi (off:=80) (by decide) (by decide)).rd
  · simp [sumLog,quiet,rwEvent,row,atSP,calls]

theorem safeNext (ha : admitted e m a) (_he : Entry m a) : Safe e a (nextLog e a) := by
  apply localSafe ha
  · simp [nextLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [nextLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [nextLog,quiet,rwEvent,row,atSP,calls]

theorem safeFloor (ha : admitted e m a) (_he : Entry m a) : Safe e a (floorLog e a) := by
  apply localSafe ha
  · simp [floorLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [floorLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [floorLog,quiet,rwEvent,row,atSP,calls]

theorem safeRaise (ha : admitted e m a) (_he : Entry m a) : Safe e a (raiseLog e a) := by
  apply localSafe ha
  · simp [raiseLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [raiseLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [raiseLog,quiet,rwEvent,row,atSP,calls]

theorem safeScale (ha : admitted e m a) (_he : Entry m a) : Safe e a (scaleLog e a) := by
  apply localSafe ha
  · simp [scaleLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [scaleLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [scaleLog,quiet,rwEvent,row,atSP,calls]

theorem safeDivide (ha : admitted e m a) (_he : Entry m a) : Safe e a (divideLog e a) := by
  apply localSafe ha
  · simp [divideLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [divideLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [divideLog,quiet,rwEvent,row,atSP,calls]

theorem safeWindow (ha : admitted e m a) (_he : Entry m a) : Safe e a (windowLog e a) := by
  apply localSafe ha
  · simp [windowLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [windowLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [windowLog,quiet,rwEvent,row,atSP,calls]

theorem safeWeight (ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : Safe e a (weightLog e a idx) := by
  apply localSafe ha
  · simp [weightLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [weightLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (paySpan he (i:=7 * idx) (by omega)).fit (paySpan he (i:=7 * idx) (by omega)).rd
  · simp [weightLog,quiet,rwEvent,row,atSP,calls]

theorem safeTake0 (ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : Safe e a (take0Log e a idx) := by
  apply localSafe ha
  · simp [take0Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [take0Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (paySpan he (i:=7 * idx+1+0) (by omega)).fit (paySpan he (i:=7 * idx+1+0) (by omega)).rd
  · simp [take0Log,quiet,rwEvent,row,atSP,calls]

theorem safePut0 (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hk : k < slots a) : Safe e a (put0Log e a k) := by
  apply localSafe ha
  · simp [put0Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [put0Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (dstSpan he en hk (j:=0) (by decide)).fit (dstSpan he en hk (j:=0) (by decide)).wr
  · simp [put0Log,quiet,rwEvent,row,atSP,calls]

theorem safeTake1 (ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : Safe e a (take1Log e a idx) := by
  apply localSafe ha
  · simp [take1Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [take1Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (paySpan he (i:=7 * idx+1+1) (by omega)).fit (paySpan he (i:=7 * idx+1+1) (by omega)).rd
  · simp [take1Log,quiet,rwEvent,row,atSP,calls]

theorem safePut1 (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hk : k < slots a) : Safe e a (put1Log e a k) := by
  apply localSafe ha
  · simp [put1Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [put1Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (dstSpan he en hk (j:=1) (by decide)).fit (dstSpan he en hk (j:=1) (by decide)).wr
  · simp [put1Log,quiet,rwEvent,row,atSP,calls]

theorem safeTake2 (ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : Safe e a (take2Log e a idx) := by
  apply localSafe ha
  · simp [take2Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [take2Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (paySpan he (i:=7 * idx+1+2) (by omega)).fit (paySpan he (i:=7 * idx+1+2) (by omega)).rd
  · simp [take2Log,quiet,rwEvent,row,atSP,calls]

theorem safePut2 (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hk : k < slots a) : Safe e a (put2Log e a k) := by
  apply localSafe ha
  · simp [put2Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [put2Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (dstSpan he en hk (j:=2) (by decide)).fit (dstSpan he en hk (j:=2) (by decide)).wr
  · simp [put2Log,quiet,rwEvent,row,atSP,calls]

theorem safeTake3 (ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : Safe e a (take3Log e a idx) := by
  apply localSafe ha
  · simp [take3Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [take3Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (paySpan he (i:=7 * idx+1+3) (by omega)).fit (paySpan he (i:=7 * idx+1+3) (by omega)).rd
  · simp [take3Log,quiet,rwEvent,row,atSP,calls]

theorem safePut3 (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hk : k < slots a) : Safe e a (put3Log e a k) := by
  apply localSafe ha
  · simp [put3Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [put3Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (dstSpan he en hk (j:=3) (by decide)).fit (dstSpan he en hk (j:=3) (by decide)).wr
  · simp [put3Log,quiet,rwEvent,row,atSP,calls]

theorem safeTake4 (ha : admitted e m a) (he : Entry m a) (hi : idx < slots a) : Safe e a (take4Log e a idx) := by
  apply localSafe ha
  · simp [take4Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [take4Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (paySpan he (i:=7 * idx+1+4) (by omega)).fit (paySpan he (i:=7 * idx+1+4) (by omega)).rd
  · simp [take4Log,quiet,rwEvent,row,atSP,calls]

theorem safePut4 (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hk : k < slots a) : Safe e a (put4Log e a k) := by
  apply localSafe ha
  · simp [put4Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [put4Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (dstSpan he en hk (j:=4) (by decide)).fit (dstSpan he en hk (j:=4) (by decide)).wr
  · simp [put4Log,quiet,rwEvent,row,atSP,calls]

theorem safeAdvance (ha : admitted e m a) (_he : Entry m a) : Safe e a (advanceLog e a) := by
  apply localSafe ha
  · simp [advanceLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [advanceLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [advanceLog,quiet,rwEvent,row,atSP,calls]

theorem safeBump (ha : admitted e m a) (_he : Entry m a) : Safe e a (bumpLog e a) := by
  apply localSafe ha
  · simp [bumpLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [bumpLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [bumpLog,quiet,rwEvent,row,atSP,calls]

theorem safeCount (ha : admitted e m a) (he : Entry m a) (_en : sufficient a) : Safe e a (countLog e a) := by
  apply localSafe ha
  · simp [countLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [countLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (countSpan he).fit (countSpan he).wr
  · simp [countLog,quiet,rwEvent,row,atSP,calls]

theorem safePrepare (ha : admitted e m a) (_he : Entry m a) : Safe e a (prepareLog e a) := by
  apply localSafe ha
  · simp [prepareLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [prepareLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [prepareLog,quiet,rwEvent,row,atSP,calls]

theorem safeRead (ha : admitted e m a) (he : Entry m a) (hi : idx < 7*slots a) : Safe e a (readLog e a idx) := by
  apply localSafe ha
  · simp [readLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [readLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (paySpan he (i:=(7*slots a + idx)) (by omega)).fit (paySpan he (i:=(7*slots a + idx)) (by omega)).rd
  · simp [readLog,quiet,rwEvent,row,atSP,calls]

theorem safeWrite (ha : admitted e m a) (he : Entry m a) (hi : idx < 7*slots a) : Safe e a (writeLog e a idx) := by
  apply localSafe ha
  · simp [writeLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [writeLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (paySpan he (i:=idx) (by omega)).fit (paySpan he (i:=idx) (by omega)).wr
  · simp [writeLog,quiet,rwEvent,row,atSP,calls]

theorem safeClear (ha : admitted e m a) (he : Entry m a) (hi : idx < 7*slots a) : Safe e a (clearLog e a idx) := by
  apply localSafe ha
  · simp [clearLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [clearLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (paySpan he (i:=(7*slots a + idx)) (by omega)).fit (paySpan he (i:=(7*slots a + idx)) (by omega)).wr
  · simp [clearLog,quiet,rwEvent,row,atSP,calls]

theorem safeRotate (ha : admitted e m a) (_he : Entry m a) : Safe e a (rotateLog e a) := by
  apply localSafe ha
  · simp [rotateLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [rotateLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [rotateLog,quiet,rwEvent,row,atSP,calls]

theorem safeDone (ha : admitted e m a) (he : Entry m a) : Safe e a (doneLog e a) := by
  apply localSafe ha
  · simp [doneLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [doneLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he).fit (outSpan he).wr
  · simp [doneLog,quiet,rwEvent,row,atSP,calls]

theorem safeInvalid (ha : admitted e m a) (he : Entry m a) : Safe e a (invalidLog e a) := by
  apply localSafe ha
  · simp [invalidLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [invalidLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he).fit (outSpan he).wr
  · simp [invalidLog,quiet,rwEvent,row,atSP,calls]

theorem safeShort (ha : admitted e m a) (_he : Entry m a) : Safe e a (shortLog e a) := by
  apply localSafe ha
  · simp [shortLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [shortLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [shortLog,quiet,rwEvent,row,atSP,calls]

theorem safeCommit (ha : admitted e m a) (_he : Entry m a) : Safe e a (commitLog e a) := by
  apply localSafe ha
  · simp [commitLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [commitLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [commitLog,quiet,rwEvent,row,atSP,calls]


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

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
