import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessInactivityUpdates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessInactivityUpdates

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)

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
    rcases hd with rfl|rfl
    · exact readPerm (fieldSpan he (off:=8) (by decide)).fit (fieldSpan he (off:=8) (by decide)).rd
    · exact readPerm (scratchSpan he).fit (scratchSpan he).rd
  · simp [roomLog,quiet,rwEvent,row,atSP,calls]

theorem safeGenesis (ha : admitted e m a) (he : Entry m a) : Safe e a (genesisLog e a) := by
  apply localSafe ha
  · simp [genesisLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [genesisLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (slotSpan he).fit (slotSpan he).rd
  · simp [genesisLog,quiet,rwEvent,row,atSP,calls]

theorem safeFinal (ha : admitted e m a) (he : Entry m a) : Safe e a (finalLog e a) := by
  apply localSafe ha
  · simp [finalLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [finalLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (flagsSpan he (off:=120) (by decide)).fit (flagsSpan he (off:=120) (by decide)).rd
  · simp [finalLog,quiet,rwEvent,row,atSP,calls]

theorem safeInvalidTime (ha : admitted e m a) (_he : Entry m a) : Safe e a (invalidtimeLog e a) := by
  apply localSafe ha
  · simp [invalidtimeLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [invalidtimeLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [invalidtimeLog,quiet,rwEvent,row,atSP,calls]

theorem safeDelay (ha : admitted e m a) (_he : Entry m a) : Safe e a (delayLog e a) := by
  apply localSafe ha
  · simp [delayLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [delayLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [delayLog,quiet,rwEvent,row,atSP,calls]

theorem safeRate (ha : admitted e m a) (he : Entry m a) : Safe e a (rateLog e a) := by
  apply localSafe ha
  · simp [rateLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [rateLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (configSpan he (off:=200) (by decide)).fit (configSpan he (off:=200) (by decide)).rd
  · simp [rateLog,quiet,rwEvent,row,atSP,calls]

theorem safeInit (ha : admitted e m a) (he : Entry m a) : Safe e a (initLog e a) := by
  apply localSafe ha
  · simp [initLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [initLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact readPerm (flagsSpan he (off:=0) (by decide)).fit (flagsSpan he (off:=0) (by decide)).rd
    · exact readPerm (flagsSpan he (off:=160) (by decide)).fit (flagsSpan he (off:=160) (by decide)).rd
    · exact readPerm (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).rd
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
    · exact readPerm (itemAligned he hi (off:=104) (by decide) (by decide)).fit (itemAligned he hi (off:=104) (by decide) (by decide)).rd
  · simp [activationLog,quiet,rwEvent,row,atSP,calls]

theorem safeExitCheck (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (exitcheckLog e a idx) := by
  apply localSafe ha
  · simp [exitcheckLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [exitcheckLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemAligned he hi (off:=112) (by decide) (by decide)).fit (itemAligned he hi (off:=112) (by decide) (by decide)).rd
  · simp [exitcheckLog,quiet,rwEvent,row,atSP,calls]

theorem safeSlashed (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (slashedLog e a idx) := by
  apply localSafe ha
  · simp [slashedLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [slashedLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=88) (n:=1) (by decide)).fit (itemSpan he hi (off:=88) (n:=1) (by decide)).rd
  · simp [slashedLog,quiet,rwEvent,row,atSP,calls]

theorem safeFlag (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (flagLog e a idx) := by
  apply localSafe ha
  · simp [flagLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [flagLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (flagSpan he hi).fit (flagSpan he hi).rd
  · simp [flagLog,quiet,rwEvent,row,atSP,calls]

theorem safeHit (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (hitLog e a idx) := by
  apply localSafe ha
  · simp [hitLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [hitLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (destSpan he hi).fit (destSpan he hi).rd
  · simp [hitLog,quiet,rwEvent,row,atSP,calls]

theorem safeDec (ha : admitted e m a) (_he : Entry m a) : Safe e a (decLog e a) := by
  apply localSafe ha
  · simp [decLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [decLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [decLog,quiet,rwEvent,row,atSP,calls]

theorem safeInactive (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (inactiveLog e a idx) := by
  apply localSafe ha
  · simp [inactiveLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [inactiveLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=88) (n:=1) (by decide)).fit (itemSpan he hi (off:=88) (n:=1) (by decide)).rd
  · simp [inactiveLog,quiet,rwEvent,row,atSP,calls]

theorem safeWithdraw (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (withdrawLog e a idx) := by
  apply localSafe ha
  · simp [withdrawLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [withdrawLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemAligned he hi (off:=120) (by decide) (by decide)).fit (itemAligned he hi (off:=120) (by decide) (by decide)).rd
  · simp [withdrawLog,quiet,rwEvent,row,atSP,calls]

theorem safeMiss (ha : admitted e m a) (_he : Entry m a) : Safe e a (missLog e a) := by
  apply localSafe ha
  · simp [missLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [missLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [missLog,quiet,rwEvent,row,atSP,calls]

theorem safeAdd (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (addLog e a idx) := by
  apply localSafe ha
  · simp [addLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [addLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (destSpan he hi).fit (destSpan he hi).rd
    · exact readPerm (configSpan he (off:=192) (by decide)).fit (configSpan he (off:=192) (by decide)).rd
  · simp [addLog,quiet,rwEvent,row,atSP,calls]

theorem safeAdvance (ha : admitted e m a) (_he : Entry m a) : Safe e a (advanceLog e a) := by
  apply localSafe ha
  · simp [advanceLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [advanceLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [advanceLog,quiet,rwEvent,row,atSP,calls]

theorem safeCheckHit (ha : admitted e m a) (_he : Entry m a) : Safe e a (checkhitLog e a) := by
  apply localSafe ha
  · simp [checkhitLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [checkhitLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [checkhitLog,quiet,rwEvent,row,atSP,calls]

theorem safeRecover (ha : admitted e m a) (_he : Entry m a) : Safe e a (recoverLog e a) := by
  apply localSafe ha
  · simp [recoverLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [recoverLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [recoverLog,quiet,rwEvent,row,atSP,calls]

theorem safeClamp (ha : admitted e m a) (_he : Entry m a) : Safe e a (clampLog e a) := by
  apply localSafe ha
  · simp [clampLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [clampLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [clampLog,quiet,rwEvent,row,atSP,calls]

theorem safeSub (ha : admitted e m a) (_he : Entry m a) : Safe e a (subLog e a) := by
  apply localSafe ha
  · simp [subLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [subLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [subLog,quiet,rwEvent,row,atSP,calls]

theorem safeStore (ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : Safe e a (storeLog e a idx) := by
  apply localSafe ha
  · simp [storeLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [storeLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (destSpan he hi).fit (destSpan he hi).wr
  · simp [storeLog,quiet,rwEvent,row,atSP,calls]

theorem safeNext (ha : admitted e m a) (_he : Entry m a) : Safe e a (nextLog e a) := by
  apply localSafe ha
  · simp [nextLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [nextLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [nextLog,quiet,rwEvent,row,atSP,calls]

theorem safeDone (ha : admitted e m a) (he : Entry m a) : Safe e a (doneLog e a) := by
  apply localSafe ha
  · simp [doneLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [doneLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he).fit (outSpan he).wr
  · simp [doneLog,quiet,rwEvent,row,atSP,calls]

theorem safeShort (ha : admitted e m a) (_he : Entry m a) : Safe e a (shortLog e a) := by
  apply localSafe ha
  · simp [shortLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [shortLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [shortLog,quiet,rwEvent,row,atSP,calls]

theorem safeInvalid (ha : admitted e m a) (he : Entry m a) : Safe e a (invalidLog e a) := by
  apply localSafe ha
  · simp [invalidLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [invalidLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he).fit (outSpan he).wr
  · simp [invalidLog,quiet,rwEvent,row,atSP,calls]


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

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
