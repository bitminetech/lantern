import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetUnslashedParticipatingIndices

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)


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
    · exact readPerm (fieldSpan he (off:=8) (by decide) (by decide)).fit (fieldSpan he (off:=8) (by decide) (by decide)).rd
    · exact readPerm (roomSpan he).fit (roomSpan he).rd
  · simp [roomLog,quiet,rwEvent,row,atSP,calls]

theorem safeScratch (ha : admitted e m a) (he : Entry m a) : Safe e a (scratchLog e a) := by
  apply localSafe ha
  · simp [scratchLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [scratchLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (scratchSpan he).fit (scratchSpan he).rd
  · simp [scratchLog,quiet,rwEvent,row,atSP,calls]

theorem safeEpoch (ha : admitted e m a) (he : Entry m a) : Safe e a (epochLog e a) := by
  apply localSafe ha
  · simp [epochLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [epochLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact readPerm (bitSpan he).fit (bitSpan he).rd
    · exact readPerm (epochSpan he).fit (epochSpan he).rd
    · exact readPerm (slotSpan he).fit (slotSpan he).rd
  · simp [epochLog,quiet,rwEvent,row,atSP,calls]

theorem safeZero (ha : admitted e m a) (_he : Entry m a) : Safe e a (zeroLog e a) := by
  apply localSafe ha
  · simp [zeroLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [zeroLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [zeroLog,quiet,rwEvent,row,atSP,calls]

theorem safePrevious (ha : admitted e m a) (_he : Entry m a) : Safe e a (previousLog e a) := by
  apply localSafe ha
  · simp [previousLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [previousLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [previousLog,quiet,rwEvent,row,atSP,calls]

theorem safePrev (ha : admitted e m a) (he : Entry m a) : Safe e a (prevLog e a) := by
  apply localSafe ha
  · simp [prevLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [prevLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (flagsSpan he (off:=0) (by decide) (by decide)).fit (flagsSpan he (off:=0) (by decide) (by decide)).rd
  · simp [prevLog,quiet,rwEvent,row,atSP,calls]

theorem safeCur (ha : admitted e m a) (he : Entry m a) : Safe e a (curLog e a) := by
  apply localSafe ha
  · simp [curLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [curLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (flagsSpan he (off:=16) (by decide) (by decide)).fit (flagsSpan he (off:=16) (by decide) (by decide)).rd
  · simp [curLog,quiet,rwEvent,row,atSP,calls]

theorem safeInit (ha : admitted e m a) (he : Entry m a) (room : extent a ≤ a.room) : Safe e a (initLog e a) := by
  apply localSafe ha
  · simp [initLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [initLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (fieldSpan he (off:=0) (by decide) (by decide)).fit (fieldSpan he (off:=0) (by decide) (by decide)).rd
    · exact writePerm (outSpan he room (off:=8) (by decide)).fit (outSpan he room (off:=8) (by decide)).wr
  · simp [initLog,quiet,rwEvent,row,atSP,calls]

theorem safeBeginScan (ha : admitted e m a) (_he : Entry m a) : Safe e a (beginscanLog e a) := by
  apply localSafe ha
  · simp [beginscanLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [beginscanLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [beginscanLog,quiet,rwEvent,row,atSP,calls]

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

theorem safeEmit (ha : admitted e m a) (he : Entry m a) (room : extent a ≤ a.room) (hj : j < a.validators) : Safe e a (emitLog e a j) := by
  apply localSafe ha
  · simp [emitLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [emitLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (destSpan he room hj).fit (destSpan he room hj).wr
  · simp [emitLog,quiet,rwEvent,row,atSP,calls]

theorem safeBump (ha : admitted e m a) (_he : Entry m a) : Safe e a (bumpLog e a) := by
  apply localSafe ha
  · simp [bumpLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [bumpLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [bumpLog,quiet,rwEvent,row,atSP,calls]

theorem safeNext (ha : admitted e m a) (_he : Entry m a) : Safe e a (nextLog e a) := by
  apply localSafe ha
  · simp [nextLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [nextLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [nextLog,quiet,rwEvent,row,atSP,calls]

theorem safeFinish (ha : admitted e m a) (he : Entry m a) (room : extent a ≤ a.room) : Safe e a (finishLog e a) := by
  apply localSafe ha
  · simp [finishLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [finishLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he room (off:=16) (by decide)).fit (outSpan he room (off:=16) (by decide)).wr
  · simp [finishLog,quiet,rwEvent,row,atSP,calls]

theorem safeDone (ha : admitted e m a) (_he : Entry m a) : Safe e a (doneLog e a) := by
  apply localSafe ha
  · simp [doneLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [doneLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [doneLog,quiet,rwEvent,row,atSP,calls]

theorem safeShort (ha : admitted e m a) (_he : Entry m a) : Safe e a (shortLog e a) := by
  apply localSafe ha
  · simp [shortLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [shortLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [shortLog,quiet,rwEvent,row,atSP,calls]

theorem safeInvalid (ha : admitted e m a) (_he : Entry m a) : Safe e a (invalidLog e a) := by
  apply localSafe ha
  · simp [invalidLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [invalidLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [invalidLog,quiet,rwEvent,row,atSP,calls]


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted a x) :
    Safe e a (blockLog e a x) := by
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
    Safe e a (eventsLog e a path) := by
  induction path with
  | nil => apply localSafe ha <;> simp [eventsLog,calls]
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).join (ih rest)

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
