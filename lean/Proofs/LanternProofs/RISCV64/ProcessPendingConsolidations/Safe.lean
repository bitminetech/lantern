import LanternProofs.ConsolidationsSchedule
import LanternProofs.ConsolidationsFold
import LanternProofs.RISCV64.ProcessPendingConsolidations.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessPendingConsolidations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessPendingConsolidations

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}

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



theorem safeInit (ha : admitted e m a) (he : Entry m a) : Safe e a (initLog e a) := by
  apply localSafe ha
  · simp [initLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [initLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact readPerm (slotSpan he).fit (slotSpan he).rd
    · exact readPerm (queueSpan he (off:=0) (by decide)).fit (queueSpan he (off:=0) (by decide)).rd
    · exact readPerm (queueSpan he (off:=8) (by decide)).fit (queueSpan he (off:=8) (by decide)).rd
  · simp [initLog,quiet,rwEvent,row,atSP,calls]

theorem safeTest (ha : admitted e m a) (_he : Entry m a) : Safe e a (testLog e a) := by
  apply localSafe ha
  · simp [testLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [testLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [testLog,quiet,rwEvent,row,atSP,calls]

theorem safeSlashed (ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : Safe e a (slashedLog e a idx) := by
  apply localSafe ha
  · simp [slashedLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [slashedLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact readPerm (ticketSpan he hi (off:=0) (by decide)).fit (ticketSpan he hi (off:=0) (by decide)).rd
    · exact readPerm (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).rd
    · exact readPerm (itemSpan he hi (off:=88) (n:=1) (by decide)).fit (itemSpan he hi (off:=88) (n:=1) (by decide)).rd
  · simp [slashedLog,quiet,rwEvent,row,atSP,calls]

theorem safeFuture (ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : Safe e a (futureLog e a idx) := by
  apply localSafe ha
  · simp [futureLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [futureLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemAligned he hi (off:=120) (by decide) (by decide)).fit (itemAligned he hi (off:=120) (by decide) (by decide)).rd
  · simp [futureLog,quiet,rwEvent,row,atSP,calls]

theorem safeAlias (ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : Safe e a (aliasLog e a idx) := by
  apply localSafe ha
  · simp [aliasLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [aliasLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (ticketSpan he hi (off:=8) (by decide)).fit (ticketSpan he hi (off:=8) (by decide)).rd
  · simp [aliasLog,quiet,rwEvent,row,atSP,calls]

theorem safeAmount (ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : Safe e a (amountLog e a idx) := by
  apply localSafe ha
  · simp [amountLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [amountLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact readPerm (itemAligned he hi (off:=80) (by decide) (by decide)).fit (itemAligned he hi (off:=80) (by decide) (by decide)).rd
    · exact readPerm (fieldSpan he (off:=16) (by decide)).fit (fieldSpan he (off:=16) (by decide)).rd
    · exact readPerm (cellSpan he (he.indices idx hi).1).fit (cellSpan he (he.indices idx hi).1).rd
  · simp [amountLog,quiet,rwEvent,row,atSP,calls]

theorem safeLower (ha : admitted e m a) (_he : Entry m a) : Safe e a (lowerLog e a) := by
  apply localSafe ha
  · simp [lowerLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [lowerLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [lowerLog,quiet,rwEvent,row,atSP,calls]

theorem safeAdd (ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : Safe e a (addLog e a idx) := by
  apply localSafe ha
  · simp [addLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [addLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (cellSpan he (he.indices idx hi).2).fit (cellSpan he (he.indices idx hi).2).rd
  · simp [addLog,quiet,rwEvent,row,atSP,calls]

theorem safeCredit (ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : Safe e a (creditLog e a idx) := by
  apply localSafe ha
  · simp [creditLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [creditLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (cellSpan he (he.indices idx hi).2).fit (cellSpan he (he.indices idx hi).2).wr
  · simp [creditLog,quiet,rwEvent,row,atSP,calls]

theorem safeReload (ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : Safe e a (reloadLog e a idx) := by
  apply localSafe ha
  · simp [reloadLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [reloadLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (cellSpan he (he.indices idx hi).1).fit (cellSpan he (he.indices idx hi).1).rd
  · simp [reloadLog,quiet,rwEvent,row,atSP,calls]

theorem safeDebit (ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : Safe e a (debitLog e a idx) := by
  apply localSafe ha
  · simp [debitLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [debitLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (cellSpan he (he.indices idx hi).1).fit (cellSpan he (he.indices idx hi).1).wr
  · simp [debitLog,quiet,rwEvent,row,atSP,calls]

theorem safeNext (ha : admitted e m a) (_he : Entry m a) : Safe e a (nextLog e a) := by
  apply localSafe ha
  · simp [nextLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [nextLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [nextLog,quiet,rwEvent,row,atSP,calls]

theorem safeFinish (ha : admitted e m a) (he : Entry m a) : Safe e a (finishLog e a) := by
  apply localSafe ha
  · simp [finishLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [finishLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (queueSpan he (off:=8) (by decide)).fit (queueSpan he (off:=8) (by decide)).rd
  · simp [finishLog,quiet,rwEvent,row,atSP,calls]

theorem safeCount (ha : admitted e m a) (he : Entry m a) : Safe e a (countLog e a) := by
  apply localSafe ha
  · simp [countLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [countLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (countSpan he).fit (countSpan he).wr
  · simp [countLog,quiet,rwEvent,row,atSP,calls]

theorem safeCompact (ha : admitted e m a) (he : Entry m a) : Safe e a (compactLog e a) := by
  apply localSafe ha
  · simp [compactLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [compactLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (queueSpan he (off:=0) (by decide)).fit (queueSpan he (off:=0) (by decide)).rd
  · simp [compactLog,quiet,rwEvent,row,atSP,calls]

theorem safeCopyTest (ha : admitted e m a) (_he : Entry m a) : Safe e a (copytestLog e a) := by
  apply localSafe ha
  · simp [copytestLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [copytestLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [copytestLog,quiet,rwEvent,row,atSP,calls]

theorem safeReadSource (ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : Safe e a (readsourceLog e a idx) := by
  apply localSafe ha
  · simp [readsourceLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [readsourceLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (ticketSpan he hi (off:=0) (by decide)).fit (ticketSpan he hi (off:=0) (by decide)).rd
  · simp [readsourceLog,quiet,rwEvent,row,atSP,calls]

theorem safePutSource (ha : admitted e m a) (he : Entry m a) (hj : j < a.count) : Safe e a (putsourceLog e a j) := by
  apply localSafe ha
  · simp [putsourceLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [putsourceLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (copySpan he hj (off:=0) (by decide)).fit (copySpan he hj (off:=0) (by decide)).wr
  · simp [putsourceLog,quiet,rwEvent,row,atSP,calls]

theorem safeReadTarget (ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : Safe e a (readtargetLog e a idx) := by
  apply localSafe ha
  · simp [readtargetLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [readtargetLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (ticketSpan he hi (off:=8) (by decide)).fit (ticketSpan he hi (off:=8) (by decide)).rd
  · simp [readtargetLog,quiet,rwEvent,row,atSP,calls]

theorem safePutTarget (ha : admitted e m a) (he : Entry m a) (hj : j < a.count) : Safe e a (puttargetLog e a j) := by
  apply localSafe ha
  · simp [puttargetLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [puttargetLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (copySpan he hj (off:=8) (by decide)).fit (copySpan he hj (off:=8) (by decide)).wr
  · simp [puttargetLog,quiet,rwEvent,row,atSP,calls]

theorem safeBump (ha : admitted e m a) (_he : Entry m a) : Safe e a (bumpLog e a) := by
  apply localSafe ha
  · simp [bumpLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [bumpLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [bumpLog,quiet,rwEvent,row,atSP,calls]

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


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted a x) :
    Safe e a (blockLog e a x) := by
  cases x with
  | init => exact safeInit ha he
  | test => exact safeTest ha he
  | slashed idx => exact safeSlashed ha he ok
  | future idx => exact safeFuture ha he ok
  | «alias» idx => exact safeAlias ha he ok
  | amount idx => exact safeAmount ha he ok
  | lower => exact safeLower ha he
  | add idx => exact safeAdd ha he ok
  | credit idx => exact safeCredit ha he ok
  | reload idx => exact safeReload ha he ok
  | debit idx => exact safeDebit ha he ok
  | next => exact safeNext ha he
  | finish => exact safeFinish ha he
  | count => exact safeCount ha he
  | compact => exact safeCompact ha he
  | copyTest => exact safeCopyTest ha he
  | readSource idx => exact safeReadSource ha he ok
  | putSource j => exact safePutSource ha he ok
  | readTarget idx => exact safeReadTarget ha he ok
  | putTarget j => exact safePutTarget ha he ok
  | bump => exact safeBump ha he
  | done => exact safeDone ha he
  | invalid => exact safeInvalid ha he

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (ok : Allowed a path) :
    Safe e a (eventsLog e a path) := by
  induction path with
  | nil => apply localSafe ha <;> simp [eventsLog,calls]
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).join (ih rest)

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
