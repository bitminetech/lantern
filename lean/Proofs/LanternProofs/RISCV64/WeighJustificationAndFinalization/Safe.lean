import LanternProofs.JustificationSchedule
import LanternProofs.RISCV64.WeighJustificationAndFinalization.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}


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



theorem safeDoubleLeft (ha : admitted e m a) (he : Entry m a) : Safe e a (doubleleftLog e a) := by
  apply localSafe ha
  · simp [doubleleftLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [doubleleftLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (prevSpan he).fit (prevSpan he).rd
  · simp [doubleleftLog,quiet,rwEvent,row,atSP,calls]

theorem safeTripleLeft (ha : admitted e m a) (_he : Entry m a) : Safe e a (tripleleftLog e a) := by
  apply localSafe ha
  · simp [tripleleftLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [tripleleftLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [tripleleftLog,quiet,rwEvent,row,atSP,calls]

theorem safeTwiceTotal (ha : admitted e m a) (he : Entry m a) : Safe e a (twicetotalLog e a) := by
  apply localSafe ha
  · simp [twicetotalLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [twicetotalLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (totalSpan he).fit (totalSpan he).rd
  · simp [twicetotalLog,quiet,rwEvent,row,atSP,calls]

theorem safeThreshold (ha : admitted e m a) (he : Entry m a) : Safe e a (thresholdLog e a) := by
  apply localSafe ha
  · simp [thresholdLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [thresholdLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (slotSpan he).fit (slotSpan he).rd
    · exact readPerm (cellSpan he 0 (by decide)).fit (cellSpan he 0 (by decide)).rd
  · simp [thresholdLog,quiet,rwEvent,row,atSP,calls]

theorem safeGenesis (ha : admitted e m a) (_he : Entry m a) : Safe e a (genesisLog e a) := by
  apply localSafe ha
  · simp [genesisLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [genesisLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [genesisLog,quiet,rwEvent,row,atSP,calls]

theorem safeBack (ha : admitted e m a) (_he : Entry m a) : Safe e a (backLog e a) := by
  apply localSafe ha
  · simp [backLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [backLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [backLog,quiet,rwEvent,row,atSP,calls]

theorem safePreviousSlot (ha : admitted e m a) (he : Entry m a) : Safe e a (previousslotLog e a) := by
  apply localSafe ha
  · simp [previousslotLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [previousslotLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (slotSpan he).fit (slotSpan he).rd
  · simp [previousslotLog,quiet,rwEvent,row,atSP,calls]

theorem safePreviousLimit (ha : admitted e m a) (_he : Entry m a) : Safe e a (previouslimitLog e a) := by
  apply localSafe ha
  · simp [previouslimitLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [previouslimitLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [previouslimitLog,quiet,rwEvent,row,atSP,calls]

theorem safeMarkPrevious (ha : admitted e m a) (_he : Entry m a) : Safe e a (markpreviousLog e a) := by
  apply localSafe ha
  · simp [markpreviousLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [markpreviousLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [markpreviousLog,quiet,rwEvent,row,atSP,calls]

theorem safeDoubleRight (ha : admitted e m a) (he : Entry m a) : Safe e a (doublerightLog e a) := by
  apply localSafe ha
  · simp [doublerightLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [doublerightLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (currSpan he).fit (currSpan he).rd
  · simp [doublerightLog,quiet,rwEvent,row,atSP,calls]

theorem safeTripleRight (ha : admitted e m a) (_he : Entry m a) : Safe e a (triplerightLog e a) := by
  apply localSafe ha
  · simp [triplerightLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [triplerightLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [triplerightLog,quiet,rwEvent,row,atSP,calls]

theorem safeCurrentTest (ha : admitted e m a) (_he : Entry m a) : Safe e a (currenttestLog e a) := by
  apply localSafe ha
  · simp [currenttestLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [currenttestLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [currenttestLog,quiet,rwEvent,row,atSP,calls]

theorem safeCurrentSlot (ha : admitted e m a) (he : Entry m a) : Safe e a (currentslotLog e a) := by
  apply localSafe ha
  · simp [currentslotLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [currentslotLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (slotSpan he).fit (slotSpan he).rd
  · simp [currentslotLog,quiet,rwEvent,row,atSP,calls]

theorem safeCurrentLimit (ha : admitted e m a) (_he : Entry m a) : Safe e a (currentlimitLog e a) := by
  apply localSafe ha
  · simp [currentlimitLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [currentlimitLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [currentlimitLog,quiet,rwEvent,row,atSP,calls]

theorem safeMarkCurrent (ha : admitted e m a) (_he : Entry m a) : Safe e a (markcurrentLog e a) := by
  apply localSafe ha
  · simp [markcurrentLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [markcurrentLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [markcurrentLog,quiet,rwEvent,row,atSP,calls]

theorem safeBegin (ha : admitted e m a) (_he : Entry m a) : Safe e a (beginLog e a) := by
  apply localSafe ha
  · simp [beginLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [beginLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [beginLog,quiet,rwEvent,row,atSP,calls]

theorem safeMask0 (ha : admitted e m a) (_he : Entry m a) : Safe e a (mask0Log e a) := by
  apply localSafe ha
  · simp [mask0Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [mask0Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [mask0Log,quiet,rwEvent,row,atSP,calls]

theorem safeAdd0 (ha : admitted e m a) (he : Entry m a) : Safe e a (add0Log e a) := by
  apply localSafe ha
  · simp [add0Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [add0Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (cellSpan he 1 (by decide)).fit (cellSpan he 1 (by decide)).rd
  · simp [add0Log,quiet,rwEvent,row,atSP,calls]

theorem safeCompare0 (ha : admitted e m a) (_he : Entry m a) : Safe e a (compare0Log e a) := by
  apply localSafe ha
  · simp [compare0Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [compare0Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [compare0Log,quiet,rwEvent,row,atSP,calls]

theorem safeSelect0 (ha : admitted e m a) (_he : Entry m a) : Safe e a (select0Log e a) := by
  apply localSafe ha
  · simp [select0Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [select0Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [select0Log,quiet,rwEvent,row,atSP,calls]

theorem safeMask1 (ha : admitted e m a) (_he : Entry m a) : Safe e a (mask1Log e a) := by
  apply localSafe ha
  · simp [mask1Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [mask1Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [mask1Log,quiet,rwEvent,row,atSP,calls]

theorem safeAdd1 (ha : admitted e m a) (he : Entry m a) : Safe e a (add1Log e a) := by
  apply localSafe ha
  · simp [add1Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [add1Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (cellSpan he 1 (by decide)).fit (cellSpan he 1 (by decide)).rd
  · simp [add1Log,quiet,rwEvent,row,atSP,calls]

theorem safeCompare1 (ha : admitted e m a) (_he : Entry m a) : Safe e a (compare1Log e a) := by
  apply localSafe ha
  · simp [compare1Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [compare1Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [compare1Log,quiet,rwEvent,row,atSP,calls]

theorem safeSelect1 (ha : admitted e m a) (_he : Entry m a) : Safe e a (select1Log e a) := by
  apply localSafe ha
  · simp [select1Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [select1Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [select1Log,quiet,rwEvent,row,atSP,calls]

theorem safeMask2 (ha : admitted e m a) (_he : Entry m a) : Safe e a (mask2Log e a) := by
  apply localSafe ha
  · simp [mask2Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [mask2Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [mask2Log,quiet,rwEvent,row,atSP,calls]

theorem safeAdd2 (ha : admitted e m a) (he : Entry m a) : Safe e a (add2Log e a) := by
  apply localSafe ha
  · simp [add2Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [add2Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (cellSpan he 6 (by decide)).fit (cellSpan he 6 (by decide)).rd
  · simp [add2Log,quiet,rwEvent,row,atSP,calls]

theorem safeCompare2 (ha : admitted e m a) (_he : Entry m a) : Safe e a (compare2Log e a) := by
  apply localSafe ha
  · simp [compare2Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [compare2Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [compare2Log,quiet,rwEvent,row,atSP,calls]

theorem safeSelect2 (ha : admitted e m a) (_he : Entry m a) : Safe e a (select2Log e a) := by
  apply localSafe ha
  · simp [select2Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [select2Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [select2Log,quiet,rwEvent,row,atSP,calls]

theorem safeMask3 (ha : admitted e m a) (_he : Entry m a) : Safe e a (mask3Log e a) := by
  apply localSafe ha
  · simp [mask3Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [mask3Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [mask3Log,quiet,rwEvent,row,atSP,calls]

theorem safeAdd3 (ha : admitted e m a) (he : Entry m a) : Safe e a (add3Log e a) := by
  apply localSafe ha
  · simp [add3Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [add3Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (cellSpan he 6 (by decide)).fit (cellSpan he 6 (by decide)).rd
  · simp [add3Log,quiet,rwEvent,row,atSP,calls]

theorem safeCompare3 (ha : admitted e m a) (_he : Entry m a) : Safe e a (compare3Log e a) := by
  apply localSafe ha
  · simp [compare3Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [compare3Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [compare3Log,quiet,rwEvent,row,atSP,calls]

theorem safeSelect3 (ha : admitted e m a) (_he : Entry m a) : Safe e a (select3Log e a) := by
  apply localSafe ha
  · simp [select3Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [select3Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [select3Log,quiet,rwEvent,row,atSP,calls]

theorem safeFinal (ha : admitted e m a) (_he : Entry m a) : Safe e a (finalLog e a) := by
  apply localSafe ha
  · simp [finalLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [finalLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [finalLog,quiet,rwEvent,row,atSP,calls]

theorem safeCommit0 (ha : admitted e m a) (he : Entry m a) : Safe e a (commit0Log e a) := by
  apply localSafe ha
  · simp [commit0Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [commit0Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (cellSpan he (finalIndex a+0) (by have := srcIndex a;omega)).fit (cellSpan he (finalIndex a+0) (by have := srcIndex a;omega)).rd
    · exact writePerm (cellSpan he 11 (by decide)).fit (cellSpan he 11 (by decide)).wr
  · simp [commit0Log,quiet,rwEvent,row,atSP,calls]

theorem safeCommit1 (ha : admitted e m a) (he : Entry m a) : Safe e a (commit1Log e a) := by
  apply localSafe ha
  · simp [commit1Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [commit1Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (cellSpan he (finalIndex a+1) (by have := srcIndex a;omega)).fit (cellSpan he (finalIndex a+1) (by have := srcIndex a;omega)).rd
    · exact writePerm (cellSpan he 12 (by decide)).fit (cellSpan he 12 (by decide)).wr
  · simp [commit1Log,quiet,rwEvent,row,atSP,calls]

theorem safeCommit2 (ha : admitted e m a) (he : Entry m a) : Safe e a (commit2Log e a) := by
  apply localSafe ha
  · simp [commit2Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [commit2Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (cellSpan he (finalIndex a+2) (by have := srcIndex a;omega)).fit (cellSpan he (finalIndex a+2) (by have := srcIndex a;omega)).rd
    · exact writePerm (cellSpan he 13 (by decide)).fit (cellSpan he 13 (by decide)).wr
  · simp [commit2Log,quiet,rwEvent,row,atSP,calls]

theorem safeCommit3 (ha : admitted e m a) (he : Entry m a) : Safe e a (commit3Log e a) := by
  apply localSafe ha
  · simp [commit3Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [commit3Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (cellSpan he (finalIndex a+3) (by have := srcIndex a;omega)).fit (cellSpan he (finalIndex a+3) (by have := srcIndex a;omega)).rd
    · exact writePerm (cellSpan he 14 (by decide)).fit (cellSpan he 14 (by decide)).wr
  · simp [commit3Log,quiet,rwEvent,row,atSP,calls]

theorem safeCommit4 (ha : admitted e m a) (he : Entry m a) : Safe e a (commit4Log e a) := by
  apply localSafe ha
  · simp [commit4Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [commit4Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (cellSpan he (finalIndex a+4) (by have := srcIndex a;omega)).fit (cellSpan he (finalIndex a+4) (by have := srcIndex a;omega)).rd
    · exact writePerm (cellSpan he 15 (by decide)).fit (cellSpan he 15 (by decide)).wr
  · simp [commit4Log,quiet,rwEvent,row,atSP,calls]

theorem safeWriteBits (ha : admitted e m a) (he : Entry m a) : Safe e a (writebitsLog e a) := by
  apply localSafe ha
  · simp [writebitsLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [writebitsLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (cellSpan he 0 (by decide)).fit (cellSpan he 0 (by decide)).wr
  · simp [writebitsLog,quiet,rwEvent,row,atSP,calls]

theorem safeMove0 (ha : admitted e m a) (he : Entry m a) : Safe e a (move0Log e a) := by
  apply localSafe ha
  · simp [move0Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [move0Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (cellSpan he 6 (by decide)).fit (cellSpan he 6 (by decide)).rd
    · exact writePerm (cellSpan he 1 (by decide)).fit (cellSpan he 1 (by decide)).wr
  · simp [move0Log,quiet,rwEvent,row,atSP,calls]

theorem safeMove1 (ha : admitted e m a) (he : Entry m a) : Safe e a (move1Log e a) := by
  apply localSafe ha
  · simp [move1Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [move1Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (cellSpan he 7 (by decide)).fit (cellSpan he 7 (by decide)).rd
    · exact writePerm (cellSpan he 2 (by decide)).fit (cellSpan he 2 (by decide)).wr
  · simp [move1Log,quiet,rwEvent,row,atSP,calls]

theorem safeMove2 (ha : admitted e m a) (he : Entry m a) : Safe e a (move2Log e a) := by
  apply localSafe ha
  · simp [move2Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [move2Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (cellSpan he 8 (by decide)).fit (cellSpan he 8 (by decide)).rd
    · exact writePerm (cellSpan he 3 (by decide)).fit (cellSpan he 3 (by decide)).wr
  · simp [move2Log,quiet,rwEvent,row,atSP,calls]

theorem safeMove3 (ha : admitted e m a) (he : Entry m a) : Safe e a (move3Log e a) := by
  apply localSafe ha
  · simp [move3Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [move3Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (cellSpan he 9 (by decide)).fit (cellSpan he 9 (by decide)).rd
    · exact writePerm (cellSpan he 4 (by decide)).fit (cellSpan he 4 (by decide)).wr
  · simp [move3Log,quiet,rwEvent,row,atSP,calls]

theorem safeMove4 (ha : admitted e m a) (he : Entry m a) : Safe e a (move4Log e a) := by
  apply localSafe ha
  · simp [move4Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [move4Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (cellSpan he 10 (by decide)).fit (cellSpan he 10 (by decide)).rd
    · exact writePerm (cellSpan he 5 (by decide)).fit (cellSpan he 5 (by decide)).wr
  · simp [move4Log,quiet,rwEvent,row,atSP,calls]

theorem safeNew (ha : admitted e m a) (_he : Entry m a) : Safe e a (newLog e a) := by
  apply localSafe ha
  · simp [newLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [newLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [newLog,quiet,rwEvent,row,atSP,calls]

theorem safeEpoch (ha : admitted e m a) (he : Entry m a) : Safe e a (epochLog e a) := by
  apply localSafe ha
  · simp [epochLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [epochLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (cellSpan he 6 (by decide)).fit (cellSpan he 6 (by decide)).wr
  · simp [epochLog,quiet,rwEvent,row,atSP,calls]

theorem safeLocate (ha : admitted e m a) (_he : Entry m a) : Safe e a (locateLog e a) := by
  apply localSafe ha
  · simp [locateLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [locateLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [locateLog,quiet,rwEvent,row,atSP,calls]

theorem safeRoot0 (ha : admitted e m a) (he : Entry m a) : Safe e a (root0Log e a) := by
  apply localSafe ha
  · simp [root0Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [root0Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (tableSpan he (rowIndex a) 0 (indexLt a) (by decide)).fit (tableSpan he (rowIndex a) 0 (indexLt a) (by decide)).rd
    · exact writePerm (cellSpan he 7 (by decide)).fit (cellSpan he 7 (by decide)).wr
  · simp [root0Log,quiet,rwEvent,row,atSP,calls]

theorem safeRoot1 (ha : admitted e m a) (he : Entry m a) : Safe e a (root1Log e a) := by
  apply localSafe ha
  · simp [root1Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [root1Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (tableSpan he (rowIndex a) 1 (indexLt a) (by decide)).fit (tableSpan he (rowIndex a) 1 (indexLt a) (by decide)).rd
    · exact writePerm (cellSpan he 8 (by decide)).fit (cellSpan he 8 (by decide)).wr
  · simp [root1Log,quiet,rwEvent,row,atSP,calls]

theorem safeRoot2 (ha : admitted e m a) (he : Entry m a) : Safe e a (root2Log e a) := by
  apply localSafe ha
  · simp [root2Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [root2Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (tableSpan he (rowIndex a) 2 (indexLt a) (by decide)).fit (tableSpan he (rowIndex a) 2 (indexLt a) (by decide)).rd
    · exact writePerm (cellSpan he 9 (by decide)).fit (cellSpan he 9 (by decide)).wr
  · simp [root2Log,quiet,rwEvent,row,atSP,calls]

theorem safeRoot3 (ha : admitted e m a) (he : Entry m a) : Safe e a (root3Log e a) := by
  apply localSafe ha
  · simp [root3Log,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [root3Log,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (tableSpan he (rowIndex a) 3 (indexLt a) (by decide)).fit (tableSpan he (rowIndex a) 3 (indexLt a) (by decide)).rd
    · exact writePerm (cellSpan he 10 (by decide)).fit (cellSpan he 10 (by decide)).wr
  · simp [root3Log,quiet,rwEvent,row,atSP,calls]

theorem safeDone (ha : admitted e m a) (he : Entry m a) : Safe e a (doneLog e a) := by
  apply localSafe ha
  · simp [doneLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [doneLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he).fit (outSpan he).wr
  · simp [doneLog,quiet,rwEvent,row,atSP,calls]

theorem safeSlotError (ha : admitted e m a) (he : Entry m a) : Safe e a (sloterrorLog e a) := by
  apply localSafe ha
  · simp [sloterrorLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [sloterrorLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he).fit (outSpan he).wr
  · simp [sloterrorLog,quiet,rwEvent,row,atSP,calls]

theorem safeOverflow (ha : admitted e m a) (he : Entry m a) : Safe e a (overflowLog e a) := by
  apply localSafe ha
  · simp [overflowLog,quiet,rwEvent,row,atSP]
  · intro d hd
    simp only [overflowLog,quiet,rwEvent,row,atSP,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he).fit (outSpan he).wr
  · simp [overflowLog,quiet,rwEvent,row,atSP,calls]


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) :
    Safe e a (blockLog e a x) := by
  cases x with
  | doubleLeft => exact safeDoubleLeft ha he
  | tripleLeft => exact safeTripleLeft ha he
  | twiceTotal => exact safeTwiceTotal ha he
  | threshold => exact safeThreshold ha he
  | genesis => exact safeGenesis ha he
  | back => exact safeBack ha he
  | previousSlot => exact safePreviousSlot ha he
  | previousLimit => exact safePreviousLimit ha he
  | markPrevious => exact safeMarkPrevious ha he
  | doubleRight => exact safeDoubleRight ha he
  | tripleRight => exact safeTripleRight ha he
  | currentTest => exact safeCurrentTest ha he
  | currentSlot => exact safeCurrentSlot ha he
  | currentLimit => exact safeCurrentLimit ha he
  | markCurrent => exact safeMarkCurrent ha he
  | begin => exact safeBegin ha he
  | mask0 => exact safeMask0 ha he
  | add0 => exact safeAdd0 ha he
  | compare0 => exact safeCompare0 ha he
  | select0 => exact safeSelect0 ha he
  | mask1 => exact safeMask1 ha he
  | add1 => exact safeAdd1 ha he
  | compare1 => exact safeCompare1 ha he
  | select1 => exact safeSelect1 ha he
  | mask2 => exact safeMask2 ha he
  | add2 => exact safeAdd2 ha he
  | compare2 => exact safeCompare2 ha he
  | select2 => exact safeSelect2 ha he
  | mask3 => exact safeMask3 ha he
  | add3 => exact safeAdd3 ha he
  | compare3 => exact safeCompare3 ha he
  | select3 => exact safeSelect3 ha he
  | final => exact safeFinal ha he
  | commit0 => exact safeCommit0 ha he
  | commit1 => exact safeCommit1 ha he
  | commit2 => exact safeCommit2 ha he
  | commit3 => exact safeCommit3 ha he
  | commit4 => exact safeCommit4 ha he
  | writeBits => exact safeWriteBits ha he
  | move0 => exact safeMove0 ha he
  | move1 => exact safeMove1 ha he
  | move2 => exact safeMove2 ha he
  | move3 => exact safeMove3 ha he
  | move4 => exact safeMove4 ha he
  | new => exact safeNew ha he
  | epoch => exact safeEpoch ha he
  | locate => exact safeLocate ha he
  | root0 => exact safeRoot0 ha he
  | root1 => exact safeRoot1 ha he
  | root2 => exact safeRoot2 ha he
  | root3 => exact safeRoot3 ha he
  | done => exact safeDone ha he
  | slotError => exact safeSlotError ha he
  | overflow => exact safeOverflow ha he

theorem safeRoute (ha : admitted e m a) (he : Entry m a) :
    Safe e a (eventsLog e a path) := by
  induction path with
  | nil => apply localSafe ha <;> simp [eventsLog,calls]
  | cons x xs ih =>
    exact (safeBlock ha he x).join ih

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
