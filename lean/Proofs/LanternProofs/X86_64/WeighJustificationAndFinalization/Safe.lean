import LanternProofs.JustificationSchedule
import LanternProofs.X86_64.WeighJustificationAndFinalization.Logs

namespace Lantern.Proofs.X86_64.WeighJustificationAndFinalization

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.WeighJustificationAndFinalization
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}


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


theorem safeDoubleLeft (_ha : admitted e m a) (he : Entry m a) : All e a (doubleleftData e a) := by
  intro d hd
  simp only [doubleleftData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (prevSpan he).fit (prevSpan he).rd

theorem safeTripleLeft (_ha : admitted e m a) (_he : Entry m a) : All e a (tripleleftData e a) := by
  intro d hd
  simp only [tripleleftData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeTwiceTotal (_ha : admitted e m a) (he : Entry m a) : All e a (twicetotalData e a) := by
  intro d hd
  simp only [twicetotalData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (totalSpan he).fit (totalSpan he).rd

theorem safeThreshold (_ha : admitted e m a) (he : Entry m a) : All e a (thresholdData e a) := by
  intro d hd
  simp only [thresholdData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (slotSpan he).fit (slotSpan he).rd
  · exact readPerm (cellSpan he 0 (by decide)).fit (cellSpan he 0 (by decide)).rd

theorem safeGenesis (_ha : admitted e m a) (_he : Entry m a) : All e a (genesisData e a) := by
  intro d hd
  simp only [genesisData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeBack (_ha : admitted e m a) (_he : Entry m a) : All e a (backData e a) := by
  intro d hd
  simp only [backData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safePreviousSlot (_ha : admitted e m a) (he : Entry m a) : All e a (previousslotData e a) := by
  intro d hd
  simp only [previousslotData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (slotSpan he).fit (slotSpan he).rd

theorem safePreviousLimit (_ha : admitted e m a) (_he : Entry m a) : All e a (previouslimitData e a) := by
  intro d hd
  simp only [previouslimitData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeMarkPrevious (_ha : admitted e m a) (_he : Entry m a) : All e a (markpreviousData e a) := by
  intro d hd
  simp only [markpreviousData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeDoubleRight (_ha : admitted e m a) (he : Entry m a) : All e a (doublerightData e a) := by
  intro d hd
  simp only [doublerightData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (currSpan he).fit (currSpan he).rd

theorem safeTripleRight (_ha : admitted e m a) (_he : Entry m a) : All e a (triplerightData e a) := by
  intro d hd
  simp only [triplerightData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeCurrentTest (_ha : admitted e m a) (_he : Entry m a) : All e a (currenttestData e a) := by
  intro d hd
  simp only [currenttestData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeCurrentSlot (_ha : admitted e m a) (he : Entry m a) : All e a (currentslotData e a) := by
  intro d hd
  simp only [currentslotData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (slotSpan he).fit (slotSpan he).rd

theorem safeCurrentLimit (_ha : admitted e m a) (_he : Entry m a) : All e a (currentlimitData e a) := by
  intro d hd
  simp only [currentlimitData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeMarkCurrent (_ha : admitted e m a) (_he : Entry m a) : All e a (markcurrentData e a) := by
  intro d hd
  simp only [markcurrentData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeBegin (_ha : admitted e m a) (_he : Entry m a) : All e a (beginData e a) := by
  intro d hd
  simp only [beginData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeMask0 (_ha : admitted e m a) (_he : Entry m a) : All e a (mask0Data e a) := by
  intro d hd
  simp only [mask0Data,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeAdd0 (_ha : admitted e m a) (he : Entry m a) : All e a (add0Data e a) := by
  intro d hd
  simp only [add0Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (cellSpan he 1 (by decide)).fit (cellSpan he 1 (by decide)).rd

theorem safeCompare0 (_ha : admitted e m a) (_he : Entry m a) : All e a (compare0Data e a) := by
  intro d hd
  simp only [compare0Data,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeSelect0 (_ha : admitted e m a) (_he : Entry m a) : All e a (select0Data e a) := by
  intro d hd
  simp only [select0Data,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeMask1 (_ha : admitted e m a) (_he : Entry m a) : All e a (mask1Data e a) := by
  intro d hd
  simp only [mask1Data,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeAdd1 (_ha : admitted e m a) (he : Entry m a) : All e a (add1Data e a) := by
  intro d hd
  simp only [add1Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (cellSpan he 1 (by decide)).fit (cellSpan he 1 (by decide)).rd

theorem safeCompare1 (_ha : admitted e m a) (_he : Entry m a) : All e a (compare1Data e a) := by
  intro d hd
  simp only [compare1Data,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeSelect1 (_ha : admitted e m a) (_he : Entry m a) : All e a (select1Data e a) := by
  intro d hd
  simp only [select1Data,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeMask2 (_ha : admitted e m a) (_he : Entry m a) : All e a (mask2Data e a) := by
  intro d hd
  simp only [mask2Data,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeAdd2 (_ha : admitted e m a) (he : Entry m a) : All e a (add2Data e a) := by
  intro d hd
  simp only [add2Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (cellSpan he 6 (by decide)).fit (cellSpan he 6 (by decide)).rd

theorem safeCompare2 (_ha : admitted e m a) (_he : Entry m a) : All e a (compare2Data e a) := by
  intro d hd
  simp only [compare2Data,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeSelect2 (_ha : admitted e m a) (_he : Entry m a) : All e a (select2Data e a) := by
  intro d hd
  simp only [select2Data,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeMask3 (_ha : admitted e m a) (_he : Entry m a) : All e a (mask3Data e a) := by
  intro d hd
  simp only [mask3Data,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeAdd3 (_ha : admitted e m a) (he : Entry m a) : All e a (add3Data e a) := by
  intro d hd
  simp only [add3Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (cellSpan he 6 (by decide)).fit (cellSpan he 6 (by decide)).rd

theorem safeCompare3 (_ha : admitted e m a) (_he : Entry m a) : All e a (compare3Data e a) := by
  intro d hd
  simp only [compare3Data,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeSelect3 (_ha : admitted e m a) (_he : Entry m a) : All e a (select3Data e a) := by
  intro d hd
  simp only [select3Data,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeFinal (_ha : admitted e m a) (_he : Entry m a) : All e a (finalData e a) := by
  intro d hd
  simp only [finalData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeCommit0 (_ha : admitted e m a) (he : Entry m a) : All e a (commit0Data e a) := by
  intro d hd
  simp only [commit0Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (cellSpan he (finalIndex a+0) (by have := srcIndex a;omega)).fit (cellSpan he (finalIndex a+0) (by have := srcIndex a;omega)).rd
  · exact writePerm (cellSpan he 11 (by decide)).fit (cellSpan he 11 (by decide)).wr

theorem safeCommit1 (_ha : admitted e m a) (he : Entry m a) : All e a (commit1Data e a) := by
  intro d hd
  simp only [commit1Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (cellSpan he (finalIndex a+1) (by have := srcIndex a;omega)).fit (cellSpan he (finalIndex a+1) (by have := srcIndex a;omega)).rd
  · exact writePerm (cellSpan he 12 (by decide)).fit (cellSpan he 12 (by decide)).wr

theorem safeCommit2 (_ha : admitted e m a) (he : Entry m a) : All e a (commit2Data e a) := by
  intro d hd
  simp only [commit2Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (cellSpan he (finalIndex a+2) (by have := srcIndex a;omega)).fit (cellSpan he (finalIndex a+2) (by have := srcIndex a;omega)).rd
  · exact writePerm (cellSpan he 13 (by decide)).fit (cellSpan he 13 (by decide)).wr

theorem safeCommit3 (_ha : admitted e m a) (he : Entry m a) : All e a (commit3Data e a) := by
  intro d hd
  simp only [commit3Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (cellSpan he (finalIndex a+3) (by have := srcIndex a;omega)).fit (cellSpan he (finalIndex a+3) (by have := srcIndex a;omega)).rd
  · exact writePerm (cellSpan he 14 (by decide)).fit (cellSpan he 14 (by decide)).wr

theorem safeCommit4 (_ha : admitted e m a) (he : Entry m a) : All e a (commit4Data e a) := by
  intro d hd
  simp only [commit4Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (cellSpan he (finalIndex a+4) (by have := srcIndex a;omega)).fit (cellSpan he (finalIndex a+4) (by have := srcIndex a;omega)).rd
  · exact writePerm (cellSpan he 15 (by decide)).fit (cellSpan he 15 (by decide)).wr

theorem safeWriteBits (_ha : admitted e m a) (he : Entry m a) : All e a (writebitsData e a) := by
  intro d hd
  simp only [writebitsData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (cellSpan he 0 (by decide)).fit (cellSpan he 0 (by decide)).wr

theorem safeMove0 (_ha : admitted e m a) (he : Entry m a) : All e a (move0Data e a) := by
  intro d hd
  simp only [move0Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (cellSpan he 6 (by decide)).fit (cellSpan he 6 (by decide)).rd
  · exact writePerm (cellSpan he 1 (by decide)).fit (cellSpan he 1 (by decide)).wr

theorem safeMove1 (_ha : admitted e m a) (he : Entry m a) : All e a (move1Data e a) := by
  intro d hd
  simp only [move1Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (cellSpan he 7 (by decide)).fit (cellSpan he 7 (by decide)).rd
  · exact writePerm (cellSpan he 2 (by decide)).fit (cellSpan he 2 (by decide)).wr

theorem safeMove2 (_ha : admitted e m a) (he : Entry m a) : All e a (move2Data e a) := by
  intro d hd
  simp only [move2Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (cellSpan he 8 (by decide)).fit (cellSpan he 8 (by decide)).rd
  · exact writePerm (cellSpan he 3 (by decide)).fit (cellSpan he 3 (by decide)).wr

theorem safeMove3 (_ha : admitted e m a) (he : Entry m a) : All e a (move3Data e a) := by
  intro d hd
  simp only [move3Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (cellSpan he 9 (by decide)).fit (cellSpan he 9 (by decide)).rd
  · exact writePerm (cellSpan he 4 (by decide)).fit (cellSpan he 4 (by decide)).wr

theorem safeMove4 (_ha : admitted e m a) (he : Entry m a) : All e a (move4Data e a) := by
  intro d hd
  simp only [move4Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (cellSpan he 10 (by decide)).fit (cellSpan he 10 (by decide)).rd
  · exact writePerm (cellSpan he 5 (by decide)).fit (cellSpan he 5 (by decide)).wr

theorem safeNew (_ha : admitted e m a) (_he : Entry m a) : All e a (newData e a) := by
  intro d hd
  simp only [newData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeEpoch (_ha : admitted e m a) (he : Entry m a) : All e a (epochData e a) := by
  intro d hd
  simp only [epochData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (cellSpan he 6 (by decide)).fit (cellSpan he 6 (by decide)).wr

theorem safeLocate (_ha : admitted e m a) (_he : Entry m a) : All e a (locateData e a) := by
  intro d hd
  simp only [locateData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeRoot0 (_ha : admitted e m a) (he : Entry m a) : All e a (root0Data e a) := by
  intro d hd
  simp only [root0Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (tableSpan he (rowIndex a) 0 (indexLt a) (by decide)).fit (tableSpan he (rowIndex a) 0 (indexLt a) (by decide)).rd
  · exact writePerm (cellSpan he 7 (by decide)).fit (cellSpan he 7 (by decide)).wr

theorem safeRoot1 (_ha : admitted e m a) (he : Entry m a) : All e a (root1Data e a) := by
  intro d hd
  simp only [root1Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (tableSpan he (rowIndex a) 1 (indexLt a) (by decide)).fit (tableSpan he (rowIndex a) 1 (indexLt a) (by decide)).rd
  · exact writePerm (cellSpan he 8 (by decide)).fit (cellSpan he 8 (by decide)).wr

theorem safeRoot2 (_ha : admitted e m a) (he : Entry m a) : All e a (root2Data e a) := by
  intro d hd
  simp only [root2Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (tableSpan he (rowIndex a) 2 (indexLt a) (by decide)).fit (tableSpan he (rowIndex a) 2 (indexLt a) (by decide)).rd
  · exact writePerm (cellSpan he 9 (by decide)).fit (cellSpan he 9 (by decide)).wr

theorem safeRoot3 (_ha : admitted e m a) (he : Entry m a) : All e a (root3Data e a) := by
  intro d hd
  simp only [root3Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (tableSpan he (rowIndex a) 3 (indexLt a) (by decide)).fit (tableSpan he (rowIndex a) 3 (indexLt a) (by decide)).rd
  · exact writePerm (cellSpan he 10 (by decide)).fit (cellSpan he 10 (by decide)).wr

theorem safeDone (_ha : admitted e m a) (he : Entry m a) : All e a (doneData e a) := by
  intro d hd
  simp only [doneData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (outSpan he).fit (outSpan he).wr

theorem safeSlotError (_ha : admitted e m a) (he : Entry m a) : All e a (sloterrorData e a) := by
  intro d hd
  simp only [sloterrorData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (outSpan he).fit (outSpan he).wr

theorem safeOverflow (_ha : admitted e m a) (he : Entry m a) : All e a (overflowData e a) := by
  intro d hd
  simp only [overflowData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (outSpan he).fit (outSpan he).wr


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) :
    All e a (blockData e a x) := by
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
    All e a (eventsData e a path) := by
  induction path with
  | nil => intro d hd;cases hd
  | cons x xs ih =>
    exact (safeBlock ha he x).app ih

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
