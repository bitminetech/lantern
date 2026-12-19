import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.ReadFlag
import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Logs

namespace Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetValidatorsSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}


open Lantern.Reference.GetBuilderWithdrawals (Answer)
variable {path : Tape} {ans : Answer} {pos : Nat} {batch : Batch}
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


theorem outPerm (fit : Fits p n) (dest : ∀ q, Within p n q → Writable a q) :
    Safe e a ⟨false,addr p,n⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inr (dest _ (within_of_add fit (List.mem_range.mp hj)))

theorem safeScratch (_ha : admitted e m a) (he : Entry m a) : All e a (scratchData e a) := by
  intro d hd
  simp only [scratchData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (scratchSpan he).fit (scratchSpan he).rd

theorem safeLimit (_ha : admitted e m a) (he : Entry m a) : All e a (limitData e a) := by
  intro d hd
  simp only [limitData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (priorSpan he (off:=16) (by decide) (by omega)).fit (priorSpan he (off:=16) (by decide) (by omega)).rd

theorem safeInit (_ha : admitted e m a) (he : Entry m a) : All e a (initData e a) := by
  intro d hd
  simp only [initData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · exact readPerm (indexSpan he).fit (indexSpan he).rd
  · exact writePerm (outSpan he (off:=0) (by decide) (by decide)).fit (outSpan he (off:=0) (by decide) (by decide)).wr
  · exact writePerm (outSpan he (off:=8) (by decide) (by decide)).fit (outSpan he (off:=8) (by decide) (by decide)).wr
  · exact writePerm (outSpan he (off:=16) (by decide) (by decide)).fit (outSpan he (off:=16) (by decide) (by decide)).wr
  · exact writePerm (outSpan he (off:=24) (by decide) (by decide)).fit (outSpan he (off:=24) (by decide) (by decide)).wr
  · exact writePerm (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr

theorem safePrep (_ha : admitted e m a) (he : Entry m a) : All e a (prepData e a) := by
  intro d hd
  simp only [prepData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (cursorSpan he).fit (cursorSpan he).rd

theorem safeBound (_ha : admitted e m a) (he : Entry m a) : All e a (boundData e a) := by
  intro d hd
  simp only [boundData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact outPerm (outSpan he (off:=8) (by decide) (by decide)).fit (outSpan he (off:=8) (by decide) (by decide)).wr

theorem safeCount (_ha : admitted e m a) (he : Entry m a) : All e a (countData e a) := by
  intro d hd
  simp only [countData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (fieldSpan he (off:=8) (by decide) (by decide)).fit (fieldSpan he (off:=8) (by decide) (by decide)).rd

theorem safeFull (_ha : admitted e m a) (he : Entry m a) : All e a (fullData e a) := by
  intro d hd
  simp only [fullData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (priorSpan he (off:=16) (by decide) (by omega)).fit (priorSpan he (off:=16) (by decide) (by omega)).rd
  · exact outPerm (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr

theorem safeValid (_ha : admitted e m a) (he : Entry m a) : All e a (validData e a) := by
  intro d hd
  simp only [validData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (fieldSpan he (off:=8) (by decide) (by decide)).fit (fieldSpan he (off:=8) (by decide) (by decide)).rd

theorem safeOpen (_ha : admitted e m a) (_he : Entry m a) : All e a (openData e a) := by
  intro d hd
  simp only [openData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safePT (_ha : admitted e m a) (_he : Entry m a) : All e a (ptData e a) := by
  intro d hd
  simp only [ptData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safePK (_ha : admitted e m a) (he : Entry m a) (hj : j < a.used) : All e a (pkData e a j) := by
  intro d hd
  simp only [pkData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (priorAligned he hj (off:=32) (by decide) (by decide)).fit (priorAligned he hj (off:=32) (by decide) (by decide)).rd

theorem safePA (_ha : admitted e m a) (he : Entry m a) (hj : j < a.used) : All e a (paData e a j) := by
  intro d hd
  simp only [paData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (priorAligned he hj (off:=64) (by decide) (by decide)).fit (priorAligned he hj (off:=64) (by decide) (by decide)).rd

theorem safePN (_ha : admitted e m a) (_he : Entry m a) : All e a (pnData e a) := by
  intro d hd
  simp only [pnData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeSwitch (_ha : admitted e m a) (he : Entry m a) : All e a (switchData e a) := by
  intro d hd
  simp only [switchData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact outPerm (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr

theorem safeWT (_ha : admitted e m a) (_he : Entry m a) : All e a (wtData e a) := by
  intro d hd
  simp only [wtData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeWK (_ha : admitted e m a) (he : Entry m a) (hj : j < limit a) : All e a (wkData e a j) := by
  intro d hd
  simp only [wkData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact outPerm (destSpan he (i:=j) hj (n:=8) (off:=48) (by decide) (by decide)).fit (destSpan he (i:=j) hj (n:=8) (off:=48) (by decide) (by decide)).wr

theorem safeWA (_ha : admitted e m a) (he : Entry m a) (hj : j < limit a) : All e a (waData e a j) := by
  intro d hd
  simp only [waData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact outPerm (destSpan he (i:=j) hj (n:=8) (off:=80) (by decide) (by decide)).fit (destSpan he (i:=j) hj (n:=8) (off:=80) (by decide) (by decide)).wr

theorem safeWN (_ha : admitted e m a) (_he : Entry m a) : All e a (wnData e a) := by
  intro d hd
  simp only [wnData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeBalance (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (balanceData e a idx) := by
  intro d hd
  simp only [balanceData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (fieldSpan he (off:=16) (by decide) (by decide)).fit (fieldSpan he (off:=16) (by decide) (by decide)).rd
  · exact readPerm (accountSpan he hi).fit (accountSpan he hi).rd

theorem safePrefixTest (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (prefixtestData e a idx) := by
  intro d hd
  simp only [prefixtestData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (fieldSpan he (off:=0) (by decide) (by decide)).fit (fieldSpan he (off:=0) (by decide) (by decide)).rd
  · exact readPerm (itemSpan he hi (off:=48) (n:=1) (by decide)).fit (itemSpan he hi (off:=48) (n:=1) (by decide)).rd

theorem safeOther (_ha : admitted e m a) (_he : Entry m a) : All e a (otherData e a) := by
  intro d hd
  simp only [otherData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeDue (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (dueData e a idx) := by
  intro d hd
  simp only [dueData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (slotSpan he).fit (slotSpan he).rd
  · exact readPerm (itemAligned he hi (off:=120) (by decide) (by decide)).fit (itemAligned he hi (off:=120) (by decide) (by decide)).rd

theorem safePositive (_ha : admitted e m a) (_he : Entry m a) : All e a (positiveData e a) := by
  intro d hd
  simp only [positiveData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeDirect (_ha : admitted e m a) (_he : Entry m a) : All e a (directData e a) := by
  intro d hd
  simp only [directData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeCap (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (capData e a idx) := by
  intro d hd
  simp only [capData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (itemSpan he hi (off:=48) (n:=1) (by decide)).fit (itemSpan he hi (off:=48) (n:=1) (by decide)).rd

theorem safeGrow (_ha : admitted e m a) (_he : Entry m a) : All e a (growData e a) := by
  intro d hd
  simp only [growData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeEffectiveTest (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) : All e a (effectivetestData e a idx) := by
  intro d hd
  simp only [effectivetestData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (itemAligned he hi (off:=80) (by decide) (by decide)).fit (itemAligned he hi (off:=80) (by decide) (by decide)).rd

theorem safeExcess (_ha : admitted e m a) (_he : Entry m a) : All e a (excessData e a) := by
  intro d hd
  simp only [excessData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeReduce (_ha : admitted e m a) (_he : Entry m a) : All e a (reduceData e a) := by
  intro d hd
  simp only [reduceData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeCheck (_ha : admitted e m a) (he : Entry m a) : All e a (checkData e a) := by
  intro d hd
  simp only [checkData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact outPerm (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr
  · exact outPerm (outSpan he (off:=0) (by decide) (by decide)).fit (outSpan he (off:=0) (by decide) (by decide)).wr

theorem safePay (_ha : admitted e m a) (he : Entry m a) (space : pos < limit a) : All e a (payData e a pos) := by
  intro d hd
  simp only [payData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · exact writePerm (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=40) (n:=8) (by decide) (by decide)).wr
  · exact writePerm (outSpan he (off:=0) (by decide) (by decide)).fit (outSpan he (off:=0) (by decide) (by decide)).wr
  · exact writePerm (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=48) (n:=8) (by decide) (by decide)).wr
  · exact writePerm (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=80) (n:=8) (by decide) (by decide)).wr

theorem safeAddress0 (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) (space : pos < limit a) : All e a (address0Data e a idx pos) := by
  intro d hd
  simp only [address0Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (itemSpan he hi (off:=60) (n:=8) (by decide)).fit (itemSpan he hi (off:=60) (n:=8) (by decide)).rd
  · exact writePerm (destSpan he space (off:=56) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=56) (n:=8) (by decide) (by decide)).wr

theorem safeAddress1 (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) (space : pos < limit a) : All e a (address1Data e a idx pos) := by
  intro d hd
  simp only [address1Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (itemSpan he hi (off:=68) (n:=8) (by decide)).fit (itemSpan he hi (off:=68) (n:=8) (by decide)).rd
  · exact writePerm (destSpan he space (off:=64) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=64) (n:=8) (by decide) (by decide)).wr

theorem safeAddress2 (_ha : admitted e m a) (he : Entry m a) (hi : idx < a.validators) (space : pos < limit a) : All e a (address2Data e a idx pos) := by
  intro d hd
  simp only [address2Data,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (itemSpan he hi (off:=76) (n:=4) (by decide)).fit (itemSpan he hi (off:=76) (n:=4) (by decide)).rd
  · exact writePerm (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).fit (destSpan he space (off:=72) (n:=8) (by decide) (by decide)).wr

theorem safeBump (_ha : admitted e m a) (he : Entry m a) : All e a (bumpData e a) := by
  intro d hd
  simp only [bumpData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact outPerm (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr
  · exact writePerm (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr

theorem safeCycle (_ha : admitted e m a) (he : Entry m a) : All e a (cycleData e a) := by
  intro d hd
  simp only [cycleData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (fieldSpan he (off:=8) (by decide) (by decide)).fit (fieldSpan he (off:=8) (by decide) (by decide)).rd

theorem safeWrap (_ha : admitted e m a) (_he : Entry m a) : All e a (wrapData e a) := by
  intro d hd
  simp only [wrapData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeIncrement (_ha : admitted e m a) (he : Entry m a) : All e a (incrementData e a) := by
  intro d hd
  simp only [incrementData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact outPerm (outSpan he (off:=8) (by decide) (by decide)).fit (outSpan he (off:=8) (by decide) (by decide)).wr
  · exact writePerm (outSpan he (off:=8) (by decide) (by decide)).fit (outSpan he (off:=8) (by decide) (by decide)).wr

theorem safeDone (_ha : admitted e m a) (_he : Entry m a) : All e a (doneData e a) := by
  intro d hd
  simp only [doneData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeShort (_ha : admitted e m a) (_he : Entry m a) : All e a (shortData e a) := by
  intro d hd
  simp only [shortData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeInvalid (_ha : admitted e m a) (_he : Entry m a) : All e a (invalidData e a) := by
  intro d hd
  simp only [invalidData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeBad (_ha : admitted e m a) (_he : Entry m a) : All e a (badData e a) := by
  intro d hd
  simp only [badData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeOverflow (_ha : admitted e m a) (_he : Entry m a) : All e a (overflowData e a) := by
  intro d hd
  simp only [overflowData,List.mem_cons,List.not_mem_nil,or_false] at hd


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted a x) :
    All e a (blockData e a x) := by
  cases x with
  | scratch => exact safeScratch ha he
  | limitCheck => exact safeLimit ha he
  | init => exact safeInit ha he
  | prep => exact safePrep ha he
  | bound => exact safeBound ha he
  | count => exact safeCount ha he
  | full => exact safeFull ha he
  | valid => exact safeValid ha he
  | start => exact safeOpen ha he
  | test p =>
    cases p
    · exact safeWT ha he
    · exact safePT ha he
  | key p j =>
    cases p
    · exact safeWK ha he ok
    · exact safePK ha he ok
  | amount p j =>
    cases p
    · exact safeWA ha he ok
    · exact safePA ha he ok
  | step p =>
    cases p
    · exact safeWN ha he
    · exact safePN ha he
  | switch => exact safeSwitch ha he
  | balance idx => exact safeBalance ha he ok
  | prefixTest idx => exact safePrefixTest ha he ok
  | other => exact safeOther ha he
  | due idx => exact safeDue ha he ok
  | positive => exact safePositive ha he
  | direct => exact safeDirect ha he
  | cap idx => exact safeCap ha he ok
  | grow => exact safeGrow ha he
  | effectiveTest idx => exact safeEffectiveTest ha he ok
  | excess => exact safeExcess ha he
  | reduce => exact safeReduce ha he
  | check => exact safeCheck ha he
  | pay pos => exact safePay ha he ok
  | address0 idx pos => exact safeAddress0 ha he ok.1 ok.2
  | address1 idx pos => exact safeAddress1 ha he ok.1 ok.2
  | address2 idx pos => exact safeAddress2 ha he ok.1 ok.2
  | bump => exact safeBump ha he
  | cycle => exact safeCycle ha he
  | wrap => exact safeWrap ha he
  | increment => exact safeIncrement ha he
  | done => exact safeDone ha he
  | short => exact safeShort ha he
  | invalid => exact safeInvalid ha he
  | bad => exact safeBad ha he
  | overflow => exact safeOverflow ha he

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (ok : Allowed a path) :
    All e a (eventsData e a path) := by
  induction path with
  | nil => intro d hd;cases hd
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).app (ih rest)

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
