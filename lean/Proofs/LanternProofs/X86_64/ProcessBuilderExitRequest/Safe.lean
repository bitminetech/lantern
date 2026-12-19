import LanternProofs.ProcessBuilderExitRequest.Stored
import LanternProofs.X86_64.ProcessBuilderExitRequest.Logs
namespace Lantern.Proofs.X86_64.ProcessBuilderExitRequest

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderExitRequest
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}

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


variable {pos : Nat}

theorem safeInit (_ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.init)) : All e a (initData e a) := by
  intro d hd
  simp only [initData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (fieldSpan he).fit (fieldSpan he).rd
  · exact readPerm (sizeSpan he).fit (sizeSpan he).rd

theorem safeSearch (_ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.search idx)) : All e a (searchData e a idx) := by
  intro d hd
  simp only [searchData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeBeginKey (_ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.beginKey idx)) : All e a (beginkeyData e a idx) := by
  intro d hd
  simp only [beginkeyData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeKeyAt (_ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.keyAt idx k)) : All e a (keyatData e a idx k) := by
  obtain ⟨hi,hk,le⟩ := hp
  intro d hd
  simp only [keyatData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (keySpan he hi hk le).fit (keySpan he hi hk le).rd
  · exact readPerm (wantSpan he hk le).fit (wantSpan he hk le).rd

theorem safeKeyNext (_ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.keyNext idx k)) : All e a (keynextData e a idx k) := by
  intro d hd
  simp only [keynextData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeHit (_ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.hit idx)) : All e a (hitData e a idx) := by
  intro d hd
  simp only [hitData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeAdvance (_ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.advance idx)) : All e a (advanceData e a idx) := by
  intro d hd
  simp only [advanceData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeCheckDeposit (_ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.checkDeposit idx)) : All e a (checkdepositData e a idx) := by
  have hi : idx < a.size := hp
  intro d hd
  simp only [checkdepositData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (depositSpan he hi).fit (depositSpan he hi).rd
  · exact readPerm (finalSpan he).fit (finalSpan he).rd

theorem safeCheckExit (_ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.checkExit idx)) : All e a (checkexitData e a idx) := by
  have hi : idx < a.size := hp
  intro d hd
  simp only [checkexitData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (withdrawSpan he hi).fit (withdrawSpan he hi).rd

theorem safeBeginAddress (_ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.beginAddress idx)) : All e a (beginaddressData e a idx) := by
  intro d hd
  simp only [beginaddressData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeAddressAt (_ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.addressAt idx k)) : All e a (addressatData e a idx k) := by
  obtain ⟨hi,hk⟩ := hp
  intro d hd
  simp only [addressatData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (addressSpan he hi hk).fit (addressSpan he hi hk).rd
  · exact readPerm (sourceSpan he hk).fit (sourceSpan he hk).rd

theorem safeAddressNext (_ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.addressNext idx k)) : All e a (addressnextData e a idx k) := by
  intro d hd
  simp only [addressnextData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeBeginQueue (_ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.beginQueue idx)) : All e a (beginqueueData e a idx) := by
  intro d hd
  simp only [beginqueueData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (headerSpan he).fit (headerSpan he).rd
  · exact readPerm (countSpan he).fit (countSpan he).rd

theorem safeQueue (_ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.queue idx pos acc)) : All e a (queueData e a idx pos acc) := by
  intro d hd
  simp only [queueData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeOwner (_ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.owner false idx pos acc)) : All e a (ownerData e a idx pos acc) := by
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < a.count at hj
  intro d hd
  simp only [ownerData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (indexSpan he (pay:=false) hj).fit (indexSpan he (pay:=false) hj).rd

theorem safeCredit (_ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.credit false idx pos acc)) : All e a (creditData e a idx pos acc) := by
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < a.count at hj
  intro d hd
  simp only [creditData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (amountSpan he (pay:=false) hj).fit (amountSpan he (pay:=false) hj).rd

theorem safeBump (_ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.bump false idx pos acc)) : All e a (bumpData e a idx pos acc) := by
  intro d hd
  simp only [bumpData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeBeginPay (_ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.beginPay idx acc)) : All e a (beginpayData e a idx acc) := by
  intro d hd
  simp only [beginpayData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safePayOwner (_ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.owner true idx pos acc)) : All e a (payownerData e a idx pos acc) := by
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < length a at hj
  intro d hd
  simp only [payownerData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (indexSpan he (pay:=true) hj).fit (indexSpan he (pay:=true) hj).rd

theorem safePayCredit (_ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.credit true idx pos acc)) : All e a (paycreditData e a idx pos acc) := by
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < length a at hj
  intro d hd
  simp only [paycreditData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact readPerm (amountSpan he (pay:=true) hj).fit (amountSpan he (pay:=true) hj).rd

theorem safePayBump (_ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.bump true idx pos acc)) : All e a (paybumpData e a idx pos acc) := by
  intro d hd
  simp only [paybumpData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeBalance (_ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.balance idx acc)) : All e a (balanceData e a idx acc) := by
  intro d hd
  simp only [balanceData,List.mem_cons,List.not_mem_nil,or_false] at hd

theorem safeEpochAt (_ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.epochAt idx)) : All e a (epochatData e a idx) := by
  intro d hd
  simp only [epochatData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl
  · exact readPerm (slotSpan he).fit (slotSpan he).rd
  · exact readPerm (delaySpan he).fit (delaySpan he).rd

theorem safeWrite (_ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.write idx)) : All e a (writeData e a idx) := by
  obtain ⟨hi,small⟩ := hp
  unfold cap at small
  intro d hd
  simp only [writeData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (exitSpan he hi).fit (exitSpan he hi).wr

theorem safeValid (_ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.valid)) : All e a (validData e a) := by
  intro d hd
  simp only [validData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (outSpan he).fit (outSpan he).wr

theorem safeInvalid (_ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.invalid)) : All e a (invalidData e a) := by
  intro d hd
  simp only [invalidData,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl
  · exact writePerm (outSpan he).fit (outSpan he).wr

theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted a x) :
    All e a (blockData e a x) := by
  cases x with
  | «init» => exact safeInit ha he ok
  | «search» idx => exact safeSearch ha he ok
  | «beginKey» idx => exact safeBeginKey ha he ok
  | «keyAt» idx k => exact safeKeyAt ha he ok
  | «keyNext» idx k => exact safeKeyNext ha he ok
  | «hit» idx => exact safeHit ha he ok
  | «advance» idx => exact safeAdvance ha he ok
  | «checkDeposit» idx => exact safeCheckDeposit ha he ok
  | «checkExit» idx => exact safeCheckExit ha he ok
  | «beginAddress» idx => exact safeBeginAddress ha he ok
  | «addressAt» idx k => exact safeAddressAt ha he ok
  | «addressNext» idx k => exact safeAddressNext ha he ok
  | «beginQueue» idx => exact safeBeginQueue ha he ok
  | «queue» idx pos acc => exact safeQueue ha he ok
  | «owner» pay idx pos acc =>
    cases pay
    · exact safeOwner ha he ok
    · exact safePayOwner ha he ok
  | «credit» pay idx pos acc =>
    cases pay
    · exact safeCredit ha he ok
    · exact safePayCredit ha he ok
  | «bump» pay idx pos acc =>
    cases pay
    · exact safeBump ha he ok
    · exact safePayBump ha he ok
  | «beginPay» idx acc => exact safeBeginPay ha he ok
  | «balance» idx acc => exact safeBalance ha he ok
  | «epochAt» idx => exact safeEpochAt ha he ok
  | «write» idx => exact (safeWrite ha he ok).app (safeValid ha he True.intro)
  | «valid» => exact safeValid ha he ok
  | «invalid» => exact safeInvalid ha he ok
  | done _ => contradiction

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (ok : Allowed a path) :
    All e a (eventsData e a path) := by
  induction path with
  | nil => intro d hd;cases hd
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).app (ih rest)

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
