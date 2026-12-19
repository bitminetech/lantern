import LanternProofs.ProcessBuilderExitRequest.Stored
import LanternProofs.ARM64.ProcessBuilderExitRequest.Logs
namespace Lantern.Proofs.ARM64.ProcessBuilderExitRequest

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.ProcessBuilderExitRequest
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



variable {pos : Nat}

theorem safeInit (ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.init)) : Safe e a (initLog e a) := by
  apply localSafe ha
  · simp [initLog,ev,rd,wr]
  · intro d hd
    simp only [initLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (fieldSpan he).fit (fieldSpan he).rd
    · exact readPerm (sizeSpan he).fit (sizeSpan he).rd
  · simp [initLog,ev,rd,wr,calls]

theorem safeSearch (ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.search idx)) : Safe e a (searchLog e a idx) := by
  apply localSafe ha
  · simp [searchLog,ev,rd,wr]
  · intro d hd
    simp only [searchLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [searchLog,ev,rd,wr,calls]

theorem safeBeginKey (ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.beginKey idx)) : Safe e a (beginkeyLog e a idx) := by
  apply localSafe ha
  · simp [beginkeyLog,ev,rd,wr]
  · intro d hd
    simp only [beginkeyLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [beginkeyLog,ev,rd,wr,calls]

theorem safeKeyAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.keyAt idx k)) : Safe e a (keyatLog e a idx k) := by
  obtain ⟨hi,hk,le⟩ := hp
  apply localSafe ha
  · simp [keyatLog,ev,rd,wr]
  · intro d hd
    simp only [keyatLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (keySpan he hi hk le).fit (keySpan he hi hk le).rd
    · exact readPerm (wantSpan he hk le).fit (wantSpan he hk le).rd
  · simp [keyatLog,ev,rd,wr,calls]

theorem safeKeyNext (ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.keyNext idx k)) : Safe e a (keynextLog e a idx k) := by
  apply localSafe ha
  · simp [keynextLog,ev,rd,wr]
  · intro d hd
    simp only [keynextLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [keynextLog,ev,rd,wr,calls]

theorem safeHit (ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.hit idx)) : Safe e a (hitLog e a idx) := by
  apply localSafe ha
  · simp [hitLog,ev,rd,wr]
  · intro d hd
    simp only [hitLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [hitLog,ev,rd,wr,calls]

theorem safeAdvance (ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.advance idx)) : Safe e a (advanceLog e a idx) := by
  apply localSafe ha
  · simp [advanceLog,ev,rd,wr]
  · intro d hd
    simp only [advanceLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [advanceLog,ev,rd,wr,calls]

theorem safeCheckDeposit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.checkDeposit idx)) : Safe e a (checkdepositLog e a idx) := by
  have hi : idx < a.size := hp
  apply localSafe ha
  · simp [checkdepositLog,ev,rd,wr]
  · intro d hd
    simp only [checkdepositLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (finalSpan he).fit (finalSpan he).rd
    · exact readPerm (depositSpan he hi).fit (depositSpan he hi).rd
  · simp [checkdepositLog,ev,rd,wr,calls]

theorem safeCheckExit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.checkExit idx)) : Safe e a (checkexitLog e a idx) := by
  have hi : idx < a.size := hp
  apply localSafe ha
  · simp [checkexitLog,ev,rd,wr]
  · intro d hd
    simp only [checkexitLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (withdrawSpan he hi).fit (withdrawSpan he hi).rd
  · simp [checkexitLog,ev,rd,wr,calls]

theorem safeBeginAddress (ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.beginAddress idx)) : Safe e a (beginaddressLog e a idx) := by
  apply localSafe ha
  · simp [beginaddressLog,ev,rd,wr]
  · intro d hd
    simp only [beginaddressLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [beginaddressLog,ev,rd,wr,calls]

theorem safeAddressAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.addressAt idx k)) : Safe e a (addressatLog e a idx k) := by
  obtain ⟨hi,hk⟩ := hp
  apply localSafe ha
  · simp [addressatLog,ev,rd,wr]
  · intro d hd
    simp only [addressatLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (addressSpan he hi hk).fit (addressSpan he hi hk).rd
    · exact readPerm (sourceSpan he hk).fit (sourceSpan he hk).rd
  · simp [addressatLog,ev,rd,wr,calls]

theorem safeAddressNext (ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.addressNext idx k)) : Safe e a (addressnextLog e a idx k) := by
  apply localSafe ha
  · simp [addressnextLog,ev,rd,wr]
  · intro d hd
    simp only [addressnextLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [addressnextLog,ev,rd,wr,calls]

theorem safeBeginQueue (ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.beginQueue idx)) : Safe e a (beginqueueLog e a idx) := by
  apply localSafe ha
  · simp [beginqueueLog,ev,rd,wr]
  · intro d hd
    simp only [beginqueueLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (headerSpan he).fit (headerSpan he).rd
    · exact readPerm (countSpan he).fit (countSpan he).rd
  · simp [beginqueueLog,ev,rd,wr,calls]

theorem safeQueue (ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.queue idx pos acc)) : Safe e a (queueLog e a idx pos acc) := by
  apply localSafe ha
  · simp [queueLog,ev,rd,wr]
  · intro d hd
    simp only [queueLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [queueLog,ev,rd,wr,calls]

theorem safeOwner (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.owner false idx pos acc)) : Safe e a (ownerLog e a idx pos acc) := by
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < a.count at hj
  apply localSafe ha
  · simp [ownerLog,ev,rd,wr]
  · intro d hd
    simp only [ownerLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (indexSpan he (pay:=false) hj).fit (indexSpan he (pay:=false) hj).rd
  · simp [ownerLog,ev,rd,wr,calls]

theorem safeCredit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.credit false idx pos acc)) : Safe e a (creditLog e a idx pos acc) := by
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < a.count at hj
  apply localSafe ha
  · simp [creditLog,ev,rd,wr]
  · intro d hd
    simp only [creditLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (amountSpan he (pay:=false) hj).fit (amountSpan he (pay:=false) hj).rd
  · simp [creditLog,ev,rd,wr,calls]

theorem safeBump (ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.bump false idx pos acc)) : Safe e a (bumpLog e a idx pos acc) := by
  apply localSafe ha
  · simp [bumpLog,ev,rd,wr]
  · intro d hd
    simp only [bumpLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [bumpLog,ev,rd,wr,calls]

theorem safeBeginPay (ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.beginPay idx acc)) : Safe e a (beginpayLog e a idx acc) := by
  apply localSafe ha
  · simp [beginpayLog,ev,rd,wr]
  · intro d hd
    simp only [beginpayLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [beginpayLog,ev,rd,wr,calls]

theorem safePayOwner (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.owner true idx pos acc)) : Safe e a (payownerLog e a idx pos acc) := by
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < length a at hj
  apply localSafe ha
  · simp [payownerLog,ev,rd,wr]
  · intro d hd
    simp only [payownerLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (indexSpan he (pay:=true) hj).fit (indexSpan he (pay:=true) hj).rd
  · simp [payownerLog,ev,rd,wr,calls]

theorem safePayCredit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.credit true idx pos acc)) : Safe e a (paycreditLog e a idx pos acc) := by
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < length a at hj
  apply localSafe ha
  · simp [paycreditLog,ev,rd,wr]
  · intro d hd
    simp only [paycreditLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (amountSpan he (pay:=true) hj).fit (amountSpan he (pay:=true) hj).rd
  · simp [paycreditLog,ev,rd,wr,calls]

theorem safePayBump (ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.bump true idx pos acc)) : Safe e a (paybumpLog e a idx pos acc) := by
  apply localSafe ha
  · simp [paybumpLog,ev,rd,wr]
  · intro d hd
    simp only [paybumpLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [paybumpLog,ev,rd,wr,calls]

theorem safeBalance (ha : admitted e m a) (_he : Entry m a)
    (_hp : permitted a (.balance idx acc)) : Safe e a (balanceLog e a idx acc) := by
  apply localSafe ha
  · simp [balanceLog,ev,rd,wr]
  · intro d hd
    simp only [balanceLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [balanceLog,ev,rd,wr,calls]

theorem safeEpochAt (ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.epochAt idx)) : Safe e a (epochatLog e a idx) := by
  apply localSafe ha
  · simp [epochatLog,ev,rd,wr]
  · intro d hd
    simp only [epochatLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (slotSpan he).fit (slotSpan he).rd
    · exact readPerm (delaySpan he).fit (delaySpan he).rd
  · simp [epochatLog,ev,rd,wr,calls]

theorem safeWrite (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.write idx)) : Safe e a (writeLog e a idx) := by
  obtain ⟨hi,small⟩ := hp
  unfold cap at small
  apply localSafe ha
  · simp [writeLog,ev,rd,wr]
  · intro d hd
    simp only [writeLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (exitSpan he hi).fit (exitSpan he hi).wr
  · simp [writeLog,ev,rd,wr,calls]

theorem safeValid (ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.valid)) : Safe e a (validLog e a) := by
  apply localSafe ha
  · simp [validLog,ev,rd,wr]
  · intro d hd
    simp only [validLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he).fit (outSpan he).wr
  · simp [validLog,ev,rd,wr,calls]

theorem safeInvalid (ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.invalid)) : Safe e a (invalidLog e a) := by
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
  | «write» idx => exact (safeWrite ha he ok).join (safeValid ha he True.intro)
  | «valid» => exact safeValid ha he ok
  | «invalid» => exact safeInvalid ha he ok
  | done _ => contradiction

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (ok : Allowed a path) :
    Safe e a (eventsLog e a path) := by
  induction path with
  | nil => apply localSafe ha <;> simp [eventsLog,calls]
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).join (ih rest)

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
