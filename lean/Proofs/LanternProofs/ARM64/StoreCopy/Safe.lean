import LanternProofs.StoreResizeSchedule
import LanternProofs.ARM64.StoreCopy.Logs

namespace Lantern.Proofs.ARM64.StoreCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Proofs.StoreCopy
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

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



theorem safeBlocks (ha : admitted e m a) (he : Entry m a) : Safe e a (blocksLog e a) := by
  apply localSafe ha
  · simp [blocksLog,ev,rd,wr]
  · intro d hd
    simp only [blocksLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact readPerm ((roomSpan he).1).fit ((roomSpan he).1).rd
    · exact readPerm ((roomSpan he).2).fit ((roomSpan he).2).rd
    · exact readPerm (storeSpan he (off:=272) (by decide) (by decide)).fit (storeSpan he (off:=272) (by decide) (by decide)).rd
  · simp [blocksLog,ev,rd,wr,calls]

theorem safeCount (ha : admitted e m a) (he : Entry m a) : Safe e a (countLog e a) := by
  apply localSafe ha
  · simp [countLog,ev,rd,wr]
  · intro d hd
    simp only [countLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (storeSpan he (off:=288) (by decide) (by decide)).fit (storeSpan he (off:=288) (by decide) (by decide)).rd
  · simp [countLog,ev,rd,wr,calls]

theorem safeMultiply (ha : admitted e m a) (_he : Entry m a) : Safe e a (multiplyLog e a) := by
  apply localSafe ha
  · simp [multiplyLog,ev,rd,wr]
  · intro d hd
    simp only [multiplyLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [multiplyLog,ev,rd,wr,calls]

theorem safeOffset (ha : admitted e m a) (_he : Entry m a) : Safe e a (offsetLog e a) := by
  apply localSafe ha
  · simp [offsetLog,ev,rd,wr]
  · intro d hd
    simp only [offsetLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [offsetLog,ev,rd,wr,calls]

theorem safeHeader (ha : admitted e m a) (he : Entry m a) : Safe e a (headerLog e a) := by
  apply localSafe ha
  · simp [headerLog,ev,rd,wr]
  · intro d hd
    simp only [headerLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (headerSpan he).fit (headerSpan he).rd
  · simp [headerLog,ev,rd,wr,calls]

theorem safeCapacity (ha : admitted e m a) (_he : Entry m a) : Safe e a (capacityLog e a) := by
  apply localSafe ha
  · simp [capacityLog,ev,rd,wr]
  · intro d hd
    simp only [capacityLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [capacityLog,ev,rd,wr,calls]

theorem safeSetup (ha : admitted e m a) (_he : Entry m a) : Safe e a (setupLog e a) := by
  apply localSafe ha
  · simp [setupLog,ev,rd,wr]
  · intro d hd
    simp only [setupLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [setupLog,ev,rd,wr,calls]

theorem safeFixFirst (ha : admitted e m a) (he : Entry m a) (en : sufficient a) : Safe e a (fixfirstLog e a) := by
  apply localSafe ha
  · simp [fixfirstLog,ev,rd,wr]
  · intro d hd
    simp only [fixfirstLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he en (off:=264) (by decide) (by decide) (by decide)).fit (outSpan he en (off:=264) (by decide) (by decide) (by decide)).wr
  · simp [fixfirstLog,ev,rd,wr,calls]

theorem safeFixSecond (ha : admitted e m a) (he : Entry m a) (en : sufficient a) : Safe e a (fixsecondLog e a) := by
  apply localSafe ha
  · simp [fixsecondLog,ev,rd,wr]
  · intro d hd
    simp only [fixsecondLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he en (off:=280) (by decide) (by decide) (by decide)).fit (outSpan he en (off:=280) (by decide) (by decide) (by decide)).wr
  · simp [fixsecondLog,ev,rd,wr,calls]

theorem safeFixThird (ha : admitted e m a) (he : Entry m a) (en : sufficient a) : Safe e a (fixthirdLog e a) := by
  apply localSafe ha
  · simp [fixthirdLog,ev,rd,wr]
  · intro d hd
    simp only [fixthirdLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (outSpan he en (off:=288) (by decide) (by decide) (by decide)).fit (outSpan he en (off:=288) (by decide) (by decide) (by decide)).wr
  · simp [fixthirdLog,ev,rd,wr,calls]

theorem safeNodeSetup (ha : admitted e m a) (he : Entry m a) : Safe e a (nodesetupLog e a) := by
  apply localSafe ha
  · simp [nodesetupLog,ev,rd,wr]
  · intro d hd
    simp only [nodesetupLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (storeSpan he (off:=264) (by decide) (by decide)).fit (storeSpan he (off:=264) (by decide) (by decide)).rd
    · exact readPerm (storeSpan he (off:=272) (by decide) (by decide)).fit (storeSpan he (off:=272) (by decide) (by decide)).rd
  · simp [nodesetupLog,ev,rd,wr,calls]

theorem safeVoteSetup (ha : admitted e m a) (he : Entry m a) : Safe e a (votesetupLog e a) := by
  apply localSafe ha
  · simp [votesetupLog,ev,rd,wr]
  · intro d hd
    simp only [votesetupLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (storeSpan he (off:=280) (by decide) (by decide)).fit (storeSpan he (off:=280) (by decide) (by decide)).rd
    · exact readPerm (storeSpan he (off:=288) (by decide) (by decide)).fit (storeSpan he (off:=288) (by decide) (by decide)).rd
  · simp [votesetupLog,ev,rd,wr,calls]

theorem safeCheck (ha : admitted e m a) (_he : Entry m a) : Safe e a (checkLog e a) := by
  apply localSafe ha
  · simp [checkLog,ev,rd,wr]
  · intro d hd
    simp only [checkLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [checkLog,ev,rd,wr,calls]

theorem safeInit (ha : admitted e m a) (_he : Entry m a) : Safe e a (initLog e a) := by
  apply localSafe ha
  · simp [initLog,ev,rd,wr]
  · intro d hd
    simp only [initLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [initLog,ev,rd,wr,calls]

theorem safeBlank0 (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hi : idx < a.validators) : Safe e a (blank0Log e a idx) := by
  apply localSafe ha
  · simp [blank0Log,ev,rd,wr]
  · intro d hd
    simp only [blank0Log,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (cellSpan he en hi (off:=0) (by decide) (by decide)).fit (cellSpan he en hi (off:=0) (by decide) (by decide)).wr
  · simp [blank0Log,ev,rd,wr,calls]

theorem safeBlank1 (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hi : idx < a.validators) : Safe e a (blank1Log e a idx) := by
  apply localSafe ha
  · simp [blank1Log,ev,rd,wr]
  · intro d hd
    simp only [blank1Log,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (cellSpan he en hi (off:=8) (by decide) (by decide)).fit (cellSpan he en hi (off:=8) (by decide) (by decide)).wr
  · simp [blank1Log,ev,rd,wr,calls]

theorem safeBlank2 (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hi : idx < a.validators) : Safe e a (blank2Log e a idx) := by
  apply localSafe ha
  · simp [blank2Log,ev,rd,wr]
  · intro d hd
    simp only [blank2Log,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (cellSpan he en hi (off:=16) (by decide) (by decide)).fit (cellSpan he en hi (off:=16) (by decide) (by decide)).wr
  · simp [blank2Log,ev,rd,wr,calls]

theorem safeBlank3 (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hi : idx < a.validators) : Safe e a (blank3Log e a idx) := by
  apply localSafe ha
  · simp [blank3Log,ev,rd,wr]
  · intro d hd
    simp only [blank3Log,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (cellSpan he en hi (off:=24) (by decide) (by decide)).fit (cellSpan he en hi (off:=24) (by decide) (by decide)).wr
  · simp [blank3Log,ev,rd,wr,calls]

theorem safeNext (ha : admitted e m a) (_he : Entry m a) : Safe e a (nextLog e a idx) := by
  apply localSafe ha
  · simp [nextLog,ev,rd,wr]
  · intro d hd
    simp only [nextLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [nextLog,ev,rd,wr,calls]

theorem safeGood (ha : admitted e m a) (_he : Entry m a) : Safe e a (goodLog e a) := by
  apply localSafe ha
  · simp [goodLog,ev,rd,wr]
  · intro d hd
    simp only [goodLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [goodLog,ev,rd,wr,calls]

theorem safeBad (ha : admitted e m a) (_he : Entry m a) : Safe e a (badLog e a) := by
  apply localSafe ha
  · simp [badLog,ev,rd,wr]
  · intro d hd
    simp only [badLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [badLog,ev,rd,wr,calls]

theorem safeGate (ha : admitted e m a) (_he : Entry m a) (site : Site) : Safe e a (gateLog e a site) := by
  apply localSafe ha
  · simp [gateLog,ev,rd,wr]
  · intro d hd
    simp only [gateLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [gateLog,ev,rd,wr,calls]

theorem safeBulk (ha : admitted e m a) (he : Entry m a) (site : Site) (idx : Nat) (ok : permitted 64 a (.bulk site idx)) : Safe e a (bulkLog e a site idx) := by
  have v := validRegion he ok.1 site
  have hi : idx+64 ≤ (region a site).len := ok.2
  apply localSafe ha
  · simp [bulkLog,ev,rd,wr]
  · intro d hd
    simp only [bulkLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact readPerm (v.source he (i:=idx) (n:=16) (by omega)).1 (v.source he (i:=idx) (n:=16) (by omega)).2
    · exact readPerm (v.source he (i:=idx+16) (n:=16) (by omega)).1 (v.source he (i:=idx+16) (n:=16) (by omega)).2
    · exact readPerm (v.source he (i:=idx+32) (n:=16) (by omega)).1 (v.source he (i:=idx+32) (n:=16) (by omega)).2
    · exact readPerm (v.source he (i:=idx+48) (n:=16) (by omega)).1 (v.source he (i:=idx+48) (n:=16) (by omega)).2
    · exact writePerm (v.destRange he (i:=idx) (n:=16) (by omega)).1 (v.destRange he (i:=idx) (n:=16) (by omega)).2
    · exact writePerm (v.destRange he (i:=idx+16) (n:=16) (by omega)).1 (v.destRange he (i:=idx+16) (n:=16) (by omega)).2
    · exact writePerm (v.destRange he (i:=idx+32) (n:=16) (by omega)).1 (v.destRange he (i:=idx+32) (n:=16) (by omega)).2
    · exact writePerm (v.destRange he (i:=idx+48) (n:=16) (by omega)).1 (v.destRange he (i:=idx+48) (n:=16) (by omega)).2
  · simp [bulkLog,ev,rd,wr,calls]

theorem safeTail (ha : admitted e m a) (_he : Entry m a) (site : Site) : Safe e a (tailLog e a site) := by
  apply localSafe ha
  · simp [tailLog,ev,rd,wr]
  · intro d hd
    simp only [tailLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [tailLog,ev,rd,wr,calls]

theorem safeWord (ha : admitted e m a) (he : Entry m a) (site : Site) (idx : Nat) (ok : permitted 64 a (.word site idx)) : Safe e a (wordLog e a site idx) := by
  have v := validRegion he ok.1 site
  have hi : idx+8 ≤ (region a site).len := ok.2
  apply localSafe ha
  · simp [wordLog,ev,rd,wr]
  · intro d hd
    simp only [wordLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (v.source he (i:=idx) (n:=8) (by omega)).1 (v.source he (i:=idx) (n:=8) (by omega)).2
    · exact writePerm (v.destRange he (i:=idx) (n:=8) (by omega)).1 (v.destRange he (i:=idx) (n:=8) (by omega)).2
  · simp [wordLog,ev,rd,wr,calls]


theorem safeBlock (ha : admitted e m a) (he : Entry m a) (x : Block) (ok : permitted 64 a x) :
    Safe e a (blockLog e a x) := by
  cases x with
  | «blocks» => exact safeBlocks ha he
  | «count» => exact safeCount ha he
  | «multiply» => exact safeMultiply ha he
  | «offset» => exact safeOffset ha he
  | «header» => exact safeHeader ha he
  | «capacity» => exact safeCapacity ha he
  | «setup» => exact safeSetup ha he
  | «fixfirst» => exact safeFixFirst ha he ok
  | «fixsecond» => exact safeFixSecond ha he ok
  | «fixthird» => exact safeFixThird ha he ok
  | «nodesetup» => exact safeNodeSetup ha he
  | «votesetup» => exact safeVoteSetup ha he
  | «check» => exact safeCheck ha he
  | «init» => exact safeInit ha he
  | «blank0» idx => exact safeBlank0 (idx:=idx) ha he ok.1 ok.2
  | «blank1» idx => exact safeBlank1 (idx:=idx) ha he ok.1 ok.2
  | «blank2» idx => exact safeBlank2 (idx:=idx) ha he ok.1 ok.2
  | «blank3» idx => exact safeBlank3 (idx:=idx) ha he ok.1 ok.2
  | «next» idx => exact safeNext (idx:=idx) ha he
  | «good» => exact safeGood ha he
  | «bad» => exact safeBad ha he
  | «gate» site => exact safeGate ha he site
  | «bulk» site idx => exact safeBulk ha he site idx ok
  | «tail» site => exact safeTail ha he site
  | «word» site idx => exact safeWord ha he site idx ok

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (ok : Allowed 64 a path) :
    Safe e a (eventsLog e a path) := by
  induction path with
  | nil => apply localSafe ha <;> simp [eventsLog,calls]
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := (allowHead ..).mp ok
    exact (safeBlock ha he x hx).join (ih rest)

end Lantern.Proofs.ARM64.StoreCopy
