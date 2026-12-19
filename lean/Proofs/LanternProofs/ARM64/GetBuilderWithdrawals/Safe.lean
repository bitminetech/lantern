import LanternProofs.GetBuilderWithdrawals
import LanternProofs.ARM64.GetBuilderWithdrawals.Logs

namespace Lantern.Proofs.ARM64.GetBuilderWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.GetBuilderWithdrawals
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



theorem safeGate (ha : admitted e m a) (he : Entry m a) : Safe e a (gateLog e a) := by
  apply localSafe ha
  · simp [gateLog,ev,rd,wr]
  · intro d hd
    simp only [gateLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (priorSpan he).fit (priorSpan he).rd
  · simp [gateLog,ev,rd,wr,calls]

theorem safeQueue (ha : admitted e m a) (he : Entry m a) : Safe e a (queueLog e a) := by
  apply localSafe ha
  · simp [queueLog,ev,rd,wr]
  · intro d hd
    simp only [queueLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (fieldSpan he 8 (.inr rfl)).fit (fieldSpan he 8 (.inr rfl)).rd
  · simp [queueLog,ev,rd,wr,calls]

theorem safeTrim (ha : admitted e m a) (_he : Entry m a) : Safe e a (trimLog e a) := by
  apply localSafe ha
  · simp [trimLog,ev,rd,wr]
  · intro d hd
    simp only [trimLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [trimLog,ev,rd,wr,calls]

theorem safeCheck (ha : admitted e m a) (he : Entry m a) : Safe e a (checkLog e a) := by
  apply localSafe ha
  · simp [checkLog,ev,rd,wr]
  · intro d hd
    simp only [checkLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (indexSpan he).fit (indexSpan he).rd
  · simp [checkLog,ev,rd,wr,calls]

theorem safeStart (ha : admitted e m a) (he : Entry m a) : Safe e a (startLog e a) := by
  apply localSafe ha
  · simp [startLog,ev,rd,wr]
  · intro d hd
    simp only [startLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
    · exact readPerm (fieldSpan he 0 (.inl rfl)).fit (fieldSpan he 0 (.inl rfl)).rd
    · exact writePerm (outSpan he (off:=0) (by decide) (by decide)).fit (outSpan he (off:=0) (by decide) (by decide)).wr
    · exact writePerm (outSpan he (off:=8) (by decide) (by decide)).fit (outSpan he (off:=8) (by decide) (by decide)).wr
    · exact writePerm (outSpan he (off:=16) (by decide) (by decide)).fit (outSpan he (off:=16) (by decide) (by decide)).wr
    · exact writePerm (outSpan he (off:=24) (by decide) (by decide)).fit (outSpan he (off:=24) (by decide) (by decide)).wr
    · exact writePerm (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr
  · simp [startLog,ev,rd,wr,calls]

theorem safeTest (ha : admitted e m a) (_he : Entry m a) : Safe e a (testLog e a) := by
  apply localSafe ha
  · simp [testLog,ev,rd,wr]
  · intro d hd
    simp only [testLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [testLog,ev,rd,wr,calls]

theorem safePair (ha : admitted e m a) (he : Entry m a) (hi : idx < count a) : Safe e a (pairLog e a idx) := by
  apply localSafe ha
  · simp [pairLog,ev,rd,wr]
  · intro d hd
    simp only [pairLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact writePerm (destSpan he hi (off:=40) (by decide) (by decide)).fit (destSpan he hi (off:=40) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (n:=8) (off:=32) (by decide) (by decide)).fit (itemSpan he hi (n:=8) (off:=32) (by decide) (by decide)).rd
    · exact writePerm (destSpan he hi (off:=48) (by decide) (by decide)).fit (destSpan he hi (off:=48) (by decide) (by decide)).wr
  · simp [pairLog,ev,rd,wr,calls]

theorem safeBytes (ha : admitted e m a) (he : Entry m a) (hi : idx < count a) : Safe e a (bytesLog e a idx) := by
  apply localSafe ha
  · simp [bytesLog,ev,rd,wr]
  · intro d hd
    simp only [bytesLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact readPerm (itemSpan he hi (n:=8) (off:=0) (by decide) (by decide)).fit (itemSpan he hi (n:=8) (off:=0) (by decide) (by decide)).rd
    · exact writePerm (destSpan he hi (off:=56) (by decide) (by decide)).fit (destSpan he hi (off:=56) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (n:=8) (off:=8) (by decide) (by decide)).fit (itemSpan he hi (n:=8) (off:=8) (by decide) (by decide)).rd
    · exact writePerm (destSpan he hi (off:=64) (by decide) (by decide)).fit (destSpan he hi (off:=64) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (n:=4) (off:=16) (by decide) (by decide)).fit (itemSpan he hi (n:=4) (off:=16) (by decide) (by decide)).rd
    · exact writePerm (destSpan he hi (off:=72) (by decide) (by decide)).fit (destSpan he hi (off:=72) (by decide) (by decide)).wr
    · exact readPerm (itemSpan he hi (n:=8) (off:=24) (by decide) (by decide)).fit (itemSpan he hi (n:=8) (off:=24) (by decide) (by decide)).rd
    · exact writePerm (destSpan he hi (off:=80) (by decide) (by decide)).fit (destSpan he hi (off:=80) (by decide) (by decide)).wr
  · simp [bytesLog,ev,rd,wr,calls]

theorem safeNext (ha : admitted e m a) (_he : Entry m a) : Safe e a (nextLog e a) := by
  apply localSafe ha
  · simp [nextLog,ev,rd,wr]
  · intro d hd
    simp only [nextLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [nextLog,ev,rd,wr,calls]

theorem safeDone (ha : admitted e m a) (_he : Entry m a) : Safe e a (doneLog e a) := by
  apply localSafe ha
  · simp [doneLog,ev,rd,wr]
  · intro d hd
    simp only [doneLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [doneLog,ev,rd,wr,calls]

theorem safeInvalid (ha : admitted e m a) (_he : Entry m a) : Safe e a (invalidLog e a) := by
  apply localSafe ha
  · simp [invalidLog,ev,rd,wr]
  · intro d hd
    simp only [invalidLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [invalidLog,ev,rd,wr,calls]

theorem safeOverflow (ha : admitted e m a) (_he : Entry m a) : Safe e a (overflowLog e a) := by
  apply localSafe ha
  · simp [overflowLog,ev,rd,wr]
  · intro d hd
    simp only [overflowLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [overflowLog,ev,rd,wr,calls]


theorem safeLoop (ha : admitted e m a) (he : Entry m a) (idx n : Nat)
    (bd : idx+n = count a) : Safe e a (loopLog e a idx n) := by
  induction n generalizing idx with
  | zero =>
    rw [loopLog]
    exact (safeTest ha he).join (safeDone ha he)
  | succ n ih =>
    have hi : idx < count a := by omega
    rw [loopLog]
    apply (safeTest ha he).join
    apply (safePair ha he hi).join
    apply (safeBytes ha he hi).join
    exact (safeNext ha he).join (ih (idx+1) (by omega))

theorem safeRoute (ha : admitted e m a) (he : Entry m a) :
    Safe e a (routeLog e a) := by
  have checked : Safe e a (checkedLog e a) := by
    apply (safeCheck ha he).join
    split
    · exact safeOverflow ha he
    exact (safeStart ha he).join (safeLoop ha he 0 _ (Nat.zero_add _))
  apply (safeGate ha he).join
  split
  · exact safeInvalid ha he
  apply (safeQueue ha he).join
  split
  · exact checked
  exact (safeTrim ha he).join checked

end Lantern.Proofs.ARM64.GetBuilderWithdrawals
