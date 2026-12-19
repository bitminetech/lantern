import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.ARM64.AddBuilderToRegistry.Logs

namespace Lantern.Proofs.ARM64.AddBuilderToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.AddBuilderToRegistry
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



theorem safeInit (ha : admitted e m a) (he : Entry m a) : Safe e a (initLog e a) := by
  apply localSafe ha
  · simp [initLog,ev,rd,wr]
  · intro d hd
    simp only [initLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact readPerm (slotSpan he).fit (slotSpan he).rd
    · exact readPerm (fieldSpan he).fit (fieldSpan he).rd
    · exact readPerm (countSpan he).fit (countSpan he).rd
  · simp [initLog,ev,rd,wr,calls]

theorem safeTest (ha : admitted e m a) (_he : Entry m a) : Safe e a (testLog e a) := by
  apply localSafe ha
  · simp [testLog,ev,rd,wr]
  · intro d hd
    simp only [testLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [testLog,ev,rd,wr,calls]

theorem safeDue (ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : Safe e a (dueLog e a idx) := by
  apply localSafe ha
  · simp [dueLog,ev,rd,wr]
  · intro d hd
    simp only [dueLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=88) (.inr rfl)).fit (itemSpan he hi (off:=88) (.inr rfl)).rd
  · simp [dueLog,ev,rd,wr,calls]

theorem safeBalance (ha : admitted e m a) (he : Entry m a) (hi : idx < a.count) : Safe e a (balanceLog e a idx) := by
  apply localSafe ha
  · simp [balanceLog,ev,rd,wr]
  · intro d hd
    simp only [balanceLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (itemSpan he hi (off:=72) (.inl rfl)).fit (itemSpan he hi (off:=72) (.inl rfl)).rd
  · simp [balanceLog,ev,rd,wr,calls]

theorem safeNext (ha : admitted e m a) (_he : Entry m a) : Safe e a (nextLog e a) := by
  apply localSafe ha
  · simp [nextLog,ev,rd,wr]
  · intro d hd
    simp only [nextLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [nextLog,ev,rd,wr,calls]

theorem safeRoom (ha : admitted e m a) (he : Entry m a) : Safe e a (roomLog e a) := by
  apply localSafe ha
  · simp [roomLog,ev,rd,wr]
  · intro d hd
    simp only [roomLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (endSpan he).fit (endSpan he).rd
  · simp [roomLog,ev,rd,wr,calls]

theorem safeExtend (ha : admitted e m a) (he : Entry m a) : Safe e a (extendLog e a) := by
  apply localSafe ha
  · simp [extendLog,ev,rd,wr]
  · intro d hd
    simp only [extendLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (countSpan he).fit (countSpan he).rd
    · exact writePerm (countSpan he).fit (countSpan he).wr
  · simp [extendLog,ev,rd,wr,calls]

theorem safeFail (ha : admitted e m a) (_he : Entry m a) : Safe e a (failLog e a) := by
  apply localSafe ha
  · simp [failLog,ev,rd,wr]
  · intro d hd
    simp only [failLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [failLog,ev,rd,wr,calls]

theorem safe0 (ha : admitted e m a) (he : Entry m a) (ok : enough m a) : Safe e a (log0 e m a) := by
  apply localSafe ha
  · simp [log0,ev,rd,wr]
  · intro d hd
    simp only [log0,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
    · have f : Fits (a.key+0) 8 := by have := he.keyFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=0) (n:=8) (by decide)) (output he ok (by decide))
    · have f : Fits (a.key+8) 8 := by have := he.keyFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=8) (n:=8) (by decide)) (output he ok (by decide))
    · have f : Fits (a.key+16) 8 := by have := he.keyFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=16) (n:=8) (by decide)) (output he ok (by decide))
  · simp [log0,ev,rd,wr,calls]

theorem safe1 (ha : admitted e m a) (he : Entry m a) (ok : enough m a) : Safe e a (log1 e m a) := by
  apply localSafe ha
  · simp [log1,ev,rd,wr]
  · intro d hd
    simp only [log1,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
    · have f : Fits (a.key+24) 8 := by have := he.keyFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=24) (n:=8) (by decide)) (output he ok (by decide))
    · have f : Fits (a.key+32) 8 := by have := he.keyFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=32) (n:=8) (by decide)) (output he ok (by decide))
    · have f : Fits (a.key+40) 8 := by have := he.keyFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=40) (n:=8) (by decide)) (output he ok (by decide))
  · simp [log1,ev,rd,wr,calls]

theorem safe2 (ha : admitted e m a) (he : Entry m a) (ok : enough m a) : Safe e a (log2 e m a) := by
  apply localSafe ha
  · simp [log2,ev,rd,wr]
  · intro d hd
    simp only [log2,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · have f : Fits (a.version+0) 1 := by have := he.versionFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=48) (n:=8) (by decide)) (output he ok (by decide))
    · exact writePerm (fit he ok (off:=64) (n:=8) (by decide)) (output he ok (by decide))
  · simp [log2,ev,rd,wr,calls]

theorem safe3 (ha : admitted e m a) (he : Entry m a) (ok : enough m a) : Safe e a (log3 e m a) := by
  apply localSafe ha
  · simp [log3,ev,rd,wr]
  · intro d hd
    simp only [log3,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have f : Fits (a.recipient+0) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=49) (n:=1) (by decide)) (output he ok (by decide))
    · have f : Fits (a.recipient+1) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=50) (n:=1) (by decide)) (output he ok (by decide))
    · have f : Fits (a.recipient+2) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=51) (n:=1) (by decide)) (output he ok (by decide))
    · have f : Fits (a.recipient+3) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=52) (n:=1) (by decide)) (output he ok (by decide))
  · simp [log3,ev,rd,wr,calls]

theorem safe4 (ha : admitted e m a) (he : Entry m a) (ok : enough m a) : Safe e a (log4 e m a) := by
  apply localSafe ha
  · simp [log4,ev,rd,wr]
  · intro d hd
    simp only [log4,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have f : Fits (a.recipient+4) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=53) (n:=1) (by decide)) (output he ok (by decide))
    · have f : Fits (a.recipient+5) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=54) (n:=1) (by decide)) (output he ok (by decide))
    · have f : Fits (a.recipient+6) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=55) (n:=1) (by decide)) (output he ok (by decide))
    · have f : Fits (a.recipient+7) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=56) (n:=1) (by decide)) (output he ok (by decide))
  · simp [log4,ev,rd,wr,calls]

theorem safe5 (ha : admitted e m a) (he : Entry m a) (ok : enough m a) : Safe e a (log5 e m a) := by
  apply localSafe ha
  · simp [log5,ev,rd,wr]
  · intro d hd
    simp only [log5,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have f : Fits (a.recipient+8) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=57) (n:=1) (by decide)) (output he ok (by decide))
    · have f : Fits (a.recipient+9) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=58) (n:=1) (by decide)) (output he ok (by decide))
    · have f : Fits (a.recipient+10) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=59) (n:=1) (by decide)) (output he ok (by decide))
    · have f : Fits (a.recipient+11) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=60) (n:=1) (by decide)) (output he ok (by decide))
  · simp [log5,ev,rd,wr,calls]

theorem safe6 (ha : admitted e m a) (he : Entry m a) (ok : enough m a) : Safe e a (log6 e m a) := by
  apply localSafe ha
  · simp [log6,ev,rd,wr]
  · intro d hd
    simp only [log6,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have f : Fits (a.recipient+12) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=61) (n:=1) (by decide)) (output he ok (by decide))
    · have f : Fits (a.recipient+13) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=62) (n:=1) (by decide)) (output he ok (by decide))
    · have f : Fits (a.recipient+14) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=63) (n:=1) (by decide)) (output he ok (by decide))
    · have f : Fits (a.recipient+15) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=64) (n:=1) (by decide)) (output he ok (by decide))
  · simp [log6,ev,rd,wr,calls]

theorem safe7 (ha : admitted e m a) (he : Entry m a) (ok : enough m a) : Safe e a (log7 e m a) := by
  apply localSafe ha
  · simp [log7,ev,rd,wr]
  · intro d hd
    simp only [log7,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have f : Fits (a.recipient+16) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=65) (n:=1) (by decide)) (output he ok (by decide))
    · have f : Fits (a.recipient+17) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=66) (n:=1) (by decide)) (output he ok (by decide))
    · have f : Fits (a.recipient+18) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=67) (n:=1) (by decide)) (output he ok (by decide))
    · have f : Fits (a.recipient+19) 1 := by have := he.recipientFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=68) (n:=1) (by decide)) (output he ok (by decide))
  · simp [log7,ev,rd,wr,calls]

theorem safe8 (ha : admitted e m a) (he : Entry m a) (ok : enough m a) : Safe e a (log8 e m a) := by
  apply localSafe ha
  · simp [log8,ev,rd,wr]
  · intro d hd
    simp only [log8,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · have f : Fits (a.amount+0) 8 := by have := he.amountFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; right; left; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=72) (n:=8) (by decide)) (output he ok (by decide))
  · simp [log8,ev,rd,wr,calls]

theorem safe9 (ha : admitted e m a) (he : Entry m a) (ok : enough m a) : Safe e a (log9 e m a) := by
  apply localSafe ha
  · simp [log9,ev,rd,wr]
  · intro d hd
    simp only [log9,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · have f : Fits (a.slot+0) 8 := by have := he.slotFit;unfold Fits at *;omega
      apply readPerm f
      intro q hq
      right; right; right; right; right; unfold Within at *;omega
    · exact writePerm (fit he ok (off:=80) (n:=8) (by decide)) (output he ok (by decide))
    · exact writePerm (fit he ok (off:=88) (n:=8) (by decide)) (output he ok (by decide))
  · simp [log9,ev,rd,wr,calls]


theorem safeWrite (ha : admitted e m a) (he : Entry m a) (ok : enough m a) :
    Safe e a (writeLog e m a) := ((((((((((safe0 ha he ok).join (safe1 ha he ok)).join (safe2 ha he ok)).join (safe3 ha he ok)).join (safe4 ha he ok)).join (safe5 ha he ok)).join (safe6 ha he ok)).join (safe7 ha he ok)).join (safe8 ha he ok)).join (safe9 ha he ok))

theorem safeScan (ha : admitted e m a) (he : Entry m a) (idx n : Nat)
    (bd : idx+n = a.count) (found : index m a = GetIndexForNewBuilder.findRem m a.scan idx n) :
    Safe e a (scanLog e m a idx n) := by
  induction n generalizing idx with
  | zero =>
    rw [scanLog]
    apply (safeTest ha he).join
    apply (safeRoom ha he).join
    split
    · exact (safeExtend ha he).join (safeWrite ha he ‹_›)
    · exact safeFail ha he
  | succ n ih =>
    have hi : idx < a.count := by omega
    rw [scanStep he] at found
    rw [scanLog]
    apply (safeTest ha he).join
    apply (safeDue ha he hi).join
    split
    · rw [ite_eq_right (by omega)] at found
      exact (safeNext ha he).join (ih (idx+1) (by omega) found)
    apply (safeBalance ha he hi).join
    split
    · rw [ite_eq_left (by omega)] at found
      exact safeWrite ha he (reuse he (by omega)).ready
    · rw [ite_eq_right (by omega)] at found
      exact (safeNext ha he).join (ih (idx+1) (by omega) found)

theorem safeRoute (ha : admitted e m a) (he : Entry m a) :
    Safe e a (routeLog e m a) :=
  (safeInit ha he).join (safeScan ha he 0 a.count (Nat.zero_add _) he.indexEq)

end Lantern.Proofs.ARM64.AddBuilderToRegistry
