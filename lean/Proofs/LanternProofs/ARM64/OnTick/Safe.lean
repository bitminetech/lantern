import LanternProofs.OnTickCalc
import LanternProofs.OnTick
import LanternProofs.ARM64.OnTick.Route

namespace Lantern.Proofs.ARM64.OnTick

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.OnTick Lantern.Proofs.OnTick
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


open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
abbrev allowed (a : Args) (w : Bool) (q : Reference.Address) :=
  if w then writable a q else readable a q ∨ writable a q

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

theorem readPerm (fit : Fits p 8) (read : ∀ q, Within p 8 q → readable a q) :
    Permitted e a ⟨false,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj)))



theorem writePerm (fit : Fits p 8) (dest : ∀ q, Within p 8 q → writable a q) :
    Permitted e a ⟨true,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact dest _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj))



theorem safeStart (ha : admitted e m a) (he : Entry m a) : Safe e a (startLog e a) := by
  apply localSafe ha
  · simp [startLog,ev,rd,wr]
  · intro d hd
    simp only [startLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact readPerm (fit he (i:=53) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact readPerm (fit he (i:=2) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact readPerm (fit he (i:=1) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact readPerm (fit he (i:=52) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · simp [startLog,ev,rd,wr,calls]

theorem safeBefore (ha : admitted e m a) (_he : Entry m a) : Safe e a (beforeLog e a) := by
  apply localSafe ha
  · simp [beforeLog,ev,rd,wr]
  · intro d hd
    simp only [beforeLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [beforeLog,ev,rd,wr,calls]

theorem safeDivide (ha : admitted e m a) (he : Entry m a) : Safe e a (divideLog e a) := by
  apply localSafe ha
  · simp [divideLog,ev,rd,wr]
  · intro d hd
    simp only [divideLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact writePerm (fit he (i:=0) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact writePerm (fit he (i:=1) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · simp [divideLog,ev,rd,wr,calls]

theorem safeClear (ha : admitted e m a) (he : Entry m a) : Safe e a (clearLog e a) := by
  apply localSafe ha
  · simp [clearLog,ev,rd,wr]
  · intro d hd
    simp only [clearLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact writePerm (fit he (i:=23) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact writePerm (fit he (i:=24) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact writePerm (fit he (i:=25) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact writePerm (fit he (i:=26) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · simp [clearLog,ev,rd,wr,calls]

theorem safeJust (ha : admitted e m a) (he : Entry m a) : Safe e a (justLog e a) := by
  apply localSafe ha
  · simp [justLog,ev,rd,wr]
  · intro d hd
    simp only [justLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (fit he (i:=3) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact readPerm (fit he (i:=13) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · simp [justLog,ev,rd,wr,calls]

theorem safeJustCopy (ha : admitted e m a) (he : Entry m a) : Safe e a (justcopyLog e a) := by
  apply localSafe ha
  · simp [justcopyLog,ev,rd,wr]
  · intro d hd
    simp only [justcopyLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact writePerm (fit he (i:=3) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact readPerm (fit he (i:=14) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact writePerm (fit he (i:=4) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact readPerm (fit he (i:=15) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact writePerm (fit he (i:=5) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact readPerm (fit he (i:=16) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact writePerm (fit he (i:=6) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact readPerm (fit he (i:=17) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact writePerm (fit he (i:=7) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · simp [justcopyLog,ev,rd,wr,calls]

theorem safeFinal (ha : admitted e m a) (he : Entry m a) : Safe e a (finalLog e a) := by
  apply localSafe ha
  · simp [finalLog,ev,rd,wr]
  · intro d hd
    simp only [finalLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (fit he (i:=8) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact readPerm (fit he (i:=18) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
  · simp [finalLog,ev,rd,wr,calls]

theorem safeFinalCopy (ha : admitted e m a) (he : Entry m a) : Safe e a (finalcopyLog e a) := by
  apply localSafe ha
  · simp [finalcopyLog,ev,rd,wr]
  · intro d hd
    simp only [finalcopyLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact writePerm (fit he (i:=8) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact readPerm (fit he (i:=19) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact writePerm (fit he (i:=9) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact readPerm (fit he (i:=20) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact writePerm (fit he (i:=10) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact readPerm (fit he (i:=21) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact writePerm (fit he (i:=11) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
    · exact readPerm (fit he (i:=22) (by decide)) (fun _ => Lantern.Proofs.OnTick.read he (by decide))
    · exact writePerm (fit he (i:=12) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · simp [finalcopyLog,ev,rd,wr,calls]

theorem safeGood (ha : admitted e m a) (_he : Entry m a) : Safe e a (goodLog e a) := by
  apply localSafe ha
  · simp [goodLog,ev,rd,wr]
  · intro d hd
    simp only [goodLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [goodLog,ev,rd,wr,calls]

theorem safeBad (ha : admitted e m a) (he : Entry m a) : Safe e a (badLog e a) := by
  apply localSafe ha
  · simp [badLog,ev,rd,wr]
  · intro d hd
    simp only [badLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (fit he (i:=0) (by decide)) (fun _ => Lantern.Proofs.OnTick.write (by decide))
  · simp [badLog,ev,rd,wr,calls]

theorem safeNil (e : Env) (a : Args) : Safe e a [] := by
  constructor <;> simp [dataBytes,calls]

theorem safePullJ (ha : admitted e m a) (he : Entry m a) (w : Words) :
    Safe e a (pullJLog e a w) := by
  apply Safe.join (safeJust ha he)
  split
  · exact safeNil e a
  · exact safeJustCopy ha he

theorem safePullF (ha : admitted e m a) (he : Entry m a) (w : Words) :
    Safe e a (pullFLog e a w) := by
  apply Safe.join (safeFinal ha he)
  split
  · exact safeNil e a
  · exact safeFinalCopy ha he

theorem safeRoute (ha : admitted e m a) (he : Entry m a) (w : Words) :
    Safe e a (routeLog e a w) := by
  unfold routeLog
  apply Safe.join (safeStart ha he)
  split
  · exact safeBad ha he
  apply Safe.join (safeBefore ha he)
  split
  · exact safeBad ha he
  apply Safe.join _ (safeGood ha he)
  apply Safe.join (safeDivide ha he)
  split
  · exact safeNil e a
  apply Safe.join (safeClear ha he)
  split
  · exact Safe.join (safePullJ ha he _) (safePullF ha he _)
  · exact safeNil e a

theorem routeBound (e : Env) (a : Args) (w : Words) : (routeLog e a w).length < 64 := by
  have cj : ∀ x, (pullJLog e a x).length ≤ 13 := by
    intro x; unfold pullJLog; split <;> simp [justLog,justcopyLog]
  have cf : ∀ x, (pullFLog e a x).length ≤ 13 := by
    intro x; unfold pullFLog; split <;> simp [finalLog,finalcopyLog]
  have := cj (reset (timed w))
  have boundF := cf (raised (reset (timed w)) 3)
  unfold routeLog
  (repeat' split) <;>
    simp only [List.length_append,startLog,beforeLog,divideLog,clearLog,justLog,justcopyLog,finalLog,finalcopyLog,goodLog,badLog,List.length_cons,List.length_nil] <;> omega

end Lantern.Proofs.ARM64.OnTick
