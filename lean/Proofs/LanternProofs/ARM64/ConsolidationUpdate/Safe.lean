import LanternProofs.ARM64.ConsolidationUpdate.Output

namespace Lantern.Proofs.ARM64.ConsolidationUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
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

abbrev allowed (a : Args) (w : Bool) (q : Reference.Address) :=
  if w then writable .consolidation a q else readable a q ∨ writable .consolidation a q

structure Safe (e : Env) (a : Args) (l : List Event) : Prop where
  access : ∀ w q, q ∈ dataBytes e w l → allowed a w q
  low : ∀ x ∈ l, (e.state.sp-x.low).toNat ≤ 224
  names : ∀ c ∈ calls e l, c ∈ (spec .consolidation).callees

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

theorem localSafe (ha : admitted e m a)
    (whereSP : ∀ x ∈ l, x.low = e.state.sp ∨ x.low = addr (low e))
    (rw : ∀ x ∈ l.flatMap Event.accesses, Permitted e a x)
    (names : ∀ c ∈ calls e l, c ∈ (spec .consolidation).callees) : Safe e a l := by
  refine ⟨?_,?_,names⟩
  · intro w q hq
    obtain ⟨raw,filt⟩ := List.mem_filter.mp hq
    have ns : ¬stack e q := by intro sk;simp [sk] at filt
    obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp raw
    obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
    rw [← beq_iff_eq.mp hw]
    exact rw x hx q inside ns
  · intro x hx
    have top : e.state.sp = addr (low e)+64#64 := by rw [← lowAddr ha,BitVec.add_assoc];exact (BitVec.add_zero _).symm
    rcases whereSP x hx with z|z
    · rw [z,BitVec.sub_self];decide
    · rw [z,top];bv_omega

theorem onStack (ha : admitted e m a) (w : Bool) (i : Nat) (hi : i+8 ≤ 64) :
    Permitted e a ⟨w,addr (low e+i),8⟩ := by
  intro q hq ns
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact (ns (localByte ha hi (ForkDataRoot.byteIn (localFit ha hi) (List.mem_range.mp hj)))).elim

theorem readPerm (fit : Fits p 8) (read : ∀ q, Within p 8 q → readable a q) :
    Permitted e a ⟨false,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj)))



theorem writePerm (fit : Fits p 8) (dest : ∀ q, Within p 8 q → writable .consolidation a q) :
    Permitted e a ⟨true,addr p,8⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact dest _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj))


variable {site : Site} {tr : List Event}

theorem beforeSafe (ha : admitted e m a) : Safe e a (before e a) := by
  apply localSafe ha
  · simp [before,prep,front,startEvent,ev]
  · intro d hd
    simp only [before,prep,front,ev,startEvent,slots,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact onStack ha true _ (by decide)
  · simp [before,prep,front,ev,startEvent,calls,ha.1.name,spec]

theorem loadSafe (ha : admitted e m a) (he : Entry .consolidation m a) : Safe e a (queueLog e a) := by
  apply localSafe ha
  · simp [queueLog,readLog,ev]
  · intro d hd
    simp only [queueLog,readLog,ev,slots,rd,pair,List.flatMap_cons,List.flatMap_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    have qfit := queueFit he
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact onStack ha false 16 (by decide)
    · exact onStack ha false 24 (by decide)
    · exact readPerm he.amountFit fun _ z => .inr (.inr (.inr z))
    · exact onStack ha false 48 (by decide)
    · have ft := stateFit he;have := slotInside he
      exact readPerm (p:=slot a) (by unfold Fits slot at *;omega) (fun _ z => slotRead he z)
    · exact readPerm (p:=queue .consolidation a) (by unfold Fits at *;omega)
        (fun _ z => .inl (queueIn he (by unfold Within at *;omega)))
    · exact readPerm (p:=queue .consolidation a+8) qfit
        (fun _ z => .inl (queueIn he (by unfold Within at *;omega)))
  · simp [queueLog,readLog,ev,calls]

theorem outputSafe (ha : admitted e m a) (he : Entry .consolidation m a) :
    Safe e a (okLog e a) ∧ Safe e a (badLog e a) := by
  have qfit := queueFit he
  constructor
  · apply localSafe ha
    · simp [okLog,ev]
    · intro d hd
      simp only [okLog,ev,pair,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,
        List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl|rfl
      · exact writePerm (p:=queue .consolidation a) (by unfold Fits at *;omega)
          (fun _ z => .inl (by unfold Within at *;omega))
      · exact writePerm (p:=queue .consolidation a+8) qfit (fun _ z => .inl (by unfold Within at *;omega))
      · exact writePerm (outFit he) (fun _ z => .inr (.inl z))
      · exact writePerm he.verdictFit (fun _ z => .inr (.inr z))
    · simp [okLog,ev,calls]
  · apply localSafe ha
    · simp [badLog,ev]
    · intro d hd
      simp [badLog,ev,wr] at hd
      subst d;exact writePerm he.verdictFit (fun _ z => .inr (.inr z))
    · simp [badLog,ev,calls]

theorem quietSafe (ha : admitted e m a) (i : Nat) : Safe e a [ev e i] := by
  apply localSafe ha <;> simp [ev,calls]

theorem calcSafe (ha : admitted e m a) (y : ChurnQueue.Input) : Safe e a (calcLog e y) := by
  unfold calcLog
  split_ifs <;> apply localSafe ha <;> simp [ev,calls]

end Lantern.Proofs.ARM64.ConsolidationUpdate
