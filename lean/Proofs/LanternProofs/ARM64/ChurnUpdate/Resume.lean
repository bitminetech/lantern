import LanternProofs.ARM64.ChurnUpdate.Invoke

namespace Lantern.Proofs.ARM64.ChurnUpdate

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


variable {l : Site} {tr : List Event}

structure Resume (e : Env) (m : Reference.Memory) (a : Args) (t : State) : Prop where
  ready : Ready e 8 t
  saved : Saved e t.mem.read8
  outside : Original e m t.mem.read8
  status : (get t 0).toNat = BalanceCall.status m a.toBalance
  rateAt : (get t 0).toNat = Status.OK → HoldsU64 t.mem.read8 (tmp e) (rate .exit m a)

set_option linter.constructorNameAsVariable false in
theorem resume (ha : admitted e m a) (he : Entry .exit m a) (hl : Layout e a l)
    (h : Call e m a s) (w : Ran e a l s t tr) : Resume e m a t := by
  have inp := h.inputs ha he
  have ent := inp.enter he (tmpSlot ha he hl.separate)
  have pe := w.perm
  have la := w.lazy
  have outside (q : Reference.Address) (ns : ¬stack e q) : t.mem.read8 q = s.mem.read8 q :=
    w.unchanged q (fun ht => ns (tmpIn ha ht)) (fun hs => ns (stackSub ha h hs).1)
  have res : (get t 0).toNat = BalanceCall.status m a.toBalance ∧
      ((get t 0).toNat = Status.OK → HoldsU64 t.mem.read8 (tmp e) (rate .exit m a)) := by
    have ok := w.res
    unfold limitKind at ent
    split at ok
    next g =>
      have eq := of_decide_eq_true g
      rw [ite_eq_left eq] at ent
      exact inp.late eq ent ok
    next g =>
      have eq : a.fork ≠ .gloas := fun y => g (decide_eq_true y)
      rw [ite_eq_right eq] at ent
      exact inp.early eq ent ok
  refine ⟨⟨w.ret.1.trans h.link,w.walk.alive,w.ret.2.1.trans h.sp,?_,?_⟩,?_,
    fun q ns => (outside q ns).trans (h.outside q ns),res.1,res.2⟩
  · intro j lo hi
    apply Eq.trans _ (h.rest j lo hi)
    by_cases eq : j = 18
    · subst j;exact w.ret.2.2.2
    · exact w.ret.2.2.1 j (by omega) (by omega)
  · exact ⟨fun q hi => (outside q (fun hs => (ha.2.stackApart q hs).1 hi)).trans (h.stable.unchanged q hi),
      fun q => (pe q).trans (h.stable.perm q),fun q hq => la q (h.stable.lazy q hq)⟩
  · apply h.saved.keep ha
    intro q hq
    refine w.unchanged q ?_ ?_
    · unfold Within tmp at *;omega
    · exact fun hs => Nat.not_lt.mpr hq.1 (stackSub ha h hs).2

theorem splice (ha : admitted e m a) (h : Call e m a s) (w : Ran e a l s t tr) :
    Segment e e.state t (before e a ++ tr) := by
  intro f log cont
  rw [List.append_assoc]
  apply h.lift
  rw [ha.1.prog,ha.1.mkEvent]
  exact Lantern.Proofs.ARM64.BalanceChurn.dwalk_compose_call (Nat.le_refl 1) (w1 := childWords e a l)
    (base1 := target e a) w.walk (by rw [ha.1.prog,ha.1.mkEvent] at cont;exact cont)

end Lantern.Proofs.ARM64.ChurnUpdate
