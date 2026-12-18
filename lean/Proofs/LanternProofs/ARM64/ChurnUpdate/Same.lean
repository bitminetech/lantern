import LanternProofs.ARM64.ChurnUpdate.ChildSafe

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


variable {n : Reference.Memory} {d : Env} {l : Site} {u v : State} {tr ys : List Event}

theorem childInputs (ha : admitted e m a) (hb : admitted d n a)
    (he : Entry .exit m a) (hl : Layout e a l)
    (agree : ∀ p, readable a p → m p = n p)
    (h : Call e m a s) (h' : Call d n a u) :
    BalanceCall.Inputs s.mem.read8 u.mem.read8 (childArgs a (tmp e)).toBalance := by
  have inp := h.inputs ha he
  have ent := inp.enter he (tmpSlot ha he hl.separate)
  apply BalanceCall.inputs ent.balance
  intro p hp
  have read : readable a p := exitRead he (.inl ((inp.limits.readable_iff (tmp e) p).mp (.inl hp)))
  exact (h.outside p (fun hs => (ha.2.stackApart p hs).2.1 read)).trans
    ((agree p read).trans (h'.outside p (fun hs => (hb.2.stackApart p hs).2.1 read)).symm)

theorem childSame (ha : admitted e m a) (hb : admitted d n a)
    (he : Entry .exit m a) (hl : Layout e a l) (pub : SamePublic e d)
    (agree : ∀ p, readable a p → m p = n p)
    (h : Call e m a s) (h' : Call d n a u)
    (w : Ran e a l s t tr) (w' : Ran d a l u v ys) :
    tr.map Event.pc = ys.map Event.pc ∧ dataBytes e false tr = dataBytes d false ys ∧
    dataBytes e true tr = dataBytes d true ys ∧ calls e tr = calls d ys := by
  have inp := childInputs ha hb he hl agree h h'
  have eq := inp.status_eq
  obtain ⟨base,text,_,size,_,sp,_⟩ := pub
  have lowEq : low d = low e := by unfold low;rw [sp]
  have tmpEq : tmp d = tmp e := by unfold tmp;rw [lowEq]
  have targetEq : target d a = target e a := by unfold target;rw [base]
  have pc : Lantern.Proofs.ARM64.BalanceChurn.pcTrace l.toSite s.mem.read8 (childArgs a (tmp e)) =
      Lantern.Proofs.ARM64.BalanceChurn.pcTrace l.toSite u.mem.read8 (childArgs a (tmp e)) :=
    lantern_get_total_active_balance.pcs_congr inp _ _ _
  have mask : Lantern.Proofs.ARM64.BalanceChurn.visible e = Lantern.Proofs.ARM64.BalanceChurn.visible d := by
    funext p;simp only [Lantern.Proofs.ARM64.BalanceChurn.visible,stack,image,sp,size,base,text]
  have mask' : Lantern.Proofs.ARM64.ActivationChurn.visible e = Lantern.Proofs.ARM64.ActivationChurn.visible d := mask
  have rd : Lantern.Proofs.ARM64.BalanceChurn.readTrace e s.mem.read8 (childArgs a (tmp e)) = Lantern.Proofs.ARM64.BalanceChurn.readTrace d u.mem.read8 (childArgs a (tmp e)) := by
    change List.filter (Lantern.Proofs.ARM64.BalanceChurn.visible e) _ = List.filter (Lantern.Proofs.ARM64.BalanceChurn.visible d) _
    rw [mask,Lantern.Proofs.ARM64.BalanceChurn.readEq (c:=(childArgs a (tmp e)).toBalance) inp rfl rfl rfl]
  refine ⟨?_,?_,w.writes.trans w'.writes.symm,w.calls.trans w'.calls.symm⟩
  · rw [w.control,w'.control]
    simp only [childPC,tmpEq,Lantern.Proofs.ARM64.ActivationChurn.control,Lantern.Proofs.ARM64.BalanceChurn.control,Lantern.Proofs.ARM64.ActivationChurn.pcTrace,pc,eq,sub,h.sp,h'.sp,lowEq,targetEq]
  · rw [w.reads,w'.reads]
    simp only [childReads,tmpEq,Lantern.Proofs.ARM64.ActivationChurn.accesses,Lantern.Proofs.ARM64.ActivationChurn.readTrace,Lantern.Proofs.ARM64.BalanceChurn.accesses,rd,eq,Lantern.Proofs.ARM64.ActivationChurn.span8,Lantern.Proofs.ARM64.BalanceChurn.span8,mask,mask']

end Lantern.Proofs.ARM64.ChurnUpdate
