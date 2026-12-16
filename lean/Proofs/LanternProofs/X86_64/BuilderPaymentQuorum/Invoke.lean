import LanternProofs.X86_64.BuilderPaymentQuorum.Resume

namespace Lantern.Proofs.X86_64.BuilderPaymentQuorum

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.BuilderPaymentQuorum
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Preset} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 400000 in
theorem invoke (h : Layout k e a l) (v : Valid k e m a)
    (incl : ∀ p, stack e p → stack viewer p) (ent : Entry m a)
    (pre : Pre e viewer a l s) : ∃ t tr, Invocation e viewer m a l s t tr := by
  have inp := inputEq v ent pre
  have en := inp.enter ent.balance (tmpSlot h v ent)
  have same : Lantern.Reference.BalanceCall.Inputs m s.mem.read (args e a) :=
    shifted h v ent (fun p hp =>
      ((pre.outside p (fun st => (v.stackApart p st).2.1 hp)).trans (v.memory p)).symm)
  have link : lantern_get_total_active_balance.LinkedAt (child e l s) (args e a).preset l.epoch l.slot := by
    change lantern_get_total_active_balance.LinkedAt _ a.preset _ _
    rw [← h.preset]
    exact h.link
  have cp : lantern_get_total_active_balance.HasCalleePreset (child e l s) (args e a).preset :=
    ⟨rfl,rfl,rfl,l.epoch,l.slot,link⟩
  have sub : ∀ p, stack (child e l s) p → stack e p := fun p hp => (childStack h v pre.sp p hp).1
  obtain ⟨t,tr,run,closed,pcs,live,len,res,unch,ret,rd,wr,callsEq,bound,_⟩ :=
    lantern_get_total_active_balance.evalIn (child e l s) viewer (fun p st => incl p (sub p st)) s.mem.read (args e a) (enter h v ent pre) rfl cp en l.epoch l.slot link
  have write : dataBytes viewer true (obs s tr) = [] := by
    refine wr.trans ?_
    split
    · rfl
    · change visible viewer (addr (tmp e)) = []
      have eq : addr (tmp e) = rsp e - 72#64 := by
        simp only [tmp,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      rw [eq]
      exact masked h v incl 72 (by decide)
  have pcEq := lantern_get_total_active_balance.pcs_congr same l.callee l.epoch l.slot
  have step : tr.length ≤ lantern_get_total_active_balance.stepBound m a := by
    unfold lantern_get_total_active_balance.stepBound
    rw [inp.count]
    change tr.length ≤ 44 + 10 * Lantern.Reference.GetTotalActiveBalance.validatorsCount s.mem.read (args e a) at len
    exact len
  with_reducible
    simp only [Lantern.Reference.GetTotalActiveBalance.spec,args] at res unch
  have one : (t.regs.get .rax).toNat = Lantern.Reference.BalanceCall.status m a ∧
      ((t.regs.get .rax).toNat = Status.OK → HoldsU64 t.mem.read (tmp e) (Lantern.Reference.GetTotalActiveBalance.expectedTotalActiveBalance m a)) := by
    with_reducible exact inp.returned (f := t.mem.read) (tmp := tmp e) (code := (t.regs.get .rax).toNat) res
  refine ⟨t,tr,⟨run_mono (subFetch h s) run,rd.trans (readsEq (e := viewer) same).symm,write,callsEq,liftBound pre bound⟩,
    closed,pcs.trans pcEq.symm,step,live,?_,ret.2.2.2,?_,?_,?_,?_,?_,one.1,one.2⟩
  · have retPC : t.rip = s.mem.readSize .q (s.regs.get .rsp) := ret.1
    rw [retPC,pre.sp,pre.ret]
  · have sp : t.regs.get .rsp = s.regs.get .rsp + 8 := ret.2.1
    rw [sp,pre.sp]; bv_omega
  · constructor
    · exact (restore h v pre (t := t) unch 8 (by decide)).trans pre.spills.rbx
    · exact (restore h v pre (t := t) unch 16 (by decide)).trans pre.spills.rbp
    · exact (restore h v pre (t := t) unch 24 (by decide)).trans pre.spills.r12
    · exact (restore h v pre (t := t) unch 32 (by decide)).trans pre.spills.r13
    · exact (restore h v pre (t := t) unch 40 (by decide)).trans pre.spills.r14
    · exact (restore h v pre (t := t) unch 48 (by decide)).trans pre.spills.r15

  · exact fun p ns => (unch p (fun hp => ns (slotIn h v 72 (by decide) p hp))
      (fun sc => ns (sub _ sc))).trans (pre.outside _ ns)
  · exact (ret.2.2.1 .rbx (by simp [sysvCalleeSaved])).trans pre.out
  · have rest := restore h v pre (t := t) unch 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] at rest
    exact rest.trans pre.caller

end Lantern.Proofs.X86_64.BuilderPaymentQuorum
