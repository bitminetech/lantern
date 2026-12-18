import LanternProofs.X86_64.EarlierConsolidation.Resume

namespace Lantern.Proofs.X86_64.EarlierConsolidation

open X86
open Lantern.Proofs.X86_64.BalanceChurn (run_mono)
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.EarlierConsolidation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 400000 in
theorem invoke (h : Layout e a l) (v : Valid e m a)
    (inc : ∀ p, stack e p → stack viewer p) (ent : Entry m a)
    (pre : Pre e viewer a l s) : ∃ t tr, Invocation e viewer m a l s t tr := by
  have inp := inputEq v ent pre
  have en := inp.enter ent.toEntry (tmpSlot h v ent)
  have same : Lantern.Reference.BalanceCall.Inputs m s.mem.read (activeArgs e a) :=
    shifted h v ent (fun p hp =>
      ((pre.outside p (fun st => (v.stackApart p st).2.1 (.inl hp))).trans (v.memory p)).symm)
  have incl : ∀ p, stack (child e l s) p → stack e p := fun p hp => (childStack h v pre.sp p hp).1
  obtain ⟨t,tr,o,ret,live,unch,res⟩ :=
    Lantern.Proofs.X86_64.BalanceChurn.evalIn (nestedLayout h v pre) (enter h v ent pre) en viewer (fun p hp => inc p (incl p hp))
  have write : dataBytes viewer true (obs s tr) = [] := by
    refine o.part.writesEq.trans ?_
    unfold Lantern.Proofs.X86_64.BalanceChurn.stores
    split
    · change visible viewer (addr (tmp e)) = []
      have eq : addr (tmp e) = rsp e - 24#64 := by
        simp only [tmp,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      rw [eq]
      exact masked h v inc 24 (by decide)
    · rfl
  have rd : dataBytes viewer false (obs s tr) = nestedReadsIn viewer e m a := by
    refine o.part.readsEq.trans ?_
    unfold nestedReadsIn Lantern.Proofs.X86_64.BalanceChurn.added
    rw [subArgs pre,Lantern.Proofs.X86_64.BalanceChurn.readsEq (e := viewer) same]
    simp only [subStatus (e := e) inp]
  have pcs : tr.map Prod.fst = calleePCs e l m a := by
    refine o.pcs.trans ?_
    unfold Lantern.Proofs.X86_64.BalanceChurn.control Lantern.Proofs.X86_64.BalanceChurn.calleePCs calleePCs
    rw [subArgs pre,← lantern_get_total_active_balance.pcs_congr same]
    simp only [Lantern.Proofs.X86_64.BalanceChurn.tailTrace,subStatus (e := e) inp]
    rfl
  have step : tr.length ≤ Lantern.Proofs.X86_64.BalanceChurn.stepBound m a := by
    have len := o.len
    unfold Lantern.Proofs.X86_64.BalanceChurn.stepBound lantern_get_total_active_balance.stepBound
    rw [inp.base.count]
    exact len
  have one : (t.regs.get .rax).toNat = Lantern.Reference.BalanceCall.status m a.toBalance ∧
      ((t.regs.get .rax).toNat = Status.OK → HoldsU64 t.mem.read (tmp e) (Lantern.Reference.BalanceChurn.rounded .balance m a)) := by
    with_reducible
      simp only [args] at res
      exact inp.returned (f := t.mem.read) (tmp := tmp e) (code := (t.regs.get .rax).toNat) en res
  refine ⟨t,tr,⟨run_mono (subFetch h s) o.part.run,rd,write,o.part.callsEq,liftBound pre o.part.bound⟩,
    o.closed,pcs,step,live,?_,ret.2.2.2,?_,?_,?_,?_,?_,?_,one.1,one.2⟩
  · have retPC : t.rip = s.mem.readSize .q (s.regs.get .rsp) := ret.1
    rw [retPC,pre.sp,pre.ret]
  · have sp : t.regs.get .rsp = s.regs.get .rsp + 8 := ret.2.1
    rw [sp,pre.sp]; bv_omega
  · exact fun g hg => (ret.2.2.1 g hg).trans (pre.saved g hg)
  · exact fun p ns => (unch p (fun hp => ns (slotIn h v 24 (by decide) p hp))
      (fun sc => ns (incl _ sc))).trans (pre.outside _ ns)
  · exact (restore h v pre (t := t) unch 40 (.inr (.inr rfl))).trans pre.cfg
  · exact (restore h v pre (t := t) unch 32 (.inr (.inl rfl))).trans pre.out
  · have rest := restore h v pre (t := t) unch 0 (.inl rfl)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] at rest
    exact rest.trans pre.caller

end Lantern.Proofs.X86_64.EarlierConsolidation
