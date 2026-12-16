import LanternProofs.ARM64.DbFindRoot.Compute

namespace Lantern.Proofs.ARM64.DbFindRoot

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbFindRoot Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}


def writeTrace (e : Env) (a : Args) :=
  [atStep e a 10 [⟨true,addr a.out,8⟩],atStep e a 11]

theorem publish (v : Admit e m a) (ent : Entry m a) (c : Cursor e m a s 10)
    (out : s.readReg64 (argReg 7) = addr a.out) (val : s.readReg64 (argReg 0) = addr (ref m a)) :
    ∃ t, Exit e a t ∧ Prefix e s t (writeTrace e a) ∧
      t.readReg64 (argReg 0) = 0#64 ∧
      (∀ q, ¬Within a.out 8 q → ¬stack e q → t.mem.read8 q = m q) ∧
      t.mem = s.mem.write64 (addr a.out) (addr (ref m a)) := by
  have dst : s.readReg64 (.gpr 7#5) + 0#64 = addr a.out := by rw [BitVec.add_zero];exact out
  have cw : s.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    exact c.frame.writePerm _ (v.entry.writePerm _ (BaseReward.within_of_add ent.outFits hj)).2
  have st := BaseReward.step_str_off e.prog s 0#5 7#5 0#64 _ _ dst val cw
  obtain ⟨u,eu⟩ : ∃ u, u = e.prog.evalInst i10 s := ⟨_,rfl⟩
  have p := one (x:=i10) v c ⟨by decide,dec10⟩ rfl rfl
    (ValidatorReward.mkEvent_str_off s 0 7 _ _ dst)
  rw [← eu] at p
  unfold i10 at eu
  erw [← eu] at st
  obtain ⟨pc,mem,run,sp,regs⟩ := st
  obtain ⟨fm,kept⟩ := updated (s:=s) (t:=u) v ent c.frame c.kept (addr (ref m a)) mem
  have cu : Cursor e m a u 11 := by
    refine ⟨run.trans c.run,by rw [pc,c.pc,advancePc],sp.trans c.sp,
      fun j lo hi => (regs _).trans (c.preserved j lo hi),kept,fm,?_⟩
    intro q ns nw
    rw [mem,read8_write64_outside _ _ ent.outFits _ _ nw,c.outside q ns nw]
  obtain ⟨t,et⟩ : ∃ t, t = e.prog.evalInst i11 u := ⟨_,rfl⟩
  have q := one (x:=i11) (ac:=[]) v cu ⟨by decide,dec11⟩ rfl rfl rfl
  rw [← et] at q
  have fin := BaseReward.step_movz e.prog u 0 (by decide) 0 0
  erw [← et] at fin
  obtain ⟨pc',mem',run',sp',_,status,rest⟩ := fin
  have ct := tick (t:=t) (d:=0#5) cu (by decide) pc' mem' run' sp' rest
  exact ⟨t,⟨ct.run,ct.pc,ct.sp,ct.preserved,ct.kept 0 (by decide),ct.kept 1 (by decide),
    ct.frame.perm,ct.frame.lazy,ct.frame.loaded⟩,p.append q,status,
    fun q nw ns => ct.outside q ns nw,mem'.trans mem⟩

end Lantern.Proofs.ARM64.DbFindRoot
