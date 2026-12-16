import LanternProofs.ARM64.SeenAddBlock.Test

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}




variable {i : Nat}
theorem assign (v : Admit e m a) (c : Cursor e m a s i) {x : Instr} {ac : List DataAccess}
    {d : BitVec 5} {z : BitVec 64}
    (hd : Decoded i x) (nr : isReturn x = false) (nc : isCall x = false)
    (ev : mkEvent x s = ⟨s.pc,s.sp,ac,none⟩) (small : d.toNat < 18)
    (step : e.prog.evalInst x s = (s.writeReg64 (.gpr d) z).advancePC) :
    ∃ t, Cursor e m a t (i+1) ∧ Prefix e s t [atStep e a i ac] ∧ t.mem = s.mem ∧
      t.pstate = s.pstate ∧ t.readReg64 (.gpr d) = z ∧
      ∀ k : BitVec 5, k ≠ d → t.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
  have p := one v c hd nr nc ev
  rw [step] at p
  have rest (k : BitVec 5) (hk : k ≠ d) :
      (s.writeReg64 (.gpr d) z).advancePC.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
    rw [BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ hk]
  refine ⟨(s.writeReg64 (.gpr d) z).advancePC,tick c small rfl rfl rfl rfl rest,p,rfl,rfl,?_,rest⟩
  rw [BaseReward.readReg64_advancePC,writeReg64_readReg64_same _ _ (by intro eq;rw [eq] at small;revert small;decide)]

theorem jump (v : Admit e m a) (c : Cursor e m a s i) {x : Instr} {j : Nat}
    (hd : Decoded i x) (nr : isReturn x = false) (nc : isCall x = false)
    (ev : mkEvent x s = ⟨s.pc,s.sp,[],none⟩)
    (step : let t := e.prog.evalInst x s
            t.pc = wrapperPC e (4*j) ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
            ∀ k, t.readReg64 (.gpr k) = s.readReg64 (.gpr k)) :
    ∃ t, Cursor e m a t j ∧ Prefix e s t [atStep e a i] ∧ t.mem = s.mem ∧
      ∀ k, t.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
  obtain ⟨pc,mem,run,sp,reg⟩ := step
  exact ⟨_,⟨run.trans c.run,pc,sp.trans c.sp,fun j lo hi => (reg _).trans (c.preserved j lo hi),
    by unfold SavedWords;rw [mem];exact c.kept,by rw [mem];exact c.frame,by rw [mem];exact c.outside⟩,
    one v c hd nr nc ev,mem,reg⟩

def selection (m : Lantern.Reference.Memory) (a : Args) :=
  if found m a = missing then 0#64 else addr (dest m a)

def pathPC (m : Lantern.Reference.Memory) (a : Args) :=
  if found m a = missing then 25 else 44

def dispatchTrace (e : Env) (a : Args) :=
  [atStep e a 19 [⟨false,cell e a 96,8⟩,⟨false,cell e a 104,8⟩],
    atStep e a 20,atStep e a 21,atStep e a 22,atStep e a 23,atStep e a 24]

theorem dispatch (v : Admit e m a) (ent : Entry m a) (r : Resume e m a s) :
    ∃ t, Cursor e m a t (pathPC m a) ∧ Prefix e s t (dispatchTrace e a) ∧
      t.mem = s.mem ∧ t.readReg64 (.gpr 0#5) = selection m a := by
  have ad : s.readReg64 .sp + 96#64 = cell e a 96 := by
    change s.sp + 96#64 = _;rw [r.sp];exact (BitVec.ofNat_add ..).symm
  have hi : cell e a 96 + 8#64 = cell e a 104 := by unfold cell;rw [← BitVec.ofNat_add _ 8,Nat.add_assoc]
  have ld := ldpQ e.prog s 9 10 .sp 96 _ (r.cursor.al v) ad
    (readSaved (s:=s) v r.frame 96 (by decide)) (by rw [hi]; exact readSaved (s:=s) v r.frame 104 (by decide))
  rw [hi,r.result,r.tablePtr] at ld
  obtain ⟨s20,c20,p19,m20,x9,x10,_⟩ := pair (x:=i19) (r:=9#5) (k:=10#5)
    (ac:=[⟨false,cell e a 96,8⟩,⟨false,cell e a 104,8⟩]) v r.cursor ⟨by decide,dec19⟩ rfl rfl
    (by change Event.mk s.pc s.sp [⟨false,s.readReg64 .sp + 96#64,8⟩,⟨false,s.readReg64 .sp + 96#64 + 8#64,8⟩] none = _
        rw [ad,hi]) (by decide) (by decide) (by decide) ld
  obtain ⟨s21,c21,p20,m21,_,x11,reg21⟩ := assign (x:=i20) (d:=11#5) (z:=48#64) (ac:=[])
    v c20 ⟨by decide,dec20⟩ rfl rfl rfl (by decide) (lantern_app_store_slot.movZStep e.prog s20 11 48)
  let s22 := (s21.setPState (AddWithCarry64 (addr (found m a)) 1#64 false).2).advancePC
  have test : e.prog.evalInst i21 s21 = s22 := by
    change (s21.setPState (AddWithCarry64 (s21.readReg64 (.gpr 9#5)) 1#64 false).2).advancePC = _
    rw [reg21 _ (by decide),x9]
  have p21 := one (x:=i21) (ac:=[]) v c21 ⟨by decide,dec21⟩ rfl rfl rfl
  rw [test] at p21
  have c22 : Cursor e m a s22 22 := tick (d:=0#5) c21 (by decide) rfl rfl rfl rfl (fun _ _ => rfl)
  have madd : e.prog.evalInst i22 s22 =
      (s22.writeReg64 (.gpr 0#5) (addr (table a)+addr (found m a)*48#64)).advancePC := by
    change (s22.writeReg64 (.gpr 0#5) (s21.readReg64 (.gpr 10#5) +
      s21.readReg64 (.gpr 9#5) * s21.readReg64 (.gpr 11#5))).advancePC = _
    rw [reg21 _ (by decide),reg21 _ (by decide),x9,x10,x11]
  obtain ⟨s23,c23,p22,m23,fl,val,_⟩ := assign (x:=i22) (d:=0#5) (ac:=[]) v c22
    ⟨by decide,dec22⟩ rfl rfl rfl (by decide) madd
  have flag : ConditionHolds .EQ s23.pstate = decide (found m a = missing) := by
    rw [fl];change ConditionHolds .EQ (AddWithCarry64 (addr (found m a)) 1#64 false).2 = _
    simp only [cmn,eqMissing ent]
  have sel : e.prog.evalInst i23 s23 = (s23.writeReg64 (.gpr 0#5) (selection m a)).advancePC := by
    change (s23.writeReg64 (.gpr 0#5) (if ConditionHolds .EQ s23.pstate then 0#64 else s23.readReg64 (.gpr 0#5))).advancePC = _
    simp only [flag,decide_eq_true_eq,val,selection]
    split
    · rfl
    · rename_i hit;rw [destHit hit]
  obtain ⟨s24,c24,p23,m24,_,sel24,_⟩ := assign (x:=i23) (d:=0#5) (ac:=[]) v c23
    ⟨by decide,dec23⟩ rfl rfl rfl (by decide) sel
  have ⟨pc,mem,run,sp,reg⟩ := BaseReward.step_cbnz e.prog s24 0#5 80#64
  have next : (e.prog.evalInst i24 s24).pc = wrapperPC e (4*pathPC m a) := by
    refine pc.trans ?_
    rw [sel24,c24.pc]
    simp only [selection,pathPC,beq_iff_eq]
    split
    · rw [ite_eq_left rfl];exact advancePc e 96
    · rename_i hit;rw [ite_eq_right (show addr (dest m a) ≠ 0#64 from ent.addrNe (.inl hit))]
      unfold wrapperPC;rw [BitVec.add_assoc];rfl
  obtain ⟨t,ct,p24,mt,regs⟩ := jump (x:=i24) v c24 ⟨by decide,dec24⟩ rfl rfl rfl ⟨next,mem,run,sp,reg⟩
  exact ⟨t,ct,p19.append (p20.append (p21.append (p22.append (p23.append p24)))),
    mt.trans (m24.trans (m23.trans (m21.trans m20))),(regs _).trans sel24⟩

end Lantern.Proofs.ARM64.SeenAddBlock
