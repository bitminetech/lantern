import LanternProofs.ARM64.SeenAddBlock.Dispatch

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}




def limitTrace (e : Env) (a : Args) :=
  [atStep e a 25 [⟨false,cell e a 16,8⟩,⟨false,cell e a 24,8⟩],
   atStep e a 26 [⟨false,addr (a.seen+40),8⟩],
   atStep e a 27 [⟨false,addr (a.seen+48),8⟩],
   atStep e a 28 [],
   atStep e a 29 [⟨false,addr (a.seen+96),8⟩],
   atStep e a 30 [⟨false,addr (a.seen+40),8⟩],
   atStep e a 31 [],
   atStep e a 32 [],
   atStep e a 33 []]

theorem limit (v : Admit e m a) (ent : Entry m a) (c25 : Cursor e m a s 25)
    (fm : FrameMemory e m s.mem) (lo : s.mem.read64 (cell e a 16) = addr a.seen)
    (hi : s.mem.read64 (cell e a 24) = addr a.root) :
    ∃ t, Cursor e m a t 34 ∧ Prefix e s t (limitTrace e a) ∧ t.mem = s.mem ∧
      t.readReg64 (.gpr 0#5) = addr a.seen ∧ t.readReg64 (.gpr 1#5) = addr a.root ∧
      t.readReg64 (.gpr 9#5) = addr (table a) ∧ t.readReg64 (.gpr 10#5) = addr a.count ∧
      t.readReg64 (.gpr 11#5) = addr (capacity a) ∧ t.readReg64 (.gpr 12#5) = 48#64 := by
  let s25 := s
  have ad25 : s25.readReg64 .sp + 16#64 = cell e a 16 := by
    change s25.sp + 16#64 = _;rw [c25.sp];exact (BitVec.ofNat_add ..).symm
  have hi25 : cell e a 16 + 8#64 = cell e a 24 := by unfold cell;rw [← BitVec.ofNat_add _ 8,Nat.add_assoc]
  have ld25 := ldpQ e.prog s25 0#5 1#5 .sp 16#64 _ (c25.al v) ad25
    (slotCanRead (k:=16) v c25.frame (by decide)) (by rw [hi25];exact slotCanRead (k:=24) v c25.frame (by decide))
  rw [hi25,lo,hi] at ld25
  obtain ⟨s26,c26,p25,m26,x0,x1,reg26⟩ := pair (x:=i25) (r:=0#5) (k:=1#5)
    (ac:=[⟨false,cell e a 16,8⟩,⟨false,cell e a 24,8⟩]) v c25 ⟨by decide,dec25⟩ rfl rfl
    (by change Event.mk s25.pc s25.sp [⟨false,s25.readReg64 .sp + 16#64,8⟩,⟨false,s25.readReg64 .sp + 16#64 + 8#64,8⟩] none = _
        rw [ad25,hi25]) (by decide) (by decide) (by decide) ld25
  have ad26 : s26.readReg64 (.gpr 0#5) + 40#64 = addr (a.seen+40) := by
    rw [x0];exact (BitVec.ofNat_add ..).symm
  have info26 := ent.header 40 (by decide) (by decide)
  have fm26 : FrameMemory e m s26.mem := by rw [m26];exact fm
  obtain ⟨can26,read26⟩ := readOriginal (s:=s26) v fm26 (a.seen+40) info26.fit info26.rd
  have ld26 := ldrQ e.prog s26 9#5 0#5 40#64 (by rw [ad26];exact can26)
  rw [ad26,read26,ent.blocksEq] at ld26
  obtain ⟨s27,c27,p26,m27,_,set27,reg27⟩ := assign (x:=i26) (d:=9#5) (ac:=[⟨false,addr (a.seen+40),8⟩])
    v c26 ⟨by decide,dec26⟩ rfl rfl (by change Event.mk s26.pc s26.sp [⟨false,s26.readReg64 (.gpr 0#5) + 40#64,8⟩] none = _;rw [ad26]) (by decide) ld26
  have ad27 : s27.readReg64 (.gpr 0#5) + 48#64 = addr (a.seen+48) := by
    rw [reg27 _ (by decide),x0];exact (BitVec.ofNat_add ..).symm
  have info27 := ent.header 48 (by decide) (by decide)
  have fm27 : FrameMemory e m s27.mem := by rw [m27,m26];exact fm
  obtain ⟨can27,read27⟩ := readOriginal (s:=s27) v fm27 (a.seen+48) info27.fit info27.rd
  have ld27 := ldrQ e.prog s27 10#5 0#5 48#64 (by rw [ad27];exact can27)
  rw [ad27,read27,show u64At m (a.seen+48) = a.count from ent.countEq] at ld27
  obtain ⟨s28,c28,p27,m28,_,set28,reg28⟩ := assign (x:=i27) (d:=10#5) (ac:=[⟨false,addr (a.seen+48),8⟩])
    v c27 ⟨by decide,dec27⟩ rfl rfl (by change Event.mk s27.pc s27.sp [⟨false,s27.readReg64 (.gpr 0#5) + 48#64,8⟩] none = _;rw [ad27]) (by decide) ld27
  have ld28 := lantern_app_store_slot.addRegStep e.prog s28 9 0 9
  simp only [lantern_app_store_slot.put,lantern_app_store_slot.get,lantern_app_store_slot.r,argReg] at ld28
  rw [reg28 _ (by decide),reg27 _ (by decide),x0,reg28 _ (by decide),set27,← BitVec.ofNat_add] at ld28
  obtain ⟨s29,c29,p28,m29,_,set29,reg29⟩ := assign (x:=i28) (d:=9#5) (ac:=[])
    v c28 ⟨by decide,dec28⟩ rfl rfl rfl (by decide) ld28
  have ad29 : s29.readReg64 (.gpr 0#5) + 96#64 = addr (a.seen+96) := by
    rw [reg29 _ (by decide),reg28 _ (by decide),reg27 _ (by decide),x0];exact (BitVec.ofNat_add ..).symm
  have info29 := ent.header 96 (by decide) (by decide)
  have fm29 : FrameMemory e m s29.mem := by rw [m29,m28,m27,m26];exact fm
  obtain ⟨can29,read29⟩ := readOriginal (s:=s29) v fm29 (a.seen+96) info29.fit info29.rd
  have ld29 := ldrQ e.prog s29 11#5 0#5 96#64 (by rw [ad29];exact can29)
  rw [ad29,read29,ent.rootsEq] at ld29
  obtain ⟨s30,c30,p29,m30,_,set30,reg30⟩ := assign (x:=i29) (d:=11#5) (ac:=[⟨false,addr (a.seen+96),8⟩])
    v c29 ⟨by decide,dec29⟩ rfl rfl (by change Event.mk s29.pc s29.sp [⟨false,s29.readReg64 (.gpr 0#5) + 96#64,8⟩] none = _;rw [ad29]) (by decide) ld29
  have ad30 : s30.readReg64 (.gpr 0#5) + 40#64 = addr (a.seen+40) := by
    rw [reg30 _ (by decide),reg29 _ (by decide),reg28 _ (by decide),reg27 _ (by decide),x0];exact (BitVec.ofNat_add ..).symm
  have info30 := ent.header 40 (by decide) (by decide)
  have fm30 : FrameMemory e m s30.mem := by rw [m30,m29,m28,m27,m26];exact fm
  obtain ⟨can30,read30⟩ := readOriginal (s:=s30) v fm30 (a.seen+40) info30.fit info30.rd
  have ld30 := ldrQ e.prog s30 12#5 0#5 40#64 (by rw [ad30];exact can30)
  rw [ad30,read30,ent.blocksEq] at ld30
  obtain ⟨s31,c31,p30,m31,_,set31,reg31⟩ := assign (x:=i30) (d:=12#5) (ac:=[⟨false,addr (a.seen+40),8⟩])
    v c30 ⟨by decide,dec30⟩ rfl rfl (by change Event.mk s30.pc s30.sp [⟨false,s30.readReg64 (.gpr 0#5) + 40#64,8⟩] none = _;rw [ad30]) (by decide) ld30
  have ld31 := lantern_app_store_slot.subRegStep e.prog s31 11 11 12
  simp only [lantern_app_store_slot.put,lantern_app_store_slot.get,lantern_app_store_slot.r,argReg] at ld31
  rw [reg31 _ (by decide),set30,set31] at ld31
  obtain ⟨s32,c32,p31,m32,_,set32,reg32⟩ := assign (x:=i31) (d:=11#5) (ac:=[])
    v c31 ⟨by decide,dec31⟩ rfl rfl rfl (by decide) ld31
  have ld32 : e.prog.evalInst i32 s32 = (s32.writeReg64 (.gpr 12#5) 48#64).advancePC := lantern_app_store_slot.movZStep e.prog s32 12 48
  obtain ⟨s33,c33,p32,m33,_,set33,reg33⟩ := assign (x:=i32) (d:=12#5) (ac:=[])
    v c32 ⟨by decide,dec32⟩ rfl rfl rfl (by decide) ld32
  have ld33 : e.prog.evalInst i33 s33 = (s33.writeReg64 (.gpr 11#5) (addr (capacity a))).advancePC := by
    have nz : (s33.readReg64 (.gpr 12#5) == 0#64) = false := by rw [set33];decide
    simp only [i33,Program.evalInst,execInstWithSvc,execDataProc2,State.readReg,nz,
      Bool.false_eq_true,ite_false,State.writeReg]
    rw [reg33 _ (by decide),set32,set33,ent.space]
  obtain ⟨s34,c34,p33,m34,_,set34,reg34⟩ := assign (x:=i33) (d:=11#5) (ac:=[])
    v c33 ⟨by decide,dec33⟩ rfl rfl rfl (by decide) ld33
  exact ⟨s34,c34,p25.append (p26.append (p27.append (p28.append (p29.append (p30.append (p31.append (p32.append (p33)))))))),by rw [m34,m33,m32,m31,m30,m29,m28,m27,m26],
    by rw [reg34 _ (by decide),reg33 _ (by decide),reg32 _ (by decide),reg31 _ (by decide),reg30 _ (by decide),reg29 _ (by decide),reg28 _ (by decide),reg27 _ (by decide),x0] <;> rfl,
    by rw [reg34 _ (by decide),reg33 _ (by decide),reg32 _ (by decide),reg31 _ (by decide),reg30 _ (by decide),reg29 _ (by decide),reg28 _ (by decide),reg27 _ (by decide),x1] <;> rfl,
    by rw [reg34 _ (by decide),reg33 _ (by decide),reg32 _ (by decide),reg31 _ (by decide),reg30 _ (by decide),set29] <;> rfl,
    by rw [reg34 _ (by decide),reg33 _ (by decide),reg32 _ (by decide),reg31 _ (by decide),reg30 _ (by decide),reg29 _ (by decide),set28] <;> rfl,
    by rw [set34] <;> rfl,
    by rw [reg34 _ (by decide),set33] <;> rfl⟩

def capPC (a : Args) := if a.count < capacity a then 36 else 49

theorem checkSpace (v : Admit e m a) (ent : Entry m a) (c : Cursor e m a s 34)
    (cnt : s.readReg64 (.gpr 10#5) = addr a.count) (cap : s.readReg64 (.gpr 11#5) = addr (capacity a)) :
    ∃ t, Cursor e m a t (capPC a) ∧ Prefix e s t [atStep e a 34,atStep e a 35] ∧
      t.mem = s.mem ∧ ∀ k, t.readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
  let u := (s.setPState (AddWithCarry64 (addr a.count) (~~~(addr (capacity a))) true).2).advancePC
  have cp : e.prog.evalInst i34 s = u := by
    simp only [i34,Program.evalInst,execInstWithSvc,execAddSubShift,evalAddSub,
      shiftVal,shift64,Nat.zero_mod,BitVec.shiftLeft_zero,ite_true,State.readReg,State.writeReg,
      State.writeReg64,cnt,cap] <;> rfl
  have p := one (x:=i34) (ac:=[]) v c ⟨by decide,dec34⟩ rfl rfl rfl
  rw [cp] at p
  have cu : Cursor e m a u 35 := tick (d:=0#5) c (by decide) rfl rfl rfl rfl (fun _ _ => rfl)
  have flag : ConditionHolds .CS u.pstate = decide (capacity a ≤ a.count) := by
    change (AddWithCarry64 (addr a.count) (~~~(addr (capacity a))) true).2.c = _
    rw [BaseReward.subs64_c_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ent.countLt,
      Nat.mod_eq_of_lt ent.capLt]
  have br : e.prog.evalInst i35 u = if a.count < capacity a then u.advancePC else u.setPC (u.pc+56#64) := by
    change (if ConditionHolds .CS u.pstate then u.setPC (u.pc+56#64) else u.advancePC) = _
    by_cases lt : a.count < capacity a
    · simp [flag,lt,Nat.not_le_of_lt lt]
    · simp [flag,lt,Nat.le_of_not_gt lt]
  have step : let t := e.prog.evalInst i35 u
              t.pc = wrapperPC e (4*capPC a) ∧ t.mem = u.mem ∧ t.status = u.status ∧ t.sp = u.sp ∧
              ∀ k, t.readReg64 (.gpr k) = u.readReg64 (.gpr k) := by
    rw [br,capPC];split
    · refine ⟨?_,rfl,rfl,rfl,fun _ => rfl⟩
      change u.pc + 4#64 = _;rw [cu.pc,advancePc]
    · refine ⟨?_,rfl,rfl,rfl,fun _ => rfl⟩
      change u.pc + 56#64 = _;rw [cu.pc];unfold wrapperPC;rw [BitVec.add_assoc] <;> rfl
  obtain ⟨t,ct,q,mem,regs⟩ := jump (x:=i35) (j:=capPC a) v cu ⟨by decide,dec35⟩ rfl rfl rfl step
  exact ⟨t,ct,p.append q,mem,regs⟩

end Lantern.Proofs.ARM64.SeenAddBlock
