import LanternProofs.ARM64.ProposerReward.Epilogue

namespace Lantern.Proofs.ARM64.ProposerReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetProposerReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

open GetTotalActiveBalance (validatorsPartOffset validatorsOffset validatorsCountOffset)

open ValidatorReward (ldrSpEvent mkEvent_str_off)

def calcTrace (e : Env) (a : Args) :=
  [atStep e a 6 [⟨false,addr (tmp e a),8⟩], atStep e a 7, atStep e a 8]

theorem compute (v : Admit e m a) (C : Cursor e m a s 6)
    (held : HoldsU64 s.mem.read8 (tmp e a) (GetBaseReward.reward m a)) :
    ∃ u, Cursor e m a u 9 ∧ Prefix e s u (calcTrace e a) ∧
      u.readReg64 (.gpr 9#5) = addr (reward m a) ∧
      u.readReg64 (argReg 0) = s.readReg64 (argReg 0) := by
  have ea : s.sp + 24#64 = addr (tmp e a) := by rw [C.sp];exact frameAddress e a 24
  have can := slotCanRead v C.frame (k:=24) (by decide)
  obtain ⟨s1,C1,P0,V0,R0⟩ := move (x:=i6) (d:=9#5) (ac:=[⟨false,addr (tmp e a),8⟩]) v C
    ⟨by decide,dec6⟩ rfl rfl (ldrSpEvent s 9#5 24#64 _ ea) (by decide)
    (BaseReward.step_ldr_sp e.prog s 9#5 (by decide) 24#64 _ (C.al v) ea can)
  have num : (s1.readReg64 (.gpr 9#5)).toNat = GetBaseReward.reward m a := by
    rw [V0]
    rw [BaseReward.read64_of_holdsU64 _ (tmp e a) _ (slotFits v (k:=24) (by decide)) held.1 held, BitVec.toNat_ofNat, Nat.mod_eq_of_lt held.1]
  obtain ⟨s2,C2,P1,V1,R1⟩ := move (x:=i7) (d:=10#5) (ac:=[]) v C1
    ⟨by decide,dec7⟩ rfl rfl rfl (by decide) (BaseReward.step_movz e.prog s1 10#5 (by decide) 8 0)
  have den : s2.readReg64 (.gpr 10#5) = 8#64 := V1
  obtain ⟨s3,C3,P2,V2,R2⟩ := move (x:=i8) (d:=9#5) (ac:=[]) v C2
    ⟨by decide,dec8⟩ rfl rfl rfl (by decide)
    (BaseReward.step_udiv e.prog 9#5 9#5 10#5 s2 (by decide) (by rw [den];decide))
  refine ⟨s3,C3,Prefix.append P0 (Prefix.append P1 P2),?_,?_⟩
  · rw [V2,den,R1 _ (by decide),num];rfl
  · exact (R2 0 (by decide)).trans ((R1 0 (by decide)).trans (R0 0 (by decide)))

def writeTrace (e : Env) (a : Args) :=
  [atStep e a 9 [⟨false,addr (frameBase e a+16),8⟩],atStep e a 10 [⟨true,addr a.out,8⟩]]

theorem publish (v : Admit e m a) (ent : Entry m a)
    (C0 : Cursor e m a s 9)
    (val : s.readReg64 (.gpr 9#5) = addr (reward m a)) :
    ∃ z, Exit e a z ∧ Prefix e s z (writeTrace e a) ∧
      (z.readReg64 (argReg 0)).toNat = (s.readReg64 (argReg 0)).toNat ∧
      (∀ q, ¬Within a.out 8 q → ¬stack e q → z.mem.read8 q = m q) ∧
      ∃ b : Arm64.Memory, z.mem = b.write64 (addr a.out) (addr (reward m a)) := by
  have ea : s.sp + 16#64 = addr (frameBase e a + 16) := by rw [C0.sp];exact frameAddress e a 16
  have can := slotCanRead v C0.frame (k:=16) (by decide)
  obtain ⟨s1,C1,P0,V0,R0⟩ := move (x:=i9) (d:=10#5) (ac:=[⟨false,addr (frameBase e a+16),8⟩])
    v C0 ⟨by decide,dec9⟩ rfl rfl (ldrSpEvent s 10#5 16#64 _ ea) (by decide)
    (BaseReward.step_ldr_sp e.prog s 10#5 (by decide) 16#64 _ (C0.al v) ea can)
  have dst : s1.readReg64 (.gpr 10#5) + 0#64 = addr a.out := by
    rw [BitVec.add_zero,V0];exact C0.kept 2 (by decide)
  have fit : Fits a.out 8 := ent.base.balance.2.2.2.2.2.2.2.1
  have cw : s1.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    exact C1.frame.writePerm _ (v.entry.writePerm _ (BaseReward.within_of_add fit hj)).2
  have st := BaseReward.step_str_off e.prog s1 9#5 10#5 0#64 _ _ dst ((R0 _ (by decide)).trans val) cw
  obtain ⟨u,eu⟩ : ∃ u, u = e.prog.evalInst i10 s1 := ⟨_,rfl⟩
  have P1 := one (x:=i10) v C1 ⟨by decide,dec10⟩ rfl rfl
    (mkEvent_str_off s1 9 10 _ _ dst)
  rw [← eu] at P1
  unfold i10 at eu
  rw [← eu] at st
  obtain ⟨pc,mem,run,sp,regs⟩ := st
  have cu : u.pc = wrapperPC e (4*(11)) := by
    rw [pc,C1.pc,advancePc]
  have load : e.prog.CodeLoaded u.mem := by
    rw [mem]
    obtain ⟨x,pr⟩ := v.matching.words
    exact BaseReward.codeLoaded_write64_outside C1.frame.loaded
      (show e.prog.base = e.base by rw [pr];rfl) v.codeSize.symm _ _ fit v.entry.dataApart
  have keep (k : Nat) (lt : k < 2) : u.mem.read64 (addr (frameBase e a + 8*k)) = value e a k := by
    rw [mem]
    refine Eq.trans ?_ (C1.kept k (by omega))
    apply readWordAgree
    intro j hj
    exact read8_write64_outside _ _ fit _ _ (v.entry.stackApart _
      (slotInside v (k:=8*k) (by omega) _ (within_addr (slotFits v (k:=8*k) (by omega)) hj))).2.2
  refine ⟨u,⟨run.trans C1.run,cu,sp.trans C1.sp,?_,keep 0 (by decide),keep 1 (by decide),?_,?_,load⟩,
    Prefix.append P0 P1,?_,?_⟩
  · exact fun j lo hi => (regs _).trans (C1.preserved j lo hi)
  · intro p;rw [mem,perm_write64];exact C1.frame.perm p
  · intro p hp;rw [mem];exact isLazyFree_write64_false _ _ _ _ (C1.frame.lazy p hp)
  · exact congrArg BitVec.toNat ((regs _).trans (R0 0 (by decide)))
  · exact ⟨fun q hq hs => by rw [mem,read8_write64_outside _ _ fit _ _ hq,C1.frame.preserved q hs],s1.mem,mem⟩

end Lantern.Proofs.ARM64.ProposerReward
