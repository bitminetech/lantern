import LanternProofs.ARM64.ValidatorReward.Epilogue

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

open GetTotalActiveBalance (validatorsPartOffset validatorsOffset validatorsCountOffset)

def writeTrace (e : Env) (a : Args) :=
  let i := tail (early a) a.preset
  [atStep e a (i+8) [⟨false,addr (frameBase e a+32),8⟩],
   atStep e a (i+9) [⟨true,addr a.out,8⟩],atStep e a (i+10)]

theorem publish (v : Admit e m a) (ent : Entry m a)
    (C0 : Cursor e m a s (tail (early a) a.preset+8))
    (val : s.readReg64 (.gpr 9#5) = addr (reward m a)) :
    ∃ z, Exit e a z ∧ Prefix e s z (writeTrace e a) ∧
      (z.readReg64 (argReg 0)).toNat = Status.OK ∧
      (∀ q, ¬Within a.out 8 q → ¬stack e q → z.mem.read8 q = m q) ∧
      ∃ b : Arm64.Memory, z.mem = b.write64 (addr a.out) (addr (reward m a)) := by
  have ea : s.sp + 32#64 = addr (frameBase e a + 32) := by rw [C0.sp];exact frameAddress e a 32
  have can := slotCanRead v C0.frame (k:=32) (by decide)
  have D0 : Decoded (early a) a.preset (tail (early a) a.preset + 8) destination :=
    ⟨by cases early a <;> cases a.preset <;> decide,decdestination _ _⟩
  obtain ⟨s1,C1,P0,V0,R0⟩ := move (d:=12#5) (ac:=[⟨false,addr (frameBase e a+32),8⟩]) v C0 D0 rfl rfl
    (ldrSpEvent s 12#5 32#64 _ ea) (by decide) (BaseReward.step_ldr_sp e.prog s 12#5 (by decide) 32#64 _ (C0.al v) ea can)

  have dst : s1.readReg64 (.gpr 12#5) + 0#64 = addr a.out := by
    rw [BitVec.add_zero,V0];exact C0.kept 4 (by decide)
  have fit : Fits a.out 8 := ent.balance.2.2.2.2.2.2.2.1
  have cw : s1.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    exact C1.frame.writePerm _ (v.entry.writePerm _ (BaseReward.within_of_add fit hj)).2
  have st := BaseReward.step_str_off e.prog s1 9#5 12#5 0#64 _ _ dst ((R0 _ (by decide)).trans val) cw
  obtain ⟨u,eu⟩ : ∃ u, u = e.prog.evalInst store s1 := ⟨_,rfl⟩
  have P1 := one (x:=store) v C1 ⟨by cases early a <;> cases a.preset <;> decide,decstore _ _⟩ rfl rfl
    (mkEvent_str_off s1 9 12 _ _ dst)
  rw [← eu] at P1
  unfold store at eu
  rw [← eu] at st
  obtain ⟨pc,mem,run,sp,regs⟩ := st
  have cu : u.pc = wrapperPC e (4*(tail (early a) a.preset+10)) := by
    rw [pc,C1.pc,advancePc];congr 1
  have load : e.prog.CodeLoaded u.mem := by
    rw [mem]
    obtain ⟨x,y,pr⟩ := v.matching.words
    exact BaseReward.codeLoaded_write64_outside C1.frame.loaded
      (show e.prog.base = e.base by rw [pr];rfl) v.codeSize.symm _ _ fit v.entry.dataApart
  have fetch := fetchD (x:=success) v load cu ⟨by cases early a <;> cases a.preset <;> decide,decsuccess _ _⟩
  obtain ⟨z,ez⟩ : ∃ z, z = e.prog.evalInst success u := ⟨_,rfl⟩
  have done' := BaseReward.step_movz e.prog u 0#5 (by decide) 0#16 0
  have eval : z = e.prog.evalInst (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) u := ez
  rw [← eval] at done'
  obtain ⟨zc,zm,zr,zs,_,z0,zreg⟩ := done'
  have P2 : Prefix e u z [atStep e a (tail (early a) a.preset+10)] := by
    have event : e.mkEvent success u = atStep e a (tail (early a) a.preset+10) := by
      rw [v.matching.mkEvent]
      change Event.mk u.pc u.sp [] none = _
      rw [cu,sp,C1.sp];rfl
    rw [← event]
    intro f ev w
    exact BaseReward.dwalk_flat_step_state (run.trans C1.run) fetch rfl rfl ez w
  have keep (k : Nat) (lt : k < 2) : z.mem.read64 (addr (frameBase e a + 8*k)) = value e a k := by
    rw [zm,mem]
    refine Eq.trans ?_ (C1.kept k (by omega))
    apply readWordAgree
    intro j hj
    exact read8_write64_outside _ _ fit _ _ (v.entry.stackApart _
      (slotInside v (k:=8*k) (by omega) _ (within_addr (slotFits v (k:=8*k) (by omega)) hj))).2.2
  refine ⟨z,⟨zr.trans (run.trans C1.run),?_,zs.trans (sp.trans C1.sp),?_,keep 0 (by decide),
    keep 1 (by decide),?_,?_,by rw [zm];exact load⟩,Prefix.append P0 (Prefix.append P1 P2),?_,?_⟩
  · rw [zc,cu,advancePc];congr 1
  · intro j lo hi
    have ne : BitVec.ofNat 5 j ≠ 0#5 := by
      intro eq
      have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
      change j = 0 at this
      omega
    exact (zreg _ ne).trans ((regs _).trans (C1.preserved j lo hi))
  · intro p;rw [zm,mem,perm_write64];exact C1.frame.perm p
  · intro p hp;rw [zm,mem];exact isLazyFree_write64_false _ _ _ _ (C1.frame.lazy p hp)
  · exact congrArg BitVec.toNat z0
  · exact ⟨fun q hq hs => by rw [zm,mem,read8_write64_outside _ _ fit _ _ hq,C1.frame.preserved q hs],s1.mem,zm.trans mem⟩

end Lantern.Proofs.ARM64.ValidatorReward
