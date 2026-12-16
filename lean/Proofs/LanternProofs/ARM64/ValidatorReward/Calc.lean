import LanternProofs.ARM64.ValidatorReward.Lookup

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

open GetTotalActiveBalance (validatorsPartOffset validatorsOffset validatorsCountOffset)

def calcTrace (e : Env) (a : Args) :=
  let i := tail (early a) a.preset
  let ac := [DataAccess.mk false (addr (opPos e a)) 8]
  [atStep e a (i+3),atStep e a (i+4),atStep e a (i+5) (if early a then ac else []),
   atStep e a (i+6) (if early a then [] else ac),atStep e a (i+7)]

theorem opRead (v : Admit e m a) {i} (C : Cursor e m a s i) :
    s.mem.canRead (addr (opPos e a)) 8 = true := by
  unfold opPos
  split
  next old =>
    apply canRead8_of_canRead1
    intro j hj
    exact C.frame.readPerm _ (v.entry.stackPerm _ (rootIn v old _ (BaseReward.within_of_add (rootFit v old) hj))).1
  next late => exact slotCanRead v C.frame (k:=40) (by decide)

theorem ldrSpEvent (s : State) (rt : BitVec 5) (off ea : BitVec 64)
    (hea : s.sp + off = ea) :
    mkEvent (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s =
      ⟨s.pc,s.sp,[⟨false,ea,8⟩],none⟩ := by
  simp only [mkEvent,lantern_get_total_active_balance.mkEvent,dataAccesses,evalAddrMode,State.readReg64,MemWidth.bytes,hea]

theorem rewardFit (ent : Entry m a) (ok : code m a = Status.OK) : reward m a < 2^64 := by
  unfold reward
  dsimp only
  split
  next k => exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self ..) (Nat.div_le_self ..)) (ent.scaled k)
  next k => exact incrementBound m a (safe ok)


theorem calc_phase0 (v : Admit e m a) (ent : Entry m a) (hk : early a = true)
    (C0 : Cursor e m a s (tail (early a) a.preset+3))
    (x9 : s.readReg64 (.gpr 9#5) = addr (effective m a)) :
    ∃ u, Cursor e m a u (tail (early a) a.preset+8) ∧ Prefix e s u (calcTrace e a) ∧
      u.readReg64 (.gpr 9#5) = addr (reward m a) := by
  have D0 : Decoded (early a) a.preset (tail (early a) a.preset + 3) factor :=
    by rw [hk];exact ⟨by cases a.preset <;> decide,decfactor0 _⟩
  obtain ⟨s1,C1,P0,V0,R0⟩ := move (d:=10#5) (ac:=[]) v C0 D0 rfl rfl
    rfl (by decide) (BaseReward.step_movz e.prog s 10#5 (by decide) 64#16 0)
  have D1 : Decoded (early a) a.preset (tail (early a) a.preset + 4) scale :=
    by rw [hk];exact ⟨by cases a.preset <;> decide,decscale1 _⟩
  obtain ⟨s2,C2,P1,V1,R1⟩ := move (d:=9#5) (ac:=[]) v C1 D1 rfl rfl
    rfl (by decide) (BaseReward.step_madd e.prog s1 9#5 9#5 10#5 (by decide))

  have mul : s2.readReg64 (.gpr 9#5) = addr (effective m a * 64) := by
    rw [V1,R0 9#5 (by decide),x9,V0,show s1.readReg64 .xzr = 0#64 by rfl,BitVec.zero_add]
    unfold addr;rw [BitVec.ofNat_mul];rfl
  have ea : s2.sp + 48#64 = addr (opPos e a) := by
    simp only [C2.sp,opPos,hk,Bool.false_eq_true,ite_false,ite_true]
    exact frameAddress e a 48
  have D2 : Decoded (early a) a.preset (tail (early a) a.preset + 5) rootValue :=
    by rw [hk];exact ⟨by cases a.preset <;> decide,decrootValue2 _⟩
  obtain ⟨s3,C3,P2,V2,R2⟩ := move (d:=10#5) (ac:=[⟨false,addr (opPos e a),8⟩]) v C2 D2 rfl rfl
    (ldrSpEvent s2 10#5 48#64 _ ea) (by decide) (BaseReward.step_ldr_sp e.prog s2 10#5 (by decide) 48#64 _ (C2.al v) ea (opRead v C2))

  have den := V2.trans C2.value
  have nz : s3.readReg64 (.gpr 10#5) ≠ 0#64 := by
    intro he
    have h := congrArg BitVec.toNat (den.symm.trans he)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt C2.upper] at h
    exact (Nat.ne_of_gt (C2.pos hk)) h
  have D3 : Decoded (early a) a.preset (tail (early a) a.preset + 6) divide :=
    by rw [hk];exact ⟨by cases a.preset <;> decide,decdivide3 _⟩
  obtain ⟨s4,C4,P3,V3,R3⟩ := move (d:=9#5) (ac:=[]) v C3 D3 rfl rfl
    rfl (by decide) (BaseReward.step_udiv e.prog 9#5 9#5 10#5 s3 (by decide) nz)
  have D4 : Decoded (early a) a.preset (tail (early a) a.preset + 7) quarter :=
    by rw [hk];exact ⟨by cases a.preset <;> decide,decquarter4 _⟩
  obtain ⟨s5,C5,P4,V4,R4⟩ := move (d:=9#5) (ac:=[]) v C4 D4 rfl rfl
    rfl (by decide) (step_ubfm_lsr e.prog 9#5 9#5 (by decide) 2 rfl s4)

  have is0 : a.fork = .phase0 := by simpa [early] using hk
  have fit := ent.scaled is0
  have small := Nat.lt_of_le_of_lt (Nat.div_le_self _ (operand m a)) fit
  have res : s5.readReg64 (.gpr 9#5) = addr (reward m a) := by
    rw [V4,V3,R2 9#5 (by decide),mul,den,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt C2.upper]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,BitVec.toNat_ofNat]
    have fit' := Nat.lt_of_le_of_lt (Nat.div_le_self _ 4) small
    simp only [reward,is0,ite_true,operand,hk,total] at fit' ⊢
    rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt fit']
  refine ⟨s5,C5,?_,res⟩
  simp only [calcTrace,hk,Bool.false_eq_true,ite_false,ite_true]
  have path := Prefix.append P0 (Prefix.append P1 (Prefix.append P2 (Prefix.append P3 P4)))
  simp only [hk] at path
  exact path

theorem calc_later (v : Admit e m a) (hk : early a = false)
    (C0 : Cursor e m a s (tail (early a) a.preset+3))
    (x9 : s.readReg64 (.gpr 9#5) = addr (effective m a)) :
    ∃ u, Cursor e m a u (tail (early a) a.preset+8) ∧ Prefix e s u (calcTrace e a) ∧
      u.readReg64 (.gpr 9#5) = addr (reward m a) := by
  have D0 : Decoded (early a) a.preset (tail (early a) a.preset + 3) incLo :=
    by rw [hk];exact ⟨by cases a.preset <;> decide,decincLo0 _⟩
  obtain ⟨s1,C1,P0,V0,R0⟩ := move (d:=10#5) (ac:=[]) v C0 D0 rfl rfl
    rfl (by decide) (BaseReward.step_movz e.prog s 10#5 (by decide) 0xca00#16 0)
  have D1 : Decoded (early a) a.preset (tail (early a) a.preset + 4) incHi :=
    by rw [hk];exact ⟨by cases a.preset <;> decide,decincHi1 _⟩
  obtain ⟨s2,C2,P1,V1,R1⟩ := move (d:=10#5) (ac:=[]) v C1 D1 rfl rfl
    rfl (by decide) (BaseReward.step_movk e.prog s1 10#5 (by decide) 0x3b9a#16 16 _ V0)

  have den : s2.readReg64 (.gpr 10#5) = addr 1000000000 := V1
  have nz : s2.readReg64 (.gpr 10#5) ≠ 0#64 := by rw [den];decide
  have D2 : Decoded (early a) a.preset (tail (early a) a.preset + 5) divide :=
    by rw [hk];exact ⟨by cases a.preset <;> decide,decdivide2 _⟩
  obtain ⟨s3,C3,P2,V2,R2⟩ := move (d:=9#5) (ac:=[]) v C2 D2 rfl rfl
    rfl (by decide) (BaseReward.step_udiv e.prog 9#5 9#5 10#5 s2 (by decide) nz)
  have ea : s3.sp + 40#64 = addr (opPos e a) := by
    simp only [C3.sp,opPos,hk,Bool.false_eq_true,ite_false,ite_true]
    exact frameAddress e a 40
  have D3 : Decoded (early a) a.preset (tail (early a) a.preset + 6) perInc :=
    by rw [hk];exact ⟨by cases a.preset <;> decide,decperInc3 _⟩
  obtain ⟨s4,C4,P3,V3,R3⟩ := move (d:=11#5) (ac:=[⟨false,addr (opPos e a),8⟩]) v C3 D3 rfl rfl
    (ldrSpEvent s3 11#5 40#64 _ ea) (by decide) (BaseReward.step_ldr_sp e.prog s3 11#5 (by decide) 40#64 _ (C3.al v) ea (opRead v C3))
  have D4 : Decoded (early a) a.preset (tail (early a) a.preset + 7) product :=
    by rw [hk];exact ⟨by cases a.preset <;> decide,decproduct4 _⟩
  obtain ⟨s5,C5,P4,V4,R4⟩ := move (d:=9#5) (ac:=[]) v C4 D4 rfl rfl
    rfl (by decide) (BaseReward.step_madd e.prog s4 9#5 9#5 11#5 (by decide))

  have late : a.fork ≠ .phase0 := by simpa [early] using hk
  have fit : effective m a < 2^64 := IntegerSquareroot.u64At_lt _ _
  have res : s5.readReg64 (.gpr 9#5) = addr (reward m a) := by
    rw [V4,R3 9#5 (by decide),V2,R1 9#5 (by decide),R0 9#5 (by decide),x9,den,
      V3,C3.value,show s4.readReg64 .xzr = 0#64 by rfl,BitVec.zero_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
    simp only [reward,late,ite_false,operand,hk,response,Bool.false_eq_true,addr,BitVec.ofNat_mul]
    rfl
  refine ⟨s5,C5,?_,res⟩
  simp only [calcTrace,hk,Bool.false_eq_true,ite_false,ite_true]
  have path := Prefix.append P0 (Prefix.append P1 (Prefix.append P2 (Prefix.append P3 P4)))
  simp only [hk] at path
  exact path

end Lantern.Proofs.ARM64.ValidatorReward
