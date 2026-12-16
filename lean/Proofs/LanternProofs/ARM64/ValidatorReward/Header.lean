import LanternProofs.ARM64.ValidatorReward.LoadArgs

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

open GetTotalActiveBalance (validatorsPartOffset validatorsOffset validatorsCountOffset)

def headerTrace (e : Env) (a : Args) :=
  let i := start (early a)+2
  let o := [DataAccess.mk false (addr (a.state+validatorsOffset a.preset)) 8]
  let c := [DataAccess.mk false (addr (a.state+validatorsCountOffset a.preset)) 8]
  if a.preset = .mainnet then
    [atStep e a i,atStep e a (i+1),atStep e a (i+2) o,atStep e a (i+3),
     atStep e a (i+4),atStep e a (i+5) c]
  else [atStep e a i o,atStep e a (i+1) c]


theorem load_minimal (v : Admit e m a) (ent : Entry m a) (hp : a.preset = .minimal)
    (C0 : Cursor e m a s (start (early a)+2))
    (x0 : s.readReg64 (.gpr 0#5) = addr a.state) (x1 : s.readReg64 (.gpr 1#5) = addr (idx m a)) :
    ∃ u, Cursor e m a u (tail (early a) a.preset) ∧ Prefix e s u (headerTrace e a) ∧
      u.readReg64 (.gpr 0#5) = addr a.state ∧ u.readReg64 (.gpr 1#5) = addr (idx m a) ∧
      u.readReg64 (.gpr 9#5) = addr (validatorsPartOffset m a.toArgs) := by
  obtain ⟨can9,read9⟩ := headerWord v C0 ent (validatorsOffset a.preset) (.inl rfl)
  have a9 : s.readReg64 (.gpr 0#5) + 4392#64 = addr (a.state+validatorsOffset a.preset) := by
    have base : s.readReg64 (.gpr 0#5) = addr a.state := x0
    rw [base,hp]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have D0 : Decoded (early a) a.preset (start (early a) + 2) offsetImm :=
    by rw [hp];exact ⟨by cases early a <;> decide,decoffsetImm0 _⟩
  obtain ⟨s1,C1,P0,V0,R0⟩ := move (d:=9#5) (ac:=[⟨false,addr (a.state+validatorsOffset a.preset),8⟩]) v C0 D0 rfl rfl
    (mkEvent_ldr_off s 9#5 0#5 4392#64 _ a9) (by decide) (BaseReward.step_ldr_off e.prog s 9#5 0#5 (by decide) 4392#64 _ a9 can9)
  obtain ⟨can10,read10⟩ := headerWord v C1 ent (validatorsCountOffset a.preset) (.inr rfl)
  have a10 : s1.readReg64 (.gpr 0#5) + 4400#64 = addr (a.state+validatorsCountOffset a.preset) := by
    have base : s1.readReg64 (.gpr 0#5) = addr a.state := (R0 0#5 (by decide)).trans <| x0
    rw [base,hp]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have D1 : Decoded (early a) a.preset (start (early a) + 3) countImm :=
    by rw [hp];exact ⟨by cases early a <;> decide,deccountImm1 _⟩
  obtain ⟨s2,C2,P1,V1,R1⟩ := move (d:=10#5) (ac:=[⟨false,addr (a.state+validatorsCountOffset a.preset),8⟩]) v C1 D1 rfl rfl
    (mkEvent_ldr_off s1 10#5 0#5 4400#64 _ a10) (by decide) (BaseReward.step_ldr_off e.prog s1 10#5 0#5 (by decide) 4400#64 _ a10 can10)
  have len : tail (early a) a.preset = start (early a)+4 := by
    rw [hp];cases early a <;> rfl
  rw [len]
  refine ⟨s2,C2,?_,(R1 0#5 (by decide)).trans <| (R0 0#5 (by decide)).trans <| x0,
    (R1 1#5 (by decide)).trans <| (R0 1#5 (by decide)).trans <| x1,(R1 9#5 (by decide)).trans <| V0.trans read9⟩
  · have test : (a.preset = .mainnet) = False := by simp [hp]
    simp only [headerTrace,test,ite_true,ite_false]
    exact Prefix.append P0 P1

theorem load_mainnet (v : Admit e m a) (ent : Entry m a) (hp : a.preset = .mainnet)
    (C0 : Cursor e m a s (start (early a)+2))
    (x0 : s.readReg64 (.gpr 0#5) = addr a.state) (x1 : s.readReg64 (.gpr 1#5) = addr (idx m a)) :
    ∃ u, Cursor e m a u (tail (early a) a.preset) ∧ Prefix e s u (headerTrace e a) ∧
      u.readReg64 (.gpr 0#5) = addr a.state ∧ u.readReg64 (.gpr 1#5) = addr (idx m a) ∧
      u.readReg64 (.gpr 9#5) = addr (validatorsPartOffset m a.toArgs) := by
  have D0 : Decoded (early a) a.preset (start (early a) + 2) offsetLo :=
    by rw [hp];exact ⟨by cases early a <;> decide,decoffsetLo0 _⟩
  obtain ⟨s1,C1,P0,V0,R0⟩ := move (d:=16#5) (ac:=[]) v C0 D0 rfl rfl
    rfl (by decide) (BaseReward.step_movz e.prog s 16#5 (by decide) 296#16 0)
  have D1 : Decoded (early a) a.preset (start (early a) + 3) offsetHi :=
    by rw [hp];exact ⟨by cases early a <;> decide,decoffsetHi1 _⟩
  obtain ⟨s2,C2,P1,V1,R1⟩ := move (d:=16#5) (ac:=[]) v C1 D1 rfl rfl
    rfl (by decide) (BaseReward.step_movk e.prog s1 16#5 (by decide) 8#16 16 _ V0)
  obtain ⟨can9,read9⟩ := headerWord v C2 ent (validatorsOffset a.preset) (.inl rfl)
  have a9 : s2.readReg64 (.gpr 0#5) + s2.readReg64 (.gpr 16#5) = addr (a.state+validatorsOffset a.preset) := by
    have base : s2.readReg64 (.gpr 0#5) = addr a.state := (R1 0#5 (by decide)).trans <| (R0 0#5 (by decide)).trans <| x0
    rw [base,V1,hp]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have D2 : Decoded (early a) a.preset (start (early a) + 4) offsetReg :=
    by rw [hp];exact ⟨by cases early a <;> decide,decoffsetReg2 _⟩
  obtain ⟨s3,C3,P2,V2,R2⟩ := move (d:=9#5) (ac:=[⟨false,addr (a.state+validatorsOffset a.preset),8⟩]) v C2 D2 rfl rfl
    (mkEvent_ldr_reg s2 9#5 0#5 16#5 _ a9) (by decide) (step_ldr_reg e.prog s2 9#5 0#5 16#5 (by decide) _ a9 can9)
  have D3 : Decoded (early a) a.preset (start (early a) + 5) countLo :=
    by rw [hp];exact ⟨by cases early a <;> decide,deccountLo3 _⟩
  obtain ⟨s4,C4,P3,V3,R3⟩ := move (d:=16#5) (ac:=[]) v C3 D3 rfl rfl
    rfl (by decide) (BaseReward.step_movz e.prog s3 16#5 (by decide) 304#16 0)
  have D4 : Decoded (early a) a.preset (start (early a) + 6) offsetHi :=
    by rw [hp];exact ⟨by cases early a <;> decide,decoffsetHi4 _⟩
  obtain ⟨s5,C5,P4,V4,R4⟩ := move (d:=16#5) (ac:=[]) v C4 D4 rfl rfl
    rfl (by decide) (BaseReward.step_movk e.prog s4 16#5 (by decide) 8#16 16 _ V3)
  obtain ⟨can10,read10⟩ := headerWord v C5 ent (validatorsCountOffset a.preset) (.inr rfl)
  have a10 : s5.readReg64 (.gpr 0#5) + s5.readReg64 (.gpr 16#5) = addr (a.state+validatorsCountOffset a.preset) := by
    have base : s5.readReg64 (.gpr 0#5) = addr a.state := (R4 0#5 (by decide)).trans <| (R3 0#5 (by decide)).trans <| (R2 0#5 (by decide)).trans <| (R1 0#5 (by decide)).trans <| (R0 0#5 (by decide)).trans <| x0
    rw [base,V4,hp]
    unfold addr;rw [BitVec.ofNat_add];rfl
  have D5 : Decoded (early a) a.preset (start (early a) + 7) countReg :=
    by rw [hp];exact ⟨by cases early a <;> decide,deccountReg5 _⟩
  obtain ⟨s6,C6,P5,V5,R5⟩ := move (d:=10#5) (ac:=[⟨false,addr (a.state+validatorsCountOffset a.preset),8⟩]) v C5 D5 rfl rfl
    (mkEvent_ldr_reg s5 10#5 0#5 16#5 _ a10) (by decide) (step_ldr_reg e.prog s5 10#5 0#5 16#5 (by decide) _ a10 can10)
  have len : tail (early a) a.preset = start (early a)+8 := by
    rw [hp];cases early a <;> rfl
  rw [len]
  refine ⟨s6,C6,?_,(R5 0#5 (by decide)).trans <| (R4 0#5 (by decide)).trans <| (R3 0#5 (by decide)).trans <| (R2 0#5 (by decide)).trans <| (R1 0#5 (by decide)).trans <| (R0 0#5 (by decide)).trans <| x0,
    (R5 1#5 (by decide)).trans <| (R4 1#5 (by decide)).trans <| (R3 1#5 (by decide)).trans <| (R2 1#5 (by decide)).trans <| (R1 1#5 (by decide)).trans <| (R0 1#5 (by decide)).trans <| x1,(R5 9#5 (by decide)).trans <| (R4 9#5 (by decide)).trans <| (R3 9#5 (by decide)).trans <| V2.trans read9⟩
  · have test : (a.preset = .mainnet) = True := by simp [hp]
    simp only [headerTrace,test,ite_true,ite_false]
    exact Prefix.append P0 (Prefix.append P1 (Prefix.append P2 (Prefix.append P3 (Prefix.append P4 P5))))

end Lantern.Proofs.ARM64.ValidatorReward
