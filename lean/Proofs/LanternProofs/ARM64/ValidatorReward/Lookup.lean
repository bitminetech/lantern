import LanternProofs.ARM64.ValidatorReward.Header

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

open GetTotalActiveBalance (validatorsPartOffset validatorsOffset validatorsCountOffset)

def readTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  let i := tail (early a) a.preset
  argTrace e a ++ (headerTrace e a ++ [atStep e a i,atStep e a (i+1),
    atStep e a (i+2) [⟨false,addr (location m a),8⟩]])

theorem lookup (v : Admit e m a) (ent : Entry m a) (p : Ready e m a t) :
    ∃ u, Cursor e m a u (tail (early a) a.preset+3) ∧ Prefix e t u (readTrace e m a) ∧
      u.readReg64 (.gpr 9#5) = addr (effective m a) := by
  obtain ⟨b,H,path,g0,g1⟩ := loadArgs v ent p
  have hd : ∃ u, Cursor e m a u (tail (early a) a.preset) ∧ Prefix e b u (headerTrace e a) ∧
      u.readReg64 (.gpr 0#5) = addr a.state ∧ u.readReg64 (.gpr 1#5) = addr (idx m a) ∧
      u.readReg64 (.gpr 9#5) = addr (validatorsPartOffset m a.toArgs) := by
    cases k : a.preset with
    | mainnet => rw [← k];exact load_mainnet v ent k H g0 g1
    | minimal => rw [← k];exact load_minimal v ent k H g0 g1
  obtain ⟨s,C0,ph,x0,x1,x9⟩ := hd
  have D0 : Decoded (early a) a.preset (tail (early a) a.preset + 0) addOffset :=
    ⟨by cases early a <;> cases a.preset <;> decide,decaddOffset _ _⟩
  obtain ⟨s1,C1,P0,V0,R0⟩ := move (d:=9#5) (ac:=[]) v C0 D0 rfl rfl
    rfl (by decide) (step_add_shift e.prog s 9#5 0#5 9#5 (by decide))
  have D1 : Decoded (early a) a.preset (tail (early a) a.preset + 1) addIndex :=
    ⟨by cases early a <;> cases a.preset <;> decide,decaddIndex _ _⟩
  obtain ⟨s2,C2,P1,V1,R1⟩ := move (d:=9#5) (ac:=[]) v C1 D1 rfl rfl
    rfl (by decide) (step_add_scaled e.prog s1 9#5 9#5 1#5 (by decide))

  have addr9 : s2.readReg64 (.gpr 9#5) + 80#64 = addr (location m a) := by
    rw [V1,V0,R0 1#5 (by decide),x0,x1,x9,BitVec.shiftLeft_eq_mul_twoPow]
    unfold location addr
    rw [Nat.mul_comm 128]
    simp only [BitVec.ofNat_add,BitVec.ofNat_mul]
    rfl
  obtain ⟨can,val⟩ := publicWord v C2 (location_fit ent) (location_read ent)
  have D2 : Decoded (early a) a.preset (tail (early a) a.preset + 2) balance :=
    ⟨by cases early a <;> cases a.preset <;> decide,decbalance _ _⟩
  obtain ⟨s3,C3,P2,V2,R2⟩ := move (d:=9#5) (ac:=[⟨false,addr (location m a),8⟩]) v C2 D2 rfl rfl
    (mkEvent_ldr_off s2 9 9 80 _ addr9) (by decide) (BaseReward.step_ldr_off e.prog s2 9#5 9#5 (by decide) 80#64 _ addr9 can)

  exact ⟨s3,C3,Prefix.append path (Prefix.append ph (Prefix.append P0 (Prefix.append P1 P2))),V2.trans val⟩

end Lantern.Proofs.ARM64.ValidatorReward
