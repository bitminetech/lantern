import LanternProofs.RISCV64.ValidatorReward.Word

noncomputable section
namespace Lantern.Proofs.RISCV64.ValidatorReward

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.GetBaseReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)
variable {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

open _root_.Lantern.Proofs.RISCV64.BaseReward (visible span8 readsAt activeReadsEq mem_stackUse_le_of_foldl agreed)

open BalanceCall (Inputs inputs status)

open GetTotalActiveBalance (validatorsOffset validatorsCountOffset validatorsPartOffset)

def calcPC (l : Site) := if l.k then off80 l else off180 l

theorem fieldAccess (ent : Entry m a) (i : Nat) (hi : i = 0 ∨ i = 8) :
    let b := a.state + validatorsOffset a.preset + i
    Fits b 8 ∧ b % 8 = 0 ∧ ∀ p, Within b 8 p → readable m a p := by
  have le : validatorsOffset a.preset + 16 ≤ GetTotalActiveBalance.beaconStateMinBytes a.preset :=
    by cases a.preset <;> decide
  have al : validatorsOffset a.preset % 8 = 0 := by cases a.preset <;> decide
  have ok := ent.balance.1
  have ft := ent.balance.2.1
  dsimp only
  unfold Fits at ft ⊢
  refine ⟨by omega,by omega,?_⟩
  intro p hp;left;left
  unfold Within at hp ⊢
  omega

theorem fieldAligned (ent : Entry m a) : location m a % 8 = 0 := by
  have base := ent.balance.1
  have shift := ent.balance.2.2.2.1
  unfold location;omega

def upper (p : Preset) : Addr := if p = .mainnet then 0x80000 else 0x1000

def lookupTrace (e : Env) (m : Memory) (a : Args) (l : Site) : List Event :=
  [
    ⟨e.base + addr (off36 l),frame e a,[⟨false,cell e a 0,8⟩],none⟩,
    ⟨e.base + addr (off38 l),frame e a,[⟨false,cell e a 8,8⟩],none⟩,
    ⟨e.base + addr (off40 l),frame e a,[⟨false,addr a.index,8⟩],none⟩,
    ⟨e.base + addr (off42 l),frame e a,[],none⟩,
    ⟨e.base + addr (off46 l),frame e a,[],none⟩,
    ⟨e.base + addr (off50 l),frame e a,[],none⟩,
    ⟨e.base + addr (off52 l),frame e a,[⟨false,addr (a.state + validatorsOffset a.preset + 8),8⟩],none⟩,
    ⟨e.base + addr (off56 l),frame e a,[],none⟩,
    ⟨e.base + addr (off60 l),frame e a,[],none⟩,
    ⟨e.base + addr (off64 l),frame e a,[],none⟩,
    ⟨e.base + addr (off66 l),frame e a,[⟨false,addr (a.state + validatorsOffset a.preset),8⟩],none⟩,
    ⟨e.base + addr (off70 l),frame e a,[],none⟩,
    ⟨e.base + addr (off72 l),frame e a,[],none⟩,
    ⟨e.base + addr (off74 l),frame e a,[],none⟩,
    ⟨e.base + addr (off76 l),frame e a,[⟨false,addr (location m a),8⟩],none⟩]

theorem lookup {u0 : SailMachine} {s0 : CPU} (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (root : RootDone e m a l u0 s0) :
    ∃ u s, Ready e a l u s (calcPC l) ∧ Segment e u0 s0 u s (lookupTrace e m a l) ∧
      s.mem = s0.mem ∧ s.reg 5#5 = addr (effective m a) := by
  have dim := dims a
  have R0 := root.ready
  have W := publicWord h v root.outside ent.fits ent.aligned (fun _ w => .inr w)
  obtain ⟨u1,s1,R1,P0,M1,V1,K1⟩ := putStep (pc := off38 l) h v R0 (at36 l)
    (retire_6502 (R0.act h v)
      (by rw [R0.stack];exact cellWin v 0 (by omega))
      (by rw [R0.stack];exact cellAligned v 0 (by omega) (by decide))
      (by rw [R0.stack];exact cellSpan v 0 (by omega)))
    10#5 (read64Mem s0.mem (s0.reg 2#5 + 0#64)) [⟨false,cell e a 0,8⟩] (by decide) (by decide) (by decide) rfl rfl
    rfl (by
      change Event.mk _ _ [⟨false,s0.reg 2#5 + 0#64,8⟩] none = _
      rw [R0.stack]) (by unfold off36 off38;cases l.k <;> cases l.preset <;> rfl)
  obtain ⟨u2,s2,R2,P1,M2,V2,K2⟩ := putStep (pc := off40 l) h v R1 (at38 l)
    (retire_65a2 (R1.act h v)
      (by rw [R1.stack];exact cellWin v 8 (by omega))
      (by rw [R1.stack];exact cellAligned v 8 (by omega) (by decide))
      (by rw [R1.stack];exact cellSpan v 8 (by omega)))
    11#5 (read64Mem s1.mem (s1.reg 2#5 + 8#64)) [⟨false,cell e a 8,8⟩] (by decide) (by decide) (by decide) rfl rfl
    rfl (by
      change Event.mk _ _ [⟨false,s1.reg 2#5 + 8#64,8⟩] none = _
      rw [R1.stack]) (by unfold off38 off40;cases l.k <;> cases l.preset <;> rfl)
  have S1 : s1.reg 10#5 = addr a.state := by rw [V1,R0.stack];exact root.arg0
  have I2 : s2.reg 11#5 = addr a.index := by rw [V2,R1.stack,M1];exact root.arg1
  have A2 : s2.reg 11#5 + 0#64 = addr (a.index) := by
    rw [I2,BitVec.add_zero]
  obtain ⟨u3,s3,R3,P2,M3,V3,K3⟩ := putStep (pc := off42 l) h v R2 (at40 l)
    (retire_618c (R2.act h v)
      (by rw [A2];exact W.1)
      (by rw [A2];exact W.2.1)
      (by rw [A2];exact W.2.2.1))
    11#5 (read64Mem s2.mem (s2.reg 11#5)) [⟨false,addr (a.index),8⟩] (by decide) (by decide) (by decide) rfl rfl
    rfl (by
      change Event.mk _ _ [⟨false,s2.reg 11#5,8⟩] none = _
      rw [I2]) (by unfold off40 off42;cases l.k <;> cases l.preset <;> rfl)
  have index : s3.reg 11#5 = addr (idx m a) := by rw [V3,I2,M2,M1];exact W.2.2.2
  have ret3 : Retires e (if l.preset = .mainnet then 4 else 2) (i42 l) u3 s3 := by
    unfold i42;cases l.preset
    · exact retire_000808b7 (R3.act h v)
    · exact retire_6885 (R3.act h v)
  obtain ⟨u4,s4,R4,P3,M4,V4,K4⟩ := putStep (pc := off46 l) h v R3 (at42 l)
    ret3
    17#5 (upper l.preset) [] (by decide) (by decide) (by decide) (by unfold i42;cases l.preset <;> rfl) (by unfold i42;cases l.preset <;> rfl)
    (by unfold i42 upper;cases l.preset <;> rfl) (by unfold i42;cases l.preset <;> rfl) (by unfold off42 off46;cases l.k <;> cases l.preset <;> rfl)
  obtain ⟨u5,s5,R5,P4,M5,V5,K5⟩ := putStep (pc := off50 l) h v R4 (at46 l)
    (retire_13088893 (R4.act h v))
    17#5 (s4.reg 17#5 + 304#64) [] (by decide) (by decide) (by decide) rfl rfl
    rfl rfl (by unfold off46 off50;cases l.k <;> cases l.preset <;> rfl)
  obtain ⟨u6,s6,R6,P5,M6,V6,K6⟩ := putStep (pc := off52 l) h v R5 (at50 l)
    (retire_98aa (R5.act h v))
    17#5 (s5.reg 17#5 + s5.reg 10#5) [] (by decide) (by decide) (by decide) rfl rfl
    rfl rfl (by unfold off50 off52;cases l.k <;> cases l.preset <;> rfl)
  have field3 := fieldAccess ent 8 (by simp)
  have W3 := publicWord h v root.outside field3.1 field3.2.1 field3.2.2
  have A6 : s6.reg 17#5 + 0#64 = addr (a.state + validatorsOffset a.preset + 8) := by
    rw [BitVec.add_zero,V6,V5,V4,K5 _ (by decide) (by decide),K4 _ (by decide) (by decide),K3 _ (by decide) (by decide),K2 _ (by decide) (by decide),S1,h.preset]
    unfold upper;cases a.preset <;> simp [validatorsOffset,addr,BitVec.ofNat_add] <;> bv_omega
  obtain ⟨u7,s7,R7,P6,M7,V7,K7⟩ := putStep (pc := off56 l) h v R6 (at52 l)
    (retire_0008b303 (R6.act h v)
      (by rw [A6];exact W3.1)
      (by rw [A6];exact W3.2.1)
      (by rw [A6];exact W3.2.2.1))
    6#5 (read64Mem s6.mem (s6.reg 17#5 + 0#64)) [⟨false,addr (a.state + validatorsOffset a.preset + 8),8⟩] (by decide) (by decide) (by decide) rfl rfl
    rfl (by
      change Event.mk _ _ [⟨false,s6.reg 17#5 + 0#64,8⟩] none = _
      rw [A6]) (by unfold off52 off56;cases l.k <;> cases l.preset <;> rfl)
  have ret7 : Retires e (if l.preset = .mainnet then 4 else 2) (i56 l) u7 s7 := by
    unfold i56;cases l.preset
    · exact retire_000808b7 (R7.act h v)
    · exact retire_6885 (R7.act h v)
  obtain ⟨u8,s8,R8,P7,M8,V8,K8⟩ := putStep (pc := off60 l) h v R7 (at56 l)
    ret7
    17#5 (upper l.preset) [] (by decide) (by decide) (by decide) (by unfold i56;cases l.preset <;> rfl) (by unfold i56;cases l.preset <;> rfl)
    (by unfold i56 upper;cases l.preset <;> rfl) (by unfold i56;cases l.preset <;> rfl) (by unfold off56 off60;cases l.k <;> cases l.preset <;> rfl)
  obtain ⟨u9,s9,R9,P8,M9,V9,K9⟩ := putStep (pc := off64 l) h v R8 (at60 l)
    (retire_12888893 (R8.act h v))
    17#5 (s8.reg 17#5 + 296#64) [] (by decide) (by decide) (by decide) rfl rfl
    rfl rfl (by unfold off60 off64;cases l.k <;> cases l.preset <;> rfl)
  obtain ⟨u10,s10,R10,P9,M10,V10,K10⟩ := putStep (pc := off66 l) h v R9 (at64 l)
    (retire_98aa (R9.act h v))
    17#5 (s9.reg 17#5 + s9.reg 10#5) [] (by decide) (by decide) (by decide) rfl rfl
    rfl rfl (by unfold off64 off66;cases l.k <;> cases l.preset <;> rfl)
  have field7 := fieldAccess ent 0 (by simp)
  have W7 := publicWord h v root.outside field7.1 field7.2.1 field7.2.2
  have A10 : s10.reg 17#5 + 0#64 = addr (a.state + validatorsOffset a.preset) := by
    rw [BitVec.add_zero,V10,V9,V8,K9 _ (by decide) (by decide),K8 _ (by decide) (by decide),K7 _ (by decide) (by decide),K6 _ (by decide) (by decide),K5 _ (by decide) (by decide),K4 _ (by decide) (by decide),K3 _ (by decide) (by decide),K2 _ (by decide) (by decide),S1,h.preset]
    unfold upper;cases a.preset <;> simp [validatorsOffset,addr,BitVec.ofNat_add] <;> bv_omega
  obtain ⟨u11,s11,R11,P10,M11,V11,K11⟩ := putStep (pc := off70 l) h v R10 (at66 l)
    (retire_0008b283 (R10.act h v)
      (by rw [A10];exact W7.1)
      (by rw [A10];exact W7.2.1)
      (by rw [A10];exact W7.2.2.1))
    5#5 (read64Mem s10.mem (s10.reg 17#5 + 0#64)) [⟨false,addr (a.state + validatorsOffset a.preset),8⟩] (by decide) (by decide) (by decide) rfl rfl
    rfl (by
      change Event.mk _ _ [⟨false,s10.reg 17#5 + 0#64,8⟩] none = _
      rw [A10]) (by unfold off66 off70;cases l.k <;> cases l.preset <;> rfl)
  have part : s11.reg 5#5 = addr (validatorsPartOffset m a.toArgs) := by
    rw [V11,A10,M10,M9,M8,M7,M6,M5,M4,M3,M2,M1];exact W7.2.2.2
  obtain ⟨u12,s12,R12,P11,M12,V12,K12⟩ := putStep (pc := off72 l) h v R11 (at70 l)
    (retire_92aa (R11.act h v))
    5#5 (s11.reg 5#5 + s11.reg 10#5) [] (by decide) (by decide) (by decide) rfl rfl
    rfl rfl (by unfold off70 off72;cases l.k <;> cases l.preset <;> rfl)
  obtain ⟨u13,s13,R13,P12,M13,V13,K13⟩ := putStep (pc := off74 l) h v R12 (at72 l)
    (retire_059e (R12.act h v))
    11#5 (s12.reg 11#5 <<< 7) [] (by decide) (by decide) (by decide) rfl rfl
    rfl rfl (by unfold off72 off74;cases l.k <;> cases l.preset <;> rfl)
  obtain ⟨u14,s14,R14,P13,M14,V14,K14⟩ := putStep (pc := off76 l) h v R13 (at74 l)
    (retire_92ae (R13.act h v))
    5#5 (s13.reg 5#5 + s13.reg 11#5) [] (by decide) (by decide) (by decide) rfl rfl
    rfl rfl (by unfold off74 off76;cases l.k <;> cases l.preset <;> rfl)
  have base : s11.reg 10#5 = addr a.state := by rw [K11 _ (by decide) (by decide),K10 _ (by decide) (by decide),K9 _ (by decide) (by decide),K8 _ (by decide) (by decide),K7 _ (by decide) (by decide),K6 _ (by decide) (by decide),K5 _ (by decide) (by decide),K4 _ (by decide) (by decide),K3 _ (by decide) (by decide),K2 _ (by decide) (by decide),S1]
  have ix : s12.reg 11#5 = addr (idx m a) := by rw [K12 _ (by decide) (by decide),K11 _ (by decide) (by decide),K10 _ (by decide) (by decide),K9 _ (by decide) (by decide),K8 _ (by decide) (by decide),K7 _ (by decide) (by decide),K6 _ (by decide) (by decide),K5 _ (by decide) (by decide),K4 _ (by decide) (by decide),index]
  have eff := publicWord h v root.outside (location_fit ent) (fieldAligned ent) (location_read ent)
  have A14 : s14.reg 5#5 + 80#64 = addr (location m a) := by
    rw [V14,K13 _ (by decide) (by decide),V12,V13,part,base,ix]
    unfold location addr
    rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul]
    bv_omega
  obtain ⟨u15,s15,R15,P14,M15,V15,K15⟩ := putStep (pc := calcPC l) h v R14 (at76 l)
    (retire_0502b283 (R14.act h v)
      (by rw [A14];exact eff.1)
      (by rw [A14];exact eff.2.1)
      (by rw [A14];exact eff.2.2.1))
    5#5 (read64Mem s14.mem (s14.reg 5#5 + 80#64)) [⟨false,addr (location m a),8⟩] (by decide) (by decide) (by decide) rfl rfl
    rfl (by
      change Event.mk _ _ [⟨false,s14.reg 5#5 + 80#64,8⟩] none = _
      rw [A14]) (by unfold off76 calcPC off80 off180;cases l.k <;> cases l.preset <;> rfl)
  refine ⟨u15,s15,R15,((((((((((((((P0.join P1).join P2).join P3).join P4).join P5).join P6).join P7).join P8).join P9).join P10).join P11).join P12).join P13).join P14),?_,?_⟩
  · rw [M15,M14,M13,M12,M11,M10,M9,M8,M7,M6,M5,M4,M3,M2,M1]
  · rw [V15,A14,M14,M13,M12,M11,M10,M9,M8,M7,M6,M5,M4,M3,M2,M1];exact eff.2.2.2

end Lantern.Proofs.RISCV64.ValidatorReward
