import LanternProofs.RISCV64.BuilderPaymentQuorum.Arithmetic
import LanternProofs.RISCV64.ValidatorReward.Find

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

open _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum (mult_signed_low)

def mathTrace (e : Env) (a : Args) (l : Site) : List Event :=
  if l.k then [
    ⟨e.base + addr (off80 l),frame e a,[],none⟩,
    ⟨e.base + addr (off84 l),frame e a,[],none⟩,
    ⟨e.base + addr (off88 l),frame e a,[⟨false,cell e a 32,8⟩],none⟩,
    ⟨e.base + addr (off90 l),frame e a,[],none⟩,
    ⟨e.base + addr (off94 l),frame e a,[],none⟩,
    ⟨e.base + addr (off98 l),frame e a,[⟨false,cell e a 16,8⟩],none⟩]
  else [
    ⟨e.base + addr (off180 l),frame e a,[],none⟩,
    ⟨e.base + addr (off184 l),frame e a,[],none⟩,
    ⟨e.base + addr (off188 l),frame e a,[],none⟩,
    ⟨e.base + addr (off192 l),frame e a,[⟨false,cell e a 24,8⟩],none⟩,
    ⟨e.base + addr (off194 l),frame e a,[],none⟩,
    ⟨e.base + addr (off98 l),frame e a,[⟨false,cell e a 16,8⟩],none⟩]

theorem compute_phase0 {s0 : CPU} {u0 : SailMachine} (h : Layout e a l) (v : Valid e m a)
    (hk : l.k = true) (ent : Entry m a)
    (root : RootDone e m a l w t) (start : Ready e a l u0 s0 (calcPC l))
    (mem : s0.mem = t.mem) (eff : s0.reg 5#5 = addr (effective m a)) :
    ∃ u s, Segment e u0 s0 u s (mathTrace e a l) ∧ Ready e a l u s (off100 l) ∧
      s.mem = t.mem ∧ s.reg 28#5 = addr a.out ∧ (s.reg 5#5).toNat = reward m a := by
  have dim := dims a
  have R0 : Ready e a l u0 s0 (off80 l) := by unfold calcPC at start;rw [hk] at start;exact start
  have fit : effective m a < 2^64 := IntegerSquareroot.u64At_lt _ _
  have fork : a.fork = .phase0 := by rw [h.fork] at hk;simpa [early] using hk
  obtain ⟨u1,s1,R1,P0,M1,V1,K1⟩ := putStep (pc := off84 l) h v R0 (at80 l hk)
    (retire_04000313 (R0.act h v))
    6#5 (s0.reg 0#5 + 64#64) [] (by decide) (by decide) (by decide) rfl rfl
    rfl rfl (by unfold off80 off84;cases l.preset <;> rfl)
  obtain ⟨u2,s2,R2,P1,M2,V2,K2⟩ := putStep (pc := off88 l) h v R1 (at84 l hk)
    (retire_026282b3 (R1.act h v))
    5#5 (mult_to_bits_half (l := 64) .Signed .Signed (s1.reg 5#5) (s1.reg 6#5) .Low) [] (by decide) (by decide) (by decide) rfl rfl
    rfl rfl (by unfold off84 off88;cases l.preset <;> rfl)
  obtain ⟨u3,s3,R3,P2,M3,V3,K3⟩ := putStep (pc := off90 l) h v R2 (at88 l hk)
    (retire_7302 (R2.act h v)
      (by rw [R2.stack];exact cellWin v 32 (by omega))
      (by rw [R2.stack];exact cellAligned v 32 (by omega) (by decide))
      (by rw [R2.stack];exact cellSpan v 32 (by omega)))
    6#5 (read64Mem s2.mem (s2.reg 2#5 + 32#64)) [⟨false,cell e a 32,8⟩] (by decide) (by decide) (by decide) rfl rfl
    rfl (by
      change Event.mk _ _ [⟨false,s2.reg 2#5 + 32#64,8⟩] none = _
      rw [R2.stack]) (by unfold off88 off90;cases l.preset <;> rfl)
  have mul : (s2.reg 5#5).toNat = effective m a * 64 := by
    have small := ent.scaled fork
    rw [V2,mult_signed_low,K1 _ (by decide) (by decide),eff,V1]
    change (BitVec.ofNat 64 (((addr (effective m a)).toNat * 64) % 2^64)).toNat = _
    rw [addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt small]
  have denom : (s3.reg 6#5).toNat = divisor m a := by
    have he := read64Mem_eq_u64At t.mem (cell e a 32).toNat (cellFits v 32 (by omega))
    rw [addrNat] at he
    rw [V3,R2.stack,M2,M1,mem];exact he.trans (root.root hk).2
  have nz : s3.reg 6#5 ≠ 0#64 := by
    intro zero
    have gt := root.lower hk
    rw [zero] at denom
    exact Nat.ne_of_gt gt denom.symm
  obtain ⟨u4,s4,R4,P3,M4,V4,K4⟩ := putStep (pc := off94 l) h v R3 (at90 l hk)
    (retire_0262d2b3 (R3.act h v) nz)
    5#5 (if s3.reg 6#5 = 0#64 then 0xffffffffffffffff#64 else addr ((s3.reg 5#5).toNat / (s3.reg 6#5).toNat)) [] (by decide) (by decide) (by decide) rfl rfl
    rfl rfl (by unfold off90 off94;cases l.preset <;> rfl)
  obtain ⟨u5,s5,R5,P4,M5,V5,K5⟩ := putStep (pc := off98 l) h v R4 (at94 l hk)
    (retire_0022d293 (R4.act h v))
    5#5 (s4.reg 5#5 >>> 2) [] (by decide) (by decide) (by decide) rfl rfl
    rfl rfl (by unfold off94 off98;rw [hk];cases l.preset <;> rfl)
  obtain ⟨u6,s6,R6,P5,M6,V6,K6⟩ := putStep (pc := off100 l) h v R5 (at98 l)
    (retire_6e42 (R5.act h v)
      (by rw [R5.stack];exact cellWin v 16 (by omega))
      (by rw [R5.stack];exact cellAligned v 16 (by omega) (by decide))
      (by rw [R5.stack];exact cellSpan v 16 (by omega)))
    28#5 (read64Mem s5.mem (s5.reg 2#5 + 16#64)) [⟨false,cell e a 16,8⟩] (by decide) (by decide) (by decide) rfl rfl
    rfl (by
      change Event.mk _ _ [⟨false,s5.reg 2#5 + 16#64,8⟩] none = _
      rw [R5.stack]) (by unfold off98 off100;cases l.k <;> cases l.preset <;> rfl)
  unfold mathTrace;rw [hk]
  refine ⟨u6,s6,(((((P0.join P1).join P2).join P3).join P4).join P5),R6,?_,?_,?_⟩
  · rw [M6,M5,M4,M3,M2,M1,mem]
  · rw [V6,R5.stack,M5,M4,M3,M2,M1,mem];exact root.out
  · have sm := Nat.lt_of_le_of_lt (Nat.div_le_self (effective m a * 64) (divisor m a)) (ent.scaled fork)
    rw [K6 _ (by decide) (by decide),V5,V4,ite_eq_right nz,BitVec.toNat_ushiftRight,
      addr,BitVec.toNat_ofNat,K3 _ (by decide) (by decide),mul,denom,Nat.mod_eq_of_lt sm,Nat.shiftRight_eq_div_pow]
    unfold reward;dsimp only;rw [ite_eq_left fork];rfl

theorem compute_later {s0 : CPU} {u0 : SailMachine} (h : Layout e a l) (v : Valid e m a)
    (hk : l.k = false) (ok : good m a)
    (root : RootDone e m a l w t) (start : Ready e a l u0 s0 (calcPC l))
    (mem : s0.mem = t.mem) (eff : s0.reg 5#5 = addr (effective m a)) :
    ∃ u s, Segment e u0 s0 u s (mathTrace e a l) ∧ Ready e a l u s (off100 l) ∧
      s.mem = t.mem ∧ s.reg 28#5 = addr a.out ∧ (s.reg 5#5).toNat = reward m a := by
  have dim := dims a
  have R0 : Ready e a l u0 s0 (off180 l) := by unfold calcPC at start;rw [hk] at start;exact start
  have fit : effective m a < 2^64 := IntegerSquareroot.u64At_lt _ _
  have fork : a.fork ≠ .phase0 := by rw [h.fork] at hk;simpa [early] using hk
  obtain ⟨u1,s1,R1,P0,M1,V1,K1⟩ := putStep (pc := off184 l) h v R0 (at180 l hk)
    (retire_3b9ad337 (R0.act h v))
    6#5 (0x3b9ad000#64) [] (by decide) (by decide) (by decide) rfl rfl
    rfl rfl (by unfold off180 off184;cases l.preset <;> rfl)
  obtain ⟨u2,s2,R2,P1,M2,V2,K2⟩ := putStep (pc := off188 l) h v R1 (at184 l hk)
    (retire_a0030313 (R1.act h v))
    6#5 (s1.reg 6#5 + (0xa00#12 : BitVec 12).signExtend 64) [] (by decide) (by decide) (by decide) rfl rfl
    rfl rfl (by unfold off184 off188;cases l.preset <;> rfl)
  have unit : s2.reg 6#5 = 1000000000#64 := by rw [V2,V1];rfl
  have nz : s2.reg 6#5 ≠ 0#64 := by rw [unit];decide
  obtain ⟨u3,s3,R3,P2,M3,V3,K3⟩ := putStep (pc := off192 l) h v R2 (at188 l hk)
    (retire_0262d2b3 (R2.act h v) nz)
    5#5 (if s2.reg 6#5 = 0#64 then 0xffffffffffffffff#64 else addr ((s2.reg 5#5).toNat / (s2.reg 6#5).toNat)) [] (by decide) (by decide) (by decide) rfl rfl
    rfl rfl (by unfold off188 off192;cases l.preset <;> rfl)
  obtain ⟨u4,s4,R4,P3,M4,V4,K4⟩ := putStep (pc := off194 l) h v R3 (at192 l hk)
    (retire_63e2 (R3.act h v)
      (by rw [R3.stack];exact cellWin v 24 (by omega))
      (by rw [R3.stack];exact cellAligned v 24 (by omega) (by decide))
      (by rw [R3.stack];exact cellSpan v 24 (by omega)))
    7#5 (read64Mem s3.mem (s3.reg 2#5 + 24#64)) [⟨false,cell e a 24,8⟩] (by decide) (by decide) (by decide) rfl rfl
    rfl (by
      change Event.mk _ _ [⟨false,s3.reg 2#5 + 24#64,8⟩] none = _
      rw [R3.stack]) (by unfold off192 off194;cases l.preset <;> rfl)
  obtain ⟨u5,s5,R5,P4,M5,V5,K5⟩ := putStep (pc := off98 l) h v R4 (at194 l hk)
    (retire_027282b3 (R4.act h v))
    5#5 (mult_to_bits_half (l := 64) .Signed .Signed (s4.reg 5#5) (s4.reg 7#5) .Low) [] (by decide) (by decide) (by decide) rfl rfl
    rfl rfl (by unfold off194 off98;rw [hk];cases l.preset <;> rfl)
  have amount : (s3.reg 5#5).toNat = effective m a / 1000000000 := by
    have sm := Nat.lt_of_le_of_lt (Nat.div_le_self (effective m a) 1000000000) fit
    rw [V3,ite_eq_right nz,K2 _ (by decide) (by decide),K1 _ (by decide) (by decide),eff,unit]
    change (addr ((addr (effective m a)).toNat / 1000000000)).toNat = _
    rw [addr,addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt sm]
  have inc : (s4.reg 7#5).toNat = perIncrement m a := by
    have he := read64Mem_eq_u64At t.mem (cell e a 24).toNat (cellFits v 24 (by omega))
    rw [addrNat] at he
    rw [V4,R3.stack,M3,M2,M1,mem];exact he.trans (root.later hk).2
  obtain ⟨u6,s6,R6,P5,M6,V6,K6⟩ := putStep (pc := off100 l) h v R5 (at98 l)
    (retire_6e42 (R5.act h v)
      (by rw [R5.stack];exact cellWin v 16 (by omega))
      (by rw [R5.stack];exact cellAligned v 16 (by omega) (by decide))
      (by rw [R5.stack];exact cellSpan v 16 (by omega)))
    28#5 (read64Mem s5.mem (s5.reg 2#5 + 16#64)) [⟨false,cell e a 16,8⟩] (by decide) (by decide) (by decide) rfl rfl
    rfl (by
      change Event.mk _ _ [⟨false,s5.reg 2#5 + 16#64,8⟩] none = _
      rw [R5.stack]) (by unfold off98 off100;cases l.k <;> cases l.preset <;> rfl)
  unfold mathTrace;rw [hk]
  refine ⟨u6,s6,(((((P0.join P1).join P2).join P3).join P4).join P5),R6,?_,?_,?_⟩
  · rw [M6,M5,M4,M3,M2,M1,mem]
  · rw [V6,R5.stack,M5,M4,M3,M2,M1,mem];exact root.out
  · have sm : effective m a / 1000000000 * perIncrement m a < 2^64 := incrementBound m a (safe ok)
    rw [K6 _ (by decide) (by decide),V5,mult_signed_low,K4 _ (by decide) (by decide),amount,inc,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt sm]
    unfold reward;dsimp only;rw [ite_eq_right fork];rfl

end Lantern.Proofs.RISCV64.ValidatorReward
