import LanternProofs.ARM64.ConsolidationUpdate.More

namespace Lantern.Proofs.ARM64.ConsolidationUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64

theorem umulh_val (x y : BitVec 64) :
    ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64 =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  have hle : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hprod : x.toNat * y.toNat < 2 ^ 128 := by omega
  have h128 : (x.zeroExtend 128 * y.zeroExtend 128).toNat = x.toNat * y.toNat := by
    dsimp only [BitVec.zeroExtend]
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt hprod]
  dsimp only [BitVec.truncate]
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h128, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]

theorem high_zero_iff (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 ((x * y) / 2 ^ 64) = 0#64 ↔ x * y < 2 ^ 64 := by
  have hp : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hq : (x * y) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  constructor
  · intro h
    have h0 : (x * y) / 2 ^ 64 = 0 := by
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq,BitVec.toNat_zero] using congrArg BitVec.toNat h
    exact (Nat.div_eq_zero_iff_lt (by decide : 0 < 2 ^ 64)).mp h0
  · intro hlt
    rw [Nat.div_eq_of_lt hlt]


open ChurnQueue (Input)
theorem product (ha : admitted e m a) (h : Data e m a s 34)
    (b : (x m a).Bounded) (gt : (x m a).available < (x m a).amount)
    (v : get s 10 = addr (x m a).more) :
    ∃ t, Data e m a t (if ¬(x m a).product < 2^64 then 44 else 37) ∧
      Segment e s t [ev e 34,ev e 35,ev e 36] ∧ get t 11 = addr (x m a).product ∧
      get t 3 = get s 3 ∧ get t 6 = get s 6 := by
  have fit := Input.moreLt b gt
  let s34 := s
  have h34 : Ready e 34 s34 := h.ready
  have cpu34 : e.prog.evalInst (.dataProc3 .W64 .MADD (r 11) (r 10) (r 2) .xzr) s34 = (put s34 11 (addr (x m a).product)).advancePC := by
    change (put s34 11 (0#64 + get s34 10 * get s34 2)).advancePC = _
    rw [BitVec.zero_add,show get s34 10 = _ from v,show get s34 2 = _ from h.rate]
    exact congrArg (fun v => (put s34 11 v).advancePC) (BitVec.ofNat_mul _ _).symm
  obtain ⟨s35,h35,w34,z34,r34,m34⟩ := register ha h34 (by decide)
    (op:=.dataProc3 .W64 .MADD (r 11) (r 10) (r 2) .xzr) rfl rfl rfl 11 (by decide) _ cpu34 [] (Event.mk.injEq .. |>.mpr ⟨h34.pc,h34.sp,rfl,rfl⟩)
  have cpu35 : e.prog.evalInst (.dataProc3 .W64 .UMULH (r 12) (r 10) (r 2) .xzr) s35 = (put s35 12 (addr ((x m a).product / 2^64))).advancePC := by
    change (put s35 12 ((((get s35 10).zeroExtend 128 * (get s35 2).zeroExtend 128) >>> 64).truncate 64)).advancePC = _
    rw [umulh_val,r34 10 (by decide) (by decide),r34 2 (by decide) (by decide),
      show get s34 10 = _ from v,show get s34 2 = _ from h.rate,natAddr fit,natAddr b.rate]
    rfl
  obtain ⟨s36,h36,w35,z35,r35,m35⟩ := register ha h35 (by decide)
    (op:=.dataProc3 .W64 .UMULH (r 12) (r 10) (r 2) .xzr) rfl rfl rfl 12 (by decide) _ cpu35 [] (Event.mk.injEq .. |>.mpr ⟨h35.pc,h35.sp,rfl,rfl⟩)

  obtain ⟨t,ht,wt,mt,rt⟩ := branch36 ha h36 (¬(x m a).product < 2^64) (by
    rw [z35];exact not_congr (high_zero_iff _ _ fit b.rate))
  have keep (j : Nat) (hj : j < 11) : get t j = get s j := by
    rw [rt,r35 j (by omega) (by omega),r34 j (by omega) (by omega)]
  exact ⟨t,h.carry ht (mt.trans (m35.trans m34)) (fun j hj => keep _ (by omega)),
    w34.join (w35.join wt),by rw [rt,r35 11 (by decide) (by decide),z34],keep 3 (by decide),keep 6 (by decide)⟩

theorem subtract (ha : admitted e m a) (h : Data e m a s 39)
    {n : Nat} (v : get s 6 = addr n) (le : (x m a).amount ≤ n) :
    ∃ t, Data e m a t 40 ∧ Segment e s t [ev e 39] ∧
      get t 6 = addr (n - (x m a).amount) ∧ get t 3 = get s 3 := by
  let s39 := s
  have h39 : Ready e 39 s39 := h.ready
  have cpu39 : e.prog.evalInst (regOp .SUB (r 6) (r 6) (r 1)) s39 = (put s39 6 (addr (n - (x m a).amount))).advancePC := by
    rw [subRegStep,show get s39 6 = _ from v,show get s39 1 = _ from h.amount,addrDiff le]
  obtain ⟨s40,h40,w39,z39,r39,m39⟩ := register ha h39 (by decide)
    (op:=regOp .SUB (r 6) (r 6) (r 1)) rfl rfl rfl 6 (by decide) _ cpu39 [] (Event.mk.injEq .. |>.mpr ⟨h39.pc,h39.sp,rfl,rfl⟩)

  exact ⟨_,h.carry h40 m39 (fun j hj => r39 j (by omega) (by omega)),w39,z39,r39 3 (by decide) (by decide)⟩

end Lantern.Proofs.ARM64.ConsolidationUpdate
