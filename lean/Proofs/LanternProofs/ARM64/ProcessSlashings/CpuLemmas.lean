import LanternProofs.SlashingPenaltySpan
import LanternProofs.ARM64.ProcessSlashings.Branches

namespace Lantern.Proofs.ARM64.ProcessSlashings

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings hiding field
open Lantern.Proofs.ProcessSlashings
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

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

theorem sameAddr {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,addrVal hx,addrVal hy]
theorem wordEq {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (addr x - addr y == 0) = true ↔ x = y := by
  rw [beq_iff_eq,← sameAddr hx hy]
  constructor
  · intro h
    have ha := congrArg (· + addr y) h
    simpa [BitVec.sub_add_cancel] using ha
  · intro h;rw [h,BitVec.sub_self];rfl
theorem notEq {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    (!(addr x - addr y == 0)) = true ↔ x ≠ y := by
  rw [Bool.not_eq_true',← Bool.not_eq_true,wordEq hx hy]

theorem addWithCarry64_false_sum (x y : BitVec 64) :
    (0#65 + (y.setWidth 65 + x.setWidth 65)).toNat = x.toNat + y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hy65 : (y.setWidth 65).toNat = y.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hinner : (y.setWidth 65 + x.setWidth 65).toNat = y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hy65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, show (0#65 : BitVec 65).toNat = 0 from rfl, hinner, Nat.zero_add,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem addWithCarry64_false_c (x y : BitVec 64) :
    (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  unfold AddWithCarry64; dsimp only
  change (0#65 + (y.setWidth 65 + x.setWidth 65)).msb = decide (2 ^ 64 ≤ x.toNat + y.toNat)
  rw [BitVec.msb_eq_decide, addWithCarry64_false_sum]


theorem compareImm (ha : admitted e m a) (h : Ready e i s) (hi : i < 103)
    (x : Nat) (y : BitVec 12) (code : inst a i = .addSubImm .W64 .SUBS .xzr (r x) y false) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i] ∧
      t.pstate = (AddWithCarry64 (get s x) (~~~y.zeroExtend 64) true).2 ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  let v := s.setPState (AddWithCarry64 (get s x) (~~~y.zeroExtend 64) true).2
  refine ⟨v.advancePC,⟨?_,h.running,h.sp,h.saved,h.stable⟩,
    one ha h hi code rfl rfl (by simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64];rfl) [] ?_,rfl,rfl,fun _ => rfl⟩
  · exact forward (s := v) h.pc
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩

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

end Lantern.Proofs.ARM64.ProcessSlashings
