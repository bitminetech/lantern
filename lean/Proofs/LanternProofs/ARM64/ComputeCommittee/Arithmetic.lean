import LanternProofs.ARM64.ComputeCommittee.Before
namespace Lantern.ARM64.ComputeCommittee

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)


variable {x y j : Nat}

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

theorem compareBranch (ha : admitted e m a) (h : Ready e i s)
    (hi : i+1 < 68) (op : Instr) (code : (ops a.preset)[i]! = op)
    (nr : isReturn op = false) (nc : isCall op = false)
    (hx : x < 2^64) (hy : y < 2^64)
    (cpu : e.prog.evalInst op s =
      (s.setPState (AddWithCarry64 (addr x) (~~~addr y) true).2).advancePC)
    (obs : mkEvent op s = ev e i) (cond : CondCode) (off : BitVec 64) (dest : Nat)
    (bcode : (ops a.preset)[i+1]! = .bCond cond off)
    (target : atPC e (i+1)+off = atPC e dest)
    (choose : (cond = .CS ∧ (y ≤ x → j = dest) ∧ (x < y → j = i+2)) ∨
              (cond = .CC ∧ (x < y → j = dest) ∧ (y ≤ x → j = i+2)) ∨
              (cond = .EQ ∧ (x = y → j = dest) ∧ (x ≠ y → j = i+2))) :
    ∃ t, Ready e j t ∧ Segment e s t [ev e i,ev e (i+1)] ∧ t.mem = s.mem ∧
      ∀ k, get t k = get s k := by
  let u := (s.setPState (AddWithCarry64 (addr x) (~~~addr y) true).2).advancePC
  have hu : Ready e (i+1) u := ⟨forward (s := s.setPState _) h.pc,h.running,h.sp,h.fp,h.saved,h.stable⟩
  have p := one ha h (by omega) code nr nc cpu [] obs
  have c : u.pstate.c = decide (y ≤ x) := by
    change (AddWithCarry64 (addr x) (~~~addr y) true).2.c = _
    rw [subC,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hx]
  let t := u.setPC (atPC e j)
  have branch : e.prog.evalInst (.bCond cond off) u = t := by
    have jump : u.pc + off = atPC e dest := by rw [hu.pc,target]
    have next : u.advancePC = u.setPC (atPC e (i+2)) := congrArg u.setPC (forward hu.pc)
    rcases choose with ⟨rfl,yes,no⟩ | ⟨rfl,yes,no⟩ | ⟨rfl,yes,no⟩
    · change (if u.pstate.c then u.setPC (u.pc+off) else u.advancePC) = _
      by_cases lt : y ≤ x
      · rw [c,decide_eq_true lt,ite_eq_left rfl,jump];unfold t;rw [yes lt]
      · rw [c,decide_eq_false lt,ite_eq_right (by decide),next];unfold t;rw [no (by omega)]
    · rw [conditionLo,c]
      by_cases lt : y ≤ x
      · rw [decide_eq_true lt,ite_eq_right (by decide),next];unfold t;rw [no lt]
      · rw [decide_eq_false lt,ite_eq_left rfl,jump];unfold t;rw [yes (by omega)]
    · have teq : u.pstate.z = true ↔ x = y := by
        change (AddWithCarry64 (addr x) (~~~addr y) true).2.z = true ↔ _
        rw [subZ]
        rw [beq_iff_eq,show addr x - addr y = 0 ↔ addr x = addr y by bv_omega,
          ← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
      change (if u.pstate.z then u.setPC (u.pc+off) else u.advancePC) = _
      by_cases eq : x = y
      · rw [ite_eq_left (teq.mpr eq),jump];unfold t;rw [yes eq]
      · rw [ite_eq_right (mt teq.mp eq),next];unfold t;rw [no eq]
  have b := one ha hu hi bcode rfl rfl branch [] (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  exact ⟨t,⟨rfl,h.running,h.sp,h.fp,h.saved,h.stable⟩,p.join b,rfl,fun _ => rfl⟩

end Lantern.ARM64.ComputeCommittee
