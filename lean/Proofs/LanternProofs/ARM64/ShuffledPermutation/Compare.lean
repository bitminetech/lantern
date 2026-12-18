import LanternProofs.ARM64.ShuffledPermutation.Read

namespace Lantern.ARM64.ShuffledPermutation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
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

theorem higher (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  change ((AddWithCarry64 x (~~~y) true).2.c && !(AddWithCarry64 x (~~~y) true).2.z) = _
  rw [subC,subZ]
  by_cases he : x = y
  · subst y;simp
  · have nz : x - y ≠ 0 := by
      intro h
      have eq := congrArg (· + y) h
      rw [BitVec.sub_add_cancel,show (0 : BitVec 64) = 0#64 from rfl,BitVec.zero_add] at eq
      exact he eq
    have ne : x.toNat ≠ y.toNat := fun hn => he (BitVec.eq_of_toNat_eq hn)
    rw [beq_eq_false_iff_ne.mpr nz]
    simp [show y.toNat ≤ x.toNat ↔ y.toNat < x.toNat by omega]

theorem compareBranch (ha : admitted e m a) (h : Ready e i s)
    (hi : i+1 < 114) (op : Instr) (code : (ops a.preset)[i]! = op)
    (nr : isReturn op = false) (nc : isCall op = false)
    (hx : x < 2^64) (hy : y < 2^64)
    (cpu : e.prog.evalInst op s =
      (s.setPState (AddWithCarry64 (addr x) (~~~addr y) true).2).advancePC)
    (obs : mkEvent op s = ev e i) (cond : CondCode) (off : BitVec 64) (dest : Nat)
    (bcode : (ops a.preset)[i+1]! = .bCond cond off)
    (target : atPC e (i+1)+off = atPC e dest)
    (choose : (cond = .CS ∧ (y ≤ x → j = dest) ∧ (x < y → j = i+2)) ∨
              (cond = .CC ∧ (x < y → j = dest) ∧ (y ≤ x → j = i+2)) ∨
              (cond = .HI ∧ (y < x → j = dest) ∧ (x ≤ y → j = i+2))) :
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
    · change (if ConditionHolds .HI (AddWithCarry64 (addr x) (~~~addr y) true).2 then u.setPC (u.pc+off) else u.advancePC) = _
      rw [higher,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hx]
      by_cases lt : y < x
      · rw [decide_eq_true lt,ite_eq_left rfl,jump];unfold t;rw [yes lt]
      · rw [decide_eq_false lt,ite_eq_right (by decide),next];unfold t;rw [no (by omega)]
  have b := one ha hu hi bcode rfl rfl branch [] (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  exact ⟨t,⟨rfl,h.running,h.sp,h.fp,h.saved,h.stable⟩,p.join b,rfl,fun _ => rfl⟩

end Lantern.ARM64.ShuffledPermutation
