import LanternProofs.SlotsRoom
import LanternProofs.ARM64.SlotsRoom.Frame

namespace Lantern.ARM64.SlotsRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SlotsRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

open Lantern.Proofs.ARM64.lantern_app_store_slot (subsRegStep)

abbrev subWithFlags (s : State) (d : Nat) (x y : BitVec 64) :=
  ((put s d (x-y)).setPState (AddWithCarry64 x (~~~y) true).2).advancePC

theorem deltaStep (ha : admitted e m a) (h : Ready e m a i s) (hi : i+1 < 75)
    (d l : Nat) (hd : d < 18)
    (op : (ops e a)[i]! = regOp .SUBS (r d) (r d) (r l))
    (op' : (ops e a)[i+1]! = .condSelect .W64 .CSEL (r d) (r d) .xzr .CS)
    {x y : Nat} (hx : x < cap) (hy : y < cap) (rx : get s d = addr x) (ry : get s l = addr y) :
    ∃ t, Ready e m a (i+2) t ∧ Prefix e s t [(4*i,.none),(4*(i+1),.none)] ∧ get t d = addr (x-y) ∧
      (∀ b, b < 31 → b ≠ d → get t b = get s b) ∧ t.mem = s.mem := by
  let b := subWithFlags s d (addr x) (addr y)
  have hb : Ready e m a (i+1) b := by
    refine ⟨advancePcAt (s := (put s d (addr x-addr y)).setPState _) h.pc,h.running,h.sp,h.fp,?_,
      h.loaded,h.read,h.write,h.outside,h.perms,h.lazy,h.cells⟩
    intro k lo up
    change get (put s d (addr x-addr y)) k = _
    rw [getPutOther _ _ _ _ (by
      intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega),h.saved _ lo up]
  have p := one (t:=b) ha h (by omega) op rfl rfl
    (by rw [subsRegStep,rx,ry]) .none (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have cpu : e.prog.evalInst (.condSelect .W64 .CSEL (r d) (r d) .xzr .CS) b =
      (put b d (addr (x-y))).advancePC := by
    change (put b d (if (AddWithCarry64 (addr x) (~~~addr y) true).2.c then get (put s d (addr x - addr y)) d else 0#64)).advancePC = _
    rw [subC,addrNat hx,addrNat hy,getPutSame _ _ _ (by
      intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega)]
    by_cases hl : y ≤ x
    · rw [decide_eq_true hl,ite_eq_left rfl,addrMinus hl]
    · rw [decide_eq_false hl,ite_eq_right (by decide),Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hl)]
  obtain ⟨t,ht,q,v,k,m'⟩ := register ha hb hi op' rfl rfl d hd _ cpu
    .none (Event.mk.injEq .. |>.mpr ⟨hb.pc,hb.sp,rfl,rfl⟩)
  refine ⟨t,ht,p.join q,v,?_,m'⟩
  intro l lo ne
  rw [k l lo ne]
  change get (put s d (addr x - addr y)) l = _
  rw [getPutOther _ _ _ _ (by
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega)]

end Lantern.ARM64.SlotsRoom
