import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Basic

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
attribute [local irreducible] seed count tally total cursor answer
def beginAt (pr : Preset) := if pr = .mainnet then 90 else 84
abbrev pos (e : Setup) (off : Nat) := beginAt e.pr + off

def lapLog (e : Setup) (x : Lap) : List Event :=
  [ev e (pos e 0) (rd (x.ptr+104) 8),ev e (pos e 1) (rd (x.ptr+112) 8),
    ev e (pos e 2),ev e (pos e 3),ev e (pos e 4),ev e (pos e 5),ev e (pos e 6)] ++
  if x.saturated then [] else [ev e (pos e 7),ev e (pos e 8),ev e (pos e 9)]

theorem lapCost (e : Setup) (x : Lap) : (lapLog e x).length ≤ 10 := by
  unfold lapLog
  split_ifs <;> simp

theorem routeCost (e : Setup) (sc : Scanning m a i) :
    ((route m a i).flatMap (lapLog e)).length ≤ 10*(total m a - i) :=
  route_cost sc _ fun _ _ => lapCost _ _


open Lantern.Proofs.ARM64.lantern_app_store_slot (cmpStep subC subZ subOneStep)
open Lantern.ARM64

theorem scanRead (ha : Admitted e m a) (he : Entry m a)
    (sc : Scanning m a j) (h : Ready e i s) (bd : i < length e.pr / 4)
    (sp : s.sp = addr (frame e)) (same : Before (stack e.env) m s.mem.read8)
    (ptr : get s 4 = addr (cursor m a j))
    (d off : Nat) (small : d < 31) (limit : off+8 ≤ 128)
    (code : inst e i = field d 4 (addr off)) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (rd (cursor m a j+off) 8)] ∧
      get t d = addr (u64At m (cursor m a j+off)) ∧
      (∀ k, k < 31 → k ≠ d → get t k = get s k) ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  have loc := cursorRoom he sc.index
  have fit := he.stateFit
  apply readAt ha h bd d 4 off small code sp
  · apply inRead ha h (by unfold Fits at *;omega)
    intro q hq
    left;unfold Within at *;omega
  · rw [ptr,← BitVec.ofNat_add]
  · exact sameWord (same.state (space ha) he) (by omega) (by omega)

theorem activeStepCPU (ha : Admitted e m a)
    (h : Ready e (pos e 2) s) (sp : s.sp = addr (frame e))
    (act : get s 10 = addr (u64At m (cursor m a i+104)))
    (ex : get s 11 = addr (u64At m (cursor m a i+112)))
    (ep : get s 3 = addr (u64At m a.epoch))
    (n : get s 9 = addr (tally m a i)) :
    ∃ t, Ready e (pos e 5) t ∧ Segment e s t [ev e (pos e 2),ev e (pos e 3),ev e (pos e 4)] ∧
      get t 9 = addr (tally m a (i+1)) ∧ (∀ k, k < 31 → k ≠ 9 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  let t := (s.setPState (cmpState (get s 10) (get s 3))).advancePC
  have h1 : Ready e (pos e 3) t :=
    ⟨forward (s := s.setPState _) h.pc,h.running,h.stable⟩
  have c : inst e (pos e 2) = regOp .SUBS .xzr (r 10) (r 3) := by
    unfold inst pos;cases e.pr <;> rfl
  have p1 : Segment e s t [ev e (pos e 2)] :=
    one ha h (by unfold pos;cases e.pr <;> decide) c rfl rfl (cmpStep ..)
      (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  let u := (t.setPState (guarded t)).advancePC
  have h2 : Ready e (pos e 4) u :=
    ⟨forward (s := t.setPState _) h1.pc,h.running,h.stable⟩
  have cc : inst e (pos e 3) = checkExit := by unfold inst pos;cases e.pr <;> rfl
  have p2 : Segment e t u [ev e (pos e 3)] :=
    one ha h1 (by unfold pos;cases e.pr <;> decide) cc rfl rfl (checkExitStep ..)
      (Event.mk.injEq .. |>.mpr ⟨h1.pc,sp,rfl,rfl⟩)
  have carry : u.pstate.c = false ↔ live m a i := by
    refine (guarded_iff (get s 10) (get s 3) (get s 11)).trans ?_
    rw [act,ep,ex,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _),Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _),
      Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
    rfl
  have val : (if u.pstate.c then get u 9 else get u 9 + 1) = addr (tally m a (i+1)) := by
    rw [show get u 9 = addr (tally m a i) from n,liveStep,addr,addr,BitVec.ofNat_add]
    cases hc : u.pstate.c
    · rw [ite_eq_left (carry.mp hc)];rfl
    · rw [ite_eq_right (show ¬live m a i by intro hh;exact Bool.noConfusion (hc.symm.trans (carry.mpr hh)))]
      simp
  have cb : inst e (pos e 4) = bump := by unfold inst pos;cases e.pr <;> rfl
  obtain ⟨f,hf,p3,x,rest,mem,sp'⟩ := register ha h2 (by unfold pos;cases e.pr <;> decide)
    cb rfl rfl 9 (by decide) _ (bumpStep ..) []
    (Event.mk.injEq .. |>.mpr ⟨h2.pc,sp,rfl,rfl⟩)
  exact ⟨f,hf,p1.join (p2.join p3),x.trans val,rest,mem,sp'⟩

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
