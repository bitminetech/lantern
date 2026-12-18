import LanternProofs.OnTick
import LanternProofs.ARM64.OnTick.Frame

namespace Lantern.Proofs.ARM64.OnTick

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.OnTick Lantern.Proofs.OnTick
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


theorem jump (ha : admitted e m a) (h : Ready e i s) (hi : i+1 < 56)
    (x y : Nat) (op : inst a i = cmp x y)
    (cc : CondCode) (o : BitVec 64) (j : Nat) (dest : atPC e (i+1) + o = atPC e j)
    (code : inst a (i+1) = .bCond cc o) (flag : Prop) [Decidable flag]
    (test : (if cc = .CC then (get s x).toNat < (get s y).toNat
      else (get s y).toNat ≤ (get s x).toNat) ↔ flag) (kind : cc = .CC ∨ cc = .CS) :
    ∃ t, Ready e (if flag then j else i+2) t ∧ Segment e s t [ev e i,ev e (i+1)] ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  obtain ⟨v,r,w,ps,mem,rs⟩ := compareStep ha h (by omega) x y op
  have condition : ConditionHolds cc v.pstate = true ↔ flag := by
    rw [← test,ps]
    rcases kind with rfl|rfl <;> simp [ConditionHolds,subC]
  obtain ⟨t,rt,wt,mt,st⟩ := branch ha r hi cc o dest code flag condition
  exact ⟨t,rt,w.join wt,mt.trans mem,fun d => (st d).trans (rs d)⟩

theorem shiftSlot (s : State) (prog : Program) (pr : Preset) (d : Nat) :
    prog.evalInst (.bitfield .W64 .UBFM (r d) (r d) (ComputeEpochAtSlot.log2SlotsPerEpoch pr) 63) s =
      (put s d (get s d >>> ComputeEpochAtSlot.log2SlotsPerEpoch pr)).advancePC := by
  cases pr <;> rfl

end Lantern.Proofs.ARM64.OnTick
