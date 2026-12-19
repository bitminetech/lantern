import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.ARM64.AddBuilderToRegistry.Branches

namespace Lantern.Proofs.ARM64.AddBuilderToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.AddBuilderToRegistry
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

def dueLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 9 (rd (pos a idx+88) 8),
    ev e 10,
    ev e 11]


theorem runDue (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.count)
    (h : Ready e 9 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.version))
    (g3 : get s 3 = addr (a.recipient))
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot))
    (g7 : get s 7 = addr (field a))
    (g8 : get s 8 = addr (pos a idx))
    (g6 : get s 6 = addr (now m a))
    (g9 : get s 9 = addr (n)) :
    ∃ t, Ready e (if now m a < due m a idx then 14 else 12) t ∧
      Segment e s t (dueLog e a idx) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.key) ∧
      get t 2 = addr (a.version) ∧
      get t 3 = addr (a.recipient) ∧
      get t 4 = addr (a.amount) ∧
      get t 5 = addr (a.slot) ∧
      get t 7 = addr (field a) ∧
      get t 8 = addr (pos a idx) ∧
      get t 6 = addr (now m a) ∧
      get t 9 = addr (n) := by
  let s9 := s
  have h9 : Ready e 9 s9 := h
  have b9 : s9.mem.read8 = m := orig
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := readAt ha h9 (by decide) 10 8 88 (by decide) rfl
    (inRead ha h9 (itemSpan he hi (off:=88) (.inr rfl)).fit (itemSpan he hi (off:=88) (.inr rfl)).rd)
    (by rw [g8];exact (BitVec.ofNat_add (pos a idx) 88).symm) (due m a idx) (by rw [b9];rfl)
  have b10 : s10.mem.read8 = m := by rw [m9];exact b9
  obtain ⟨s11,h11,p10,flags10,m10,r10⟩ := compareStep ha h10 (by decide) 10 6 rfl
  have b11 : s11.mem.read8 = m := by rw [m10];exact b10
  obtain ⟨s12,h12,p11,m11,r11⟩ := branch ha h11 (by decide) (j:=14) .HI 12
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (now m a < due m a idx)
    (by
      rw [flags10,x9,r9 6 (by decide) (by decide),g6]
      simp only [ConditionHolds,subC,subZ,Bool.and_eq_true,decide_eq_true_eq,
        Bool.not_eq_true',beq_eq_false_iff_ne,neDiff]
      have h1 := addrVal (nowLt m a)
      have h2 := addrVal (show due m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)
      rw [h1,h2];omega)
  have b12 : s12.mem.read8 = m := by rw [m11];exact b11
  exact ⟨_,
    h12,
    ((p9.join p10).join p11),
    b12,
    (by rw [r11 0, r10 0, r9 0 (by decide) (by decide), g0]),
    (by rw [r11 1, r10 1, r9 1 (by decide) (by decide), g1]),
    (by rw [r11 2, r10 2, r9 2 (by decide) (by decide), g2]),
    (by rw [r11 3, r10 3, r9 3 (by decide) (by decide), g3]),
    (by rw [r11 4, r10 4, r9 4 (by decide) (by decide), g4]),
    (by rw [r11 5, r10 5, r9 5 (by decide) (by decide), g5]),
    (by rw [r11 7, r10 7, r9 7 (by decide) (by decide), g7]),
    (by rw [r11 8, r10 8, r9 8 (by decide) (by decide), g8]),
    (by rw [r11 6, r10 6, r9 6 (by decide) (by decide), g6]),
    (by rw [r11 9, r10 9, r9 9 (by decide) (by decide), g9])⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
