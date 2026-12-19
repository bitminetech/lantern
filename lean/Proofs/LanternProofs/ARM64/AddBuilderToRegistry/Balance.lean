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

def balanceLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 12 (rd (pos a idx+72) 8),
    ev e 13]


theorem runBalance (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.count)
    (h : Ready e 12 s) (orig : s.mem.read8 = m)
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
    ∃ t, Ready e (if funds m a idx = 0 then 28 else 14) t ∧
      Segment e s t (balanceLog e a idx) ∧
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
  let s12 := s
  have h12 : Ready e 12 s12 := h
  have b12 : s12.mem.read8 = m := orig
  obtain ⟨s13,h13,p12,x12,r12,m12⟩ := readAt ha h12 (by decide) 10 8 72 (by decide) rfl
    (inRead ha h12 (itemSpan he hi (off:=72) (.inl rfl)).fit (itemSpan he hi (off:=72) (.inl rfl)).rd)
    (by rw [g8];exact (BitVec.ofNat_add (pos a idx) 72).symm) (funds m a idx) (by rw [b12];rfl)
  have b13 : s13.mem.read8 = m := by rw [m12];exact b12
  obtain ⟨s14,h14,p13,m13,r13⟩ := cbz ha h13 (by decide) (j:=28) 10 60
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (funds m a idx = 0)
    (by rw [x12];exact addrZero (GetIndexForNewBuilder.u64At_lt _ _))
  have b14 : s14.mem.read8 = m := by rw [m13];exact b13
  exact ⟨_,
    h14,
    (p12.join p13),
    b14,
    (by rw [r13 0, r12 0 (by decide) (by decide), g0]),
    (by rw [r13 1, r12 1 (by decide) (by decide), g1]),
    (by rw [r13 2, r12 2 (by decide) (by decide), g2]),
    (by rw [r13 3, r12 3 (by decide) (by decide), g3]),
    (by rw [r13 4, r12 4 (by decide) (by decide), g4]),
    (by rw [r13 5, r12 5 (by decide) (by decide), g5]),
    (by rw [r13 7, r12 7 (by decide) (by decide), g7]),
    (by rw [r13 8, r12 8 (by decide) (by decide), g8]),
    (by rw [r13 6, r12 6 (by decide) (by decide), g6]),
    (by rw [r13 9, r12 9 (by decide) (by decide), g9])⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
