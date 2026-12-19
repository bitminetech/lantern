import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.ARM64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.ARM64.ProcessSlashings

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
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
variable {acc : Nat} {xs : Array UInt64}
def activationLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 15 (rd (record a idx+104) 8),
    ev e 16,
    ev e 17]


theorem runActivation (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (hi : idx < a.validators)
    (h : Ready e 15 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g4 : get s 4 = addr (a.validators - idx))
    (g1 : get s 1 = addr (record a idx))
    (g2 : get s 2 = addr (current a))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e (if current a < (a.activation idx).toNat then 24 else 18) t ∧
      Segment e s t (activationLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 10 = addr (field a) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 1 = addr (record a idx) ∧
      get t 2 = addr (current a) ∧
      get t 7 = addr (acc) := by
  let s15 := s
  have h15 : Ready e 15 s15 := h
  have b15 : s15.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s16,h16,p15,x15,r15,m15⟩ := readAt ha h15 (by decide) 8 1 104 (by decide) rfl
    (inRead ha h15 (itemSpan he hi (off:=104) (by decide) (by decide)).fit (itemSpan he hi (off:=104) (by decide) (by decide)).rd)
    (by rw [g1];apply plusAddr (y:=104);omega) ((a.activation idx).toNat) (by rw [b15,orig];exact activationRead he idx hi)
  have b16 : s16.mem.read8 = s.mem.read8 := by rw [m15]
  obtain ⟨s17,h17,p16,flags16,m16,r16⟩ := compareStep ha h16 (by decide) 2 8 rfl
  have b17 : s17.mem.read8 = s.mem.read8 := by rw [m16];exact b16
  obtain ⟨s18,h18,p17,m17,r17⟩ := branch ha h17 (by decide) (j:=24) .CC 28
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (current a < (a.activation idx).toNat)
    (by rw [flags16,subZero,r15 2 (by decide) (by decide),g2,x15,addrVal (epochLt a),addrVal (a.activation idx).toNat_lt])
  have b18 : s18.mem.read8 = s.mem.read8 := by rw [m17];exact b17
  exact ⟨_,
    h18,
    ((p15.join p16).join p17),
    b18,
    (by rw [r17 0, r16 0, r15 0 (by decide) (by decide), g0]),
    (by rw [r17 3, r16 3, r15 3 (by decide) (by decide), g3]),
    (by rw [r17 10, r16 10, r15 10 (by decide) (by decide), g10]),
    (by rw [r17 4, r16 4, r15 4 (by decide) (by decide), g4]),
    (by rw [r17 1, r16 1, r15 1 (by decide) (by decide), g1]),
    (by rw [r17 2, r16 2, r15 2 (by decide) (by decide), g2]),
    (by rw [r17 7, r16 7, r15 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
