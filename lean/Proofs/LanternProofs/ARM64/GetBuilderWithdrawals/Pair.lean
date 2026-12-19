import LanternProofs.GetBuilderWithdrawals
import LanternProofs.ARM64.GetBuilderWithdrawals.Branches

namespace Lantern.Proofs.ARM64.GetBuilderWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.GetBuilderWithdrawals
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

def pairLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 28 (wr (dest a idx+40) 8),
    ev e 29 (rd (source a idx+32) 8),
    ev e 30,
    ev e 31 (wr (dest a idx+48) 8)]


theorem runPair (ha : admitted e m a) (he : Entry m a)
    (hi : idx < count a)
    (h : Ready e 28 s) (orig : Bank m a (5 + idx*6) s.mem.read8)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (a.first + idx))
    (g2 : get s 2 = addr (n))
    (g3 : get s 3 = addr (dest a idx)) :
    ∃ t, Ready e 32 t ∧
      Segment e s t (pairLog e a idx) ∧
      Bank m a (5 + idx*6+2) t.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (a.first + idx) ∧
      get t 2 = addr (n) ∧
      get t 3 = addr (dest a idx) := by
  let s28 := s
  have h28 : Ready e 28 s28 := h
  have b28 : Bank m a (5 + idx*6) s28.mem.read8 := orig
  obtain ⟨s29,h29,p28,wr28,r28⟩ := publish ha h28 (by decide)
    (destSpan he hi (off:=40) (by decide) (by decide)).fit (destSpan he hi (off:=40) (by decide) (by decide)).wr 1 3 40 rfl
    (by rw [g3];exact (BitVec.ofNat_add (dest a idx) 40).symm) (v:=a.first + idx) (valueLt b28.ok hi m 0) (show get s28 1 = addr (a.first + idx) from g1)
  have b29 := Bank.item (j:=0) b28 he hi (by decide) wr28
  obtain ⟨s30,h30,p29,x29,r29,m29⟩ := readAt ha h29 (by decide) 4 0 32 (by decide) rfl
    (inRead ha h29 (itemSpan he hi (n:=8) (off:=32) (by decide) (by decide)).fit (itemSpan he hi (n:=8) (off:=32) (by decide) (by decide)).rd)
    (by rw [r28 0,g0];exact (BitVec.ofNat_add (source a idx) 32).symm) (u64At m (source a idx+32)) (b29.read he (itemSpan he hi (n:=8) (off:=32) (by decide) (by decide)))
  have b30 : Bank m a (5 + idx*6+1) s30.mem.read8 := by rw [m29];exact b29
  have cpu30 : e.prog.evalInst (.logicalImm .W64 .ORR (r 4) (r 4) 0x10000000000) s30 = (put s30 4 (addr (flagged m (source a idx+32)))).advancePC := by
    change (put s30 4 (get s30 4 ||| addr (2^40))).advancePC = _;rw [x29,flag]
  obtain ⟨s31,h31,p30,x30,r30,m30⟩ := register ha h30 (by decide)
    (op:=.logicalImm .W64 .ORR (r 4) (r 4) 0x10000000000) rfl rfl rfl 4 (by decide) _ cpu30 [] (Event.mk.injEq .. |>.mpr ⟨h30.pc,h30.sp,rfl,rfl⟩)
  have b31 : Bank m a (5 + idx*6+1) s31.mem.read8 := by rw [m30];exact b30
  obtain ⟨s32,h32,p31,wr31,r31⟩ := publish ha h31 (by decide)
    (destSpan he hi (off:=48) (by decide) (by decide)).fit (destSpan he hi (off:=48) (by decide) (by decide)).wr 4 3 48 rfl
    (by rw [r30 3 (by decide) (by decide),r29 3 (by decide) (by decide),r28 3,g3];exact (BitVec.ofNat_add (dest a idx) 48).symm) (v:=flagged m (source a idx+32)) (valueLt b31.ok hi m 1) (show get s31 4 = addr (flagged m (source a idx+32)) from x30)
  have b32 := Bank.item (j:=1) b31 he hi (by decide) wr31
  exact ⟨_,
    h32,
    (((p28.join p29).join p30).join p31),
    b32,
    (by rw [r31 0, r30 0 (by decide) (by decide), r29 0 (by decide) (by decide), r28 0, g0]),
    (by rw [r31 1, r30 1 (by decide) (by decide), r29 1 (by decide) (by decide), r28 1, g1]),
    (by rw [r31 2, r30 2 (by decide) (by decide), r29 2 (by decide) (by decide), r28 2, g2]),
    (by rw [r31 3, r30 3 (by decide) (by decide), r29 3 (by decide) (by decide), r28 3, g3])⟩

end Lantern.Proofs.ARM64.GetBuilderWithdrawals
