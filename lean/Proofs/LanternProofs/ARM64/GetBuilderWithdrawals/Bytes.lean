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

def bytesLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 32 (rd (source a idx+0) 8),
    ev e 33 (wr (dest a idx+56) 8),
    ev e 34 (rd (source a idx+8) 8),
    ev e 35 (wr (dest a idx+64) 8),
    ev e 36 (rd (source a idx+16) 4),
    ev e 37 (wr (dest a idx+72) 8),
    ev e 38 (rd (source a idx+24) 8),
    ev e 39 (wr (dest a idx+80) 8)]


theorem runBytes (ha : admitted e m a) (he : Entry m a)
    (hi : idx < count a)
    (h : Ready e 32 s) (orig : Bank m a (5 + idx*6+2) s.mem.read8)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (a.first + idx))
    (g2 : get s 2 = addr (n))
    (g3 : get s 3 = addr (dest a idx)) :
    ∃ t, Ready e 40 t ∧
      Segment e s t (bytesLog e a idx) ∧
      Bank m a (5 + idx*6+6) t.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (a.first + idx) ∧
      get t 2 = addr (n) ∧
      get t 3 = addr (dest a idx) := by
  let s32 := s
  have h32 : Ready e 32 s32 := h
  have b32 : Bank m a (5 + idx*6+2) s32.mem.read8 := orig
  obtain ⟨s33,h33,p32,x32,r32,m32⟩ := readAt ha h32 (by decide) 4 0 0 (by decide) rfl
    (inRead ha h32 (itemSpan he hi (n:=8) (off:=0) (by decide) (by decide)).fit (itemSpan he hi (n:=8) (off:=0) (by decide) (by decide)).rd)
    (by rw [g0];exact BitVec.add_zero _) (u64At m (source a idx+0)) (b32.read he (itemSpan he hi (n:=8) (off:=0) (by decide) (by decide)))
  have b33 : Bank m a (5 + idx*6+2) s33.mem.read8 := by rw [m32];exact b32
  obtain ⟨s34,h34,p33,wr33,r33⟩ := publish ha h33 (by decide)
    (destSpan he hi (off:=56) (by decide) (by decide)).fit (destSpan he hi (off:=56) (by decide) (by decide)).wr 4 3 56 rfl
    (by rw [r32 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (dest a idx) 56).symm) (v:=u64At m (source a idx+0)) (valueLt b33.ok hi m 2) (show get s33 4 = addr (u64At m (source a idx+0)) from x32)
  have b34 := Bank.item (j:=2) b33 he hi (by decide) wr33
  obtain ⟨s35,h35,p34,x34,r34,m34⟩ := readAt ha h34 (by decide) 4 0 8 (by decide) rfl
    (inRead ha h34 (itemSpan he hi (n:=8) (off:=8) (by decide) (by decide)).fit (itemSpan he hi (n:=8) (off:=8) (by decide) (by decide)).rd)
    (by rw [r33 0,r32 0 (by decide) (by decide),g0];exact (BitVec.ofNat_add (source a idx) 8).symm) (u64At m (source a idx+8)) (b34.read he (itemSpan he hi (n:=8) (off:=8) (by decide) (by decide)))
  have b35 : Bank m a (5 + idx*6+3) s35.mem.read8 := by rw [m34];exact b34
  obtain ⟨s36,h36,p35,wr35,r35⟩ := publish ha h35 (by decide)
    (destSpan he hi (off:=64) (by decide) (by decide)).fit (destSpan he hi (off:=64) (by decide) (by decide)).wr 4 3 64 rfl
    (by rw [r34 3 (by decide) (by decide),r33 3,r32 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (dest a idx) 64).symm) (v:=u64At m (source a idx+8)) (valueLt b35.ok hi m 3) (show get s35 4 = addr (u64At m (source a idx+8)) from x34)
  have b36 := Bank.item (j:=3) b35 he hi (by decide) wr35
  obtain ⟨s37,h37,p36,x36,r36,m36⟩ := readPart ha h36 (by decide) rfl (itemSpan he hi (n:=4) (off:=16) (by decide) (by decide))
    (by rw [r35 0,r34 0 (by decide) (by decide),r33 0,r32 0 (by decide) (by decide),g0];exact (BitVec.ofNat_add (source a idx) 16).symm) (u32At m (source a idx+16)) (b36.read he (itemSpan he hi (n:=4) (off:=16) (by decide) (by decide)))
  have b37 : Bank m a (5 + idx*6+4) s37.mem.read8 := by rw [m36];exact b36
  obtain ⟨s38,h38,p37,wr37,r37⟩ := publish ha h37 (by decide)
    (destSpan he hi (off:=72) (by decide) (by decide)).fit (destSpan he hi (off:=72) (by decide) (by decide)).wr 4 3 72 rfl
    (by rw [r36 3 (by decide) (by decide),r35 3,r34 3 (by decide) (by decide),r33 3,r32 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (dest a idx) 72).symm) (v:=u32At m (source a idx+16)) (valueLt b37.ok hi m 4) (show get s37 4 = addr (u32At m (source a idx+16)) from x36)
  have b38 := Bank.item (j:=4) b37 he hi (by decide) wr37
  obtain ⟨s39,h39,p38,x38,r38,m38⟩ := readAt ha h38 (by decide) 4 0 24 (by decide) rfl
    (inRead ha h38 (itemSpan he hi (n:=8) (off:=24) (by decide) (by decide)).fit (itemSpan he hi (n:=8) (off:=24) (by decide) (by decide)).rd)
    (by rw [r37 0,r36 0 (by decide) (by decide),r35 0,r34 0 (by decide) (by decide),r33 0,r32 0 (by decide) (by decide),g0];exact (BitVec.ofNat_add (source a idx) 24).symm) (u64At m (source a idx+24)) (b38.read he (itemSpan he hi (n:=8) (off:=24) (by decide) (by decide)))
  have b39 : Bank m a (5 + idx*6+5) s39.mem.read8 := by rw [m38];exact b38
  obtain ⟨s40,h40,p39,wr39,r39⟩ := publish ha h39 (by decide)
    (destSpan he hi (off:=80) (by decide) (by decide)).fit (destSpan he hi (off:=80) (by decide) (by decide)).wr 4 3 80 rfl
    (by rw [r38 3 (by decide) (by decide),r37 3,r36 3 (by decide) (by decide),r35 3,r34 3 (by decide) (by decide),r33 3,r32 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (dest a idx) 80).symm) (v:=u64At m (source a idx+24)) (valueLt b39.ok hi m 5) (show get s39 4 = addr (u64At m (source a idx+24)) from x38)
  have b40 := Bank.item (j:=5) b39 he hi (by decide) wr39
  exact ⟨_,
    h40,
    (((((((p32.join p33).join p34).join p35).join p36).join p37).join p38).join p39),
    b40,
    (by rw [r39 0, r38 0 (by decide) (by decide), r37 0, r36 0 (by decide) (by decide), r35 0, r34 0 (by decide) (by decide), r33 0, r32 0 (by decide) (by decide), g0]),
    (by rw [r39 1, r38 1 (by decide) (by decide), r37 1, r36 1 (by decide) (by decide), r35 1, r34 1 (by decide) (by decide), r33 1, r32 1 (by decide) (by decide), g1]),
    (by rw [r39 2, r38 2 (by decide) (by decide), r37 2, r36 2 (by decide) (by decide), r35 2, r34 2 (by decide) (by decide), r33 2, r32 2 (by decide) (by decide), g2]),
    (by rw [r39 3, r38 3 (by decide) (by decide), r37 3, r36 3 (by decide) (by decide), r35 3, r34 3 (by decide) (by decide), r33 3, r32 3 (by decide) (by decide), g3])⟩

end Lantern.Proofs.ARM64.GetBuilderWithdrawals
