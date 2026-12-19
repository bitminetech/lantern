import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.GetBuildersSweepWithdrawals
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


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def address2Log (e : Env) (a : Args) (idx : Nat) (pos : Nat) : List Event := [
    ev e 121 (rd (source a idx+65) 1),
    ev e 122 (wr (dest a pos+72) 1),
    ev e 123 (rd (source a idx+66) 1),
    ev e 124 (wr (dest a pos+73) 1),
    ev e 125 (rd (source a idx+67) 1),
    ev e 126 (wr (dest a pos+74) 1),
    ev e 127 (rd (source a idx+68) 1),
    ev e 128 (wr (dest a pos+75) 1)]


theorem runAddress2 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.builders) (read : Lantern.Proofs.GetBuildersSweepWithdrawals.Frame m a s.mem.read8)
    (h : Ready e 121 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.builders))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g3 : get s 3 = addr (source a idx))
    (g6 : get s 6 = addr (dest a pos)) :
    ∃ t, Ready e 129 t ∧
      Segment e s t (address2Log e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read8 t.mem.read8 (dest a pos+72) 4 (readLE m (source a idx+65) 4) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) := by
  let s121 := s
  have h121 : Ready e 121 s121 := h
  have b121 : s121.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s122,h122,p121,x121,r121,m121⟩ := readOne ha h121 (by decide) 8 3 65 (by decide) rfl
    (itemSpan he hi (off:=65) (n:=1) (by decide)).fit (itemSpan he hi (off:=65) (n:=1) (by decide)).rd
    (by rw [g3];exact (BitVec.ofNat_add (source a idx) 65).symm) (readLE m (source a idx+65) 1) (by rw [b121];exact read.read he (itemSpan he hi (off:=65) (n:=1) (by decide)))
  have b122 : s122.mem.read8 = s.mem.read8 := by rw [m121]
  obtain ⟨s123,h123,p122,wr122,r122⟩ := publishByte ha h122 (by decide)
    (destSpan he space (off:=72) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=72) (n:=1) (by decide) (by decide)).wr 8 6 72 rfl
    (by rw [r121 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 72).symm) (v:=readLE m (source a idx+65) 1) (oneLt _ _) x121
  rw [b122] at wr122
  have b123 := wr122
  have rd123 := read.step (destSpan he space (off:=72) (n:=1) (by decide) (by decide)) wr122
  obtain ⟨s124,h124,p123,x123,r123,m123⟩ := readOne ha h123 (by decide) 8 3 66 (by decide) rfl
    (itemSpan he hi (off:=66) (n:=1) (by decide)).fit (itemSpan he hi (off:=66) (n:=1) (by decide)).rd
    (by rw [r122 3,r121 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 66).symm) (readLE m (source a idx+66) 1) (rd123.read he (itemSpan he hi (off:=66) (n:=1) (by decide)))
  have b124 := b123
  rw [← show s124.mem.read8 = s123.mem.read8 by rw [m123]] at b124
  have rd124 := rd123
  rw [← show s124.mem.read8 = s123.mem.read8 by rw [m123]] at rd124
  obtain ⟨s125,h125,p124,wr124,r124⟩ := publishByte ha h124 (by decide)
    (destSpan he space (off:=73) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=73) (n:=1) (by decide) (by decide)).wr 8 6 73 rfl
    (by rw [r123 6 (by decide) (by decide),r122 6,r121 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 73).symm) (v:=readLE m (source a idx+66) 1) (oneLt _ _) x123
  have b125 := snoc b124 (destSpan he space (off:=72) (n:=2) (by decide) (by decide)).fit wr124
  have rd125 := rd124.step (destSpan he space (off:=73) (n:=1) (by decide) (by decide)) wr124
  obtain ⟨s126,h126,p125,x125,r125,m125⟩ := readOne ha h125 (by decide) 8 3 67 (by decide) rfl
    (itemSpan he hi (off:=67) (n:=1) (by decide)).fit (itemSpan he hi (off:=67) (n:=1) (by decide)).rd
    (by rw [r124 3,r123 3 (by decide) (by decide),r122 3,r121 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 67).symm) (readLE m (source a idx+67) 1) (rd125.read he (itemSpan he hi (off:=67) (n:=1) (by decide)))
  have b126 := b125
  rw [← show s126.mem.read8 = s125.mem.read8 by rw [m125]] at b126
  have rd126 := rd125
  rw [← show s126.mem.read8 = s125.mem.read8 by rw [m125]] at rd126
  obtain ⟨s127,h127,p126,wr126,r126⟩ := publishByte ha h126 (by decide)
    (destSpan he space (off:=74) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=74) (n:=1) (by decide) (by decide)).wr 8 6 74 rfl
    (by rw [r125 6 (by decide) (by decide),r124 6,r123 6 (by decide) (by decide),r122 6,r121 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 74).symm) (v:=readLE m (source a idx+67) 1) (oneLt _ _) x125
  have b127 := snoc b126 (destSpan he space (off:=72) (n:=3) (by decide) (by decide)).fit wr126
  have rd127 := rd126.step (destSpan he space (off:=74) (n:=1) (by decide) (by decide)) wr126
  obtain ⟨s128,h128,p127,x127,r127,m127⟩ := readOne ha h127 (by decide) 8 3 68 (by decide) rfl
    (itemSpan he hi (off:=68) (n:=1) (by decide)).fit (itemSpan he hi (off:=68) (n:=1) (by decide)).rd
    (by rw [r126 3,r125 3 (by decide) (by decide),r124 3,r123 3 (by decide) (by decide),r122 3,r121 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 68).symm) (readLE m (source a idx+68) 1) (rd127.read he (itemSpan he hi (off:=68) (n:=1) (by decide)))
  have b128 := b127
  rw [← show s128.mem.read8 = s127.mem.read8 by rw [m127]] at b128
  have rd128 := rd127
  rw [← show s128.mem.read8 = s127.mem.read8 by rw [m127]] at rd128
  obtain ⟨s129,h129,p128,wr128,r128⟩ := publishByte ha h128 (by decide)
    (destSpan he space (off:=75) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=75) (n:=1) (by decide) (by decide)).wr 8 6 75 rfl
    (by rw [r127 6 (by decide) (by decide),r126 6,r125 6 (by decide) (by decide),r124 6,r123 6 (by decide) (by decide),r122 6,r121 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 75).symm) (v:=readLE m (source a idx+68) 1) (oneLt _ _) x127
  have b129 := snoc b128 (destSpan he space (off:=72) (n:=4) (by decide) (by decide)).fit wr128
  have rd129 := rd128.step (destSpan he space (off:=75) (n:=1) (by decide) (by decide)) wr128
  exact ⟨_,
    h129,
    (((((((p121.join p122).join p123).join p124).join p125).join p126).join p127).join p128),
    b129,
    (by rw [r128 0, r127 0 (by decide) (by decide), r126 0, r125 0 (by decide) (by decide), r124 0, r123 0 (by decide) (by decide), r122 0, r121 0 (by decide) (by decide), g0]),
    (by rw [r128 2, r127 2 (by decide) (by decide), r126 2, r125 2 (by decide) (by decide), r124 2, r123 2 (by decide) (by decide), r122 2, r121 2 (by decide) (by decide), g2]),
    (by rw [r128 4, r127 4 (by decide) (by decide), r126 4, r125 4 (by decide) (by decide), r124 4, r123 4 (by decide) (by decide), r122 4, r121 4 (by decide) (by decide), g4]),
    (by rw [r128 11, r127 11 (by decide) (by decide), r126 11, r125 11 (by decide) (by decide), r124 11, r123 11 (by decide) (by decide), r122 11, r121 11 (by decide) (by decide), g11]),
    (by rw [r128 9, r127 9 (by decide) (by decide), r126 9, r125 9 (by decide) (by decide), r124 9, r123 9 (by decide) (by decide), r122 9, r121 9 (by decide) (by decide), g9]),
    (by rw [r128 10, r127 10 (by decide) (by decide), r126 10, r125 10 (by decide) (by decide), r124 10, r123 10 (by decide) (by decide), r122 10, r121 10 (by decide) (by decide), g10]),
    (by rw [r128 12, r127 12 (by decide) (by decide), r126 12, r125 12 (by decide) (by decide), r124 12, r123 12 (by decide) (by decide), r122 12, r121 12 (by decide) (by decide), g12]),
    (by rw [r128 13, r127 13 (by decide) (by decide), r126 13, r125 13 (by decide) (by decide), r124 13, r123 13 (by decide) (by decide), r122 13, r121 13 (by decide) (by decide), g13]),
    (by rw [r128 5, r127 5 (by decide) (by decide), r126 5, r125 5 (by decide) (by decide), r124 5, r123 5 (by decide) (by decide), r122 5, r121 5 (by decide) (by decide), g5])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
