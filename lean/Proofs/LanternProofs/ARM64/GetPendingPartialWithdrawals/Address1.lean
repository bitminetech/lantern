import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.ARM64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetPendingPartialWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.GetPendingPartialWithdrawals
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
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def address1Log (e : Env) (a : Args) (idx : Nat) (pos : Nat) : List Event := [
    ev e 128 (rd (source a idx+68) 1),
    ev e 129 (wr (dest a pos+64) 1),
    ev e 130 (rd (source a idx+69) 1),
    ev e 131 (wr (dest a pos+65) 1),
    ev e 132 (rd (source a idx+70) 1),
    ev e 133 (wr (dest a pos+66) 1),
    ev e 134 (rd (source a idx+71) 1),
    ev e 135 (wr (dest a pos+67) 1),
    ev e 136 (rd (source a idx+72) 1),
    ev e 137 (wr (dest a pos+68) 1),
    ev e 138 (rd (source a idx+73) 1),
    ev e 139 (wr (dest a pos+69) 1),
    ev e 140 (rd (source a idx+74) 1),
    ev e 141 (wr (dest a pos+70) 1),
    ev e 142 (rd (source a idx+75) 1),
    ev e 143 (wr (dest a pos+71) 1)]


theorem runAddress1 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.validators) (read : Lantern.Proofs.GetPendingPartialWithdrawals.Frame m a s.mem.read8)
    (h : Ready e 128 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k))
    (g3 : get s 3 = addr (source a idx))
    (g6 : get s 6 = addr (dest a pos)) :
    ∃ t, Ready e 144 t ∧
      Segment e s t (address1Log e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read8 t.mem.read8 (dest a pos+64) 8 (readLE m (source a idx+68) 8) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (a.queued) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (pending a k) ∧
      get t 3 = addr (source a idx) ∧
      get t 6 = addr (dest a pos) := by
  let s128 := s
  have h128 : Ready e 128 s128 := h
  have b128 : s128.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s129,h129,p128,x128,r128,m128⟩ := readOne ha h128 (by decide) 8 3 68 (by decide) rfl
    (itemSpan he hi (off:=68) (n:=1) (by decide)).fit (itemSpan he hi (off:=68) (n:=1) (by decide)).rd
    (by rw [g3];exact (BitVec.ofNat_add (source a idx) 68).symm) (readLE m (source a idx+68) 1) (by rw [b128];exact read.read he (itemSpan he hi (off:=68) (n:=1) (by decide)))
  have b129 : s129.mem.read8 = s.mem.read8 := by rw [m128]
  obtain ⟨s130,h130,p129,wr129,r129⟩ := publishByte ha h129 (by decide)
    (destSpan he space (off:=64) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=64) (n:=1) (by decide) (by decide)).wr 8 6 64 rfl
    (by rw [r128 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 64).symm) (v:=readLE m (source a idx+68) 1) (oneLt _ _) x128
  rw [b129] at wr129
  have b130 := wr129
  have rd130 := read.step (destSpan he space (off:=64) (n:=1) (by decide) (by decide)) wr129
  obtain ⟨s131,h131,p130,x130,r130,m130⟩ := readOne ha h130 (by decide) 8 3 69 (by decide) rfl
    (itemSpan he hi (off:=69) (n:=1) (by decide)).fit (itemSpan he hi (off:=69) (n:=1) (by decide)).rd
    (by rw [r129 3,r128 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 69).symm) (readLE m (source a idx+69) 1) (rd130.read he (itemSpan he hi (off:=69) (n:=1) (by decide)))
  have b131 := b130
  rw [← show s131.mem.read8 = s130.mem.read8 by rw [m130]] at b131
  have rd131 := rd130
  rw [← show s131.mem.read8 = s130.mem.read8 by rw [m130]] at rd131
  obtain ⟨s132,h132,p131,wr131,r131⟩ := publishByte ha h131 (by decide)
    (destSpan he space (off:=65) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=65) (n:=1) (by decide) (by decide)).wr 8 6 65 rfl
    (by rw [r130 6 (by decide) (by decide),r129 6,r128 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 65).symm) (v:=readLE m (source a idx+69) 1) (oneLt _ _) x130
  have b132 := snoc b131 (destSpan he space (off:=64) (n:=2) (by decide) (by decide)).fit wr131
  have rd132 := rd131.step (destSpan he space (off:=65) (n:=1) (by decide) (by decide)) wr131
  obtain ⟨s133,h133,p132,x132,r132,m132⟩ := readOne ha h132 (by decide) 8 3 70 (by decide) rfl
    (itemSpan he hi (off:=70) (n:=1) (by decide)).fit (itemSpan he hi (off:=70) (n:=1) (by decide)).rd
    (by rw [r131 3,r130 3 (by decide) (by decide),r129 3,r128 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 70).symm) (readLE m (source a idx+70) 1) (rd132.read he (itemSpan he hi (off:=70) (n:=1) (by decide)))
  have b133 := b132
  rw [← show s133.mem.read8 = s132.mem.read8 by rw [m132]] at b133
  have rd133 := rd132
  rw [← show s133.mem.read8 = s132.mem.read8 by rw [m132]] at rd133
  obtain ⟨s134,h134,p133,wr133,r133⟩ := publishByte ha h133 (by decide)
    (destSpan he space (off:=66) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=66) (n:=1) (by decide) (by decide)).wr 8 6 66 rfl
    (by rw [r132 6 (by decide) (by decide),r131 6,r130 6 (by decide) (by decide),r129 6,r128 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 66).symm) (v:=readLE m (source a idx+70) 1) (oneLt _ _) x132
  have b134 := snoc b133 (destSpan he space (off:=64) (n:=3) (by decide) (by decide)).fit wr133
  have rd134 := rd133.step (destSpan he space (off:=66) (n:=1) (by decide) (by decide)) wr133
  obtain ⟨s135,h135,p134,x134,r134,m134⟩ := readOne ha h134 (by decide) 8 3 71 (by decide) rfl
    (itemSpan he hi (off:=71) (n:=1) (by decide)).fit (itemSpan he hi (off:=71) (n:=1) (by decide)).rd
    (by rw [r133 3,r132 3 (by decide) (by decide),r131 3,r130 3 (by decide) (by decide),r129 3,r128 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 71).symm) (readLE m (source a idx+71) 1) (rd134.read he (itemSpan he hi (off:=71) (n:=1) (by decide)))
  have b135 := b134
  rw [← show s135.mem.read8 = s134.mem.read8 by rw [m134]] at b135
  have rd135 := rd134
  rw [← show s135.mem.read8 = s134.mem.read8 by rw [m134]] at rd135
  obtain ⟨s136,h136,p135,wr135,r135⟩ := publishByte ha h135 (by decide)
    (destSpan he space (off:=67) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=67) (n:=1) (by decide) (by decide)).wr 8 6 67 rfl
    (by rw [r134 6 (by decide) (by decide),r133 6,r132 6 (by decide) (by decide),r131 6,r130 6 (by decide) (by decide),r129 6,r128 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 67).symm) (v:=readLE m (source a idx+71) 1) (oneLt _ _) x134
  have b136 := snoc b135 (destSpan he space (off:=64) (n:=4) (by decide) (by decide)).fit wr135
  have rd136 := rd135.step (destSpan he space (off:=67) (n:=1) (by decide) (by decide)) wr135
  obtain ⟨s137,h137,p136,x136,r136,m136⟩ := readOne ha h136 (by decide) 8 3 72 (by decide) rfl
    (itemSpan he hi (off:=72) (n:=1) (by decide)).fit (itemSpan he hi (off:=72) (n:=1) (by decide)).rd
    (by rw [r135 3,r134 3 (by decide) (by decide),r133 3,r132 3 (by decide) (by decide),r131 3,r130 3 (by decide) (by decide),r129 3,r128 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 72).symm) (readLE m (source a idx+72) 1) (rd136.read he (itemSpan he hi (off:=72) (n:=1) (by decide)))
  have b137 := b136
  rw [← show s137.mem.read8 = s136.mem.read8 by rw [m136]] at b137
  have rd137 := rd136
  rw [← show s137.mem.read8 = s136.mem.read8 by rw [m136]] at rd137
  obtain ⟨s138,h138,p137,wr137,r137⟩ := publishByte ha h137 (by decide)
    (destSpan he space (off:=68) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=68) (n:=1) (by decide) (by decide)).wr 8 6 68 rfl
    (by rw [r136 6 (by decide) (by decide),r135 6,r134 6 (by decide) (by decide),r133 6,r132 6 (by decide) (by decide),r131 6,r130 6 (by decide) (by decide),r129 6,r128 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 68).symm) (v:=readLE m (source a idx+72) 1) (oneLt _ _) x136
  have b138 := snoc b137 (destSpan he space (off:=64) (n:=5) (by decide) (by decide)).fit wr137
  have rd138 := rd137.step (destSpan he space (off:=68) (n:=1) (by decide) (by decide)) wr137
  obtain ⟨s139,h139,p138,x138,r138,m138⟩ := readOne ha h138 (by decide) 8 3 73 (by decide) rfl
    (itemSpan he hi (off:=73) (n:=1) (by decide)).fit (itemSpan he hi (off:=73) (n:=1) (by decide)).rd
    (by rw [r137 3,r136 3 (by decide) (by decide),r135 3,r134 3 (by decide) (by decide),r133 3,r132 3 (by decide) (by decide),r131 3,r130 3 (by decide) (by decide),r129 3,r128 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 73).symm) (readLE m (source a idx+73) 1) (rd138.read he (itemSpan he hi (off:=73) (n:=1) (by decide)))
  have b139 := b138
  rw [← show s139.mem.read8 = s138.mem.read8 by rw [m138]] at b139
  have rd139 := rd138
  rw [← show s139.mem.read8 = s138.mem.read8 by rw [m138]] at rd139
  obtain ⟨s140,h140,p139,wr139,r139⟩ := publishByte ha h139 (by decide)
    (destSpan he space (off:=69) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=69) (n:=1) (by decide) (by decide)).wr 8 6 69 rfl
    (by rw [r138 6 (by decide) (by decide),r137 6,r136 6 (by decide) (by decide),r135 6,r134 6 (by decide) (by decide),r133 6,r132 6 (by decide) (by decide),r131 6,r130 6 (by decide) (by decide),r129 6,r128 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 69).symm) (v:=readLE m (source a idx+73) 1) (oneLt _ _) x138
  have b140 := snoc b139 (destSpan he space (off:=64) (n:=6) (by decide) (by decide)).fit wr139
  have rd140 := rd139.step (destSpan he space (off:=69) (n:=1) (by decide) (by decide)) wr139
  obtain ⟨s141,h141,p140,x140,r140,m140⟩ := readOne ha h140 (by decide) 8 3 74 (by decide) rfl
    (itemSpan he hi (off:=74) (n:=1) (by decide)).fit (itemSpan he hi (off:=74) (n:=1) (by decide)).rd
    (by rw [r139 3,r138 3 (by decide) (by decide),r137 3,r136 3 (by decide) (by decide),r135 3,r134 3 (by decide) (by decide),r133 3,r132 3 (by decide) (by decide),r131 3,r130 3 (by decide) (by decide),r129 3,r128 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 74).symm) (readLE m (source a idx+74) 1) (rd140.read he (itemSpan he hi (off:=74) (n:=1) (by decide)))
  have b141 := b140
  rw [← show s141.mem.read8 = s140.mem.read8 by rw [m140]] at b141
  have rd141 := rd140
  rw [← show s141.mem.read8 = s140.mem.read8 by rw [m140]] at rd141
  obtain ⟨s142,h142,p141,wr141,r141⟩ := publishByte ha h141 (by decide)
    (destSpan he space (off:=70) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=70) (n:=1) (by decide) (by decide)).wr 8 6 70 rfl
    (by rw [r140 6 (by decide) (by decide),r139 6,r138 6 (by decide) (by decide),r137 6,r136 6 (by decide) (by decide),r135 6,r134 6 (by decide) (by decide),r133 6,r132 6 (by decide) (by decide),r131 6,r130 6 (by decide) (by decide),r129 6,r128 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 70).symm) (v:=readLE m (source a idx+74) 1) (oneLt _ _) x140
  have b142 := snoc b141 (destSpan he space (off:=64) (n:=7) (by decide) (by decide)).fit wr141
  have rd142 := rd141.step (destSpan he space (off:=70) (n:=1) (by decide) (by decide)) wr141
  obtain ⟨s143,h143,p142,x142,r142,m142⟩ := readOne ha h142 (by decide) 8 3 75 (by decide) rfl
    (itemSpan he hi (off:=75) (n:=1) (by decide)).fit (itemSpan he hi (off:=75) (n:=1) (by decide)).rd
    (by rw [r141 3,r140 3 (by decide) (by decide),r139 3,r138 3 (by decide) (by decide),r137 3,r136 3 (by decide) (by decide),r135 3,r134 3 (by decide) (by decide),r133 3,r132 3 (by decide) (by decide),r131 3,r130 3 (by decide) (by decide),r129 3,r128 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 75).symm) (readLE m (source a idx+75) 1) (rd142.read he (itemSpan he hi (off:=75) (n:=1) (by decide)))
  have b143 := b142
  rw [← show s143.mem.read8 = s142.mem.read8 by rw [m142]] at b143
  have rd143 := rd142
  rw [← show s143.mem.read8 = s142.mem.read8 by rw [m142]] at rd143
  obtain ⟨s144,h144,p143,wr143,r143⟩ := publishByte ha h143 (by decide)
    (destSpan he space (off:=71) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=71) (n:=1) (by decide) (by decide)).wr 8 6 71 rfl
    (by rw [r142 6 (by decide) (by decide),r141 6,r140 6 (by decide) (by decide),r139 6,r138 6 (by decide) (by decide),r137 6,r136 6 (by decide) (by decide),r135 6,r134 6 (by decide) (by decide),r133 6,r132 6 (by decide) (by decide),r131 6,r130 6 (by decide) (by decide),r129 6,r128 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 71).symm) (v:=readLE m (source a idx+75) 1) (oneLt _ _) x142
  have b144 := snoc b143 (destSpan he space (off:=64) (n:=8) (by decide) (by decide)).fit wr143
  have rd144 := rd143.step (destSpan he space (off:=71) (n:=1) (by decide) (by decide)) wr143
  exact ⟨_,
    h144,
    (((((((((((((((p128.join p129).join p130).join p131).join p132).join p133).join p134).join p135).join p136).join p137).join p138).join p139).join p140).join p141).join p142).join p143),
    b144,
    (by rw [r143 0, r142 0 (by decide) (by decide), r141 0, r140 0 (by decide) (by decide), r139 0, r138 0 (by decide) (by decide), r137 0, r136 0 (by decide) (by decide), r135 0, r134 0 (by decide) (by decide), r133 0, r132 0 (by decide) (by decide), r131 0, r130 0 (by decide) (by decide), r129 0, r128 0 (by decide) (by decide), g0]),
    (by rw [r143 2, r142 2 (by decide) (by decide), r141 2, r140 2 (by decide) (by decide), r139 2, r138 2 (by decide) (by decide), r137 2, r136 2 (by decide) (by decide), r135 2, r134 2 (by decide) (by decide), r133 2, r132 2 (by decide) (by decide), r131 2, r130 2 (by decide) (by decide), r129 2, r128 2 (by decide) (by decide), g2]),
    (by rw [r143 4, r142 4 (by decide) (by decide), r141 4, r140 4 (by decide) (by decide), r139 4, r138 4 (by decide) (by decide), r137 4, r136 4 (by decide) (by decide), r135 4, r134 4 (by decide) (by decide), r133 4, r132 4 (by decide) (by decide), r131 4, r130 4 (by decide) (by decide), r129 4, r128 4 (by decide) (by decide), g4]),
    (by rw [r143 11, r142 11 (by decide) (by decide), r141 11, r140 11 (by decide) (by decide), r139 11, r138 11 (by decide) (by decide), r137 11, r136 11 (by decide) (by decide), r135 11, r134 11 (by decide) (by decide), r133 11, r132 11 (by decide) (by decide), r131 11, r130 11 (by decide) (by decide), r129 11, r128 11 (by decide) (by decide), g11]),
    (by rw [r143 9, r142 9 (by decide) (by decide), r141 9, r140 9 (by decide) (by decide), r139 9, r138 9 (by decide) (by decide), r137 9, r136 9 (by decide) (by decide), r135 9, r134 9 (by decide) (by decide), r133 9, r132 9 (by decide) (by decide), r131 9, r130 9 (by decide) (by decide), r129 9, r128 9 (by decide) (by decide), g9]),
    (by rw [r143 10, r142 10 (by decide) (by decide), r141 10, r140 10 (by decide) (by decide), r139 10, r138 10 (by decide) (by decide), r137 10, r136 10 (by decide) (by decide), r135 10, r134 10 (by decide) (by decide), r133 10, r132 10 (by decide) (by decide), r131 10, r130 10 (by decide) (by decide), r129 10, r128 10 (by decide) (by decide), g10]),
    (by rw [r143 12, r142 12 (by decide) (by decide), r141 12, r140 12 (by decide) (by decide), r139 12, r138 12 (by decide) (by decide), r137 12, r136 12 (by decide) (by decide), r135 12, r134 12 (by decide) (by decide), r133 12, r132 12 (by decide) (by decide), r131 12, r130 12 (by decide) (by decide), r129 12, r128 12 (by decide) (by decide), g12]),
    (by rw [r143 13, r142 13 (by decide) (by decide), r141 13, r140 13 (by decide) (by decide), r139 13, r138 13 (by decide) (by decide), r137 13, r136 13 (by decide) (by decide), r135 13, r134 13 (by decide) (by decide), r133 13, r132 13 (by decide) (by decide), r131 13, r130 13 (by decide) (by decide), r129 13, r128 13 (by decide) (by decide), g13]),
    (by rw [r143 5, r142 5 (by decide) (by decide), r141 5, r140 5 (by decide) (by decide), r139 5, r138 5 (by decide) (by decide), r137 5, r136 5 (by decide) (by decide), r135 5, r134 5 (by decide) (by decide), r133 5, r132 5 (by decide) (by decide), r131 5, r130 5 (by decide) (by decide), r129 5, r128 5 (by decide) (by decide), g5]),
    (by rw [r143 3, r142 3 (by decide) (by decide), r141 3, r140 3 (by decide) (by decide), r139 3, r138 3 (by decide) (by decide), r137 3, r136 3 (by decide) (by decide), r135 3, r134 3 (by decide) (by decide), r133 3, r132 3 (by decide) (by decide), r131 3, r130 3 (by decide) (by decide), r129 3, r128 3 (by decide) (by decide), g3]),
    (by rw [r143 6, r142 6 (by decide) (by decide), r141 6, r140 6 (by decide) (by decide), r139 6, r138 6 (by decide) (by decide), r137 6, r136 6 (by decide) (by decide), r135 6, r134 6 (by decide) (by decide), r133 6, r132 6 (by decide) (by decide), r131 6, r130 6 (by decide) (by decide), r129 6, r128 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
