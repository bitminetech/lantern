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

def address0Log (e : Env) (a : Args) (idx : Nat) (pos : Nat) : List Event := [
    ev e 112 (rd (source a idx+60) 1),
    ev e 113 (wr (dest a pos+56) 1),
    ev e 114 (rd (source a idx+61) 1),
    ev e 115 (wr (dest a pos+57) 1),
    ev e 116 (rd (source a idx+62) 1),
    ev e 117 (wr (dest a pos+58) 1),
    ev e 118 (rd (source a idx+63) 1),
    ev e 119 (wr (dest a pos+59) 1),
    ev e 120 (rd (source a idx+64) 1),
    ev e 121 (wr (dest a pos+60) 1),
    ev e 122 (rd (source a idx+65) 1),
    ev e 123 (wr (dest a pos+61) 1),
    ev e 124 (rd (source a idx+66) 1),
    ev e 125 (wr (dest a pos+62) 1),
    ev e 126 (rd (source a idx+67) 1),
    ev e 127 (wr (dest a pos+63) 1)]


theorem runAddress0 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.validators) (read : Lantern.Proofs.GetPendingPartialWithdrawals.Frame m a s.mem.read8)
    (h : Ready e 112 s)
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
    ∃ t, Ready e 128 t ∧
      Segment e s t (address0Log e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read8 t.mem.read8 (dest a pos+56) 8 (readLE m (source a idx+60) 8) ∧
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
  let s112 := s
  have h112 : Ready e 112 s112 := h
  have b112 : s112.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s113,h113,p112,x112,r112,m112⟩ := readOne ha h112 (by decide) 8 3 60 (by decide) rfl
    (itemSpan he hi (off:=60) (n:=1) (by decide)).fit (itemSpan he hi (off:=60) (n:=1) (by decide)).rd
    (by rw [g3];exact (BitVec.ofNat_add (source a idx) 60).symm) (readLE m (source a idx+60) 1) (by rw [b112];exact read.read he (itemSpan he hi (off:=60) (n:=1) (by decide)))
  have b113 : s113.mem.read8 = s.mem.read8 := by rw [m112]
  obtain ⟨s114,h114,p113,wr113,r113⟩ := publishByte ha h113 (by decide)
    (destSpan he space (off:=56) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=56) (n:=1) (by decide) (by decide)).wr 8 6 56 rfl
    (by rw [r112 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 56).symm) (v:=readLE m (source a idx+60) 1) (oneLt _ _) x112
  rw [b113] at wr113
  have b114 := wr113
  have rd114 := read.step (destSpan he space (off:=56) (n:=1) (by decide) (by decide)) wr113
  obtain ⟨s115,h115,p114,x114,r114,m114⟩ := readOne ha h114 (by decide) 8 3 61 (by decide) rfl
    (itemSpan he hi (off:=61) (n:=1) (by decide)).fit (itemSpan he hi (off:=61) (n:=1) (by decide)).rd
    (by rw [r113 3,r112 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 61).symm) (readLE m (source a idx+61) 1) (rd114.read he (itemSpan he hi (off:=61) (n:=1) (by decide)))
  have b115 := b114
  rw [← show s115.mem.read8 = s114.mem.read8 by rw [m114]] at b115
  have rd115 := rd114
  rw [← show s115.mem.read8 = s114.mem.read8 by rw [m114]] at rd115
  obtain ⟨s116,h116,p115,wr115,r115⟩ := publishByte ha h115 (by decide)
    (destSpan he space (off:=57) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=57) (n:=1) (by decide) (by decide)).wr 8 6 57 rfl
    (by rw [r114 6 (by decide) (by decide),r113 6,r112 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 57).symm) (v:=readLE m (source a idx+61) 1) (oneLt _ _) x114
  have b116 := snoc b115 (destSpan he space (off:=56) (n:=2) (by decide) (by decide)).fit wr115
  have rd116 := rd115.step (destSpan he space (off:=57) (n:=1) (by decide) (by decide)) wr115
  obtain ⟨s117,h117,p116,x116,r116,m116⟩ := readOne ha h116 (by decide) 8 3 62 (by decide) rfl
    (itemSpan he hi (off:=62) (n:=1) (by decide)).fit (itemSpan he hi (off:=62) (n:=1) (by decide)).rd
    (by rw [r115 3,r114 3 (by decide) (by decide),r113 3,r112 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 62).symm) (readLE m (source a idx+62) 1) (rd116.read he (itemSpan he hi (off:=62) (n:=1) (by decide)))
  have b117 := b116
  rw [← show s117.mem.read8 = s116.mem.read8 by rw [m116]] at b117
  have rd117 := rd116
  rw [← show s117.mem.read8 = s116.mem.read8 by rw [m116]] at rd117
  obtain ⟨s118,h118,p117,wr117,r117⟩ := publishByte ha h117 (by decide)
    (destSpan he space (off:=58) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=58) (n:=1) (by decide) (by decide)).wr 8 6 58 rfl
    (by rw [r116 6 (by decide) (by decide),r115 6,r114 6 (by decide) (by decide),r113 6,r112 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 58).symm) (v:=readLE m (source a idx+62) 1) (oneLt _ _) x116
  have b118 := snoc b117 (destSpan he space (off:=56) (n:=3) (by decide) (by decide)).fit wr117
  have rd118 := rd117.step (destSpan he space (off:=58) (n:=1) (by decide) (by decide)) wr117
  obtain ⟨s119,h119,p118,x118,r118,m118⟩ := readOne ha h118 (by decide) 8 3 63 (by decide) rfl
    (itemSpan he hi (off:=63) (n:=1) (by decide)).fit (itemSpan he hi (off:=63) (n:=1) (by decide)).rd
    (by rw [r117 3,r116 3 (by decide) (by decide),r115 3,r114 3 (by decide) (by decide),r113 3,r112 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 63).symm) (readLE m (source a idx+63) 1) (rd118.read he (itemSpan he hi (off:=63) (n:=1) (by decide)))
  have b119 := b118
  rw [← show s119.mem.read8 = s118.mem.read8 by rw [m118]] at b119
  have rd119 := rd118
  rw [← show s119.mem.read8 = s118.mem.read8 by rw [m118]] at rd119
  obtain ⟨s120,h120,p119,wr119,r119⟩ := publishByte ha h119 (by decide)
    (destSpan he space (off:=59) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=59) (n:=1) (by decide) (by decide)).wr 8 6 59 rfl
    (by rw [r118 6 (by decide) (by decide),r117 6,r116 6 (by decide) (by decide),r115 6,r114 6 (by decide) (by decide),r113 6,r112 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 59).symm) (v:=readLE m (source a idx+63) 1) (oneLt _ _) x118
  have b120 := snoc b119 (destSpan he space (off:=56) (n:=4) (by decide) (by decide)).fit wr119
  have rd120 := rd119.step (destSpan he space (off:=59) (n:=1) (by decide) (by decide)) wr119
  obtain ⟨s121,h121,p120,x120,r120,m120⟩ := readOne ha h120 (by decide) 8 3 64 (by decide) rfl
    (itemSpan he hi (off:=64) (n:=1) (by decide)).fit (itemSpan he hi (off:=64) (n:=1) (by decide)).rd
    (by rw [r119 3,r118 3 (by decide) (by decide),r117 3,r116 3 (by decide) (by decide),r115 3,r114 3 (by decide) (by decide),r113 3,r112 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 64).symm) (readLE m (source a idx+64) 1) (rd120.read he (itemSpan he hi (off:=64) (n:=1) (by decide)))
  have b121 := b120
  rw [← show s121.mem.read8 = s120.mem.read8 by rw [m120]] at b121
  have rd121 := rd120
  rw [← show s121.mem.read8 = s120.mem.read8 by rw [m120]] at rd121
  obtain ⟨s122,h122,p121,wr121,r121⟩ := publishByte ha h121 (by decide)
    (destSpan he space (off:=60) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=60) (n:=1) (by decide) (by decide)).wr 8 6 60 rfl
    (by rw [r120 6 (by decide) (by decide),r119 6,r118 6 (by decide) (by decide),r117 6,r116 6 (by decide) (by decide),r115 6,r114 6 (by decide) (by decide),r113 6,r112 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 60).symm) (v:=readLE m (source a idx+64) 1) (oneLt _ _) x120
  have b122 := snoc b121 (destSpan he space (off:=56) (n:=5) (by decide) (by decide)).fit wr121
  have rd122 := rd121.step (destSpan he space (off:=60) (n:=1) (by decide) (by decide)) wr121
  obtain ⟨s123,h123,p122,x122,r122,m122⟩ := readOne ha h122 (by decide) 8 3 65 (by decide) rfl
    (itemSpan he hi (off:=65) (n:=1) (by decide)).fit (itemSpan he hi (off:=65) (n:=1) (by decide)).rd
    (by rw [r121 3,r120 3 (by decide) (by decide),r119 3,r118 3 (by decide) (by decide),r117 3,r116 3 (by decide) (by decide),r115 3,r114 3 (by decide) (by decide),r113 3,r112 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 65).symm) (readLE m (source a idx+65) 1) (rd122.read he (itemSpan he hi (off:=65) (n:=1) (by decide)))
  have b123 := b122
  rw [← show s123.mem.read8 = s122.mem.read8 by rw [m122]] at b123
  have rd123 := rd122
  rw [← show s123.mem.read8 = s122.mem.read8 by rw [m122]] at rd123
  obtain ⟨s124,h124,p123,wr123,r123⟩ := publishByte ha h123 (by decide)
    (destSpan he space (off:=61) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=61) (n:=1) (by decide) (by decide)).wr 8 6 61 rfl
    (by rw [r122 6 (by decide) (by decide),r121 6,r120 6 (by decide) (by decide),r119 6,r118 6 (by decide) (by decide),r117 6,r116 6 (by decide) (by decide),r115 6,r114 6 (by decide) (by decide),r113 6,r112 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 61).symm) (v:=readLE m (source a idx+65) 1) (oneLt _ _) x122
  have b124 := snoc b123 (destSpan he space (off:=56) (n:=6) (by decide) (by decide)).fit wr123
  have rd124 := rd123.step (destSpan he space (off:=61) (n:=1) (by decide) (by decide)) wr123
  obtain ⟨s125,h125,p124,x124,r124,m124⟩ := readOne ha h124 (by decide) 8 3 66 (by decide) rfl
    (itemSpan he hi (off:=66) (n:=1) (by decide)).fit (itemSpan he hi (off:=66) (n:=1) (by decide)).rd
    (by rw [r123 3,r122 3 (by decide) (by decide),r121 3,r120 3 (by decide) (by decide),r119 3,r118 3 (by decide) (by decide),r117 3,r116 3 (by decide) (by decide),r115 3,r114 3 (by decide) (by decide),r113 3,r112 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 66).symm) (readLE m (source a idx+66) 1) (rd124.read he (itemSpan he hi (off:=66) (n:=1) (by decide)))
  have b125 := b124
  rw [← show s125.mem.read8 = s124.mem.read8 by rw [m124]] at b125
  have rd125 := rd124
  rw [← show s125.mem.read8 = s124.mem.read8 by rw [m124]] at rd125
  obtain ⟨s126,h126,p125,wr125,r125⟩ := publishByte ha h125 (by decide)
    (destSpan he space (off:=62) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=62) (n:=1) (by decide) (by decide)).wr 8 6 62 rfl
    (by rw [r124 6 (by decide) (by decide),r123 6,r122 6 (by decide) (by decide),r121 6,r120 6 (by decide) (by decide),r119 6,r118 6 (by decide) (by decide),r117 6,r116 6 (by decide) (by decide),r115 6,r114 6 (by decide) (by decide),r113 6,r112 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 62).symm) (v:=readLE m (source a idx+66) 1) (oneLt _ _) x124
  have b126 := snoc b125 (destSpan he space (off:=56) (n:=7) (by decide) (by decide)).fit wr125
  have rd126 := rd125.step (destSpan he space (off:=62) (n:=1) (by decide) (by decide)) wr125
  obtain ⟨s127,h127,p126,x126,r126,m126⟩ := readOne ha h126 (by decide) 8 3 67 (by decide) rfl
    (itemSpan he hi (off:=67) (n:=1) (by decide)).fit (itemSpan he hi (off:=67) (n:=1) (by decide)).rd
    (by rw [r125 3,r124 3 (by decide) (by decide),r123 3,r122 3 (by decide) (by decide),r121 3,r120 3 (by decide) (by decide),r119 3,r118 3 (by decide) (by decide),r117 3,r116 3 (by decide) (by decide),r115 3,r114 3 (by decide) (by decide),r113 3,r112 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 67).symm) (readLE m (source a idx+67) 1) (rd126.read he (itemSpan he hi (off:=67) (n:=1) (by decide)))
  have b127 := b126
  rw [← show s127.mem.read8 = s126.mem.read8 by rw [m126]] at b127
  have rd127 := rd126
  rw [← show s127.mem.read8 = s126.mem.read8 by rw [m126]] at rd127
  obtain ⟨s128,h128,p127,wr127,r127⟩ := publishByte ha h127 (by decide)
    (destSpan he space (off:=63) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=63) (n:=1) (by decide) (by decide)).wr 8 6 63 rfl
    (by rw [r126 6 (by decide) (by decide),r125 6,r124 6 (by decide) (by decide),r123 6,r122 6 (by decide) (by decide),r121 6,r120 6 (by decide) (by decide),r119 6,r118 6 (by decide) (by decide),r117 6,r116 6 (by decide) (by decide),r115 6,r114 6 (by decide) (by decide),r113 6,r112 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 63).symm) (v:=readLE m (source a idx+67) 1) (oneLt _ _) x126
  have b128 := snoc b127 (destSpan he space (off:=56) (n:=8) (by decide) (by decide)).fit wr127
  have rd128 := rd127.step (destSpan he space (off:=63) (n:=1) (by decide) (by decide)) wr127
  exact ⟨_,
    h128,
    (((((((((((((((p112.join p113).join p114).join p115).join p116).join p117).join p118).join p119).join p120).join p121).join p122).join p123).join p124).join p125).join p126).join p127),
    b128,
    (by rw [r127 0, r126 0 (by decide) (by decide), r125 0, r124 0 (by decide) (by decide), r123 0, r122 0 (by decide) (by decide), r121 0, r120 0 (by decide) (by decide), r119 0, r118 0 (by decide) (by decide), r117 0, r116 0 (by decide) (by decide), r115 0, r114 0 (by decide) (by decide), r113 0, r112 0 (by decide) (by decide), g0]),
    (by rw [r127 2, r126 2 (by decide) (by decide), r125 2, r124 2 (by decide) (by decide), r123 2, r122 2 (by decide) (by decide), r121 2, r120 2 (by decide) (by decide), r119 2, r118 2 (by decide) (by decide), r117 2, r116 2 (by decide) (by decide), r115 2, r114 2 (by decide) (by decide), r113 2, r112 2 (by decide) (by decide), g2]),
    (by rw [r127 4, r126 4 (by decide) (by decide), r125 4, r124 4 (by decide) (by decide), r123 4, r122 4 (by decide) (by decide), r121 4, r120 4 (by decide) (by decide), r119 4, r118 4 (by decide) (by decide), r117 4, r116 4 (by decide) (by decide), r115 4, r114 4 (by decide) (by decide), r113 4, r112 4 (by decide) (by decide), g4]),
    (by rw [r127 11, r126 11 (by decide) (by decide), r125 11, r124 11 (by decide) (by decide), r123 11, r122 11 (by decide) (by decide), r121 11, r120 11 (by decide) (by decide), r119 11, r118 11 (by decide) (by decide), r117 11, r116 11 (by decide) (by decide), r115 11, r114 11 (by decide) (by decide), r113 11, r112 11 (by decide) (by decide), g11]),
    (by rw [r127 9, r126 9 (by decide) (by decide), r125 9, r124 9 (by decide) (by decide), r123 9, r122 9 (by decide) (by decide), r121 9, r120 9 (by decide) (by decide), r119 9, r118 9 (by decide) (by decide), r117 9, r116 9 (by decide) (by decide), r115 9, r114 9 (by decide) (by decide), r113 9, r112 9 (by decide) (by decide), g9]),
    (by rw [r127 10, r126 10 (by decide) (by decide), r125 10, r124 10 (by decide) (by decide), r123 10, r122 10 (by decide) (by decide), r121 10, r120 10 (by decide) (by decide), r119 10, r118 10 (by decide) (by decide), r117 10, r116 10 (by decide) (by decide), r115 10, r114 10 (by decide) (by decide), r113 10, r112 10 (by decide) (by decide), g10]),
    (by rw [r127 12, r126 12 (by decide) (by decide), r125 12, r124 12 (by decide) (by decide), r123 12, r122 12 (by decide) (by decide), r121 12, r120 12 (by decide) (by decide), r119 12, r118 12 (by decide) (by decide), r117 12, r116 12 (by decide) (by decide), r115 12, r114 12 (by decide) (by decide), r113 12, r112 12 (by decide) (by decide), g12]),
    (by rw [r127 13, r126 13 (by decide) (by decide), r125 13, r124 13 (by decide) (by decide), r123 13, r122 13 (by decide) (by decide), r121 13, r120 13 (by decide) (by decide), r119 13, r118 13 (by decide) (by decide), r117 13, r116 13 (by decide) (by decide), r115 13, r114 13 (by decide) (by decide), r113 13, r112 13 (by decide) (by decide), g13]),
    (by rw [r127 5, r126 5 (by decide) (by decide), r125 5, r124 5 (by decide) (by decide), r123 5, r122 5 (by decide) (by decide), r121 5, r120 5 (by decide) (by decide), r119 5, r118 5 (by decide) (by decide), r117 5, r116 5 (by decide) (by decide), r115 5, r114 5 (by decide) (by decide), r113 5, r112 5 (by decide) (by decide), g5]),
    (by rw [r127 3, r126 3 (by decide) (by decide), r125 3, r124 3 (by decide) (by decide), r123 3, r122 3 (by decide) (by decide), r121 3, r120 3 (by decide) (by decide), r119 3, r118 3 (by decide) (by decide), r117 3, r116 3 (by decide) (by decide), r115 3, r114 3 (by decide) (by decide), r113 3, r112 3 (by decide) (by decide), g3]),
    (by rw [r127 6, r126 6 (by decide) (by decide), r125 6, r124 6 (by decide) (by decide), r123 6, r122 6 (by decide) (by decide), r121 6, r120 6 (by decide) (by decide), r119 6, r118 6 (by decide) (by decide), r117 6, r116 6 (by decide) (by decide), r115 6, r114 6 (by decide) (by decide), r113 6, r112 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
