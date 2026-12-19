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

def address1Log (e : Env) (a : Args) (idx : Nat) (pos : Nat) : List Event := [
    ev e 105 (rd (source a idx+57) 1),
    ev e 106 (wr (dest a pos+64) 1),
    ev e 107 (rd (source a idx+58) 1),
    ev e 108 (wr (dest a pos+65) 1),
    ev e 109 (rd (source a idx+59) 1),
    ev e 110 (wr (dest a pos+66) 1),
    ev e 111 (rd (source a idx+60) 1),
    ev e 112 (wr (dest a pos+67) 1),
    ev e 113 (rd (source a idx+61) 1),
    ev e 114 (wr (dest a pos+68) 1),
    ev e 115 (rd (source a idx+62) 1),
    ev e 116 (wr (dest a pos+69) 1),
    ev e 117 (rd (source a idx+63) 1),
    ev e 118 (wr (dest a pos+70) 1),
    ev e 119 (rd (source a idx+64) 1),
    ev e 120 (wr (dest a pos+71) 1)]


theorem runAddress1 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.builders) (read : Lantern.Proofs.GetBuildersSweepWithdrawals.Frame m a s.mem.read8)
    (h : Ready e 105 s)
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
    ∃ t, Ready e 121 t ∧
      Segment e s t (address1Log e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read8 t.mem.read8 (dest a pos+64) 8 (readLE m (source a idx+57) 8) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) ∧
      get t 3 = addr (source a idx) ∧
      get t 6 = addr (dest a pos) := by
  let s105 := s
  have h105 : Ready e 105 s105 := h
  have b105 : s105.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s106,h106,p105,x105,r105,m105⟩ := readOne ha h105 (by decide) 8 3 57 (by decide) rfl
    (itemSpan he hi (off:=57) (n:=1) (by decide)).fit (itemSpan he hi (off:=57) (n:=1) (by decide)).rd
    (by rw [g3];exact (BitVec.ofNat_add (source a idx) 57).symm) (readLE m (source a idx+57) 1) (by rw [b105];exact read.read he (itemSpan he hi (off:=57) (n:=1) (by decide)))
  have b106 : s106.mem.read8 = s.mem.read8 := by rw [m105]
  obtain ⟨s107,h107,p106,wr106,r106⟩ := publishByte ha h106 (by decide)
    (destSpan he space (off:=64) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=64) (n:=1) (by decide) (by decide)).wr 8 6 64 rfl
    (by rw [r105 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 64).symm) (v:=readLE m (source a idx+57) 1) (oneLt _ _) x105
  rw [b106] at wr106
  have b107 := wr106
  have rd107 := read.step (destSpan he space (off:=64) (n:=1) (by decide) (by decide)) wr106
  obtain ⟨s108,h108,p107,x107,r107,m107⟩ := readOne ha h107 (by decide) 8 3 58 (by decide) rfl
    (itemSpan he hi (off:=58) (n:=1) (by decide)).fit (itemSpan he hi (off:=58) (n:=1) (by decide)).rd
    (by rw [r106 3,r105 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 58).symm) (readLE m (source a idx+58) 1) (rd107.read he (itemSpan he hi (off:=58) (n:=1) (by decide)))
  have b108 := b107
  rw [← show s108.mem.read8 = s107.mem.read8 by rw [m107]] at b108
  have rd108 := rd107
  rw [← show s108.mem.read8 = s107.mem.read8 by rw [m107]] at rd108
  obtain ⟨s109,h109,p108,wr108,r108⟩ := publishByte ha h108 (by decide)
    (destSpan he space (off:=65) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=65) (n:=1) (by decide) (by decide)).wr 8 6 65 rfl
    (by rw [r107 6 (by decide) (by decide),r106 6,r105 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 65).symm) (v:=readLE m (source a idx+58) 1) (oneLt _ _) x107
  have b109 := snoc b108 (destSpan he space (off:=64) (n:=2) (by decide) (by decide)).fit wr108
  have rd109 := rd108.step (destSpan he space (off:=65) (n:=1) (by decide) (by decide)) wr108
  obtain ⟨s110,h110,p109,x109,r109,m109⟩ := readOne ha h109 (by decide) 8 3 59 (by decide) rfl
    (itemSpan he hi (off:=59) (n:=1) (by decide)).fit (itemSpan he hi (off:=59) (n:=1) (by decide)).rd
    (by rw [r108 3,r107 3 (by decide) (by decide),r106 3,r105 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 59).symm) (readLE m (source a idx+59) 1) (rd109.read he (itemSpan he hi (off:=59) (n:=1) (by decide)))
  have b110 := b109
  rw [← show s110.mem.read8 = s109.mem.read8 by rw [m109]] at b110
  have rd110 := rd109
  rw [← show s110.mem.read8 = s109.mem.read8 by rw [m109]] at rd110
  obtain ⟨s111,h111,p110,wr110,r110⟩ := publishByte ha h110 (by decide)
    (destSpan he space (off:=66) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=66) (n:=1) (by decide) (by decide)).wr 8 6 66 rfl
    (by rw [r109 6 (by decide) (by decide),r108 6,r107 6 (by decide) (by decide),r106 6,r105 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 66).symm) (v:=readLE m (source a idx+59) 1) (oneLt _ _) x109
  have b111 := snoc b110 (destSpan he space (off:=64) (n:=3) (by decide) (by decide)).fit wr110
  have rd111 := rd110.step (destSpan he space (off:=66) (n:=1) (by decide) (by decide)) wr110
  obtain ⟨s112,h112,p111,x111,r111,m111⟩ := readOne ha h111 (by decide) 8 3 60 (by decide) rfl
    (itemSpan he hi (off:=60) (n:=1) (by decide)).fit (itemSpan he hi (off:=60) (n:=1) (by decide)).rd
    (by rw [r110 3,r109 3 (by decide) (by decide),r108 3,r107 3 (by decide) (by decide),r106 3,r105 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 60).symm) (readLE m (source a idx+60) 1) (rd111.read he (itemSpan he hi (off:=60) (n:=1) (by decide)))
  have b112 := b111
  rw [← show s112.mem.read8 = s111.mem.read8 by rw [m111]] at b112
  have rd112 := rd111
  rw [← show s112.mem.read8 = s111.mem.read8 by rw [m111]] at rd112
  obtain ⟨s113,h113,p112,wr112,r112⟩ := publishByte ha h112 (by decide)
    (destSpan he space (off:=67) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=67) (n:=1) (by decide) (by decide)).wr 8 6 67 rfl
    (by rw [r111 6 (by decide) (by decide),r110 6,r109 6 (by decide) (by decide),r108 6,r107 6 (by decide) (by decide),r106 6,r105 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 67).symm) (v:=readLE m (source a idx+60) 1) (oneLt _ _) x111
  have b113 := snoc b112 (destSpan he space (off:=64) (n:=4) (by decide) (by decide)).fit wr112
  have rd113 := rd112.step (destSpan he space (off:=67) (n:=1) (by decide) (by decide)) wr112
  obtain ⟨s114,h114,p113,x113,r113,m113⟩ := readOne ha h113 (by decide) 8 3 61 (by decide) rfl
    (itemSpan he hi (off:=61) (n:=1) (by decide)).fit (itemSpan he hi (off:=61) (n:=1) (by decide)).rd
    (by rw [r112 3,r111 3 (by decide) (by decide),r110 3,r109 3 (by decide) (by decide),r108 3,r107 3 (by decide) (by decide),r106 3,r105 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 61).symm) (readLE m (source a idx+61) 1) (rd113.read he (itemSpan he hi (off:=61) (n:=1) (by decide)))
  have b114 := b113
  rw [← show s114.mem.read8 = s113.mem.read8 by rw [m113]] at b114
  have rd114 := rd113
  rw [← show s114.mem.read8 = s113.mem.read8 by rw [m113]] at rd114
  obtain ⟨s115,h115,p114,wr114,r114⟩ := publishByte ha h114 (by decide)
    (destSpan he space (off:=68) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=68) (n:=1) (by decide) (by decide)).wr 8 6 68 rfl
    (by rw [r113 6 (by decide) (by decide),r112 6,r111 6 (by decide) (by decide),r110 6,r109 6 (by decide) (by decide),r108 6,r107 6 (by decide) (by decide),r106 6,r105 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 68).symm) (v:=readLE m (source a idx+61) 1) (oneLt _ _) x113
  have b115 := snoc b114 (destSpan he space (off:=64) (n:=5) (by decide) (by decide)).fit wr114
  have rd115 := rd114.step (destSpan he space (off:=68) (n:=1) (by decide) (by decide)) wr114
  obtain ⟨s116,h116,p115,x115,r115,m115⟩ := readOne ha h115 (by decide) 8 3 62 (by decide) rfl
    (itemSpan he hi (off:=62) (n:=1) (by decide)).fit (itemSpan he hi (off:=62) (n:=1) (by decide)).rd
    (by rw [r114 3,r113 3 (by decide) (by decide),r112 3,r111 3 (by decide) (by decide),r110 3,r109 3 (by decide) (by decide),r108 3,r107 3 (by decide) (by decide),r106 3,r105 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 62).symm) (readLE m (source a idx+62) 1) (rd115.read he (itemSpan he hi (off:=62) (n:=1) (by decide)))
  have b116 := b115
  rw [← show s116.mem.read8 = s115.mem.read8 by rw [m115]] at b116
  have rd116 := rd115
  rw [← show s116.mem.read8 = s115.mem.read8 by rw [m115]] at rd116
  obtain ⟨s117,h117,p116,wr116,r116⟩ := publishByte ha h116 (by decide)
    (destSpan he space (off:=69) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=69) (n:=1) (by decide) (by decide)).wr 8 6 69 rfl
    (by rw [r115 6 (by decide) (by decide),r114 6,r113 6 (by decide) (by decide),r112 6,r111 6 (by decide) (by decide),r110 6,r109 6 (by decide) (by decide),r108 6,r107 6 (by decide) (by decide),r106 6,r105 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 69).symm) (v:=readLE m (source a idx+62) 1) (oneLt _ _) x115
  have b117 := snoc b116 (destSpan he space (off:=64) (n:=6) (by decide) (by decide)).fit wr116
  have rd117 := rd116.step (destSpan he space (off:=69) (n:=1) (by decide) (by decide)) wr116
  obtain ⟨s118,h118,p117,x117,r117,m117⟩ := readOne ha h117 (by decide) 8 3 63 (by decide) rfl
    (itemSpan he hi (off:=63) (n:=1) (by decide)).fit (itemSpan he hi (off:=63) (n:=1) (by decide)).rd
    (by rw [r116 3,r115 3 (by decide) (by decide),r114 3,r113 3 (by decide) (by decide),r112 3,r111 3 (by decide) (by decide),r110 3,r109 3 (by decide) (by decide),r108 3,r107 3 (by decide) (by decide),r106 3,r105 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 63).symm) (readLE m (source a idx+63) 1) (rd117.read he (itemSpan he hi (off:=63) (n:=1) (by decide)))
  have b118 := b117
  rw [← show s118.mem.read8 = s117.mem.read8 by rw [m117]] at b118
  have rd118 := rd117
  rw [← show s118.mem.read8 = s117.mem.read8 by rw [m117]] at rd118
  obtain ⟨s119,h119,p118,wr118,r118⟩ := publishByte ha h118 (by decide)
    (destSpan he space (off:=70) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=70) (n:=1) (by decide) (by decide)).wr 8 6 70 rfl
    (by rw [r117 6 (by decide) (by decide),r116 6,r115 6 (by decide) (by decide),r114 6,r113 6 (by decide) (by decide),r112 6,r111 6 (by decide) (by decide),r110 6,r109 6 (by decide) (by decide),r108 6,r107 6 (by decide) (by decide),r106 6,r105 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 70).symm) (v:=readLE m (source a idx+63) 1) (oneLt _ _) x117
  have b119 := snoc b118 (destSpan he space (off:=64) (n:=7) (by decide) (by decide)).fit wr118
  have rd119 := rd118.step (destSpan he space (off:=70) (n:=1) (by decide) (by decide)) wr118
  obtain ⟨s120,h120,p119,x119,r119,m119⟩ := readOne ha h119 (by decide) 8 3 64 (by decide) rfl
    (itemSpan he hi (off:=64) (n:=1) (by decide)).fit (itemSpan he hi (off:=64) (n:=1) (by decide)).rd
    (by rw [r118 3,r117 3 (by decide) (by decide),r116 3,r115 3 (by decide) (by decide),r114 3,r113 3 (by decide) (by decide),r112 3,r111 3 (by decide) (by decide),r110 3,r109 3 (by decide) (by decide),r108 3,r107 3 (by decide) (by decide),r106 3,r105 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 64).symm) (readLE m (source a idx+64) 1) (rd119.read he (itemSpan he hi (off:=64) (n:=1) (by decide)))
  have b120 := b119
  rw [← show s120.mem.read8 = s119.mem.read8 by rw [m119]] at b120
  have rd120 := rd119
  rw [← show s120.mem.read8 = s119.mem.read8 by rw [m119]] at rd120
  obtain ⟨s121,h121,p120,wr120,r120⟩ := publishByte ha h120 (by decide)
    (destSpan he space (off:=71) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=71) (n:=1) (by decide) (by decide)).wr 8 6 71 rfl
    (by rw [r119 6 (by decide) (by decide),r118 6,r117 6 (by decide) (by decide),r116 6,r115 6 (by decide) (by decide),r114 6,r113 6 (by decide) (by decide),r112 6,r111 6 (by decide) (by decide),r110 6,r109 6 (by decide) (by decide),r108 6,r107 6 (by decide) (by decide),r106 6,r105 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 71).symm) (v:=readLE m (source a idx+64) 1) (oneLt _ _) x119
  have b121 := snoc b120 (destSpan he space (off:=64) (n:=8) (by decide) (by decide)).fit wr120
  have rd121 := rd120.step (destSpan he space (off:=71) (n:=1) (by decide) (by decide)) wr120
  exact ⟨_,
    h121,
    (((((((((((((((p105.join p106).join p107).join p108).join p109).join p110).join p111).join p112).join p113).join p114).join p115).join p116).join p117).join p118).join p119).join p120),
    b121,
    (by rw [r120 0, r119 0 (by decide) (by decide), r118 0, r117 0 (by decide) (by decide), r116 0, r115 0 (by decide) (by decide), r114 0, r113 0 (by decide) (by decide), r112 0, r111 0 (by decide) (by decide), r110 0, r109 0 (by decide) (by decide), r108 0, r107 0 (by decide) (by decide), r106 0, r105 0 (by decide) (by decide), g0]),
    (by rw [r120 2, r119 2 (by decide) (by decide), r118 2, r117 2 (by decide) (by decide), r116 2, r115 2 (by decide) (by decide), r114 2, r113 2 (by decide) (by decide), r112 2, r111 2 (by decide) (by decide), r110 2, r109 2 (by decide) (by decide), r108 2, r107 2 (by decide) (by decide), r106 2, r105 2 (by decide) (by decide), g2]),
    (by rw [r120 4, r119 4 (by decide) (by decide), r118 4, r117 4 (by decide) (by decide), r116 4, r115 4 (by decide) (by decide), r114 4, r113 4 (by decide) (by decide), r112 4, r111 4 (by decide) (by decide), r110 4, r109 4 (by decide) (by decide), r108 4, r107 4 (by decide) (by decide), r106 4, r105 4 (by decide) (by decide), g4]),
    (by rw [r120 11, r119 11 (by decide) (by decide), r118 11, r117 11 (by decide) (by decide), r116 11, r115 11 (by decide) (by decide), r114 11, r113 11 (by decide) (by decide), r112 11, r111 11 (by decide) (by decide), r110 11, r109 11 (by decide) (by decide), r108 11, r107 11 (by decide) (by decide), r106 11, r105 11 (by decide) (by decide), g11]),
    (by rw [r120 9, r119 9 (by decide) (by decide), r118 9, r117 9 (by decide) (by decide), r116 9, r115 9 (by decide) (by decide), r114 9, r113 9 (by decide) (by decide), r112 9, r111 9 (by decide) (by decide), r110 9, r109 9 (by decide) (by decide), r108 9, r107 9 (by decide) (by decide), r106 9, r105 9 (by decide) (by decide), g9]),
    (by rw [r120 10, r119 10 (by decide) (by decide), r118 10, r117 10 (by decide) (by decide), r116 10, r115 10 (by decide) (by decide), r114 10, r113 10 (by decide) (by decide), r112 10, r111 10 (by decide) (by decide), r110 10, r109 10 (by decide) (by decide), r108 10, r107 10 (by decide) (by decide), r106 10, r105 10 (by decide) (by decide), g10]),
    (by rw [r120 12, r119 12 (by decide) (by decide), r118 12, r117 12 (by decide) (by decide), r116 12, r115 12 (by decide) (by decide), r114 12, r113 12 (by decide) (by decide), r112 12, r111 12 (by decide) (by decide), r110 12, r109 12 (by decide) (by decide), r108 12, r107 12 (by decide) (by decide), r106 12, r105 12 (by decide) (by decide), g12]),
    (by rw [r120 13, r119 13 (by decide) (by decide), r118 13, r117 13 (by decide) (by decide), r116 13, r115 13 (by decide) (by decide), r114 13, r113 13 (by decide) (by decide), r112 13, r111 13 (by decide) (by decide), r110 13, r109 13 (by decide) (by decide), r108 13, r107 13 (by decide) (by decide), r106 13, r105 13 (by decide) (by decide), g13]),
    (by rw [r120 5, r119 5 (by decide) (by decide), r118 5, r117 5 (by decide) (by decide), r116 5, r115 5 (by decide) (by decide), r114 5, r113 5 (by decide) (by decide), r112 5, r111 5 (by decide) (by decide), r110 5, r109 5 (by decide) (by decide), r108 5, r107 5 (by decide) (by decide), r106 5, r105 5 (by decide) (by decide), g5]),
    (by rw [r120 3, r119 3 (by decide) (by decide), r118 3, r117 3 (by decide) (by decide), r116 3, r115 3 (by decide) (by decide), r114 3, r113 3 (by decide) (by decide), r112 3, r111 3 (by decide) (by decide), r110 3, r109 3 (by decide) (by decide), r108 3, r107 3 (by decide) (by decide), r106 3, r105 3 (by decide) (by decide), g3]),
    (by rw [r120 6, r119 6 (by decide) (by decide), r118 6, r117 6 (by decide) (by decide), r116 6, r115 6 (by decide) (by decide), r114 6, r113 6 (by decide) (by decide), r112 6, r111 6 (by decide) (by decide), r110 6, r109 6 (by decide) (by decide), r108 6, r107 6 (by decide) (by decide), r106 6, r105 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
