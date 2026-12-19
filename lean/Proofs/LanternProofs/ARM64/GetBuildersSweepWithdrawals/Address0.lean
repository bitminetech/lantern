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

def address0Log (e : Env) (a : Args) (idx : Nat) (pos : Nat) : List Event := [
    ev e 89 (rd (source a idx+49) 1),
    ev e 90 (wr (dest a pos+56) 1),
    ev e 91 (rd (source a idx+50) 1),
    ev e 92 (wr (dest a pos+57) 1),
    ev e 93 (rd (source a idx+51) 1),
    ev e 94 (wr (dest a pos+58) 1),
    ev e 95 (rd (source a idx+52) 1),
    ev e 96 (wr (dest a pos+59) 1),
    ev e 97 (rd (source a idx+53) 1),
    ev e 98 (wr (dest a pos+60) 1),
    ev e 99 (rd (source a idx+54) 1),
    ev e 100 (wr (dest a pos+61) 1),
    ev e 101 (rd (source a idx+55) 1),
    ev e 102 (wr (dest a pos+62) 1),
    ev e 103 (rd (source a idx+56) 1),
    ev e 104 (wr (dest a pos+63) 1)]


theorem runAddress0 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.builders) (read : Lantern.Proofs.GetBuildersSweepWithdrawals.Frame m a s.mem.read8)
    (h : Ready e 89 s)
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
    ∃ t, Ready e 105 t ∧
      Segment e s t (address0Log e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read8 t.mem.read8 (dest a pos+56) 8 (readLE m (source a idx+49) 8) ∧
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
  let s89 := s
  have h89 : Ready e 89 s89 := h
  have b89 : s89.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s90,h90,p89,x89,r89,m89⟩ := readOne ha h89 (by decide) 8 3 49 (by decide) rfl
    (itemSpan he hi (off:=49) (n:=1) (by decide)).fit (itemSpan he hi (off:=49) (n:=1) (by decide)).rd
    (by rw [g3];exact (BitVec.ofNat_add (source a idx) 49).symm) (readLE m (source a idx+49) 1) (by rw [b89];exact read.read he (itemSpan he hi (off:=49) (n:=1) (by decide)))
  have b90 : s90.mem.read8 = s.mem.read8 := by rw [m89]
  obtain ⟨s91,h91,p90,wr90,r90⟩ := publishByte ha h90 (by decide)
    (destSpan he space (off:=56) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=56) (n:=1) (by decide) (by decide)).wr 8 6 56 rfl
    (by rw [r89 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 56).symm) (v:=readLE m (source a idx+49) 1) (oneLt _ _) x89
  rw [b90] at wr90
  have b91 := wr90
  have rd91 := read.step (destSpan he space (off:=56) (n:=1) (by decide) (by decide)) wr90
  obtain ⟨s92,h92,p91,x91,r91,m91⟩ := readOne ha h91 (by decide) 8 3 50 (by decide) rfl
    (itemSpan he hi (off:=50) (n:=1) (by decide)).fit (itemSpan he hi (off:=50) (n:=1) (by decide)).rd
    (by rw [r90 3,r89 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 50).symm) (readLE m (source a idx+50) 1) (rd91.read he (itemSpan he hi (off:=50) (n:=1) (by decide)))
  have b92 := b91
  rw [← show s92.mem.read8 = s91.mem.read8 by rw [m91]] at b92
  have rd92 := rd91
  rw [← show s92.mem.read8 = s91.mem.read8 by rw [m91]] at rd92
  obtain ⟨s93,h93,p92,wr92,r92⟩ := publishByte ha h92 (by decide)
    (destSpan he space (off:=57) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=57) (n:=1) (by decide) (by decide)).wr 8 6 57 rfl
    (by rw [r91 6 (by decide) (by decide),r90 6,r89 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 57).symm) (v:=readLE m (source a idx+50) 1) (oneLt _ _) x91
  have b93 := snoc b92 (destSpan he space (off:=56) (n:=2) (by decide) (by decide)).fit wr92
  have rd93 := rd92.step (destSpan he space (off:=57) (n:=1) (by decide) (by decide)) wr92
  obtain ⟨s94,h94,p93,x93,r93,m93⟩ := readOne ha h93 (by decide) 8 3 51 (by decide) rfl
    (itemSpan he hi (off:=51) (n:=1) (by decide)).fit (itemSpan he hi (off:=51) (n:=1) (by decide)).rd
    (by rw [r92 3,r91 3 (by decide) (by decide),r90 3,r89 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 51).symm) (readLE m (source a idx+51) 1) (rd93.read he (itemSpan he hi (off:=51) (n:=1) (by decide)))
  have b94 := b93
  rw [← show s94.mem.read8 = s93.mem.read8 by rw [m93]] at b94
  have rd94 := rd93
  rw [← show s94.mem.read8 = s93.mem.read8 by rw [m93]] at rd94
  obtain ⟨s95,h95,p94,wr94,r94⟩ := publishByte ha h94 (by decide)
    (destSpan he space (off:=58) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=58) (n:=1) (by decide) (by decide)).wr 8 6 58 rfl
    (by rw [r93 6 (by decide) (by decide),r92 6,r91 6 (by decide) (by decide),r90 6,r89 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 58).symm) (v:=readLE m (source a idx+51) 1) (oneLt _ _) x93
  have b95 := snoc b94 (destSpan he space (off:=56) (n:=3) (by decide) (by decide)).fit wr94
  have rd95 := rd94.step (destSpan he space (off:=58) (n:=1) (by decide) (by decide)) wr94
  obtain ⟨s96,h96,p95,x95,r95,m95⟩ := readOne ha h95 (by decide) 8 3 52 (by decide) rfl
    (itemSpan he hi (off:=52) (n:=1) (by decide)).fit (itemSpan he hi (off:=52) (n:=1) (by decide)).rd
    (by rw [r94 3,r93 3 (by decide) (by decide),r92 3,r91 3 (by decide) (by decide),r90 3,r89 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 52).symm) (readLE m (source a idx+52) 1) (rd95.read he (itemSpan he hi (off:=52) (n:=1) (by decide)))
  have b96 := b95
  rw [← show s96.mem.read8 = s95.mem.read8 by rw [m95]] at b96
  have rd96 := rd95
  rw [← show s96.mem.read8 = s95.mem.read8 by rw [m95]] at rd96
  obtain ⟨s97,h97,p96,wr96,r96⟩ := publishByte ha h96 (by decide)
    (destSpan he space (off:=59) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=59) (n:=1) (by decide) (by decide)).wr 8 6 59 rfl
    (by rw [r95 6 (by decide) (by decide),r94 6,r93 6 (by decide) (by decide),r92 6,r91 6 (by decide) (by decide),r90 6,r89 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 59).symm) (v:=readLE m (source a idx+52) 1) (oneLt _ _) x95
  have b97 := snoc b96 (destSpan he space (off:=56) (n:=4) (by decide) (by decide)).fit wr96
  have rd97 := rd96.step (destSpan he space (off:=59) (n:=1) (by decide) (by decide)) wr96
  obtain ⟨s98,h98,p97,x97,r97,m97⟩ := readOne ha h97 (by decide) 8 3 53 (by decide) rfl
    (itemSpan he hi (off:=53) (n:=1) (by decide)).fit (itemSpan he hi (off:=53) (n:=1) (by decide)).rd
    (by rw [r96 3,r95 3 (by decide) (by decide),r94 3,r93 3 (by decide) (by decide),r92 3,r91 3 (by decide) (by decide),r90 3,r89 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 53).symm) (readLE m (source a idx+53) 1) (rd97.read he (itemSpan he hi (off:=53) (n:=1) (by decide)))
  have b98 := b97
  rw [← show s98.mem.read8 = s97.mem.read8 by rw [m97]] at b98
  have rd98 := rd97
  rw [← show s98.mem.read8 = s97.mem.read8 by rw [m97]] at rd98
  obtain ⟨s99,h99,p98,wr98,r98⟩ := publishByte ha h98 (by decide)
    (destSpan he space (off:=60) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=60) (n:=1) (by decide) (by decide)).wr 8 6 60 rfl
    (by rw [r97 6 (by decide) (by decide),r96 6,r95 6 (by decide) (by decide),r94 6,r93 6 (by decide) (by decide),r92 6,r91 6 (by decide) (by decide),r90 6,r89 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 60).symm) (v:=readLE m (source a idx+53) 1) (oneLt _ _) x97
  have b99 := snoc b98 (destSpan he space (off:=56) (n:=5) (by decide) (by decide)).fit wr98
  have rd99 := rd98.step (destSpan he space (off:=60) (n:=1) (by decide) (by decide)) wr98
  obtain ⟨s100,h100,p99,x99,r99,m99⟩ := readOne ha h99 (by decide) 8 3 54 (by decide) rfl
    (itemSpan he hi (off:=54) (n:=1) (by decide)).fit (itemSpan he hi (off:=54) (n:=1) (by decide)).rd
    (by rw [r98 3,r97 3 (by decide) (by decide),r96 3,r95 3 (by decide) (by decide),r94 3,r93 3 (by decide) (by decide),r92 3,r91 3 (by decide) (by decide),r90 3,r89 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 54).symm) (readLE m (source a idx+54) 1) (rd99.read he (itemSpan he hi (off:=54) (n:=1) (by decide)))
  have b100 := b99
  rw [← show s100.mem.read8 = s99.mem.read8 by rw [m99]] at b100
  have rd100 := rd99
  rw [← show s100.mem.read8 = s99.mem.read8 by rw [m99]] at rd100
  obtain ⟨s101,h101,p100,wr100,r100⟩ := publishByte ha h100 (by decide)
    (destSpan he space (off:=61) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=61) (n:=1) (by decide) (by decide)).wr 8 6 61 rfl
    (by rw [r99 6 (by decide) (by decide),r98 6,r97 6 (by decide) (by decide),r96 6,r95 6 (by decide) (by decide),r94 6,r93 6 (by decide) (by decide),r92 6,r91 6 (by decide) (by decide),r90 6,r89 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 61).symm) (v:=readLE m (source a idx+54) 1) (oneLt _ _) x99
  have b101 := snoc b100 (destSpan he space (off:=56) (n:=6) (by decide) (by decide)).fit wr100
  have rd101 := rd100.step (destSpan he space (off:=61) (n:=1) (by decide) (by decide)) wr100
  obtain ⟨s102,h102,p101,x101,r101,m101⟩ := readOne ha h101 (by decide) 8 3 55 (by decide) rfl
    (itemSpan he hi (off:=55) (n:=1) (by decide)).fit (itemSpan he hi (off:=55) (n:=1) (by decide)).rd
    (by rw [r100 3,r99 3 (by decide) (by decide),r98 3,r97 3 (by decide) (by decide),r96 3,r95 3 (by decide) (by decide),r94 3,r93 3 (by decide) (by decide),r92 3,r91 3 (by decide) (by decide),r90 3,r89 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 55).symm) (readLE m (source a idx+55) 1) (rd101.read he (itemSpan he hi (off:=55) (n:=1) (by decide)))
  have b102 := b101
  rw [← show s102.mem.read8 = s101.mem.read8 by rw [m101]] at b102
  have rd102 := rd101
  rw [← show s102.mem.read8 = s101.mem.read8 by rw [m101]] at rd102
  obtain ⟨s103,h103,p102,wr102,r102⟩ := publishByte ha h102 (by decide)
    (destSpan he space (off:=62) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=62) (n:=1) (by decide) (by decide)).wr 8 6 62 rfl
    (by rw [r101 6 (by decide) (by decide),r100 6,r99 6 (by decide) (by decide),r98 6,r97 6 (by decide) (by decide),r96 6,r95 6 (by decide) (by decide),r94 6,r93 6 (by decide) (by decide),r92 6,r91 6 (by decide) (by decide),r90 6,r89 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 62).symm) (v:=readLE m (source a idx+55) 1) (oneLt _ _) x101
  have b103 := snoc b102 (destSpan he space (off:=56) (n:=7) (by decide) (by decide)).fit wr102
  have rd103 := rd102.step (destSpan he space (off:=62) (n:=1) (by decide) (by decide)) wr102
  obtain ⟨s104,h104,p103,x103,r103,m103⟩ := readOne ha h103 (by decide) 8 3 56 (by decide) rfl
    (itemSpan he hi (off:=56) (n:=1) (by decide)).fit (itemSpan he hi (off:=56) (n:=1) (by decide)).rd
    (by rw [r102 3,r101 3 (by decide) (by decide),r100 3,r99 3 (by decide) (by decide),r98 3,r97 3 (by decide) (by decide),r96 3,r95 3 (by decide) (by decide),r94 3,r93 3 (by decide) (by decide),r92 3,r91 3 (by decide) (by decide),r90 3,r89 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 56).symm) (readLE m (source a idx+56) 1) (rd103.read he (itemSpan he hi (off:=56) (n:=1) (by decide)))
  have b104 := b103
  rw [← show s104.mem.read8 = s103.mem.read8 by rw [m103]] at b104
  have rd104 := rd103
  rw [← show s104.mem.read8 = s103.mem.read8 by rw [m103]] at rd104
  obtain ⟨s105,h105,p104,wr104,r104⟩ := publishByte ha h104 (by decide)
    (destSpan he space (off:=63) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=63) (n:=1) (by decide) (by decide)).wr 8 6 63 rfl
    (by rw [r103 6 (by decide) (by decide),r102 6,r101 6 (by decide) (by decide),r100 6,r99 6 (by decide) (by decide),r98 6,r97 6 (by decide) (by decide),r96 6,r95 6 (by decide) (by decide),r94 6,r93 6 (by decide) (by decide),r92 6,r91 6 (by decide) (by decide),r90 6,r89 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 63).symm) (v:=readLE m (source a idx+56) 1) (oneLt _ _) x103
  have b105 := snoc b104 (destSpan he space (off:=56) (n:=8) (by decide) (by decide)).fit wr104
  have rd105 := rd104.step (destSpan he space (off:=63) (n:=1) (by decide) (by decide)) wr104
  exact ⟨_,
    h105,
    (((((((((((((((p89.join p90).join p91).join p92).join p93).join p94).join p95).join p96).join p97).join p98).join p99).join p100).join p101).join p102).join p103).join p104),
    b105,
    (by rw [r104 0, r103 0 (by decide) (by decide), r102 0, r101 0 (by decide) (by decide), r100 0, r99 0 (by decide) (by decide), r98 0, r97 0 (by decide) (by decide), r96 0, r95 0 (by decide) (by decide), r94 0, r93 0 (by decide) (by decide), r92 0, r91 0 (by decide) (by decide), r90 0, r89 0 (by decide) (by decide), g0]),
    (by rw [r104 2, r103 2 (by decide) (by decide), r102 2, r101 2 (by decide) (by decide), r100 2, r99 2 (by decide) (by decide), r98 2, r97 2 (by decide) (by decide), r96 2, r95 2 (by decide) (by decide), r94 2, r93 2 (by decide) (by decide), r92 2, r91 2 (by decide) (by decide), r90 2, r89 2 (by decide) (by decide), g2]),
    (by rw [r104 4, r103 4 (by decide) (by decide), r102 4, r101 4 (by decide) (by decide), r100 4, r99 4 (by decide) (by decide), r98 4, r97 4 (by decide) (by decide), r96 4, r95 4 (by decide) (by decide), r94 4, r93 4 (by decide) (by decide), r92 4, r91 4 (by decide) (by decide), r90 4, r89 4 (by decide) (by decide), g4]),
    (by rw [r104 11, r103 11 (by decide) (by decide), r102 11, r101 11 (by decide) (by decide), r100 11, r99 11 (by decide) (by decide), r98 11, r97 11 (by decide) (by decide), r96 11, r95 11 (by decide) (by decide), r94 11, r93 11 (by decide) (by decide), r92 11, r91 11 (by decide) (by decide), r90 11, r89 11 (by decide) (by decide), g11]),
    (by rw [r104 9, r103 9 (by decide) (by decide), r102 9, r101 9 (by decide) (by decide), r100 9, r99 9 (by decide) (by decide), r98 9, r97 9 (by decide) (by decide), r96 9, r95 9 (by decide) (by decide), r94 9, r93 9 (by decide) (by decide), r92 9, r91 9 (by decide) (by decide), r90 9, r89 9 (by decide) (by decide), g9]),
    (by rw [r104 10, r103 10 (by decide) (by decide), r102 10, r101 10 (by decide) (by decide), r100 10, r99 10 (by decide) (by decide), r98 10, r97 10 (by decide) (by decide), r96 10, r95 10 (by decide) (by decide), r94 10, r93 10 (by decide) (by decide), r92 10, r91 10 (by decide) (by decide), r90 10, r89 10 (by decide) (by decide), g10]),
    (by rw [r104 12, r103 12 (by decide) (by decide), r102 12, r101 12 (by decide) (by decide), r100 12, r99 12 (by decide) (by decide), r98 12, r97 12 (by decide) (by decide), r96 12, r95 12 (by decide) (by decide), r94 12, r93 12 (by decide) (by decide), r92 12, r91 12 (by decide) (by decide), r90 12, r89 12 (by decide) (by decide), g12]),
    (by rw [r104 13, r103 13 (by decide) (by decide), r102 13, r101 13 (by decide) (by decide), r100 13, r99 13 (by decide) (by decide), r98 13, r97 13 (by decide) (by decide), r96 13, r95 13 (by decide) (by decide), r94 13, r93 13 (by decide) (by decide), r92 13, r91 13 (by decide) (by decide), r90 13, r89 13 (by decide) (by decide), g13]),
    (by rw [r104 5, r103 5 (by decide) (by decide), r102 5, r101 5 (by decide) (by decide), r100 5, r99 5 (by decide) (by decide), r98 5, r97 5 (by decide) (by decide), r96 5, r95 5 (by decide) (by decide), r94 5, r93 5 (by decide) (by decide), r92 5, r91 5 (by decide) (by decide), r90 5, r89 5 (by decide) (by decide), g5]),
    (by rw [r104 3, r103 3 (by decide) (by decide), r102 3, r101 3 (by decide) (by decide), r100 3, r99 3 (by decide) (by decide), r98 3, r97 3 (by decide) (by decide), r96 3, r95 3 (by decide) (by decide), r94 3, r93 3 (by decide) (by decide), r92 3, r91 3 (by decide) (by decide), r90 3, r89 3 (by decide) (by decide), g3]),
    (by rw [r104 6, r103 6 (by decide) (by decide), r102 6, r101 6 (by decide) (by decide), r100 6, r99 6 (by decide) (by decide), r98 6, r97 6 (by decide) (by decide), r96 6, r95 6 (by decide) (by decide), r94 6, r93 6 (by decide) (by decide), r92 6, r91 6 (by decide) (by decide), r90 6, r89 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
