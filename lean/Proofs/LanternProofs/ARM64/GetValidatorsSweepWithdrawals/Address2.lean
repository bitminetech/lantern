import LanternProofs.ValidatorSweepMatching
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.GetValidatorsSweepWithdrawals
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

def address2Log (e : Env) (a : Args) (idx : Nat) (pos : Nat) : List Event := [
    ev e 146 (rd (source a idx+76) 1),
    ev e 147 (wr (dest a pos+72) 1),
    ev e 148 (rd (source a idx+77) 1),
    ev e 149 (wr (dest a pos+73) 1),
    ev e 150 (rd (source a idx+78) 1),
    ev e 151 (wr (dest a pos+74) 1),
    ev e 152 (rd (source a idx+79) 1),
    ev e 153 (wr (dest a pos+75) 1)]


theorem runAddress2 (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (hi : idx < a.validators) (read : Lantern.Proofs.GetValidatorsSweepWithdrawals.Frame m a s.mem.read8)
    (h : Ready e 146 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g3 : get s 3 = addr (source a idx))
    (g6 : get s 6 = addr (dest a pos)) :
    ∃ t, Ready e 154 t ∧
      Segment e s t (address2Log e a idx pos) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem.read8 t.mem.read8 (dest a pos+72) 4 (readLE m (source a idx+76) 4) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) := by
  let s146 := s
  have h146 : Ready e 146 s146 := h
  have b146 : s146.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s147,h147,p146,x146,r146,m146⟩ := readOne ha h146 (by decide) 8 3 76 (by decide) rfl
    (itemSpan he hi (off:=76) (n:=1) (by decide)).fit (itemSpan he hi (off:=76) (n:=1) (by decide)).rd
    (by rw [g3];exact (BitVec.ofNat_add (source a idx) 76).symm) (readLE m (source a idx+76) 1) (by rw [b146];exact read.read he (itemSpan he hi (off:=76) (n:=1) (by decide)))
  have b147 : s147.mem.read8 = s.mem.read8 := by rw [m146]
  obtain ⟨s148,h148,p147,wr147,r147⟩ := publishByte ha h147 (by decide)
    (destSpan he space (off:=72) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=72) (n:=1) (by decide) (by decide)).wr 8 6 72 rfl
    (by rw [r146 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 72).symm) (v:=readLE m (source a idx+76) 1) (oneLt _ _) x146
  rw [b147] at wr147
  have b148 := wr147
  have rd148 := read.step (destSpan he space (off:=72) (n:=1) (by decide) (by decide)) wr147
  obtain ⟨s149,h149,p148,x148,r148,m148⟩ := readOne ha h148 (by decide) 8 3 77 (by decide) rfl
    (itemSpan he hi (off:=77) (n:=1) (by decide)).fit (itemSpan he hi (off:=77) (n:=1) (by decide)).rd
    (by rw [r147 3,r146 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 77).symm) (readLE m (source a idx+77) 1) (rd148.read he (itemSpan he hi (off:=77) (n:=1) (by decide)))
  have b149 := b148
  rw [← show s149.mem.read8 = s148.mem.read8 by rw [m148]] at b149
  have rd149 := rd148
  rw [← show s149.mem.read8 = s148.mem.read8 by rw [m148]] at rd149
  obtain ⟨s150,h150,p149,wr149,r149⟩ := publishByte ha h149 (by decide)
    (destSpan he space (off:=73) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=73) (n:=1) (by decide) (by decide)).wr 8 6 73 rfl
    (by rw [r148 6 (by decide) (by decide),r147 6,r146 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 73).symm) (v:=readLE m (source a idx+77) 1) (oneLt _ _) x148
  have b150 := snoc b149 (destSpan he space (off:=72) (n:=2) (by decide) (by decide)).fit wr149
  have rd150 := rd149.step (destSpan he space (off:=73) (n:=1) (by decide) (by decide)) wr149
  obtain ⟨s151,h151,p150,x150,r150,m150⟩ := readOne ha h150 (by decide) 8 3 78 (by decide) rfl
    (itemSpan he hi (off:=78) (n:=1) (by decide)).fit (itemSpan he hi (off:=78) (n:=1) (by decide)).rd
    (by rw [r149 3,r148 3 (by decide) (by decide),r147 3,r146 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 78).symm) (readLE m (source a idx+78) 1) (rd150.read he (itemSpan he hi (off:=78) (n:=1) (by decide)))
  have b151 := b150
  rw [← show s151.mem.read8 = s150.mem.read8 by rw [m150]] at b151
  have rd151 := rd150
  rw [← show s151.mem.read8 = s150.mem.read8 by rw [m150]] at rd151
  obtain ⟨s152,h152,p151,wr151,r151⟩ := publishByte ha h151 (by decide)
    (destSpan he space (off:=74) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=74) (n:=1) (by decide) (by decide)).wr 8 6 74 rfl
    (by rw [r150 6 (by decide) (by decide),r149 6,r148 6 (by decide) (by decide),r147 6,r146 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 74).symm) (v:=readLE m (source a idx+78) 1) (oneLt _ _) x150
  have b152 := snoc b151 (destSpan he space (off:=72) (n:=3) (by decide) (by decide)).fit wr151
  have rd152 := rd151.step (destSpan he space (off:=74) (n:=1) (by decide) (by decide)) wr151
  obtain ⟨s153,h153,p152,x152,r152,m152⟩ := readOne ha h152 (by decide) 8 3 79 (by decide) rfl
    (itemSpan he hi (off:=79) (n:=1) (by decide)).fit (itemSpan he hi (off:=79) (n:=1) (by decide)).rd
    (by rw [r151 3,r150 3 (by decide) (by decide),r149 3,r148 3 (by decide) (by decide),r147 3,r146 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (source a idx) 79).symm) (readLE m (source a idx+79) 1) (rd152.read he (itemSpan he hi (off:=79) (n:=1) (by decide)))
  have b153 := b152
  rw [← show s153.mem.read8 = s152.mem.read8 by rw [m152]] at b153
  have rd153 := rd152
  rw [← show s153.mem.read8 = s152.mem.read8 by rw [m152]] at rd153
  obtain ⟨s154,h154,p153,wr153,r153⟩ := publishByte ha h153 (by decide)
    (destSpan he space (off:=75) (n:=1) (by decide) (by decide)).fit (destSpan he space (off:=75) (n:=1) (by decide) (by decide)).wr 8 6 75 rfl
    (by rw [r152 6 (by decide) (by decide),r151 6,r150 6 (by decide) (by decide),r149 6,r148 6 (by decide) (by decide),r147 6,r146 6 (by decide) (by decide),g6];exact (BitVec.ofNat_add (dest a pos) 75).symm) (v:=readLE m (source a idx+79) 1) (oneLt _ _) x152
  have b154 := snoc b153 (destSpan he space (off:=72) (n:=4) (by decide) (by decide)).fit wr153
  have rd154 := rd153.step (destSpan he space (off:=75) (n:=1) (by decide) (by decide)) wr153
  exact ⟨_,
    h154,
    (((((((p146.join p147).join p148).join p149).join p150).join p151).join p152).join p153),
    b154,
    (by rw [r153 0, r152 0 (by decide) (by decide), r151 0, r150 0 (by decide) (by decide), r149 0, r148 0 (by decide) (by decide), r147 0, r146 0 (by decide) (by decide), g0]),
    (by rw [r153 2, r152 2 (by decide) (by decide), r151 2, r150 2 (by decide) (by decide), r149 2, r148 2 (by decide) (by decide), r147 2, r146 2 (by decide) (by decide), g2]),
    (by rw [r153 4, r152 4 (by decide) (by decide), r151 4, r150 4 (by decide) (by decide), r149 4, r148 4 (by decide) (by decide), r147 4, r146 4 (by decide) (by decide), g4]),
    (by rw [r153 11, r152 11 (by decide) (by decide), r151 11, r150 11 (by decide) (by decide), r149 11, r148 11 (by decide) (by decide), r147 11, r146 11 (by decide) (by decide), g11]),
    (by rw [r153 9, r152 9 (by decide) (by decide), r151 9, r150 9 (by decide) (by decide), r149 9, r148 9 (by decide) (by decide), r147 9, r146 9 (by decide) (by decide), g9]),
    (by rw [r153 10, r152 10 (by decide) (by decide), r151 10, r150 10 (by decide) (by decide), r149 10, r148 10 (by decide) (by decide), r147 10, r146 10 (by decide) (by decide), g10]),
    (by rw [r153 12, r152 12 (by decide) (by decide), r151 12, r150 12 (by decide) (by decide), r149 12, r148 12 (by decide) (by decide), r147 12, r146 12 (by decide) (by decide), g12]),
    (by rw [r153 13, r152 13 (by decide) (by decide), r151 13, r150 13 (by decide) (by decide), r149 13, r148 13 (by decide) (by decide), r147 13, r146 13 (by decide) (by decide), g13]),
    (by rw [r153 5, r152 5 (by decide) (by decide), r151 5, r150 5 (by decide) (by decide), r149 5, r148 5 (by decide) (by decide), r147 5, r146 5 (by decide) (by decide), g5])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
