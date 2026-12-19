import LanternProofs.ValidatorSweepArithmetic

namespace Lantern.Proofs.GetValidatorsSweepWithdrawals

open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.Reference.WithdrawalAppend (word)
open EthLib.Consensus (Withdrawal)
open Lantern.Models
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {a : Args} {m b c d e f g : Memory} {pos idx k : Nat} {next amount : UInt64}
  {ws : Array Withdrawal} {zero : Bool}

theorem started (h : Change b c (opened a pos idx next amount zero)) (r : Frame m a b)
    (space : pos < limit a) : Frame m a c := by
  have := inside a
  apply h.frame r
  cases zero <;> simp [opened,startWrites,dest] <;> omega

def firstWords (a : Args) (pos idx : Nat) (next amount : UInt64) (m : Memory) :=
  (dest a pos+64,u64At m (source a idx+68)) ::
  (dest a pos+56,u64At m (source a idx+60)) :: startWrites a pos idx next amount

theorem finishWords (he : Entry m a) (space : pos < limit a)
    (h : Change b c (opened a pos idx next amount zero))
    (x : Wrote c d (dest a pos+56) 8 (readLE m (source a idx+60) 8))
    (y : Wrote d e (dest a pos+64) 8 (readLE m (source a idx+68) 8))
    (z : Wrote e f (dest a pos+72) (if zero then 4 else 8) (readLE m (source a idx+76) 4)) :
    Change b f ((dest a pos+72,u32At m (source a idx+76))::firstWords a pos idx next amount m) := by
  have wide := he.outFit
  have := inside a
  unfold Fits at wide
  have u := h.push x (by cases zero <;> simp [opened,startWrites,dest] <;> omega)
    (by cases zero <;> simp [opened,startWrites,dest,Fits] <;> omega)
  have v := u.push y (by cases zero <;> simp [opened,startWrites,dest] <;> omega)
    (by cases zero <;> simp [opened,startWrites,dest,Fits] <;> omega)
  cases zero
  · exact v.push z (by simp [opened,startWrites,dest];omega)
      (by simp [opened,startWrites,dest,Fits];omega)
  have o := destSpan he space (off:=72) (n:=8) (by decide) (by decide)
  have blank : Wrote e e (dest a pos+72) 8 0 :=
    ⟨v.get _ _ (by simp [opened]),fun _ _ => rfl⟩
  have w := pad blank o.fit z
  have tmp : Change e f [(dest a pos+72,u32At m (source a idx+76))] :=
    (beginChange e).push w (by simp) (by simp)
  constructor
  · intro p val hv
    rcases List.mem_cons.mp hv with eq|hs
    · cases eq;exact w.value
    have fit : Fits p 8 := by
      simp [firstWords,startWrites,dest] at hs
      unfold Fits
      omega
    refine (tmp.read fit ?_).trans (v.get p val ?_)
    · simp [firstWords,startWrites,dest] at hs
      simp [dest]
      omega
    · simp [firstWords] at hs
      simp [opened,u64At] at hs ⊢
      exact hs.imp_right (fun r => r.imp_right Or.inr)
  · intro q hq
    have hz := hq _ (.head _)
    refine (w.frame q hz).trans (v.same q ?_)
    intro x hx
    simp [opened] at hx
    rcases hx with h|h|h|h
    · apply hq;simp [firstWords,u64At,h]
    · apply hq;simp [firstWords,u64At,h]
    · subst x;exact hz
    · apply hq;simp [firstWords,u64At,h]

theorem countBefore (he : Entry m a) (pub : Published m a b ws next k)
    (h : Change b f ((dest a ws.size+72,u32At m (source a idx+76))::firstWords a ws.size idx next amount m)) :
    u64At f (a.out+32) = ws.size :=
  (h.read (outSpan he (off:=32) (by decide) (by decide)).fit
    (by simp [firstWords,startWrites,dest];omega)).trans pub.count.2

theorem complete (he : Entry m a) (pub : Published m a b ws next k) (space : ws.size < limit a)
    (succ : next.toNat+1 < 2^64)
    (h : Change b f ((dest a ws.size+72,u32At m (source a idx+76))::firstWords a ws.size idx next amount m))
    (wr : Wrote f g (a.out+32) 8 (ws.size+1)) :
    Published m a g (ws.push (pay m a idx next amount)) (next+1) k := by
  have wide := he.outFit
  have := inside a
  unfold Fits at wide
  have done := h.push wr (by simp [firstWords,startWrites,dest];omega)
    (by simp [firstWords,startWrites,dest,Fits];omega)
  apply added he pub space
  obtain ⟨lo,mid,hi⟩ := addressWords m a idx next amount
  have after : (next+1).toNat = next.toNat+1 := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt succ
  unfold writes
  rw [lo,mid,hi,after]
  exact done

end Lantern.Proofs.GetValidatorsSweepWithdrawals
