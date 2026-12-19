import LanternProofs.ValidatorSweepBank
import LanternProofs.GetValidatorsSweepWithdrawals

namespace Lantern.Proofs.GetValidatorsSweepWithdrawals

open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Reference.GetBuilderWithdrawals (maxCount listBytes)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.Reference.WithdrawalAppend (word)
open EthLib.Consensus (Withdrawal)
open GetIndexForNewBuilder (u64At_lt)
open Lantern.Models
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {a : Args} {m b c d : Memory} {p n i j k off v : Nat}
  {next : UInt64} {ws : Array Withdrawal} {w : Withdrawal} {xs : List (Nat × Nat)}


private theorem readLE_add (m : Memory) :
    ∀ (k n p : Nat), readLE m p (k + n) = readLE m p k + 256 ^ k * readLE m (p + k) n
  | 0, n, p => by simp [readLE]
  | k + 1, n, p => by
    rw [Nat.add_right_comm, readLE, readLE, readLE_add m k n (p + 1)]
    have hp : p + 1 + k = p + (k + 1) := by omega
    rw [hp, Nat.pow_succ', Nat.mul_add, ← Nat.mul_assoc]
    omega

theorem snoc (h : Wrote b c p n (readLE m j n)) (fit : Fits p (n+1))
    (wr : Wrote c d (p+n) 1 (readLE m (j+n) 1)) : Wrote b d p (n+1) (readLE m j (n+1)) := by
  have prev : readLE d p n = readLE c p n := by
    apply GetMaxPayloadGasLimit.readLE_congr
    intro l hl
    apply wr.frame
    have := AddBuilderToRegistry.atByte (show Fits p n by unfold Fits at *;omega) hl
    unfold Within at *
    omega
  constructor
  · rw [readLE_add d n 1 p,prev,h.value,wr.value,readLE_add m n 1 j]
  · intro q hq
    refine (wr.frame q ?_).trans (h.frame q ?_) <;> unfold Within at * <;> omega

private theorem lowHalf (b : Memory) (p : Nat) :
    readLE b p 8 = readLE b p 4 + 256^4 * readLE b (p+4) 4 := by
  exact readLE_add b 4 4 p

theorem pad (zero : Wrote b c p 8 0) (fit : Fits p 8)
    (lo : Wrote c d p 4 v) : Wrote b d p 8 v := by
  have hi : readLE d (p+4) 4 = readLE c (p+4) 4 := by
    apply GetMaxPayloadGasLimit.readLE_congr
    intro l hl
    apply lo.frame
    have := AddBuilderToRegistry.atByte (show Fits (p+4) 4 by unfold Fits at *;omega) hl
    unfold Within at *
    omega
  constructor
  · have h := zero.value
    rw [lowHalf] at h
    rw [lowHalf,lo.value,hi,show readLE c (p+4) 4 = 0 by omega,Nat.mul_zero,Nat.add_zero]
  · intro q hq
    exact (lo.frame q (by unfold Within at *;omega)).trans (zero.frame q hq)

def pay (m : Memory) (a : Args) (i : Nat) (next amount : UInt64) : Withdrawal :=
  ⟨next,named i,recipient m a i,amount⟩

theorem addressWords (m : Memory) (a : Args) (i : Nat) (next amount : UInt64) :
    word (pay m a i next amount) 2 = u64At m (source a i+60) ∧
    word (pay m a i next amount) 3 = u64At m (source a i+68) ∧
    word (pay m a i next amount) 4 = u32At m (source a i+76) := by
  let d : WithdrawalAppend.Args := ⟨a.preset,0,0,0,source a i+60,0,0,0,0⟩
  exact ⟨WithdrawalAppend.pad_read (k:=.address) (a:=d) (m:=m) (i:=0) (by decide),
    WithdrawalAppend.pad_read (k:=.address) (a:=d) (m:=m) (i:=8) (by decide),
    WithdrawalAppend.pad_last (k:=.address) (a:=d) (m:=m)⟩

end Lantern.Proofs.GetValidatorsSweepWithdrawals
