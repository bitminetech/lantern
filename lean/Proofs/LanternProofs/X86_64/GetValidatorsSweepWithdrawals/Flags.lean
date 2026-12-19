import LanternProofs.ValidatorSweepBytes
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Branches

namespace Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetValidatorsSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)

theorem needLt (a : Args) : need a < 2^64 := by unfold need;cases a.preset <;> decide
theorem limitLt (a : Args) : limit a < 2^64 := by have := params a;omega
theorem sizeLt (a : Args) : listBytes a.preset < 2^64 := by have := params a;omega


theorem above (s : Cpu) (x y : Val) (hc : s.flags.cf = decide (x.toNat < y.toNat))
    (hz : s.flags.zf = (x - y == 0)) : (Cc.eval .a s.flags = true) = (y.toNat < x.toNat) := by
  simp [Cc.eval,hc,hz]
  bv_omega


end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
