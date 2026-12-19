import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Basic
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



theorem readFlag (fit : Fits p 1) {v : Nat} (val : readLE s.mem.read p 1 = v) :
    Value.writeView .d (s.regs.get .rax) (Value.zext .b (s.mem.readSize .b (addr p))) = addr v := by
  have x := readN_toNat_eq_readLE s.mem s.mem.read _ 1 (fun _ => rfl) fit (by decide)
  have lt := Lantern.Proofs.X86_64.Helpers.Mem.readLE_lt s.mem.read p 1
  apply BitVec.eq_of_toNat_eq
  simp only [Value.writeView,Value.zext,Value.trunc,BitVec.toNat_and]
  change ((s.mem.readN (addr p) 1).toNat &&& (2^8-1)) &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod,x,BitVec.toNat_ofNat]
  omega

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
