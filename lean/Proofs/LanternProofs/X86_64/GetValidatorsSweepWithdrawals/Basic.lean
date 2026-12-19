import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Scalar13
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Scalar14
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Scalar0
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Scalar1
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Scalar2
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Scalar3
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Scalar4
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Scalar5
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Scalar6
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Scalar7
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Scalar8
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Scalar9
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Scalar10
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Scalar11
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Scalar12
import LanternProofs.GetValidatorsSweepWithdrawals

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


theorem readWord (fit : Fits p 8) {v : Nat} (val : u64At s.mem.read p = v) :
    s.mem.readSize .q (addr p) = addr v := by
  rw [readSize_q_eq_ofNat_u64At _ _ p (fun _ => rfl) fit,val]

theorem publish (frame : Frame e a s) (fit : Fits p 8)
    (wr : ∀ q, Within p 8 q → Writable a q)
    (lt : n < 2^64) (mem : t.mem = s.mem.writeSize .q (addr p) (addr n)) :
    Frame e a t ∧ HoldsU64 t.mem.read p n ∧ ∀ q, ¬Within p 8 q → t.mem.read q = s.mem.read q := by
  unfold Frame
  rw [mem]
  have same := writeSize_q_unchanged s.mem _ (addr n) fit
  have eq := readLE_write8 s.mem p (addr n) fit
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt] at eq
  exact ⟨fun q nw => (same q (fun z => nw (wr q z))).trans (frame q nw),⟨lt,eq⟩,same⟩



theorem readPart (fit : Fits p 4) {v : Nat} (val : readLE s.mem.read p 4 = v) :
    Value.writeView .d (s.regs.get .rax) (s.mem.readSize .d (addr p)) = addr v := by
  have x := readN_toNat_eq_readLE s.mem s.mem.read _ 4 (fun _ => rfl) fit (by decide)
  have lt := Lantern.Proofs.X86_64.Helpers.Mem.readLE_lt s.mem.read p 4
  apply BitVec.eq_of_toNat_eq
  simp only [Value.writeView,Value.trunc,BitVec.toNat_and]
  change (s.mem.readN (addr p) 4).toNat &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,x,BitVec.toNat_ofNat]
  omega

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
