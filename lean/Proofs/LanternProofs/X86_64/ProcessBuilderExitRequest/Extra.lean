import LanternProofs.AddBuilderScan
import LanternProofs.X86_64.ProcessBuilderExitRequest.Scalar0
import LanternProofs.X86_64.ProcessBuilderExitRequest.Scalar1
import LanternProofs.X86_64.ProcessBuilderExitRequest.Scalar2
import LanternProofs.X86_64.ProcessBuilderExitRequest.Scalar3
import LanternProofs.X86_64.ProcessBuilderExitRequest.Scalar4
import LanternProofs.X86_64.ProcessBuilderExitRequest.Scalar5
import LanternProofs.X86_64.ProcessBuilderExitRequest.Scalar6
import LanternProofs.X86_64.ProcessBuilderExitRequest.Scalar7
import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.X86_64.ProcessBuilderExitRequest.Branches

namespace Lantern.Proofs.X86_64.ProcessBuilderExitRequest

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderExitRequest
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (first byte64 addrVal addrZero)
theorem readFlag (fit : Fits p 1) {v : Nat} (val : readLE s.mem.read p 1 = v) :
    Value.writeView .d (s.regs.get .rax) (Value.zext .b (s.mem.readSize .b (addr p))) = addr v := by
  have x := readN_toNat_eq_readLE s.mem s.mem.read _ 1 (fun _ => rfl) fit (by decide)
  have lt := Lantern.Proofs.X86_64.Helpers.Mem.readLE_lt s.mem.read p 1
  apply BitVec.eq_of_toNat_eq
  simp only [Value.writeView,Value.zext,Value.trunc,BitVec.toNat_and]
  change ((s.mem.readN (addr p) 1).toNat &&& (2^8-1)) &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod,x,BitVec.toNat_ofNat]
  omega

theorem readPart (fit : Fits p 4) {v : Nat} (val : readLE s.mem.read p 4 = v) :
    Value.writeView .d (s.regs.get .rax) (s.mem.readSize .d (addr p)) = addr v := by
  have x := readN_toNat_eq_readLE s.mem s.mem.read _ 4 (fun _ => rfl) fit (by decide)
  have lt := Lantern.Proofs.X86_64.Helpers.Mem.readLE_lt s.mem.read p 4
  apply BitVec.eq_of_toNat_eq
  simp only [Value.writeView,Value.trunc,BitVec.toNat_and]
  change (s.mem.readN (addr p) 4).toNat &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,x,BitVec.toNat_ofNat]
  omega


theorem narrow8 {x y : Nat} (hx : x < 2^8) (hy : y < 2^8) :
    Value.trunc .b (Value.trunc .b (addr x) - addr y) ≠ 0 ↔ x ≠ y := by
  rw [Ne,← BitVec.toNat_inj,show (0 : Val).toNat = 0 from rfl]
  simp only [Value.trunc,BitVec.toNat_and,BitVec.toNat_sub,BitVec.toNat_ofNat]
  change (2^64 - y % 2^64 + (x % 2^64 &&& (2^8-1))) % 2^64 &&& (2^8-1) ≠ 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem load8 (fit : Fits p 1) {v : Nat} (val : readLE s.mem.read p 1 = v) :
    s.mem.readSize .b (addr p) = addr v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,← val]
  exact (readN_toNat_eq_readLE s.mem s.mem.read _ 1 (fun _ => rfl) fit (by decide)).trans
    (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Lantern.Proofs.X86_64.Helpers.Mem.readLE_lt _ _ 1) (by decide))).symm

theorem narrow32 {x y : Nat} (hx : x < 2^32) (hy : y < 2^32) :
    Value.trunc .d (Value.trunc .d (addr x) - addr y) ≠ 0 ↔ x ≠ y := by
  rw [Ne,← BitVec.toNat_inj,show (0 : Val).toNat = 0 from rfl]
  simp only [Value.trunc,BitVec.toNat_and,BitVec.toNat_sub,BitVec.toNat_ofNat]
  change (2^64 - y % 2^64 + (x % 2^64 &&& (2^32-1))) % 2^64 &&& (2^32-1) ≠ 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem load32 (fit : Fits p 4) {v : Nat} (val : readLE s.mem.read p 4 = v) :
    s.mem.readSize .d (addr p) = addr v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,← val]
  exact (readN_toNat_eq_readLE s.mem s.mem.read _ 4 (fun _ => rfl) fit (by decide)).trans
    (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Lantern.Proofs.X86_64.Helpers.Mem.readLE_lt _ _ 4) (by decide))).symm

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
