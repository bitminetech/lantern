import LanternProofs.RISCV64.MerkleBranch.Link
import LanternProofs.RISCV64.ShuffledPermutation.Walk

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}
private theorem and_not_one_eq_self (v : Addr) (hv : v.toNat % 2 = 0) :
    v &&& (~~~1#64) = v := by
  have h0 : v[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [h0]
  · have hmaskBit : (18446744073709551614#64 : BitVec 64)[i] = true := by revert hi hne; revert i; decide
    simp [hmaskBit]

theorem jumpRetire (h : Ready e pr 240 u s) (al : (s.reg 1 + (-700#12).signExtend 64).toNat % 2 = 0) :
    Retired u s invoke := by
  have eq : effect s invoke = cpuPut {s with pc := s.reg 1 + (-700#12).signExtend 64} 1 (cpuAdvance s 4).pc := by
    change cpuPut {s with pc := (s.reg 1 + (-700#12).signExtend 64) &&& ~~~1#64} 1 _ = _
    rw [and_not_one_eq_self _ al]
  unfold Retired
  rw [eq]
  exact MerkleBranch.retire_jalr_system _ _ h.agree h.board (-700) 1 1 al

theorem highRetire (h : Ready e pr 236 u s) : Retired u s high :=
  lantern_validator_room.retireGpr h.agree h.board 4 _ 1 _
    (run_UTYPE_AUIPC (setNextPC u (cpuAdvance s 4).pc) s (h.agree.regs.next _) 1 0)
theorem secondJumpRetire (h : Ready e pr 300 u s) (al : (s.reg 1 + (-760#12).signExtend 64).toNat % 2 = 0) :
    Retired u s bucketInvoke := by
  have eq : effect s bucketInvoke = cpuPut {s with pc := s.reg 1 + (-760#12).signExtend 64} 1 (cpuAdvance s 4).pc := by
    change cpuPut {s with pc := (s.reg 1 + (-760#12).signExtend 64) &&& ~~~1#64} 1 _ = _
    rw [and_not_one_eq_self _ al]
  unfold Retired
  rw [eq]
  exact MerkleBranch.retire_jalr_system _ _ h.agree h.board (-760) 1 1 al

theorem secondHighRetire (h : Ready e pr 296 u s) : Retired u s high :=
  lantern_validator_room.retireGpr h.agree h.board 4 _ 1 _
    (run_UTYPE_AUIPC (setNextPC u (cpuAdvance s 4).pc) s (h.agree.regs.next _) 1 0)


end Lantern.Proofs.RISCV64.ShuffledPermutation
