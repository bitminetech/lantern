import LanternProofs.RISCV64.ShuffledPermutation.Enter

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

private theorem exec_REMU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hnz : s.reg rs2 ≠ 0#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat % (s.reg rs2).toNat)
    (executeSupported (.Make_instruction_R (.REM (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have hnz_int : Sail.BitVec.toNatInt (s.reg rs2) ≠ (0 : Int) := by
    intro h0
    apply hnz
    apply BitVec.eq_of_toNat_eq
    exact Int.ofNat.inj h0
  have hmod_lt : (s.reg rs1).toNat % (s.reg rs2).toNat < 2 ^ 64 := by
    have hpos : 0 < (s.reg rs2).toNat := by
      rcases Nat.eq_zero_or_pos (s.reg rs2).toNat with h0 | hp
      · exact absurd (BitVec.eq_of_toNat_eq h0) hnz
      · exact hp
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hpos) (Nat.le_of_lt (s.reg rs2).isLt)
  have htrunc : to_bits_truncate (l := 64)
      (Int.tmod (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat % (s.reg rs2).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have htmod : Int.tmod (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2)) =
        (((s.reg rs1).toNat % (s.reg rs2).toNat : Nat) : Int) := by
      change Int.tmod (Int.ofNat (s.reg rs1).toNat) (Int.ofNat (s.reg rs2).toNat) = _
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.ofNat_tmod]
    rw [htmod]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hmod65 : (((s.reg rs1).toNat % (s.reg rs2).toNat : Nat) : Int) %
        ((2 ^ (0 + 64 + 1) : Nat) : Int) =
        (((s.reg rs1).toNat % (s.reg rs2).toNat : Nat) : Int) := by
      change (((s.reg rs1).toNat % (s.reg rs2).toNat : Nat) : Int) % (2 ^ 65 : Int) = _
      omega
    rw [hmod65, Int.toNat_natCast, Nat.mod_eq_of_lt hmod_lt]
  simp [executeSupported, executeScalar, execute_REM, run_map, run_readGpr m s hagree,
    run_writeGpr, hnz_int, htrunc, RETIRE_SUCCESS]


theorem remRetired (h : Ready e pr i u s) (nz : s.reg 9 ≠ 0#64) : Retired u s remu :=
  lantern_validator_room.retireGpr h.agree h.board 4 _ 23 _
    (exec_REMU _ _ (h.agree.regs.next _) 9 5 23 nz)

theorem byteRetired (h : Ready e pr i u s)
    (win : RAMWindow (s.reg 29 + (0#12).signExtend 64) 1) :
    Retired u s (loadByte 29 29 0) :=
  lantern_validator_room.retireGpr h.agree h.board 4 _ 29 _
    (execute_LOAD1_RAM _ _ 29 29 0 true
      (h.board.of_system (SystemRegistersAgree.setNextPC u _)) (h.agree.regs.next _)
      (h.agree.ram.of_mem_eq rfl) win (canReadSpan_of_ramWindow _ _ win))

end Lantern.Proofs.RISCV64.ShuffledPermutation
