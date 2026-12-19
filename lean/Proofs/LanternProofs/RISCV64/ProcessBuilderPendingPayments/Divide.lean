import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hrs2 : s.reg rs2 ≠ 0#64) :
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat))) := by
  have hnz : (s.reg rs2).toNat ≠ 0 := by
    intro hz; apply hrs2; exact BitVec.eq_of_toNat_eq (by simpa using hz)
  have hne0 : (Sail.BitVec.toNatInt (s.reg rs2) == (0 : Int)) = false := by
    simp [Sail.BitVec.toNatInt, BEq.beq, hnz]
  have htb : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    simp only [Sail.BitVec.toNatInt]
    have ht : (Int.ofNat (s.reg rs1).toNat).tdiv (Int.ofNat (s.reg rs2).toNat) =
        Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) := rfl
    rw [ht]
    apply BitVec.eq_of_toNat_eq
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb'_toNat,
      BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hq : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ (0 + 64 + 1) := by
      have := Nat.div_le_self (s.reg rs1).toNat (s.reg rs2).toNat
      have := (s.reg rs1).isLt
      omega
    have hcast : (Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) : Int) % ((2 ^ (0 + 64 + 1) : Nat) : Int) =
        Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hq)
    rw [hcast]
    rfl
  simp only [executeSupported, executeScalar, Option.getD_some, execute_DIV,
    run_bind, run_readGpr m s hagree, ↓reduceIte, hne0, Bool.false_eq_true,
    Functions.not, Bool.not_true, Bool.false_and, htb, run_writeGpr, RETIRE_SUCCESS, run_pure]




def divideLog (e : Env) (_a : Args) : List Event := [
    quiet e 192]


theorem runDivide (_ha : admitted e m a) (_he : Entry m a)
    (small : acc < 2^64)
    (h : Ready e a.preset 192 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g15 : s.reg 15 = addr (entryAt a a.count))
    (g16 : s.reg 16 = addr (a.count))
    (g28 : s.reg 28 = addr (header a))
    (g5 : s.reg 5 = addr (scaled a acc))
    (g14 : s.reg 14 = addr (10)) :
    ∃ v t, Ready e a.preset 196 v t ∧
      Segment e u s v t (divideLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 15 = addr (entryAt a a.count) ∧
      t.reg 16 = addr (a.count) ∧
      t.reg 28 = addr (header a) ∧
      t.reg 14 = addr (scaled a acc / 10) := by
  let s192 := s
  have h192 : Ready e a.preset 192 u s192 := h
  have k192 : Held e s192 := keep
  have b192 : s192.mem = s.mem := rfl
  obtain ⟨u196,s196,h196,p192,z192⟩ := writeReg h192 (by decide) (by decide) (.Make_instruction_D (.DIV (.Regidx 14,.Regidx 5,.Regidx 14,true)))
    (by generalize a.preset = pr; cases pr <;> decide) (decode192 a.preset _ h192.board) (lantern_validator_room.retireGpr h192.agree h192.board 4 _ 14 _ (exec_DIVU _ _ (h192.agree.regs.next _) 14 5 14 (by rw [g14];decide))) rfl 14 (by decide)
    (BitVec.ofNat 64 ((s192.reg 5).toNat / (s192.reg 14).toNat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,rfl⟩)
  have x192 : s196.reg 14 = addr (scaled a acc / 10) := by rw [z192.value,g5,g14,addrVal (scaledLt a small),addrVal (show 10 < 2^64 by decide)]
  have m192 := z192.mem
  have k196 := k192.put z192 (by unfold Guard;decide)
  have b196 : s196.mem = s.mem := by rw [m192]
  exact ⟨_,
    _,
    h196,
    p192,
    b196,
    k196,
    (by rw [z192.other 10 (by decide), g10]),
    (by rw [z192.other 13 (by decide), g13]),
    (by rw [z192.other 15 (by decide), g15]),
    (by rw [z192.other 16 (by decide), g16]),
    (by rw [z192.other 28 (by decide), g28]),
    x192⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
