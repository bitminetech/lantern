import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.RISCV64.ProcessSlashings.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessSlashings

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def extraLog (e : Env) (_a : Args) : List Event := [
    quiet e 324]


theorem runExtra (_ha : admitted e m a) (_he : Entry m a)
    (_ok : safe a)
    (fit : product a idx < 2^64) (legacy : modern a.fork ≠ true)
    (h : Ready e a.mode 324 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (record a idx))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g10 : s.reg 10 = addr (due a))
    (g15 : s.reg 15 = addr (cell a idx))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000))
    (g5 : s.reg 5 = addr (product a idx / stake a)) :
    ∃ v t, Ready e a.mode 328 v t ∧
      Segment e u s v t (extraLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 10 = addr (due a) ∧
      t.reg 15 = addr (cell a idx) ∧
      t.reg 16 = addr (rate a) ∧
      t.reg 17 = addr (divisor a) ∧
      t.reg 28 = addr (1000000000) ∧
      t.reg 5 = addr (penalty a idx) := by
  let s324 := s
  have h324 : Ready e a.mode 324 u s324 := h
  have k324 : Held e s324 := keep
  have b324 : s324.mem = s.mem := rfl
  obtain ⟨u328,s328,h328,p324,z324⟩ := writeReg h324 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 28,.Regidx 5,.Regidx 5,lantern_store_size.mulOp)))
    (by generalize a.mode = pr; cases pr <;> decide) (decode324 a.mode _ h324.board) (lantern_validator_room.retireGpr h324.agree h324.board 4 _ 5 _ (exec_MUL _ _ (h324.agree.regs.next _) 28 5 5 lantern_store_size.mulOp)) rfl 5 (by decide)
    (mult_to_bits_half (l := 64) .Signed .Signed (s324.reg 5) (s324.reg 28) .Low) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h324.pc,h324.sp,rfl,rfl⟩)
  have x324 : s328.reg 5 = addr (penalty a idx) := by rw [z324.value,mult_signed_low,g5,g28,addrVal (divBound fit),addrVal (show 1000000000 < 2^64 by decide),legacyP legacy];apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_ofNat,Nat.mod_mod,BitVec.toNat_ofNat]
  have m324 := z324.mem
  have k328 := k324.put z324 (by unfold Guard;decide)
  have b328 : s328.mem = s.mem := by rw [m324]
  exact ⟨_,
    _,
    h328,
    p324,
    b328,
    k328,
    (by rw [z324.other 13 (by decide), g13]),
    (by rw [z324.other 11 (by decide), g11]),
    (by rw [z324.other 14 (by decide), g14]),
    (by rw [z324.other 10 (by decide), g10]),
    (by rw [z324.other 15 (by decide), g15]),
    (by rw [z324.other 16 (by decide), g16]),
    (by rw [z324.other 17 (by decide), g17]),
    (by rw [z324.other 28 (by decide), g28]),
    x324⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
