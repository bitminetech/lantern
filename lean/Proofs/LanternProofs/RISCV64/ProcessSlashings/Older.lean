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
def olderLog (e : Env) (_a : Args) : List Event := [
    quiet e 312,
    quiet e 316,
    quiet e 320]


theorem runOlder (_ha : admitted e m a) (_he : Entry m a)
    (ok : safe a)
    (fit : product a idx < 2^64) (legacy : modern a.fork ≠ true)
    (h : Ready e a.mode 312 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (record a idx))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g10 : s.reg 10 = addr (due a))
    (g15 : s.reg 15 = addr (cell a idx))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000))
    (g5 : s.reg 5 = addr (product a idx)) :
    ∃ v t, Ready e a.mode (if 2^64 ≤ penalty a idx then 376 else 324) v t ∧
      Segment e u s v t (olderLog e a) ∧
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
      t.reg 5 = addr (product a idx / stake a) := by
  let s312 := s
  have h312 : Ready e a.mode 312 u s312 := h
  have k312 : Held e s312 := keep
  have b312 : s312.mem = s.mem := rfl
  obtain ⟨u316,s316,h316,p312,z312⟩ := writeReg h312 (by decide) (by decide) (.Make_instruction_D (.DIV (.Regidx 17,.Regidx 5,.Regidx 5,true)))
    (by generalize a.mode = pr; cases pr <;> decide) (decode312 a.mode _ h312.board) (lantern_validator_room.retireGpr h312.agree h312.board 4 _ 5 _ (exec_DIVU _ _ (h312.agree.regs.next _) 17 5 5 (by rw [g17,Ne,addrZero (divisorLt ok)];exact (divNZ legacy)))) rfl 5 (by decide)
    (BitVec.ofNat 64 ((s312.reg 5).toNat / (s312.reg 17).toNat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h312.pc,h312.sp,rfl,rfl⟩)
  have x312 : s316.reg 5 = addr (product a idx / stake a) := by rw [z312.value,g5,g17,addrVal fit,addrVal (divisorLt ok),legacyD legacy]
  have m312 := z312.mem
  have k316 := k312.put z312 (by unfold Guard;decide)
  have b316 : s316.mem = s.mem := by rw [m312]
  obtain ⟨u320,s320,h320,p316,z316⟩ := writeReg h316 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 28,.Regidx 5,.Regidx 12,lantern_store_size.mulhuOp)))
    (by generalize a.mode = pr; cases pr <;> decide) (decode316 a.mode _ h316.board) (lantern_validator_room.retireGpr h316.agree h316.board 4 _ 12 _ (exec_MUL _ _ (h316.agree.regs.next _) 28 5 12 lantern_store_size.mulhuOp)) rfl 12 (by decide)
    (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s316.reg 5) (s316.reg 28) .High) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h316.pc,h316.sp,rfl,rfl⟩)
  have x316 : s320.reg 12 = addr (penalty a idx / 2^64) := by rw [z316.value,mult_unsigned_high,x312,z312.other 28 (by decide),g28,addrVal (divBound fit),addrVal (show 1000000000 < 2^64 by decide),legacyP legacy]
  have m316 := z316.mem
  have k320 := k316.put z316 (by unfold Guard;decide)
  have b320 : s320.mem = s.mem := by rw [m316];exact b316
  obtain ⟨u324,s324,h324,p320,m320,r320⟩ := jump320 h320 (2^64 ≤ penalty a idx) (by rw [x316,show s320.reg 0 = 0 from rfl];exact penaltyHigh a legacy fit)
  have k324 : Held e s324 := fun d hd ne => (r320 _).trans (k320 d hd ne)
  have b324 : s324.mem = s.mem := by rw [m320];exact b320
  exact ⟨_,
    _,
    h324,
    ((p312.join p316).join p320),
    b324,
    k324,
    (by rw [r320 13, z316.other 13 (by decide), z312.other 13 (by decide), g13]),
    (by rw [r320 11, z316.other 11 (by decide), z312.other 11 (by decide), g11]),
    (by rw [r320 14, z316.other 14 (by decide), z312.other 14 (by decide), g14]),
    (by rw [r320 10, z316.other 10 (by decide), z312.other 10 (by decide), g10]),
    (by rw [r320 15, z316.other 15 (by decide), z312.other 15 (by decide), g15]),
    (by rw [r320 16, z316.other 16 (by decide), z312.other 16 (by decide), g16]),
    (by rw [r320 17, z316.other 17 (by decide), z312.other 17 (by decide), g17]),
    (by rw [r320 28, z316.other 28 (by decide), z312.other 28 (by decide), g28]),
    (by rw [r320 5, z316.other 5 (by decide), x312])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
