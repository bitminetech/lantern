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
def writeLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    quiet e 340,
    rwEvent e 344 true (cell a idx) 8]


theorem runWrite (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.validators)
    (h : Ready e a.mode 340 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (record a idx))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g10 : s.reg 10 = addr (due a))
    (g15 : s.reg 15 = addr (cell a idx))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000))
    (g12 : s.reg 12 = addr (bal xs idx))
    (g5 : s.reg 5 = addr (min (bal xs idx) (penalty a idx))) :
    ∃ v t, Ready e a.mode 348 v t ∧
      Segment e u s v t (writeLog e a idx) ∧
      Wrote s.mem t.mem (cell a idx) 8 (bal xs idx - penalty a idx) ∧
      Held e t ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 10 = addr (due a) ∧
      t.reg 15 = addr (cell a idx) ∧
      t.reg 16 = addr (rate a) ∧
      t.reg 17 = addr (divisor a) ∧
      t.reg 28 = addr (1000000000) := by
  let s340 := s
  have h340 : Ready e a.mode 340 u s340 := h
  have k340 : Held e s340 := keep
  have b340 : s340.mem = s.mem := rfl
  obtain ⟨u344,s344,h344,p340,z340⟩ := writeReg h340 (by decide) (by decide) (alu 12 12 5 .SUB)
    (by generalize a.mode = pr; cases pr <;> decide) (decode340 a.mode _ h340.board) (lantern_validator_room.retireGpr h340.agree h340.board 4 _ 12 _ (exec_RTYPE _ s340 (h340.agree.regs.next _) 5 12 12 .SUB)) rfl 12 (by decide)
    (s340.reg 12 - s340.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h340.pc,h340.sp,rfl,rfl⟩)
  have x340 : s344.reg 12 = addr (bal xs idx - penalty a idx) := by rw [z340.value,g12,g5,debitDiff]
  have m340 := z340.mem
  have k344 := k340.put z340 (by unfold Guard;decide)
  have b344 : s344.mem = s.mem := by rw [m340]
  obtain ⟨u348,s348,h348,p344,r344,wr344⟩ := storeOutput ha h344 (by decide) (by decide)
    12 15 0 (by generalize a.mode = pr; cases pr <;> decide) (decode344 a.mode _ h344.board)
    (cellSpan he hi).fit ((cellSpan he hi).aligned) (by rw [z340.other 15 (by decide),g15];exact BitVec.add_zero _)
    (cellSpan he hi).wr (x:=bal xs idx - penalty a idx) x340 (by have := balLt xs idx;omega)
  have k348 : Held e s348 := fun d hd ne => (r344 _).trans (k344 d hd ne)
  rw [b344] at wr344
  have b348 := wr344
  exact ⟨_,
    _,
    h348,
    (p340.join p344),
    b348,
    k348,
    (by rw [r344 13, z340.other 13 (by decide), g13]),
    (by rw [r344 11, z340.other 11 (by decide), g11]),
    (by rw [r344 14, z340.other 14 (by decide), g14]),
    (by rw [r344 10, z340.other 10 (by decide), g10]),
    (by rw [r344 15, z340.other 15 (by decide), g15]),
    (by rw [r344 16, z340.other 16 (by decide), g16]),
    (by rw [r344 17, z340.other 17 (by decide), g17]),
    (by rw [r344 28, z340.other 28 (by decide), g28])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
