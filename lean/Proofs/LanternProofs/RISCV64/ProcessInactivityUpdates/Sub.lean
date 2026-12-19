import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessInactivityUpdates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessInactivityUpdates

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def subLog (e : Env) (_a : Args) : List Event := [
    quiet e 244]


theorem runSub (_ha : admitted e m a) (_he : Entry m a)
    (lo : recovery a ≤ n)
    (h : Ready e a.preset 244 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g12 : s.reg 12 = addr (recovery a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (current a))
    (g15 : s.reg 15 = addr (atFlag a idx))
    (g16 : s.reg 16 = addr (dest a idx))
    (g17 : s.reg 17 = addr (a.validators - idx))
    (g5 : s.reg 5 = addr (n)) :
    ∃ v t, Ready e a.preset 248 v t ∧
      Segment e u s v t (subLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (biasPtr a) ∧
      t.reg 12 = addr (recovery a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 15 = addr (atFlag a idx) ∧
      t.reg 16 = addr (dest a idx) ∧
      t.reg 17 = addr (a.validators - idx) ∧
      t.reg 5 = addr (n-recovery a) := by
  let s244 := s
  have h244 : Ready e a.preset 244 u s244 := h
  have k244 : Held e s244 := keep
  have b244 : s244.mem = s.mem := rfl
  obtain ⟨u248,s248,h248,p244,z244⟩ := writeReg h244 (by decide) (by decide) (alu 5 5 12 .SUB)
    (by generalize a.preset = pr; cases pr <;> decide) (decode244 a.preset _ h244.board) (lantern_validator_room.retireGpr h244.agree h244.board 4 _ 5 _ (exec_RTYPE _ s244 (h244.agree.regs.next _) 12 5 5 .SUB)) rfl 5 (by decide)
    (s244.reg 5 - s244.reg 12) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h244.pc,h244.sp,rfl,rfl⟩)
  have x244 : s248.reg 5 = addr (n-recovery a) := by rw [z244.value,g5,g12,addrDiff lo]
  have m244 := z244.mem
  have k248 := k244.put z244 (by unfold Guard;decide)
  have b248 : s248.mem = s.mem := by rw [m244]
  exact ⟨_,
    _,
    h248,
    p244,
    b248,
    k248,
    (by rw [z244.other 10 (by decide), g10]),
    (by rw [z244.other 11 (by decide), g11]),
    (by rw [z244.other 12 (by decide), g12]),
    (by rw [z244.other 13 (by decide), g13]),
    (by rw [z244.other 14 (by decide), g14]),
    (by rw [z244.other 15 (by decide), g15]),
    (by rw [z244.other 16 (by decide), g16]),
    (by rw [z244.other 17 (by decide), g17]),
    x244⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
