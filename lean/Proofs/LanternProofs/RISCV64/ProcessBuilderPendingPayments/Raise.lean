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
def raiseLog (e : Env) (_a : Args) : List Event := [
    quiet e 168]


theorem runRaise (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 168 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g15 : s.reg 15 = addr (entryAt a a.count))
    (g16 : s.reg 16 = addr (a.count))
    (g28 : s.reg 28 = addr (header a))
    (g5 : s.reg 5 = addr (1000000000)) :
    ∃ v t, Ready e a.preset 172 v t ∧
      Segment e u s v t (raiseLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 15 = addr (entryAt a a.count) ∧
      t.reg 16 = addr (a.count) ∧
      t.reg 28 = addr (header a) ∧
      t.reg 17 = addr (1000000000) := by
  let s168 := s
  have h168 : Ready e a.preset 168 u s168 := h
  have k168 : Held e s168 := keep
  have b168 : s168.mem = s.mem := rfl
  obtain ⟨u172,s172,h172,p168,z168⟩ := writeReg h168 (by decide) (by decide) (addi 17 5 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode168 a.preset _ h168.board) (lantern_store_size.retireAddi _ _ h168.agree h168.board 17 5 0) rfl 17 (by decide)
    (s168.reg 5 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h168.pc,h168.sp,rfl,rfl⟩)
  have x168 : s172.reg 17 = addr (1000000000) := by rw [z168.value,g5];exact BitVec.add_zero _
  have m168 := z168.mem
  have k172 := k168.put z168 (by unfold Guard;decide)
  have b172 : s172.mem = s.mem := by rw [m168]
  exact ⟨_,
    _,
    h172,
    p168,
    b172,
    k172,
    (by rw [z168.other 10 (by decide), g10]),
    (by rw [z168.other 13 (by decide), g13]),
    (by rw [z168.other 15 (by decide), g15]),
    (by rw [z168.other 16 (by decide), g16]),
    (by rw [z168.other 28 (by decide), g28]),
    x168⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
