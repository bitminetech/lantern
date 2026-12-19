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
def advanceLog (e : Env) (_a : Args) : List Event := [
    quiet e 260,
    quiet e 264]


theorem runAdvance (_ha : admitted e m a) (_he : Entry m a)
    (_hi : idx < slots a)
    (h : Ready e a.preset 260 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (pay a (7 * idx)))
    (g12 : s.reg 12 = addr (slots a - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (quorum a))
    (g15 : s.reg 15 = addr (entryAt a (a.count+k)))
    (g16 : s.reg 16 = addr (a.count+k))
    (g28 : s.reg 28 = addr (header a)) :
    ∃ v t, Ready e a.preset 268 v t ∧
      Segment e u s v t (advanceLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (pay a (7 * idx)) ∧
      t.reg 12 = addr (slots a - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (quorum a) ∧
      t.reg 15 = addr (entryAt a (a.count+(k+1))) ∧
      t.reg 16 = addr (a.count+(k+1)) ∧
      t.reg 28 = addr (header a) := by
  let s260 := s
  have h260 : Ready e a.preset 260 u s260 := h
  have k260 : Held e s260 := keep
  have b260 : s260.mem = s.mem := rfl
  obtain ⟨u264,s264,h264,p260,z260⟩ := writeReg h260 (by decide) (by decide) (addi 15 15 40)
    (by generalize a.preset = pr; cases pr <;> decide) (decode260 a.preset _ h260.board) (lantern_store_size.retireAddi _ _ h260.agree h260.board 15 15 40) rfl 15 (by decide)
    (s260.reg 15 + (40 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h260.pc,h260.sp,rfl,rfl⟩)
  have x260 : s264.reg 15 = addr (entryAt a (a.count+(k+1))) := by rw [z260.value,g15];exact plusAddr (entryAt a (a.count+k)) (40) (entryAt a (a.count+(k+1))) (by unfold entryAt;omega)
  have m260 := z260.mem
  have k264 := k260.put z260 (by unfold Guard;decide)
  have b264 : s264.mem = s.mem := by rw [m260]
  obtain ⟨u268,s268,h268,p264,z264⟩ := writeReg h264 (by decide) (by decide) (addi 16 16 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode264 a.preset _ h264.board) (lantern_store_size.retireAddi _ _ h264.agree h264.board 16 16 1) rfl 16 (by decide)
    (s264.reg 16 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h264.pc,h264.sp,rfl,rfl⟩)
  have x264 : s268.reg 16 = addr (a.count+(k+1)) := by rw [z264.value,z260.other 16 (by decide),g16];exact plusAddr (a.count+k) (1) (a.count+(k+1)) (by omega)
  have m264 := z264.mem
  have k268 := k264.put z264 (by unfold Guard;decide)
  have b268 : s268.mem = s.mem := by rw [m264];exact b264
  exact ⟨_,
    _,
    h268,
    (p260.join p264),
    b268,
    k268,
    (by rw [z264.other 10 (by decide), z260.other 10 (by decide), g10]),
    (by rw [z264.other 11 (by decide), z260.other 11 (by decide), g11]),
    (by rw [z264.other 12 (by decide), z260.other 12 (by decide), g12]),
    (by rw [z264.other 13 (by decide), z260.other 13 (by decide), g13]),
    (by rw [z264.other 14 (by decide), z260.other 14 (by decide), g14]),
    (by rw [z264.other 15 (by decide), x260]),
    x264,
    (by rw [z264.other 28 (by decide), z260.other 28 (by decide), g28])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
