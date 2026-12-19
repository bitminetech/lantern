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
def invalidLog (e : Env) (a : Args) : List Event := [
    quiet e 340,
    rwEvent e 344 true (a.out) 8,
    quiet e 348]


theorem runInvalid (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 340 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset 352 v t ∧
      Segment e u s v t (invalidLog e a) ∧
      Wrote s.mem t.mem (a.out) 8 (4) ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s340 := s
  have h340 : Ready e a.preset 340 u s340 := h
  have k340 : Held e s340 := keep
  have b340 : s340.mem = s.mem := rfl
  obtain ⟨u344,s344,h344,p340,z340⟩ := writeReg h340 (by decide) (by decide) (addi 5 0 4)
    (by generalize a.preset = pr; cases pr <;> decide) (decode340 a.preset _ h340.board) (lantern_store_size.retireAddi _ _ h340.agree h340.board 5 0 4) rfl 5 (by decide)
    (s340.reg 0 + (4 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h340.pc,h340.sp,rfl,rfl⟩)
  have x340 : s344.reg 5 = addr (4) := by rw [z340.value,show s340.reg 0 = 0 from rfl];rfl
  have m340 := z340.mem
  have k344 := k340.put z340 (by unfold Guard;decide)
  have b344 : s344.mem = s.mem := by rw [m340]
  obtain ⟨u348,s348,h348,p344,r344,wr344⟩ := storeOutput ha h344 (by decide) (by decide)
    5 13 0 (by generalize a.preset = pr; cases pr <;> decide) (decode344 a.preset _ h344.board)
    (outSpan he).fit ((outSpan he).aligned) (by rw [z340.other 13 (by decide),g13];exact BitVec.add_zero _)
    (outSpan he).wr (x:=4) x340 (by decide)
  have k348 : Held e s348 := fun d hd ne => (r344 _).trans (k344 d hd ne)
  rw [b344] at wr344
  have b348 := wr344
  obtain ⟨u352,s352,h352,p348,z348⟩ := writeReg h348 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode348 a.preset _ h348.board) (lantern_store_size.retireAddi _ _ h348.agree h348.board 10 0 0) rfl 10 (by decide)
    (s348.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h348.pc,h348.sp,rfl,rfl⟩)
  have x348 : s352.reg 10 = addr (0) := by rw [z348.value,show s348.reg 0 = 0 from rfl];rfl
  have m348 := z348.mem
  have k352 := k348.put z348 (by unfold Guard;decide)
  have b352 : Wrote s.mem s352.mem (a.out) 8 (4) := by rw [m348];exact b348
  exact ⟨_,
    _,
    h352,
    ((p340.join p344).join p348),
    b352,
    k352,
    x348⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
