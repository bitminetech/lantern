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
def doneLog (e : Env) (a : Args) : List Event := [
    rwEvent e 328 true (a.out) 8,
    quiet e 332]


theorem runDone (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 328 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset 336 v t ∧
      Segment e u s v t (doneLog e a) ∧
      Wrote s.mem t.mem (a.out) 8 (0) ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s328 := s
  have h328 : Ready e a.preset 328 u s328 := h
  have k328 : Held e s328 := keep
  have b328 : s328.mem = s.mem := rfl
  obtain ⟨u332,s332,h332,p328,r328,wr328⟩ := storeOutput ha h328 (by decide) (by decide)
    0 13 0 (by generalize a.preset = pr; cases pr <;> decide) (decode328 a.preset _ h328.board)
    (outSpan he).fit ((outSpan he).aligned) (by rw [g13];exact BitVec.add_zero _)
    (outSpan he).wr (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k332 : Held e s332 := fun d hd ne => (r328 _).trans (k328 d hd ne)
  rw [b328] at wr328
  have b332 := wr328
  obtain ⟨u336,s336,h336,p332,z332⟩ := writeReg h332 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode332 a.preset _ h332.board) (lantern_store_size.retireAddi _ _ h332.agree h332.board 10 0 0) rfl 10 (by decide)
    (s332.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h332.pc,h332.sp,rfl,rfl⟩)
  have x332 : s336.reg 10 = addr (0) := by rw [z332.value,show s332.reg 0 = 0 from rfl];rfl
  have m332 := z332.mem
  have k336 := k332.put z332 (by unfold Guard;decide)
  have b336 : Wrote s.mem s336.mem (a.out) 8 (0) := by rw [m332];exact b332
  exact ⟨_,
    _,
    h336,
    (p328.join p332),
    b336,
    k336,
    x332⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
