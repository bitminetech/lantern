import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.RISCV64.ProcessPendingConsolidations.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessPendingConsolidations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessPendingConsolidations

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
def doneLog (e : Env) (a : Args) : List Event := [
    rwEvent e 232 true (a.out) 8,
    quiet e 236]


theorem runDone (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.mode 232 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.mode 240 v t ∧
      Segment e u s v t (doneLog e a) ∧
      Wrote s.mem t.mem (a.out) 8 (0) ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s232 := s
  have h232 : Ready e a.mode 232 u s232 := h
  have k232 : Held e s232 := keep
  have b232 : s232.mem = s.mem := rfl
  obtain ⟨u236,s236,h236,p232,r232,wr232⟩ := storeOutput ha h232 (by decide) (by decide)
    0 13 0 (by generalize a.mode = pr; cases pr <;> decide) (decode232 a.mode _ h232.board)
    (outSpan he).fit ((outSpan he).aligned) (by rw [g13];exact BitVec.add_zero _)
    (outSpan he).wr (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k236 : Held e s236 := fun d hd ne => (r232 _).trans (k232 d hd ne)
  rw [b232] at wr232
  have b236 := wr232
  obtain ⟨u240,s240,h240,p236,z236⟩ := writeReg h236 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode236 a.mode _ h236.board) (lantern_store_size.retireAddi _ _ h236.agree h236.board 10 0 0) rfl 10 (by decide)
    (s236.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h236.pc,h236.sp,rfl,rfl⟩)
  have x236 : s240.reg 10 = addr (0) := by rw [z236.value,show s236.reg 0 = 0 from rfl];rfl
  have m236 := z236.mem
  have k240 := k236.put z236 (by unfold Guard;decide)
  have b240 : Wrote s.mem s240.mem (a.out) 8 (0) := by rw [m236];exact b236
  exact ⟨_,
    _,
    h240,
    (p232.join p236),
    b240,
    k240,
    x236⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
