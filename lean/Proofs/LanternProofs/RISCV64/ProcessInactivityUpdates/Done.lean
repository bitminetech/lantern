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
def doneLog (e : Env) (a : Args) : List Event := [
    rwEvent e 272 true (a.out) 8,
    quiet e 276]


theorem runDone (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 272 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset 280 v t ∧
      Segment e u s v t (doneLog e a) ∧
      Wrote s.mem t.mem (a.out) 8 (0) ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s272 := s
  have h272 : Ready e a.preset 272 u s272 := h
  have k272 : Held e s272 := keep
  have b272 : s272.mem = s.mem := rfl
  obtain ⟨u276,s276,h276,p272,r272,wr272⟩ := storeOutput ha h272 (by decide) (by decide)
    0 13 0 (by generalize a.preset = pr; cases pr <;> decide) (decode272 a.preset _ h272.board)
    (outSpan he).fit ((outSpan he).aligned) (by rw [g13];exact BitVec.add_zero _)
    (outSpan he).wr (x:=0) (by simp [CPU.reg,addr]) (by decide)
  have k276 : Held e s276 := fun d hd ne => (r272 _).trans (k272 d hd ne)
  rw [b272] at wr272
  have b276 := wr272
  obtain ⟨u280,s280,h280,p276,z276⟩ := writeReg h276 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode276 a.preset _ h276.board) (lantern_store_size.retireAddi _ _ h276.agree h276.board 10 0 0) rfl 10 (by decide)
    (s276.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h276.pc,h276.sp,rfl,rfl⟩)
  have x276 : s280.reg 10 = addr (0) := by rw [z276.value,show s276.reg 0 = 0 from rfl];rfl
  have m276 := z276.mem
  have k280 := k276.put z276 (by unfold Guard;decide)
  have b280 : Wrote s.mem s280.mem (a.out) 8 (0) := by rw [m276];exact b276
  exact ⟨_,
    _,
    h280,
    (p272.join p276),
    b280,
    k280,
    x276⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
