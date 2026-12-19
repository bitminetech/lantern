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
def invalidLog (e : Env) (a : Args) : List Event := [
    quiet e 292,
    rwEvent e 296 true (a.out) 8,
    quiet e 300]


theorem runInvalid (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 292 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset 304 v t ∧
      Segment e u s v t (invalidLog e a) ∧
      Wrote s.mem t.mem (a.out) 8 (4) ∧
      Held e t ∧
      t.reg 10 = addr (0) := by
  let s292 := s
  have h292 : Ready e a.preset 292 u s292 := h
  have k292 : Held e s292 := keep
  have b292 : s292.mem = s.mem := rfl
  obtain ⟨u296,s296,h296,p292,z292⟩ := writeReg h292 (by decide) (by decide) (addi 5 0 4)
    (by generalize a.preset = pr; cases pr <;> decide) (decode292 a.preset _ h292.board) (lantern_store_size.retireAddi _ _ h292.agree h292.board 5 0 4) rfl 5 (by decide)
    (s292.reg 0 + (4 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h292.pc,h292.sp,rfl,rfl⟩)
  have x292 : s296.reg 5 = addr (4) := by rw [z292.value,show s292.reg 0 = 0 from rfl];rfl
  have m292 := z292.mem
  have k296 := k292.put z292 (by unfold Guard;decide)
  have b296 : s296.mem = s.mem := by rw [m292]
  obtain ⟨u300,s300,h300,p296,r296,wr296⟩ := storeOutput ha h296 (by decide) (by decide)
    5 13 0 (by generalize a.preset = pr; cases pr <;> decide) (decode296 a.preset _ h296.board)
    (outSpan he).fit ((outSpan he).aligned) (by rw [z292.other 13 (by decide),g13];exact BitVec.add_zero _)
    (outSpan he).wr (x:=4) x292 (by decide)
  have k300 : Held e s300 := fun d hd ne => (r296 _).trans (k296 d hd ne)
  rw [b296] at wr296
  have b300 := wr296
  obtain ⟨u304,s304,h304,p300,z300⟩ := writeReg h300 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode300 a.preset _ h300.board) (lantern_store_size.retireAddi _ _ h300.agree h300.board 10 0 0) rfl 10 (by decide)
    (s300.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h300.pc,h300.sp,rfl,rfl⟩)
  have x300 : s304.reg 10 = addr (0) := by rw [z300.value,show s300.reg 0 = 0 from rfl];rfl
  have m300 := z300.mem
  have k304 := k300.put z300 (by unfold Guard;decide)
  have b304 : Wrote s.mem s304.mem (a.out) 8 (4) := by rw [m300];exact b300
  exact ⟨_,
    _,
    h304,
    ((p292.join p296).join p300),
    b304,
    k304,
    x300⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
