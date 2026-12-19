import LanternProofs.JustificationSpans
import LanternProofs.RISCV64.WeighJustificationAndFinalization.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def root1Log (e : Env) (a : Args) : List Event := [
    rwEvent e 544 false (table a (rowIndex a) 1) 8,
    rwEvent e 548 true (cell a 8) 8]


theorem runRoot1 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (table a (rowIndex a) 1) = (a.roots (rowIndex a) 1).toNat)
    (h : Ready e a.preset 544 u s)
    (keep : Held e s)
    (g12 : s.reg 12 = addr (rowBase a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 552 v t ∧
      Segment e u s v t (root1Log e a) ∧
      Wrote s.mem t.mem (cell a 8) 8 ((a.roots (rowIndex a) 1).toNat) ∧
      Held e t ∧
      t.reg 12 = addr (rowBase a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 17 = addr (header a) := by
  let s544 := s
  have h544 : Ready e a.preset 544 u s544 := h
  have k544 : Held e s544 := keep
  have b544 : s544.mem = s.mem := rfl
  obtain ⟨u548,s548,h548,p544,z544⟩ := load8 h544 (by decide) (by decide)
    5 (by decide) 12 192 (by generalize a.preset = pr; cases pr <;> decide) (decode544 a.preset _ h544.board) (table a (rowIndex a) 1) (tableSpan he (rowIndex a) 1 (indexLt a) (by decide)).fit (tableSpan he (rowIndex a) 1 (indexLt a) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((tableSpan he (rowIndex a) 1 (indexLt a) (by decide)).rd q hq))
    (by rw [g12];apply plusAddr (y:=192);unfold rowBase table;omega)
  have x544 : s548.reg 5 = addr ((a.roots (rowIndex a) 1).toNat) :=
    z544.value.trans (congrArg addr (show readLE s544.mem (table a (rowIndex a) 1) 8 = (a.roots (rowIndex a) 1).toNat from by rw [b544];exact load))
  have m544 := z544.mem
  have k548 := k544.put z544 (by unfold Guard;decide)
  have b548 : s548.mem = s.mem := by rw [m544]
  obtain ⟨u552,s552,h552,p548,r548,wr548⟩ := storeOutput ha h548 (by decide) (by decide)
    5 17 64 (by generalize a.preset = pr; cases pr <;> decide) (decode548 a.preset _ h548.board)
    (cellSpan he 8 (by decide)).fit ((cellSpan he 8 (by decide)).aligned) (by rw [z544.other 17 (by decide),g17];apply plusAddr (y:=64);unfold cell;omega)
    (cellSpan he 8 (by decide)).wr (x:=(a.roots (rowIndex a) 1).toNat) x544 (a.roots (rowIndex a) 1).toNat_lt
  have k552 : Held e s552 := fun d hd ne => (r548 _).trans (k548 d hd ne)
  rw [b548] at wr548
  have b552 := wr548
  exact ⟨_,
    _,
    h552,
    (p544.join p548),
    b552,
    k552,
    (by rw [r548 12, z544.other 12 (by decide), g12]),
    (by rw [r548 14, z544.other 14 (by decide), g14]),
    (by rw [r548 17, z544.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
