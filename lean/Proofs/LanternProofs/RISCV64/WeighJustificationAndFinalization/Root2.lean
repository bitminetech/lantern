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

def root2Log (e : Env) (a : Args) : List Event := [
    rwEvent e 552 false (table a (rowIndex a) 2) 8,
    rwEvent e 556 true (cell a 9) 8]


theorem runRoot2 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (table a (rowIndex a) 2) = (a.roots (rowIndex a) 2).toNat)
    (h : Ready e a.preset 552 u s)
    (keep : Held e s)
    (g12 : s.reg 12 = addr (rowBase a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 560 v t ∧
      Segment e u s v t (root2Log e a) ∧
      Wrote s.mem t.mem (cell a 9) 8 ((a.roots (rowIndex a) 2).toNat) ∧
      Held e t ∧
      t.reg 12 = addr (rowBase a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 17 = addr (header a) := by
  let s552 := s
  have h552 : Ready e a.preset 552 u s552 := h
  have k552 : Held e s552 := keep
  have b552 : s552.mem = s.mem := rfl
  obtain ⟨u556,s556,h556,p552,z552⟩ := load8 h552 (by decide) (by decide)
    5 (by decide) 12 200 (by generalize a.preset = pr; cases pr <;> decide) (decode552 a.preset _ h552.board) (table a (rowIndex a) 2) (tableSpan he (rowIndex a) 2 (indexLt a) (by decide)).fit (tableSpan he (rowIndex a) 2 (indexLt a) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((tableSpan he (rowIndex a) 2 (indexLt a) (by decide)).rd q hq))
    (by rw [g12];apply plusAddr (y:=200);unfold rowBase table;omega)
  have x552 : s556.reg 5 = addr ((a.roots (rowIndex a) 2).toNat) :=
    z552.value.trans (congrArg addr (show readLE s552.mem (table a (rowIndex a) 2) 8 = (a.roots (rowIndex a) 2).toNat from by rw [b552];exact load))
  have m552 := z552.mem
  have k556 := k552.put z552 (by unfold Guard;decide)
  have b556 : s556.mem = s.mem := by rw [m552]
  obtain ⟨u560,s560,h560,p556,r556,wr556⟩ := storeOutput ha h556 (by decide) (by decide)
    5 17 72 (by generalize a.preset = pr; cases pr <;> decide) (decode556 a.preset _ h556.board)
    (cellSpan he 9 (by decide)).fit ((cellSpan he 9 (by decide)).aligned) (by rw [z552.other 17 (by decide),g17];apply plusAddr (y:=72);unfold cell;omega)
    (cellSpan he 9 (by decide)).wr (x:=(a.roots (rowIndex a) 2).toNat) x552 (a.roots (rowIndex a) 2).toNat_lt
  have k560 : Held e s560 := fun d hd ne => (r556 _).trans (k556 d hd ne)
  rw [b556] at wr556
  have b560 := wr556
  exact ⟨_,
    _,
    h560,
    (p552.join p556),
    b560,
    k560,
    (by rw [r556 12, z552.other 12 (by decide), g12]),
    (by rw [r556 14, z552.other 14 (by decide), g14]),
    (by rw [r556 17, z552.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
