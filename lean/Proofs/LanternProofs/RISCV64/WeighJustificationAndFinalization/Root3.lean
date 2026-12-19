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

def root3Log (e : Env) (a : Args) : List Event := [
    rwEvent e 560 false (table a (rowIndex a) 3) 8,
    rwEvent e 564 true (cell a 10) 8]


theorem runRoot3 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (table a (rowIndex a) 3) = (a.roots (rowIndex a) 3).toNat)
    (h : Ready e a.preset 560 u s)
    (keep : Held e s)
    (g12 : s.reg 12 = addr (rowBase a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 568 v t ∧
      Segment e u s v t (root3Log e a) ∧
      Wrote s.mem t.mem (cell a 10) 8 ((a.roots (rowIndex a) 3).toNat) ∧
      Held e t ∧
      t.reg 12 = addr (rowBase a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 17 = addr (header a) := by
  let s560 := s
  have h560 : Ready e a.preset 560 u s560 := h
  have k560 : Held e s560 := keep
  have b560 : s560.mem = s.mem := rfl
  obtain ⟨u564,s564,h564,p560,z560⟩ := load8 h560 (by decide) (by decide)
    5 (by decide) 12 208 (by generalize a.preset = pr; cases pr <;> decide) (decode560 a.preset _ h560.board) (table a (rowIndex a) 3) (tableSpan he (rowIndex a) 3 (indexLt a) (by decide)).fit (tableSpan he (rowIndex a) 3 (indexLt a) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((tableSpan he (rowIndex a) 3 (indexLt a) (by decide)).rd q hq))
    (by rw [g12];apply plusAddr (y:=208);unfold rowBase table;omega)
  have x560 : s564.reg 5 = addr ((a.roots (rowIndex a) 3).toNat) :=
    z560.value.trans (congrArg addr (show readLE s560.mem (table a (rowIndex a) 3) 8 = (a.roots (rowIndex a) 3).toNat from by rw [b560];exact load))
  have m560 := z560.mem
  have k564 := k560.put z560 (by unfold Guard;decide)
  have b564 : s564.mem = s.mem := by rw [m560]
  obtain ⟨u568,s568,h568,p564,r564,wr564⟩ := storeOutput ha h564 (by decide) (by decide)
    5 17 80 (by generalize a.preset = pr; cases pr <;> decide) (decode564 a.preset _ h564.board)
    (cellSpan he 10 (by decide)).fit ((cellSpan he 10 (by decide)).aligned) (by rw [z560.other 17 (by decide),g17];apply plusAddr (y:=80);unfold cell;omega)
    (cellSpan he 10 (by decide)).wr (x:=(a.roots (rowIndex a) 3).toNat) x560 (a.roots (rowIndex a) 3).toNat_lt
  have k568 : Held e s568 := fun d hd ne => (r564 _).trans (k564 d hd ne)
  rw [b564] at wr564
  have b568 := wr564
  exact ⟨_,
    _,
    h568,
    (p560.join p564),
    b568,
    k568,
    (by rw [r564 12, z560.other 12 (by decide), g12]),
    (by rw [r564 14, z560.other 14 (by decide), g14]),
    (by rw [r564 17, z560.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
