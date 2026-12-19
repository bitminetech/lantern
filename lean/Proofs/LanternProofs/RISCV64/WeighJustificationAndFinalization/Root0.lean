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

def root0Log (e : Env) (a : Args) : List Event := [
    rwEvent e 536 false (table a (rowIndex a) 0) 8,
    rwEvent e 540 true (cell a 7) 8]


theorem runRoot0 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (table a (rowIndex a) 0) = (a.roots (rowIndex a) 0).toNat)
    (h : Ready e a.preset 536 u s)
    (keep : Held e s)
    (g12 : s.reg 12 = addr (rowBase a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 544 v t ∧
      Segment e u s v t (root0Log e a) ∧
      Wrote s.mem t.mem (cell a 7) 8 ((a.roots (rowIndex a) 0).toNat) ∧
      Held e t ∧
      t.reg 12 = addr (rowBase a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 17 = addr (header a) := by
  let s536 := s
  have h536 : Ready e a.preset 536 u s536 := h
  have k536 : Held e s536 := keep
  have b536 : s536.mem = s.mem := rfl
  obtain ⟨u540,s540,h540,p536,z536⟩ := load8 h536 (by decide) (by decide)
    5 (by decide) 12 184 (by generalize a.preset = pr; cases pr <;> decide) (decode536 a.preset _ h536.board) (table a (rowIndex a) 0) (tableSpan he (rowIndex a) 0 (indexLt a) (by decide)).fit (tableSpan he (rowIndex a) 0 (indexLt a) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((tableSpan he (rowIndex a) 0 (indexLt a) (by decide)).rd q hq))
    (by rw [g12];apply plusAddr (y:=184);unfold rowBase table;omega)
  have x536 : s540.reg 5 = addr ((a.roots (rowIndex a) 0).toNat) :=
    z536.value.trans (congrArg addr (show readLE s536.mem (table a (rowIndex a) 0) 8 = (a.roots (rowIndex a) 0).toNat from by rw [b536];exact load))
  have m536 := z536.mem
  have k540 := k536.put z536 (by unfold Guard;decide)
  have b540 : s540.mem = s.mem := by rw [m536]
  obtain ⟨u544,s544,h544,p540,r540,wr540⟩ := storeOutput ha h540 (by decide) (by decide)
    5 17 56 (by generalize a.preset = pr; cases pr <;> decide) (decode540 a.preset _ h540.board)
    (cellSpan he 7 (by decide)).fit ((cellSpan he 7 (by decide)).aligned) (by rw [z536.other 17 (by decide),g17];apply plusAddr (y:=56);unfold cell;omega)
    (cellSpan he 7 (by decide)).wr (x:=(a.roots (rowIndex a) 0).toNat) x536 (a.roots (rowIndex a) 0).toNat_lt
  have k544 : Held e s544 := fun d hd ne => (r540 _).trans (k540 d hd ne)
  rw [b540] at wr540
  have b544 := wr540
  exact ⟨_,
    _,
    h544,
    (p536.join p540),
    b544,
    k544,
    (by rw [r540 12, z536.other 12 (by decide), g12]),
    (by rw [r540 14, z536.other 14 (by decide), g14]),
    (by rw [r540 17, z536.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
