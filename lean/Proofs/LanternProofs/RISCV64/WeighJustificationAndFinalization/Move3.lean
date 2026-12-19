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

def move3Log (e : Env) (a : Args) : List Event := [
    rwEvent e 480 false (cell a 9) 8,
    rwEvent e 484 true (cell a 4) 8]


theorem runMove3 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (cell a 9) = (a.words 9).toNat)
    (h : Ready e a.preset 480 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 488 v t ∧
      Segment e u s v t (move3Log e a) ∧
      Wrote s.mem t.mem (cell a 4) 8 ((a.words 9).toNat) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 17 = addr (header a) := by
  let s480 := s
  have h480 : Ready e a.preset 480 u s480 := h
  have k480 : Held e s480 := keep
  have b480 : s480.mem = s.mem := rfl
  obtain ⟨u484,s484,h484,p480,z480⟩ := load8 h480 (by decide) (by decide)
    5 (by decide) 17 72 (by generalize a.preset = pr; cases pr <;> decide) (decode480 a.preset _ h480.board) (cell a 9) (cellSpan he 9 (by decide)).fit (cellSpan he 9 (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he 9 (by decide)).rd q hq))
    (by rw [g17];apply plusAddr (y:=72);unfold cell;omega)
  have x480 : s484.reg 5 = addr ((a.words 9).toNat) :=
    z480.value.trans (congrArg addr (show readLE s480.mem (cell a 9) 8 = (a.words 9).toNat from by rw [b480];exact load))
  have m480 := z480.mem
  have k484 := k480.put z480 (by unfold Guard;decide)
  have b484 : s484.mem = s.mem := by rw [m480]
  obtain ⟨u488,s488,h488,p484,r484,wr484⟩ := storeOutput ha h484 (by decide) (by decide)
    5 17 32 (by generalize a.preset = pr; cases pr <;> decide) (decode484 a.preset _ h484.board)
    (cellSpan he 4 (by decide)).fit ((cellSpan he 4 (by decide)).aligned) (by rw [z480.other 17 (by decide),g17];apply plusAddr (y:=32);unfold cell;omega)
    (cellSpan he 4 (by decide)).wr (x:=(a.words 9).toNat) x480 (a.words 9).toNat_lt
  have k488 : Held e s488 := fun d hd ne => (r484 _).trans (k484 d hd ne)
  rw [b484] at wr484
  have b488 := wr484
  exact ⟨_,
    _,
    h488,
    (p480.join p484),
    b488,
    k488,
    (by rw [r484 10, z480.other 10 (by decide), g10]),
    (by rw [r484 12, z480.other 12 (by decide), g12]),
    (by rw [r484 14, z480.other 14 (by decide), g14]),
    (by rw [r484 17, z480.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
