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

def move2Log (e : Env) (a : Args) : List Event := [
    rwEvent e 472 false (cell a 8) 8,
    rwEvent e 476 true (cell a 3) 8]


theorem runMove2 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (cell a 8) = (a.words 8).toNat)
    (h : Ready e a.preset 472 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 480 v t ∧
      Segment e u s v t (move2Log e a) ∧
      Wrote s.mem t.mem (cell a 3) 8 ((a.words 8).toNat) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 17 = addr (header a) := by
  let s472 := s
  have h472 : Ready e a.preset 472 u s472 := h
  have k472 : Held e s472 := keep
  have b472 : s472.mem = s.mem := rfl
  obtain ⟨u476,s476,h476,p472,z472⟩ := load8 h472 (by decide) (by decide)
    5 (by decide) 17 64 (by generalize a.preset = pr; cases pr <;> decide) (decode472 a.preset _ h472.board) (cell a 8) (cellSpan he 8 (by decide)).fit (cellSpan he 8 (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he 8 (by decide)).rd q hq))
    (by rw [g17];apply plusAddr (y:=64);unfold cell;omega)
  have x472 : s476.reg 5 = addr ((a.words 8).toNat) :=
    z472.value.trans (congrArg addr (show readLE s472.mem (cell a 8) 8 = (a.words 8).toNat from by rw [b472];exact load))
  have m472 := z472.mem
  have k476 := k472.put z472 (by unfold Guard;decide)
  have b476 : s476.mem = s.mem := by rw [m472]
  obtain ⟨u480,s480,h480,p476,r476,wr476⟩ := storeOutput ha h476 (by decide) (by decide)
    5 17 24 (by generalize a.preset = pr; cases pr <;> decide) (decode476 a.preset _ h476.board)
    (cellSpan he 3 (by decide)).fit ((cellSpan he 3 (by decide)).aligned) (by rw [z472.other 17 (by decide),g17];apply plusAddr (y:=24);unfold cell;omega)
    (cellSpan he 3 (by decide)).wr (x:=(a.words 8).toNat) x472 (a.words 8).toNat_lt
  have k480 : Held e s480 := fun d hd ne => (r476 _).trans (k476 d hd ne)
  rw [b476] at wr476
  have b480 := wr476
  exact ⟨_,
    _,
    h480,
    (p472.join p476),
    b480,
    k480,
    (by rw [r476 10, z472.other 10 (by decide), g10]),
    (by rw [r476 12, z472.other 12 (by decide), g12]),
    (by rw [r476 14, z472.other 14 (by decide), g14]),
    (by rw [r476 17, z472.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
