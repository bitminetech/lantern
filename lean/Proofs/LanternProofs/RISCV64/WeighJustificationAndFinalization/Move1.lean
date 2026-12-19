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

def move1Log (e : Env) (a : Args) : List Event := [
    rwEvent e 464 false (cell a 7) 8,
    rwEvent e 468 true (cell a 2) 8]


theorem runMove1 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (cell a 7) = (a.words 7).toNat)
    (h : Ready e a.preset 464 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 472 v t ∧
      Segment e u s v t (move1Log e a) ∧
      Wrote s.mem t.mem (cell a 2) 8 ((a.words 7).toNat) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 17 = addr (header a) := by
  let s464 := s
  have h464 : Ready e a.preset 464 u s464 := h
  have k464 : Held e s464 := keep
  have b464 : s464.mem = s.mem := rfl
  obtain ⟨u468,s468,h468,p464,z464⟩ := load8 h464 (by decide) (by decide)
    5 (by decide) 17 56 (by generalize a.preset = pr; cases pr <;> decide) (decode464 a.preset _ h464.board) (cell a 7) (cellSpan he 7 (by decide)).fit (cellSpan he 7 (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he 7 (by decide)).rd q hq))
    (by rw [g17];apply plusAddr (y:=56);unfold cell;omega)
  have x464 : s468.reg 5 = addr ((a.words 7).toNat) :=
    z464.value.trans (congrArg addr (show readLE s464.mem (cell a 7) 8 = (a.words 7).toNat from by rw [b464];exact load))
  have m464 := z464.mem
  have k468 := k464.put z464 (by unfold Guard;decide)
  have b468 : s468.mem = s.mem := by rw [m464]
  obtain ⟨u472,s472,h472,p468,r468,wr468⟩ := storeOutput ha h468 (by decide) (by decide)
    5 17 16 (by generalize a.preset = pr; cases pr <;> decide) (decode468 a.preset _ h468.board)
    (cellSpan he 2 (by decide)).fit ((cellSpan he 2 (by decide)).aligned) (by rw [z464.other 17 (by decide),g17];apply plusAddr (y:=16);unfold cell;omega)
    (cellSpan he 2 (by decide)).wr (x:=(a.words 7).toNat) x464 (a.words 7).toNat_lt
  have k472 : Held e s472 := fun d hd ne => (r468 _).trans (k468 d hd ne)
  rw [b468] at wr468
  have b472 := wr468
  exact ⟨_,
    _,
    h472,
    (p464.join p468),
    b472,
    k472,
    (by rw [r468 10, z464.other 10 (by decide), g10]),
    (by rw [r468 12, z464.other 12 (by decide), g12]),
    (by rw [r468 14, z464.other 14 (by decide), g14]),
    (by rw [r468 17, z464.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
