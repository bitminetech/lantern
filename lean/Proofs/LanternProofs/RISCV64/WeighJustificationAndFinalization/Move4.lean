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

def move4Log (e : Env) (a : Args) : List Event := [
    rwEvent e 488 false (cell a 10) 8,
    rwEvent e 492 true (cell a 5) 8]


theorem runMove4 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (cell a 10) = (a.words 10).toNat)
    (h : Ready e a.preset 488 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 496 v t ∧
      Segment e u s v t (move4Log e a) ∧
      Wrote s.mem t.mem (cell a 5) 8 ((a.words 10).toNat) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 17 = addr (header a) := by
  let s488 := s
  have h488 : Ready e a.preset 488 u s488 := h
  have k488 : Held e s488 := keep
  have b488 : s488.mem = s.mem := rfl
  obtain ⟨u492,s492,h492,p488,z488⟩ := load8 h488 (by decide) (by decide)
    5 (by decide) 17 80 (by generalize a.preset = pr; cases pr <;> decide) (decode488 a.preset _ h488.board) (cell a 10) (cellSpan he 10 (by decide)).fit (cellSpan he 10 (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he 10 (by decide)).rd q hq))
    (by rw [g17];apply plusAddr (y:=80);unfold cell;omega)
  have x488 : s492.reg 5 = addr ((a.words 10).toNat) :=
    z488.value.trans (congrArg addr (show readLE s488.mem (cell a 10) 8 = (a.words 10).toNat from by rw [b488];exact load))
  have m488 := z488.mem
  have k492 := k488.put z488 (by unfold Guard;decide)
  have b492 : s492.mem = s.mem := by rw [m488]
  obtain ⟨u496,s496,h496,p492,r492,wr492⟩ := storeOutput ha h492 (by decide) (by decide)
    5 17 40 (by generalize a.preset = pr; cases pr <;> decide) (decode492 a.preset _ h492.board)
    (cellSpan he 5 (by decide)).fit ((cellSpan he 5 (by decide)).aligned) (by rw [z488.other 17 (by decide),g17];apply plusAddr (y:=40);unfold cell;omega)
    (cellSpan he 5 (by decide)).wr (x:=(a.words 10).toNat) x488 (a.words 10).toNat_lt
  have k496 : Held e s496 := fun d hd ne => (r492 _).trans (k492 d hd ne)
  rw [b492] at wr492
  have b496 := wr492
  exact ⟨_,
    _,
    h496,
    (p488.join p492),
    b496,
    k496,
    (by rw [r492 10, z488.other 10 (by decide), g10]),
    (by rw [r492 12, z488.other 12 (by decide), g12]),
    (by rw [r492 14, z488.other 14 (by decide), g14]),
    (by rw [r492 17, z488.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
