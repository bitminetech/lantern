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

def move0Log (e : Env) (a : Args) : List Event := [
    rwEvent e 456 false (cell a 6) 8,
    rwEvent e 460 true (cell a 1) 8]


theorem runMove0 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (cell a 6) = (a.words 6).toNat)
    (h : Ready e a.preset 456 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 464 v t ∧
      Segment e u s v t (move0Log e a) ∧
      Wrote s.mem t.mem (cell a 1) 8 ((a.words 6).toNat) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 17 = addr (header a) := by
  let s456 := s
  have h456 : Ready e a.preset 456 u s456 := h
  have k456 : Held e s456 := keep
  have b456 : s456.mem = s.mem := rfl
  obtain ⟨u460,s460,h460,p456,z456⟩ := load8 h456 (by decide) (by decide)
    5 (by decide) 17 48 (by generalize a.preset = pr; cases pr <;> decide) (decode456 a.preset _ h456.board) (cell a 6) (cellSpan he 6 (by decide)).fit (cellSpan he 6 (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he 6 (by decide)).rd q hq))
    (by rw [g17];apply plusAddr (y:=48);unfold cell;omega)
  have x456 : s460.reg 5 = addr ((a.words 6).toNat) :=
    z456.value.trans (congrArg addr (show readLE s456.mem (cell a 6) 8 = (a.words 6).toNat from by rw [b456];exact load))
  have m456 := z456.mem
  have k460 := k456.put z456 (by unfold Guard;decide)
  have b460 : s460.mem = s.mem := by rw [m456]
  obtain ⟨u464,s464,h464,p460,r460,wr460⟩ := storeOutput ha h460 (by decide) (by decide)
    5 17 8 (by generalize a.preset = pr; cases pr <;> decide) (decode460 a.preset _ h460.board)
    (cellSpan he 1 (by decide)).fit ((cellSpan he 1 (by decide)).aligned) (by rw [z456.other 17 (by decide),g17];apply plusAddr (y:=8);unfold cell;omega)
    (cellSpan he 1 (by decide)).wr (x:=(a.words 6).toNat) x456 (a.words 6).toNat_lt
  have k464 : Held e s464 := fun d hd ne => (r460 _).trans (k460 d hd ne)
  rw [b460] at wr460
  have b464 := wr460
  exact ⟨_,
    _,
    h464,
    (p456.join p460),
    b464,
    k464,
    (by rw [r460 10, z456.other 10 (by decide), g10]),
    (by rw [r460 12, z456.other 12 (by decide), g12]),
    (by rw [r460 14, z456.other 14 (by decide), g14]),
    (by rw [r460 17, z456.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
