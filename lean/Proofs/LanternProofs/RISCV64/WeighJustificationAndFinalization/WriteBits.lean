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

def writebitsLog (e : Env) (a : Args) : List Event := [
    rwEvent e 452 true (cell a 0) 8]


theorem runWriteBits (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 452 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 456 v t ∧
      Segment e u s v t (writebitsLog e a) ∧
      Wrote s.mem t.mem (cell a 0) 8 (bits a) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 17 = addr (header a) := by
  let s452 := s
  have h452 : Ready e a.preset 452 u s452 := h
  have k452 : Held e s452 := keep
  have b452 : s452.mem = s.mem := rfl
  obtain ⟨u456,s456,h456,p452,r452,wr452⟩ := storeOutput ha h452 (by decide) (by decide)
    16 17 0 (by generalize a.preset = pr; cases pr <;> decide) (decode452 a.preset _ h452.board)
    (cellSpan he 0 (by decide)).fit ((cellSpan he 0 (by decide)).aligned) (by rw [g17];apply plusAddr (y:=0);unfold cell;omega)
    (cellSpan he 0 (by decide)).wr (x:=bits a) g16 (by have := bitsBound a;omega)
  have k456 : Held e s456 := fun d hd ne => (r452 _).trans (k452 d hd ne)
  rw [b452] at wr452
  have b456 := wr452
  exact ⟨_,
    _,
    h456,
    p452,
    b456,
    k456,
    (by rw [r452 10, g10]),
    (by rw [r452 12, g12]),
    (by rw [r452 14, g14]),
    (by rw [r452 17, g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
