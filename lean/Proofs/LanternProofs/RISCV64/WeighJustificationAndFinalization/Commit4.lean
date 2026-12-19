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

def commit4Log (e : Env) (a : Args) : List Event := [
    rwEvent e 444 false (cell a (finalIndex a+4)) 8,
    rwEvent e 448 true (cell a 15) 8]


theorem runCommit4 (ha : admitted e m a) (he : Entry m a)
    (ok : source a ≠ 0)
    (load : u64At s.mem (cell a (finalIndex a+4)) = (a.words (finalIndex a+4)).toNat)
    (h : Ready e a.preset 444 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (source a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 452 v t ∧
      Segment e u s v t (commit4Log e a) ∧
      Wrote s.mem t.mem (cell a 15) 8 ((a.words (finalIndex a+4)).toNat) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (source a) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s444 := s
  have h444 : Ready e a.preset 444 u s444 := h
  have k444 : Held e s444 := keep
  have b444 : s444.mem = s.mem := rfl
  obtain ⟨u448,s448,h448,p444,z444⟩ := load8 h444 (by decide) (by decide)
    5 (by decide) 11 32 (by generalize a.preset = pr; cases pr <;> decide) (decode444 a.preset _ h444.board) (cell a (finalIndex a+4)) (cellSpan he (finalIndex a+4) (by have := srcOK ok;omega)).fit (cellSpan he (finalIndex a+4) (by have := srcOK ok;omega)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he (finalIndex a+4) (by have := srcOK ok;omega)).rd q hq))
    (by rw [g11];rw [srcEq ok];apply plusAddr (y:=32);unfold cell;omega)
  have x444 : s448.reg 5 = addr ((a.words (finalIndex a+4)).toNat) :=
    z444.value.trans (congrArg addr (show readLE s444.mem (cell a (finalIndex a+4)) 8 = (a.words (finalIndex a+4)).toNat from by rw [b444];exact load))
  have m444 := z444.mem
  have k448 := k444.put z444 (by unfold Guard;decide)
  have b448 : s448.mem = s.mem := by rw [m444]
  obtain ⟨u452,s452,h452,p448,r448,wr448⟩ := storeOutput ha h448 (by decide) (by decide)
    5 17 120 (by generalize a.preset = pr; cases pr <;> decide) (decode448 a.preset _ h448.board)
    (cellSpan he 15 (by decide)).fit ((cellSpan he 15 (by decide)).aligned) (by rw [z444.other 17 (by decide),g17];apply plusAddr (y:=120);unfold cell;omega)
    (cellSpan he 15 (by decide)).wr (x:=(a.words (finalIndex a+4)).toNat) x444 (a.words (finalIndex a+4)).toNat_lt
  have k452 : Held e s452 := fun d hd ne => (r448 _).trans (k448 d hd ne)
  rw [b448] at wr448
  have b452 := wr448
  exact ⟨_,
    _,
    h452,
    (p444.join p448),
    b452,
    k452,
    (by rw [r448 10, z444.other 10 (by decide), g10]),
    (by rw [r448 11, z444.other 11 (by decide), g11]),
    (by rw [r448 12, z444.other 12 (by decide), g12]),
    (by rw [r448 14, z444.other 14 (by decide), g14]),
    (by rw [r448 16, z444.other 16 (by decide), g16]),
    (by rw [r448 17, z444.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
