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

def commit3Log (e : Env) (a : Args) : List Event := [
    rwEvent e 436 false (cell a (finalIndex a+3)) 8,
    rwEvent e 440 true (cell a 14) 8]


theorem runCommit3 (ha : admitted e m a) (he : Entry m a)
    (ok : source a ≠ 0)
    (load : u64At s.mem (cell a (finalIndex a+3)) = (a.words (finalIndex a+3)).toNat)
    (h : Ready e a.preset 436 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (source a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 444 v t ∧
      Segment e u s v t (commit3Log e a) ∧
      Wrote s.mem t.mem (cell a 14) 8 ((a.words (finalIndex a+3)).toNat) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (source a) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s436 := s
  have h436 : Ready e a.preset 436 u s436 := h
  have k436 : Held e s436 := keep
  have b436 : s436.mem = s.mem := rfl
  obtain ⟨u440,s440,h440,p436,z436⟩ := load8 h436 (by decide) (by decide)
    5 (by decide) 11 24 (by generalize a.preset = pr; cases pr <;> decide) (decode436 a.preset _ h436.board) (cell a (finalIndex a+3)) (cellSpan he (finalIndex a+3) (by have := srcOK ok;omega)).fit (cellSpan he (finalIndex a+3) (by have := srcOK ok;omega)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he (finalIndex a+3) (by have := srcOK ok;omega)).rd q hq))
    (by rw [g11];rw [srcEq ok];apply plusAddr (y:=24);unfold cell;omega)
  have x436 : s440.reg 5 = addr ((a.words (finalIndex a+3)).toNat) :=
    z436.value.trans (congrArg addr (show readLE s436.mem (cell a (finalIndex a+3)) 8 = (a.words (finalIndex a+3)).toNat from by rw [b436];exact load))
  have m436 := z436.mem
  have k440 := k436.put z436 (by unfold Guard;decide)
  have b440 : s440.mem = s.mem := by rw [m436]
  obtain ⟨u444,s444,h444,p440,r440,wr440⟩ := storeOutput ha h440 (by decide) (by decide)
    5 17 112 (by generalize a.preset = pr; cases pr <;> decide) (decode440 a.preset _ h440.board)
    (cellSpan he 14 (by decide)).fit ((cellSpan he 14 (by decide)).aligned) (by rw [z436.other 17 (by decide),g17];apply plusAddr (y:=112);unfold cell;omega)
    (cellSpan he 14 (by decide)).wr (x:=(a.words (finalIndex a+3)).toNat) x436 (a.words (finalIndex a+3)).toNat_lt
  have k444 : Held e s444 := fun d hd ne => (r440 _).trans (k440 d hd ne)
  rw [b440] at wr440
  have b444 := wr440
  exact ⟨_,
    _,
    h444,
    (p436.join p440),
    b444,
    k444,
    (by rw [r440 10, z436.other 10 (by decide), g10]),
    (by rw [r440 11, z436.other 11 (by decide), g11]),
    (by rw [r440 12, z436.other 12 (by decide), g12]),
    (by rw [r440 14, z436.other 14 (by decide), g14]),
    (by rw [r440 16, z436.other 16 (by decide), g16]),
    (by rw [r440 17, z436.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
