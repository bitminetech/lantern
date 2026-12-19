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

def commit1Log (e : Env) (a : Args) : List Event := [
    rwEvent e 420 false (cell a (finalIndex a+1)) 8,
    rwEvent e 424 true (cell a 12) 8]


theorem runCommit1 (ha : admitted e m a) (he : Entry m a)
    (ok : source a ≠ 0)
    (load : u64At s.mem (cell a (finalIndex a+1)) = (a.words (finalIndex a+1)).toNat)
    (h : Ready e a.preset 420 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (source a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 428 v t ∧
      Segment e u s v t (commit1Log e a) ∧
      Wrote s.mem t.mem (cell a 12) 8 ((a.words (finalIndex a+1)).toNat) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (source a) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s420 := s
  have h420 : Ready e a.preset 420 u s420 := h
  have k420 : Held e s420 := keep
  have b420 : s420.mem = s.mem := rfl
  obtain ⟨u424,s424,h424,p420,z420⟩ := load8 h420 (by decide) (by decide)
    5 (by decide) 11 8 (by generalize a.preset = pr; cases pr <;> decide) (decode420 a.preset _ h420.board) (cell a (finalIndex a+1)) (cellSpan he (finalIndex a+1) (by have := srcOK ok;omega)).fit (cellSpan he (finalIndex a+1) (by have := srcOK ok;omega)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he (finalIndex a+1) (by have := srcOK ok;omega)).rd q hq))
    (by rw [g11];rw [srcEq ok];apply plusAddr (y:=8);unfold cell;omega)
  have x420 : s424.reg 5 = addr ((a.words (finalIndex a+1)).toNat) :=
    z420.value.trans (congrArg addr (show readLE s420.mem (cell a (finalIndex a+1)) 8 = (a.words (finalIndex a+1)).toNat from by rw [b420];exact load))
  have m420 := z420.mem
  have k424 := k420.put z420 (by unfold Guard;decide)
  have b424 : s424.mem = s.mem := by rw [m420]
  obtain ⟨u428,s428,h428,p424,r424,wr424⟩ := storeOutput ha h424 (by decide) (by decide)
    5 17 96 (by generalize a.preset = pr; cases pr <;> decide) (decode424 a.preset _ h424.board)
    (cellSpan he 12 (by decide)).fit ((cellSpan he 12 (by decide)).aligned) (by rw [z420.other 17 (by decide),g17];apply plusAddr (y:=96);unfold cell;omega)
    (cellSpan he 12 (by decide)).wr (x:=(a.words (finalIndex a+1)).toNat) x420 (a.words (finalIndex a+1)).toNat_lt
  have k428 : Held e s428 := fun d hd ne => (r424 _).trans (k424 d hd ne)
  rw [b424] at wr424
  have b428 := wr424
  exact ⟨_,
    _,
    h428,
    (p420.join p424),
    b428,
    k428,
    (by rw [r424 10, z420.other 10 (by decide), g10]),
    (by rw [r424 11, z420.other 11 (by decide), g11]),
    (by rw [r424 12, z420.other 12 (by decide), g12]),
    (by rw [r424 14, z420.other 14 (by decide), g14]),
    (by rw [r424 16, z420.other 16 (by decide), g16]),
    (by rw [r424 17, z420.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
