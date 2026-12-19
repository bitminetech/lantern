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

def commit2Log (e : Env) (a : Args) : List Event := [
    rwEvent e 428 false (cell a (finalIndex a+2)) 8,
    rwEvent e 432 true (cell a 13) 8]


theorem runCommit2 (ha : admitted e m a) (he : Entry m a)
    (ok : source a ≠ 0)
    (load : u64At s.mem (cell a (finalIndex a+2)) = (a.words (finalIndex a+2)).toNat)
    (h : Ready e a.preset 428 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (source a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 436 v t ∧
      Segment e u s v t (commit2Log e a) ∧
      Wrote s.mem t.mem (cell a 13) 8 ((a.words (finalIndex a+2)).toNat) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (source a) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s428 := s
  have h428 : Ready e a.preset 428 u s428 := h
  have k428 : Held e s428 := keep
  have b428 : s428.mem = s.mem := rfl
  obtain ⟨u432,s432,h432,p428,z428⟩ := load8 h428 (by decide) (by decide)
    5 (by decide) 11 16 (by generalize a.preset = pr; cases pr <;> decide) (decode428 a.preset _ h428.board) (cell a (finalIndex a+2)) (cellSpan he (finalIndex a+2) (by have := srcOK ok;omega)).fit (cellSpan he (finalIndex a+2) (by have := srcOK ok;omega)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he (finalIndex a+2) (by have := srcOK ok;omega)).rd q hq))
    (by rw [g11];rw [srcEq ok];apply plusAddr (y:=16);unfold cell;omega)
  have x428 : s432.reg 5 = addr ((a.words (finalIndex a+2)).toNat) :=
    z428.value.trans (congrArg addr (show readLE s428.mem (cell a (finalIndex a+2)) 8 = (a.words (finalIndex a+2)).toNat from by rw [b428];exact load))
  have m428 := z428.mem
  have k432 := k428.put z428 (by unfold Guard;decide)
  have b432 : s432.mem = s.mem := by rw [m428]
  obtain ⟨u436,s436,h436,p432,r432,wr432⟩ := storeOutput ha h432 (by decide) (by decide)
    5 17 104 (by generalize a.preset = pr; cases pr <;> decide) (decode432 a.preset _ h432.board)
    (cellSpan he 13 (by decide)).fit ((cellSpan he 13 (by decide)).aligned) (by rw [z428.other 17 (by decide),g17];apply plusAddr (y:=104);unfold cell;omega)
    (cellSpan he 13 (by decide)).wr (x:=(a.words (finalIndex a+2)).toNat) x428 (a.words (finalIndex a+2)).toNat_lt
  have k436 : Held e s436 := fun d hd ne => (r432 _).trans (k432 d hd ne)
  rw [b432] at wr432
  have b436 := wr432
  exact ⟨_,
    _,
    h436,
    (p428.join p432),
    b436,
    k436,
    (by rw [r432 10, z428.other 10 (by decide), g10]),
    (by rw [r432 11, z428.other 11 (by decide), g11]),
    (by rw [r432 12, z428.other 12 (by decide), g12]),
    (by rw [r432 14, z428.other 14 (by decide), g14]),
    (by rw [r432 16, z428.other 16 (by decide), g16]),
    (by rw [r432 17, z428.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
