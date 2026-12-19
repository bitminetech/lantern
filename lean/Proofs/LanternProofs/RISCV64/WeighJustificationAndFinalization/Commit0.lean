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

def commit0Log (e : Env) (a : Args) : List Event := [
    rwEvent e 412 false (cell a (finalIndex a+0)) 8,
    rwEvent e 416 true (cell a 11) 8]


theorem runCommit0 (ha : admitted e m a) (he : Entry m a)
    (ok : source a ≠ 0)
    (load : u64At s.mem (cell a (finalIndex a+0)) = (a.words (finalIndex a+0)).toNat)
    (h : Ready e a.preset 412 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (source a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 420 v t ∧
      Segment e u s v t (commit0Log e a) ∧
      Wrote s.mem t.mem (cell a 11) 8 ((a.words (finalIndex a+0)).toNat) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (source a) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s412 := s
  have h412 : Ready e a.preset 412 u s412 := h
  have k412 : Held e s412 := keep
  have b412 : s412.mem = s.mem := rfl
  obtain ⟨u416,s416,h416,p412,z412⟩ := load8 h412 (by decide) (by decide)
    5 (by decide) 11 0 (by generalize a.preset = pr; cases pr <;> decide) (decode412 a.preset _ h412.board) (cell a (finalIndex a+0)) (cellSpan he (finalIndex a+0) (by have := srcOK ok;omega)).fit (cellSpan he (finalIndex a+0) (by have := srcOK ok;omega)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he (finalIndex a+0) (by have := srcOK ok;omega)).rd q hq))
    (by rw [g11];rw [srcEq ok];apply plusAddr (y:=0);unfold cell;omega)
  have x412 : s416.reg 5 = addr ((a.words (finalIndex a+0)).toNat) :=
    z412.value.trans (congrArg addr (show readLE s412.mem (cell a (finalIndex a+0)) 8 = (a.words (finalIndex a+0)).toNat from by rw [b412];exact load))
  have m412 := z412.mem
  have k416 := k412.put z412 (by unfold Guard;decide)
  have b416 : s416.mem = s.mem := by rw [m412]
  obtain ⟨u420,s420,h420,p416,r416,wr416⟩ := storeOutput ha h416 (by decide) (by decide)
    5 17 88 (by generalize a.preset = pr; cases pr <;> decide) (decode416 a.preset _ h416.board)
    (cellSpan he 11 (by decide)).fit ((cellSpan he 11 (by decide)).aligned) (by rw [z412.other 17 (by decide),g17];apply plusAddr (y:=88);unfold cell;omega)
    (cellSpan he 11 (by decide)).wr (x:=(a.words (finalIndex a+0)).toNat) x412 (a.words (finalIndex a+0)).toNat_lt
  have k420 : Held e s420 := fun d hd ne => (r416 _).trans (k416 d hd ne)
  rw [b416] at wr416
  have b420 := wr416
  exact ⟨_,
    _,
    h420,
    (p412.join p416),
    b420,
    k420,
    (by rw [r416 10, z412.other 10 (by decide), g10]),
    (by rw [r416 11, z412.other 11 (by decide), g11]),
    (by rw [r416 12, z412.other 12 (by decide), g12]),
    (by rw [r416 14, z412.other 14 (by decide), g14]),
    (by rw [r416 16, z412.other 16 (by decide), g16]),
    (by rw [r416 17, z412.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
