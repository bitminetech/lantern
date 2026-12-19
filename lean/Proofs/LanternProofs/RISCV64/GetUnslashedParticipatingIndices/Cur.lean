import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetUnslashedParticipatingIndices

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)

def curLog (e : Env) (a : Args) : List Event := [
    rwEvent e 100 false (flagsField a+16) 8]


theorem runCur (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem)
    (h : Ready e a.preset 100 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.epoch))
    (g13 : s.reg 13 = addr (a.bit))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (flagsField a)) :
    ∃ v t, Ready e a.preset 104 v t ∧
      Segment e u s v t (curLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.epoch) ∧
      t.reg 13 = addr (a.bit) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (flagsField a) ∧
      t.reg 11 = addr (a.cur) := by
  let s100 := s
  have h100 : Ready e a.preset 100 u s100 := h
  have k100 : Held e s100 := keep
  have b100 : s100.mem = s.mem := rfl
  obtain ⟨u104,s104,h104,p100,z100⟩ := load8 h100 (by decide) (by decide)
    11 (by decide) 7 16 (by generalize a.preset = pr; cases pr <;> decide) (decode100 a.preset _ h100.board) (flagsField a+16) (flagsSpan he (off:=16) (by decide) (by decide)).fit (flagsSpan he (off:=16) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((flagsSpan he (off:=16) (by decide) (by decide)).rd q hq))
    (by rw [g7];exact (BitVec.ofNat_add (flagsField a) 16).symm)
  have x100 : s104.reg 11 = addr (a.cur) :=
    z100.value.trans (congrArg addr (show readLE s100.mem (flagsField a+16) 8 = a.cur from by rw [b100];exact (read.read he (flagsSpan he (off:=16) (by decide) (by decide)).toInput).trans he.curRef))
  have m100 := z100.mem
  have k104 := k100.put z100 (by unfold Guard;decide)
  have b104 : s104.mem = s.mem := by rw [m100]
  exact ⟨_,
    _,
    h104,
    p100,
    b104,
    k104,
    (by rw [z100.other 10 (by decide), g10]),
    (by rw [z100.other 12 (by decide), g12]),
    (by rw [z100.other 13 (by decide), g13]),
    (by rw [z100.other 14 (by decide), g14]),
    (by rw [z100.other 15 (by decide), g15]),
    (by rw [z100.other 6 (by decide), g6]),
    (by rw [z100.other 7 (by decide), g7]),
    x100⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
