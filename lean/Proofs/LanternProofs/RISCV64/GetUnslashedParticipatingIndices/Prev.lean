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

def prevLog (e : Env) (a : Args) : List Event := [
    rwEvent e 92 false (flagsField a) 8,
    quiet e 96]


theorem runPrev (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem)
    (h : Ready e a.preset 92 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.epoch))
    (g13 : s.reg 13 = addr (a.bit))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (flagsField a)) :
    ∃ v t, Ready e a.preset 104 v t ∧
      Segment e u s v t (prevLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.epoch) ∧
      t.reg 13 = addr (a.bit) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (flagsField a) ∧
      t.reg 11 = addr (a.prev) := by
  let s92 := s
  have h92 : Ready e a.preset 92 u s92 := h
  have k92 : Held e s92 := keep
  have b92 : s92.mem = s.mem := rfl
  obtain ⟨u96,s96,h96,p92,z92⟩ := load8 h92 (by decide) (by decide)
    11 (by decide) 7 0 (by generalize a.preset = pr; cases pr <;> decide) (decode92 a.preset _ h92.board) (flagsField a) (flagsSpan he (off:=0) (by decide) (by decide)).fit (flagsSpan he (off:=0) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((flagsSpan he (off:=0) (by decide) (by decide)).rd q hq))
    (by rw [g7];exact BitVec.add_zero _)
  have x92 : s96.reg 11 = addr (a.prev) :=
    z92.value.trans (congrArg addr (show readLE s92.mem (flagsField a) 8 = a.prev from by rw [b92];exact (read.read he (flagsSpan he (off:=0) (by decide) (by decide)).toInput).trans he.prevRef))
  have m92 := z92.mem
  have k96 := k92.put z92 (by unfold Guard;decide)
  have b96 : s96.mem = s.mem := by rw [m92]
  obtain ⟨u100,s100,h100,p96,m96,r96⟩ := jump96 h96
  have k100 : Held e s100 := fun d hd ne => (r96 _).trans (k96 d hd ne)
  have b100 : s100.mem = s.mem := by rw [m96];exact b96
  exact ⟨_,
    _,
    h100,
    (p92.join p96),
    b100,
    k100,
    (by rw [r96 10, z92.other 10 (by decide), g10]),
    (by rw [r96 12, z92.other 12 (by decide), g12]),
    (by rw [r96 13, z92.other 13 (by decide), g13]),
    (by rw [r96 14, z92.other 14 (by decide), g14]),
    (by rw [r96 15, z92.other 15 (by decide), g15]),
    (by rw [r96 6, z92.other 6 (by decide), g6]),
    (by rw [r96 7, z92.other 7 (by decide), g7]),
    (by rw [r96 11, x92])⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
