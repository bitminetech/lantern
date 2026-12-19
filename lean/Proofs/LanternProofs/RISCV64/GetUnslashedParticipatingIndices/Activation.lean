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

def activationLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 136 false (source a idx+104) 8,
    quiet e 140]


theorem runActivation (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem)
    (hi : idx < a.validators)
    (h : Ready e a.preset 136 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (atFlag a idx))
    (g12 : s.reg 12 = addr (a.epoch))
    (g13 : s.reg 13 = addr (a.bit))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (j)) :
    ∃ v t, Ready e a.preset (if a.epoch < activation m a idx then 192 else 144) v t ∧
      Segment e u s v t (activationLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (atFlag a idx) ∧
      t.reg 12 = addr (a.epoch) ∧
      t.reg 13 = addr (a.bit) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (j) := by
  let s136 := s
  have h136 : Ready e a.preset 136 u s136 := h
  have k136 : Held e s136 := keep
  have b136 : s136.mem = s.mem := rfl
  obtain ⟨u140,s140,h140,p136,z136⟩ := load8 h136 (by decide) (by decide)
    5 (by decide) 10 104 (by generalize a.preset = pr; cases pr <;> decide) (decode136 a.preset _ h136.board) (source a idx+104) (itemAligned he hi (off:=104) (by decide) (by decide)).fit (itemAligned he hi (off:=104) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemAligned he hi (off:=104) (by decide) (by decide)).rd q hq))
    (by rw [g10];exact (BitVec.ofNat_add (source a idx) 104).symm)
  have x136 : s140.reg 5 = addr (activation m a idx) :=
    z136.value.trans (congrArg addr (show readLE s136.mem (source a idx+104) 8 = activation m a idx from by rw [b136];exact (read.read he (itemAligned he hi (off:=104) (by decide) (by decide)).toInput).trans rfl))
  have m136 := z136.mem
  have k140 := k136.put z136 (by unfold Guard;decide)
  have b140 : s140.mem = s.mem := by rw [m136]
  obtain ⟨u144,s144,h144,p140,m140,r140⟩ := jump140 h140 (a.epoch < activation m a idx) (by rw [z136.other 12 (by decide),g12,x136,addrVal he.epochLt,addrVal (show activation m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have k144 : Held e s144 := fun d hd ne => (r140 _).trans (k140 d hd ne)
  have b144 : s144.mem = s.mem := by rw [m140];exact b140
  exact ⟨_,
    _,
    h144,
    (p136.join p140),
    b144,
    k144,
    (by rw [r140 10, z136.other 10 (by decide), g10]),
    (by rw [r140 11, z136.other 11 (by decide), g11]),
    (by rw [r140 12, z136.other 12 (by decide), g12]),
    (by rw [r140 13, z136.other 13 (by decide), g13]),
    (by rw [r140 14, z136.other 14 (by decide), g14]),
    (by rw [r140 15, z136.other 15 (by decide), g15]),
    (by rw [r140 16, z136.other 16 (by decide), g16]),
    (by rw [r140 17, z136.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
