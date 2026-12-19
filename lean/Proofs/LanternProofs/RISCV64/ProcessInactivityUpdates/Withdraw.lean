import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessInactivityUpdates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessInactivityUpdates

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def withdrawLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 196 false (source a idx+120) 8,
    quiet e 200]


theorem runWithdraw (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem idx)
    (hi : idx < a.validators)
    (h : Ready e a.preset 196 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g12 : s.reg 12 = addr (recovery a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (current a))
    (g15 : s.reg 15 = addr (atFlag a idx))
    (g16 : s.reg 16 = addr (dest a idx))
    (g17 : s.reg 17 = addr (a.validators - idx)) :
    ∃ v t, Ready e a.preset (if withdraw a idx ≤ current a then 252 else 204) v t ∧
      Segment e u s v t (withdrawLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (biasPtr a) ∧
      t.reg 12 = addr (recovery a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 15 = addr (atFlag a idx) ∧
      t.reg 16 = addr (dest a idx) ∧
      t.reg 17 = addr (a.validators - idx) := by
  let s196 := s
  have h196 : Ready e a.preset 196 u s196 := h
  have k196 : Held e s196 := keep
  have b196 : s196.mem = s.mem := rfl
  obtain ⟨u200,s200,h200,p196,z196⟩ := load8 h196 (by decide) (by decide)
    5 (by decide) 10 120 (by generalize a.preset = pr; cases pr <;> decide) (decode196 a.preset _ h196.board) (source a idx+120) (itemAligned he hi (off:=120) (by decide) (by decide)).fit (itemAligned he hi (off:=120) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemAligned he hi (off:=120) (by decide) (by decide)).rd q hq))
    (by rw [g10];exact (BitVec.ofNat_add (source a idx) 120).symm)
  have x196 : s200.reg 5 = addr (withdraw a idx) :=
    z196.value.trans (congrArg addr (show readLE s196.mem (source a idx+120) 8 = withdraw a idx from by rw [b196];exact (read.read (Nat.le_of_lt hi) (itemAligned he hi (off:=120) (by decide) (by decide)).toInput).trans (rowValues he hi).2.2.1))
  have m196 := z196.mem
  have k200 := k196.put z196 (by unfold Guard;decide)
  have b200 : s200.mem = s.mem := by rw [m196]
  obtain ⟨u204,s204,h204,p200,m200,r200⟩ := jump200 h200 (withdraw a idx ≤ current a) (by rw [z196.other 14 (by decide),g14,x196,addrVal (currentLt a),addrVal (show withdraw a idx < 2^64 by rw [← (rowValues he hi).2.2.1];exact GetIndexForNewBuilder.u64At_lt _ _)])
  have k204 : Held e s204 := fun d hd ne => (r200 _).trans (k200 d hd ne)
  have b204 : s204.mem = s.mem := by rw [m200];exact b200
  exact ⟨_,
    _,
    h204,
    (p196.join p200),
    b204,
    k204,
    (by rw [r200 10, z196.other 10 (by decide), g10]),
    (by rw [r200 11, z196.other 11 (by decide), g11]),
    (by rw [r200 12, z196.other 12 (by decide), g12]),
    (by rw [r200 13, z196.other 13 (by decide), g13]),
    (by rw [r200 14, z196.other 14 (by decide), g14]),
    (by rw [r200 15, z196.other 15 (by decide), g15]),
    (by rw [r200 16, z196.other 16 (by decide), g16]),
    (by rw [r200 17, z196.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
