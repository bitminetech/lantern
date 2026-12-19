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
def exitcheckLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 144 false (source a idx+112) 8,
    quiet e 148]


theorem runExitCheck (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem idx)
    (hi : idx < a.validators)
    (h : Ready e a.preset 144 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g12 : s.reg 12 = addr (recovery a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (current a))
    (g15 : s.reg 15 = addr (atFlag a idx))
    (g16 : s.reg 16 = addr (dest a idx))
    (g17 : s.reg 17 = addr (a.validators - idx)) :
    ∃ v t, Ready e a.preset (if exitAt a idx < current a then 188 else 152) v t ∧
      Segment e u s v t (exitcheckLog e a idx) ∧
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
  let s144 := s
  have h144 : Ready e a.preset 144 u s144 := h
  have k144 : Held e s144 := keep
  have b144 : s144.mem = s.mem := rfl
  obtain ⟨u148,s148,h148,p144,z144⟩ := load8 h144 (by decide) (by decide)
    5 (by decide) 10 112 (by generalize a.preset = pr; cases pr <;> decide) (decode144 a.preset _ h144.board) (source a idx+112) (itemAligned he hi (off:=112) (by decide) (by decide)).fit (itemAligned he hi (off:=112) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemAligned he hi (off:=112) (by decide) (by decide)).rd q hq))
    (by rw [g10];exact (BitVec.ofNat_add (source a idx) 112).symm)
  have x144 : s148.reg 5 = addr (exitAt a idx) :=
    z144.value.trans (congrArg addr (show readLE s144.mem (source a idx+112) 8 = exitAt a idx from by rw [b144];exact (read.read (Nat.le_of_lt hi) (itemAligned he hi (off:=112) (by decide) (by decide)).toInput).trans (rowValues he hi).2.1))
  have m144 := z144.mem
  have k148 := k144.put z144 (by unfold Guard;decide)
  have b148 : s148.mem = s.mem := by rw [m144]
  obtain ⟨u152,s152,h152,p148,m148,r148⟩ := jump148 h148 (exitAt a idx < current a) (by rw [x144,z144.other 14 (by decide),g14,addrVal (show exitAt a idx < 2^64 by rw [← (rowValues he hi).2.1];exact GetIndexForNewBuilder.u64At_lt _ _),addrVal (currentLt a)])
  have k152 : Held e s152 := fun d hd ne => (r148 _).trans (k148 d hd ne)
  have b152 : s152.mem = s.mem := by rw [m148];exact b148
  exact ⟨_,
    _,
    h152,
    (p144.join p148),
    b152,
    k152,
    (by rw [r148 10, z144.other 10 (by decide), g10]),
    (by rw [r148 11, z144.other 11 (by decide), g11]),
    (by rw [r148 12, z144.other 12 (by decide), g12]),
    (by rw [r148 13, z144.other 13 (by decide), g13]),
    (by rw [r148 14, z144.other 14 (by decide), g14]),
    (by rw [r148 15, z144.other 15 (by decide), g15]),
    (by rw [r148 16, z144.other 16 (by decide), g16]),
    (by rw [r148 17, z144.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
