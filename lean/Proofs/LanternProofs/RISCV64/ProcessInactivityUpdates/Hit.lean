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
def hitLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 172 false (dest a idx) 8,
    quiet e 176]


theorem runHit (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem idx)
    (hi : idx < a.validators)
    (h : Ready e a.preset 172 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g12 : s.reg 12 = addr (recovery a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (current a))
    (g15 : s.reg 15 = addr (atFlag a idx))
    (g16 : s.reg 16 = addr (dest a idx))
    (g17 : s.reg 17 = addr (a.validators - idx)) :
    ∃ v t, Ready e a.preset (if (a.scores idx).toNat = 0 then 228 else 180) v t ∧
      Segment e u s v t (hitLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (biasPtr a) ∧
      t.reg 12 = addr (recovery a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 15 = addr (atFlag a idx) ∧
      t.reg 16 = addr (dest a idx) ∧
      t.reg 17 = addr (a.validators - idx) ∧
      t.reg 5 = addr ((a.scores idx).toNat) := by
  let s172 := s
  have h172 : Ready e a.preset 172 u s172 := h
  have k172 : Held e s172 := keep
  have b172 : s172.mem = s.mem := rfl
  obtain ⟨u176,s176,h176,p172,z172⟩ := load8 h172 (by decide) (by decide)
    5 (by decide) 16 0 (by generalize a.preset = pr; cases pr <;> decide) (decode172 a.preset _ h172.board) (dest a idx) (destSpan he hi).fit (destSpan he hi).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((destSpan he hi).rd q hq))
    (by rw [g16];exact BitVec.add_zero _)
  have x172 : s176.reg 5 = addr ((a.scores idx).toNat) :=
    z172.value.trans (congrArg addr (show readLE s172.mem (dest a idx) 8 = (a.scores idx).toNat from by rw [b172];exact read.score hi))
  have m172 := z172.mem
  have k176 := k172.put z172 (by unfold Guard;decide)
  have b176 : s176.mem = s.mem := by rw [m172]
  obtain ⟨u180,s180,h180,p176,m176,r176⟩ := jump176 h176 ((a.scores idx).toNat = 0) (by rw [x172,show s176.reg 0 = 0 from rfl];exact addrZero (a.scores idx).toNat_lt)
  have k180 : Held e s180 := fun d hd ne => (r176 _).trans (k176 d hd ne)
  have b180 : s180.mem = s.mem := by rw [m176];exact b176
  exact ⟨_,
    _,
    h180,
    (p172.join p176),
    b180,
    k180,
    (by rw [r176 10, z172.other 10 (by decide), g10]),
    (by rw [r176 11, z172.other 11 (by decide), g11]),
    (by rw [r176 12, z172.other 12 (by decide), g12]),
    (by rw [r176 13, z172.other 13 (by decide), g13]),
    (by rw [r176 14, z172.other 14 (by decide), g14]),
    (by rw [r176 15, z172.other 15 (by decide), g15]),
    (by rw [r176 16, z172.other 16 (by decide), g16]),
    (by rw [r176 17, z172.other 17 (by decide), g17]),
    (by rw [r176 5, x172])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
