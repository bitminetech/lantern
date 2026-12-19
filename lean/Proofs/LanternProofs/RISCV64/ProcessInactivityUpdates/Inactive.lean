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
def inactiveLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 188 false (source a idx+88) 1,
    quiet e 192]


theorem runInactive (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem idx)
    (hi : idx < a.validators)
    (h : Ready e a.preset 188 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g12 : s.reg 12 = addr (recovery a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (current a))
    (g15 : s.reg 15 = addr (atFlag a idx))
    (g16 : s.reg 16 = addr (dest a idx))
    (g17 : s.reg 17 = addr (a.validators - idx)) :
    ∃ v t, Ready e a.preset (if slashed a idx = false then 252 else 196) v t ∧
      Segment e u s v t (inactiveLog e a idx) ∧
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
  let s188 := s
  have h188 : Ready e a.preset 188 u s188 := h
  have k188 : Held e s188 := keep
  have b188 : s188.mem = s.mem := rfl
  obtain ⟨u192,s192,h192,p188,z188⟩ := load1 h188 (by decide) (by decide)
    5 (by decide) 10 88 (by generalize a.preset = pr; cases pr <;> decide) (decode188 a.preset _ h188.board) (source a idx+88) (itemSpan he hi (off:=88) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=88) (n:=1) (by decide)).rd q hq))
    (by rw [g10];exact (BitVec.ofNat_add (source a idx) 88).symm)
  have x188 : s192.reg 5 = addr (u8At m (source a idx+88)) :=
    z188.value.trans (congrArg addr (show readLE s188.mem (source a idx+88) 1 = u8At m (source a idx+88) from by rw [b188];exact (read.read (Nat.le_of_lt hi) (itemSpan he hi (off:=88) (n:=1) (by decide))).trans (byteEq _ _)))
  have m188 := z188.mem
  have k192 := k188.put z188 (by unfold Guard;decide)
  have b192 : s192.mem = s.mem := by rw [m188]
  obtain ⟨u196,s196,h196,p192,m192,r192⟩ := jump192 h192 (slashed a idx = false) (by rw [x188,show s192.reg 0 = 0 from rfl];exact rowZero he hi)
  have k196 : Held e s196 := fun d hd ne => (r192 _).trans (k192 d hd ne)
  have b196 : s196.mem = s.mem := by rw [m192];exact b192
  exact ⟨_,
    _,
    h196,
    (p188.join p192),
    b196,
    k196,
    (by rw [r192 10, z188.other 10 (by decide), g10]),
    (by rw [r192 11, z188.other 11 (by decide), g11]),
    (by rw [r192 12, z188.other 12 (by decide), g12]),
    (by rw [r192 13, z188.other 13 (by decide), g13]),
    (by rw [r192 14, z188.other 14 (by decide), g14]),
    (by rw [r192 15, z188.other 15 (by decide), g15]),
    (by rw [r192 16, z188.other 16 (by decide), g16]),
    (by rw [r192 17, z188.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
