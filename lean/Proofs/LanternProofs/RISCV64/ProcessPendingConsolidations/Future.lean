import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.RISCV64.ProcessPendingConsolidations.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessPendingConsolidations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessPendingConsolidations

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
def futureLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 80 false (record a (src a idx)+120) 8,
    quiet e 84]


theorem runFuture (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem xs)
    (hi : idx < a.count)
    (h : Ready e a.mode 80 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (following a))
    (g28 : s.reg 28 = addr (queueField a))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (src a idx))
    (g5 : s.reg 5 = addr (record a (src a idx))) :
    ∃ v t, Ready e a.mode (if following a < withdraw a idx then 176 else 88) v t ∧
      Segment e u s v t (futureLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (ticket a idx) ∧
      t.reg 12 = addr (a.count - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (following a) ∧
      t.reg 28 = addr (queueField a) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 17 = addr (src a idx) ∧
      t.reg 5 = addr (record a (src a idx)) := by
  let s80 := s
  have h80 : Ready e a.mode 80 u s80 := h
  have k80 : Held e s80 := keep
  have b80 : s80.mem = s.mem := rfl
  obtain ⟨u84,s84,h84,p80,z80⟩ := load8 h80 (by decide) (by decide)
    16 (by decide) 5 120 (by generalize a.mode = pr; cases pr <;> decide) (decode80 a.mode _ h80.board) (record a (src a idx)+120) (itemAligned he hi (off:=120) (by decide) (by decide)).fit (itemAligned he hi (off:=120) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemAligned he hi (off:=120) (by decide) (by decide)).rd q hq))
    (by rw [g5];exact (BitVec.ofNat_add (record a (src a idx)) 120).symm)
  have x80 : s84.reg 16 = addr (withdraw a idx) :=
    z80.value.trans (congrArg addr (show readLE s80.mem (record a (src a idx)+120) 8 = withdraw a idx from by rw [b80];exact (read.read (itemAligned he hi (off:=120) (by decide) (by decide)).toInput).trans (rows he hi).2.1))
  have m80 := z80.mem
  have k84 := k80.put z80 (by unfold Guard;decide)
  have b84 : s84.mem = s.mem := by rw [m80]
  obtain ⟨u88,s88,h88,p84,m84,r84⟩ := jump84 h84 (following a < withdraw a idx) (by rw [z80.other 14 (by decide),g14,x80,addrVal (followingLt a),addrVal (withdrawLt ..)])
  have k88 : Held e s88 := fun d hd ne => (r84 _).trans (k84 d hd ne)
  have b88 : s88.mem = s.mem := by rw [m84];exact b84
  exact ⟨_,
    _,
    h88,
    (p80.join p84),
    b88,
    k88,
    (by rw [r84 10, z80.other 10 (by decide), g10]),
    (by rw [r84 11, z80.other 11 (by decide), g11]),
    (by rw [r84 12, z80.other 12 (by decide), g12]),
    (by rw [r84 13, z80.other 13 (by decide), g13]),
    (by rw [r84 14, z80.other 14 (by decide), g14]),
    (by rw [r84 28, z80.other 28 (by decide), g28]),
    (by rw [r84 7, z80.other 7 (by decide), g7]),
    (by rw [r84 17, z80.other 17 (by decide), g17]),
    (by rw [r84 5, z80.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
