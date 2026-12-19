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
def aliasLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 88 false (ticket a idx+8) 8,
    quiet e 92]


theorem runAlias (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem xs)
    (hi : idx < a.count)
    (h : Ready e a.mode 88 u s)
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
    ∃ v t, Ready e a.mode (if src a idx = dst a idx then 164 else 96) v t ∧
      Segment e u s v t (aliasLog e a idx) ∧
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
      t.reg 5 = addr (record a (src a idx)) ∧
      t.reg 15 = addr (dst a idx) := by
  let s88 := s
  have h88 : Ready e a.mode 88 u s88 := h
  have k88 : Held e s88 := keep
  have b88 : s88.mem = s.mem := rfl
  obtain ⟨u92,s92,h92,p88,z88⟩ := load8 h88 (by decide) (by decide)
    15 (by decide) 11 8 (by generalize a.mode = pr; cases pr <;> decide) (decode88 a.mode _ h88.board) (ticket a idx+8) (ticketSpan he hi (off:=8) (by decide)).fit (ticketSpan he hi (off:=8) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((ticketSpan he hi (off:=8) (by decide)).rd q hq))
    (by rw [g11];exact (BitVec.ofNat_add (ticket a idx) 8).symm)
  have x88 : s92.reg 15 = addr (dst a idx) :=
    z88.value.trans (congrArg addr (show readLE s88.mem (ticket a idx+8) 8 = dst a idx from by rw [b88];exact (read.read (ticketSpan he hi (off:=8) (by decide)).toInput).trans (he.queue idx hi).2))
  have m88 := z88.mem
  have k92 := k88.put z88 (by unfold Guard;decide)
  have b92 : s92.mem = s.mem := by rw [m88]
  obtain ⟨u96,s96,h96,p92,m92,r92⟩ := jump92 h92 (src a idx = dst a idx) (by rw [z88.other 17 (by decide),g17,x88];exact (sameAddr (srcLt ..) (dstLt ..)))
  have k96 : Held e s96 := fun d hd ne => (r92 _).trans (k92 d hd ne)
  have b96 : s96.mem = s.mem := by rw [m92];exact b92
  exact ⟨_,
    _,
    h96,
    (p88.join p92),
    b96,
    k96,
    (by rw [r92 10, z88.other 10 (by decide), g10]),
    (by rw [r92 11, z88.other 11 (by decide), g11]),
    (by rw [r92 12, z88.other 12 (by decide), g12]),
    (by rw [r92 13, z88.other 13 (by decide), g13]),
    (by rw [r92 14, z88.other 14 (by decide), g14]),
    (by rw [r92 28, z88.other 28 (by decide), g28]),
    (by rw [r92 7, z88.other 7 (by decide), g7]),
    (by rw [r92 17, z88.other 17 (by decide), g17]),
    (by rw [r92 5, z88.other 5 (by decide), g5]),
    (by rw [r92 15, x88])⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
