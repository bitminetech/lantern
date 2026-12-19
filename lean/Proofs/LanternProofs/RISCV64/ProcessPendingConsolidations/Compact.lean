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
def compactLog (e : Env) (a : Args) : List Event := [
    rwEvent e 188 false (queueField a) 8,
    quiet e 192]


theorem runCompact (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (queueField a) = a.pending)
    (h : Ready e a.mode 188 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out))
    (_g14 : s.reg 14 = addr (following a))
    (g28 : s.reg 28 = addr (queueField a))
    (_g7 : s.reg 7 = addr (field a)) :
    ∃ v t, Ready e a.mode 196 v t ∧
      Segment e u s v t (compactLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (ticket a 0) ∧
      t.reg 11 = addr (ticket a idx) ∧
      t.reg 12 = addr (a.count - idx) ∧
      t.reg 13 = addr (a.out) := by
  let s188 := s
  have h188 : Ready e a.mode 188 u s188 := h
  have k188 : Held e s188 := keep
  have b188 : s188.mem = s.mem := rfl
  obtain ⟨u192,s192,h192,p188,z188⟩ := load8 h188 (by decide) (by decide)
    5 (by decide) 28 0 (by generalize a.mode = pr; cases pr <;> decide) (decode188 a.mode _ h188.board) (queueField a) (queueSpan he (off:=0) (by decide)).fit (queueSpan he (off:=0) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((queueSpan he (off:=0) (by decide)).rd q hq))
    (by rw [g28];exact BitVec.add_zero _)
  have x188 : s192.reg 5 = addr (a.pending) :=
    z188.value.trans (congrArg addr (show readLE s188.mem (queueField a) 8 = a.pending from by rw [b188];exact load))
  have m188 := z188.mem
  have k192 := k188.put z188 (by unfold Guard;decide)
  have b192 : s192.mem = s.mem := by rw [m188]
  obtain ⟨u196,s196,h196,p192,z192⟩ := writeReg h192 (by decide) (by decide) (alu 10 10 5 .ADD)
    (by generalize a.mode = pr; cases pr <;> decide) (decode192 a.mode _ h192.board) (lantern_store_size.retireAdd _ _ h192.agree h192.board 10 10 5) rfl 10 (by decide)
    (s192.reg 10 + s192.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,rfl⟩)
  have x192 : s196.reg 10 = addr (ticket a 0) := by rw [z192.value,z188.other 10 (by decide),g10,x188];exact (BitVec.ofNat_add (a.state) (a.pending)).symm
  have m192 := z192.mem
  have k196 := k192.put z192 (by unfold Guard;decide)
  have b196 : s196.mem = s.mem := by rw [m192];exact b192
  exact ⟨_,
    _,
    h196,
    (p188.join p192),
    b196,
    k196,
    x192,
    (by rw [z192.other 11 (by decide), z188.other 11 (by decide), g11]),
    (by rw [z192.other 12 (by decide), z188.other 12 (by decide), g12]),
    (by rw [z192.other 13 (by decide), z188.other 13 (by decide), g13])⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
