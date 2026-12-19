import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def take2Log (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 236 false (pay a (7 * idx+1+2)) 8]


theorem runTake2 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (pay a (7 * idx+1+2)) = (a.words (7 * idx+1+2)).toNat)
    (_hi : idx < slots a)
    (h : Ready e a.preset 236 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (pay a (7 * idx)))
    (g12 : s.reg 12 = addr (slots a - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (quorum a))
    (g15 : s.reg 15 = addr (entryAt a (a.count+k)))
    (g16 : s.reg 16 = addr (a.count+k))
    (g28 : s.reg 28 = addr (header a)) :
    ∃ v t, Ready e a.preset 240 v t ∧
      Segment e u s v t (take2Log e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (pay a (7 * idx)) ∧
      t.reg 12 = addr (slots a - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (quorum a) ∧
      t.reg 15 = addr (entryAt a (a.count+k)) ∧
      t.reg 16 = addr (a.count+k) ∧
      t.reg 28 = addr (header a) ∧
      t.reg 5 = addr ((a.words (7 * idx+1+2)).toNat) := by
  let s236 := s
  have h236 : Ready e a.preset 236 u s236 := h
  have k236 : Held e s236 := keep
  have b236 : s236.mem = s.mem := rfl
  obtain ⟨u240,s240,h240,p236,z236⟩ := load8 h236 (by decide) (by decide)
    5 (by decide) 11 24 (by generalize a.preset = pr; cases pr <;> decide) (decode236 a.preset _ h236.board) (pay a (7 * idx+1+2)) (paySpan he (i:=7 * idx+1+2) (by omega)).fit (paySpan he (i:=7 * idx+1+2) (by omega)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((paySpan he (i:=7 * idx+1+2) (by omega)).rd q hq))
    (by rw [g11];apply plusAddr (y:=24);unfold pay;omega)
  have x236 : s240.reg 5 = addr ((a.words (7 * idx+1+2)).toNat) :=
    z236.value.trans (congrArg addr (show readLE s236.mem (pay a (7 * idx+1+2)) 8 = (a.words (7 * idx+1+2)).toNat from by rw [b236];exact load))
  have m236 := z236.mem
  have k240 := k236.put z236 (by unfold Guard;decide)
  have b240 : s240.mem = s.mem := by rw [m236]
  exact ⟨_,
    _,
    h240,
    p236,
    b240,
    k240,
    (by rw [z236.other 10 (by decide), g10]),
    (by rw [z236.other 11 (by decide), g11]),
    (by rw [z236.other 12 (by decide), g12]),
    (by rw [z236.other 13 (by decide), g13]),
    (by rw [z236.other 14 (by decide), g14]),
    (by rw [z236.other 15 (by decide), g15]),
    (by rw [z236.other 16 (by decide), g16]),
    (by rw [z236.other 28 (by decide), g28]),
    x236⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
