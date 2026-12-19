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
def take3Log (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 244 false (pay a (7 * idx+1+3)) 8]


theorem runTake3 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (pay a (7 * idx+1+3)) = (a.words (7 * idx+1+3)).toNat)
    (_hi : idx < slots a)
    (h : Ready e a.preset 244 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (pay a (7 * idx)))
    (g12 : s.reg 12 = addr (slots a - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (quorum a))
    (g15 : s.reg 15 = addr (entryAt a (a.count+k)))
    (g16 : s.reg 16 = addr (a.count+k))
    (g28 : s.reg 28 = addr (header a)) :
    ∃ v t, Ready e a.preset 248 v t ∧
      Segment e u s v t (take3Log e a idx) ∧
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
      t.reg 5 = addr ((a.words (7 * idx+1+3)).toNat) := by
  let s244 := s
  have h244 : Ready e a.preset 244 u s244 := h
  have k244 : Held e s244 := keep
  have b244 : s244.mem = s.mem := rfl
  obtain ⟨u248,s248,h248,p244,z244⟩ := load8 h244 (by decide) (by decide)
    5 (by decide) 11 32 (by generalize a.preset = pr; cases pr <;> decide) (decode244 a.preset _ h244.board) (pay a (7 * idx+1+3)) (paySpan he (i:=7 * idx+1+3) (by omega)).fit (paySpan he (i:=7 * idx+1+3) (by omega)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((paySpan he (i:=7 * idx+1+3) (by omega)).rd q hq))
    (by rw [g11];apply plusAddr (y:=32);unfold pay;omega)
  have x244 : s248.reg 5 = addr ((a.words (7 * idx+1+3)).toNat) :=
    z244.value.trans (congrArg addr (show readLE s244.mem (pay a (7 * idx+1+3)) 8 = (a.words (7 * idx+1+3)).toNat from by rw [b244];exact load))
  have m244 := z244.mem
  have k248 := k244.put z244 (by unfold Guard;decide)
  have b248 : s248.mem = s.mem := by rw [m244]
  exact ⟨_,
    _,
    h248,
    p244,
    b248,
    k248,
    (by rw [z244.other 10 (by decide), g10]),
    (by rw [z244.other 11 (by decide), g11]),
    (by rw [z244.other 12 (by decide), g12]),
    (by rw [z244.other 13 (by decide), g13]),
    (by rw [z244.other 14 (by decide), g14]),
    (by rw [z244.other 15 (by decide), g15]),
    (by rw [z244.other 16 (by decide), g16]),
    (by rw [z244.other 28 (by decide), g28]),
    x244⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
