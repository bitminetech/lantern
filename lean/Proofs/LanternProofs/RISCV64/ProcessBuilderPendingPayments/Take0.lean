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
def take0Log (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 220 false (pay a (7 * idx+1+0)) 8]


theorem runTake0 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (pay a (7 * idx+1+0)) = (a.words (7 * idx+1+0)).toNat)
    (_hi : idx < slots a)
    (h : Ready e a.preset 220 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (pay a (7 * idx)))
    (g12 : s.reg 12 = addr (slots a - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (quorum a))
    (g15 : s.reg 15 = addr (entryAt a (a.count+k)))
    (g16 : s.reg 16 = addr (a.count+k))
    (g28 : s.reg 28 = addr (header a)) :
    ∃ v t, Ready e a.preset 224 v t ∧
      Segment e u s v t (take0Log e a idx) ∧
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
      t.reg 5 = addr ((a.words (7 * idx+1+0)).toNat) := by
  let s220 := s
  have h220 : Ready e a.preset 220 u s220 := h
  have k220 : Held e s220 := keep
  have b220 : s220.mem = s.mem := rfl
  obtain ⟨u224,s224,h224,p220,z220⟩ := load8 h220 (by decide) (by decide)
    5 (by decide) 11 8 (by generalize a.preset = pr; cases pr <;> decide) (decode220 a.preset _ h220.board) (pay a (7 * idx+1+0)) (paySpan he (i:=7 * idx+1+0) (by omega)).fit (paySpan he (i:=7 * idx+1+0) (by omega)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((paySpan he (i:=7 * idx+1+0) (by omega)).rd q hq))
    (by rw [g11];apply plusAddr (y:=8);unfold pay;omega)
  have x220 : s224.reg 5 = addr ((a.words (7 * idx+1+0)).toNat) :=
    z220.value.trans (congrArg addr (show readLE s220.mem (pay a (7 * idx+1+0)) 8 = (a.words (7 * idx+1+0)).toNat from by rw [b220];exact load))
  have m220 := z220.mem
  have k224 := k220.put z220 (by unfold Guard;decide)
  have b224 : s224.mem = s.mem := by rw [m220]
  exact ⟨_,
    _,
    h224,
    p220,
    b224,
    k224,
    (by rw [z220.other 10 (by decide), g10]),
    (by rw [z220.other 11 (by decide), g11]),
    (by rw [z220.other 12 (by decide), g12]),
    (by rw [z220.other 13 (by decide), g13]),
    (by rw [z220.other 14 (by decide), g14]),
    (by rw [z220.other 15 (by decide), g15]),
    (by rw [z220.other 16 (by decide), g16]),
    (by rw [z220.other 28 (by decide), g28]),
    x220⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
