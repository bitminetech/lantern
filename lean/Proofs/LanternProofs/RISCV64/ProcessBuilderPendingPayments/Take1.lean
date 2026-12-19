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
def take1Log (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 228 false (pay a (7 * idx+1+1)) 8]


theorem runTake1 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (pay a (7 * idx+1+1)) = (a.words (7 * idx+1+1)).toNat)
    (_hi : idx < slots a)
    (h : Ready e a.preset 228 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (pay a (7 * idx)))
    (g12 : s.reg 12 = addr (slots a - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (quorum a))
    (g15 : s.reg 15 = addr (entryAt a (a.count+k)))
    (g16 : s.reg 16 = addr (a.count+k))
    (g28 : s.reg 28 = addr (header a)) :
    ∃ v t, Ready e a.preset 232 v t ∧
      Segment e u s v t (take1Log e a idx) ∧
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
      t.reg 5 = addr ((a.words (7 * idx+1+1)).toNat) := by
  let s228 := s
  have h228 : Ready e a.preset 228 u s228 := h
  have k228 : Held e s228 := keep
  have b228 : s228.mem = s.mem := rfl
  obtain ⟨u232,s232,h232,p228,z228⟩ := load8 h228 (by decide) (by decide)
    5 (by decide) 11 16 (by generalize a.preset = pr; cases pr <;> decide) (decode228 a.preset _ h228.board) (pay a (7 * idx+1+1)) (paySpan he (i:=7 * idx+1+1) (by omega)).fit (paySpan he (i:=7 * idx+1+1) (by omega)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((paySpan he (i:=7 * idx+1+1) (by omega)).rd q hq))
    (by rw [g11];apply plusAddr (y:=16);unfold pay;omega)
  have x228 : s232.reg 5 = addr ((a.words (7 * idx+1+1)).toNat) :=
    z228.value.trans (congrArg addr (show readLE s228.mem (pay a (7 * idx+1+1)) 8 = (a.words (7 * idx+1+1)).toNat from by rw [b228];exact load))
  have m228 := z228.mem
  have k232 := k228.put z228 (by unfold Guard;decide)
  have b232 : s232.mem = s.mem := by rw [m228]
  exact ⟨_,
    _,
    h232,
    p228,
    b232,
    k232,
    (by rw [z228.other 10 (by decide), g10]),
    (by rw [z228.other 11 (by decide), g11]),
    (by rw [z228.other 12 (by decide), g12]),
    (by rw [z228.other 13 (by decide), g13]),
    (by rw [z228.other 14 (by decide), g14]),
    (by rw [z228.other 15 (by decide), g15]),
    (by rw [z228.other 16 (by decide), g16]),
    (by rw [z228.other 28 (by decide), g28]),
    x228⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
