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
def weightLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 212 false (pay a (7 * idx)) 8,
    quiet e 216]


theorem runWeight (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (pay a (7 * idx)) = weight a idx)
    (_hi : idx < slots a)
    (ok : total a < 2^64)
    (h : Ready e a.preset 212 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (pay a (7 * idx)))
    (g12 : s.reg 12 = addr (slots a - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (quorum a))
    (g15 : s.reg 15 = addr (entryAt a (a.count+k)))
    (g16 : s.reg 16 = addr (a.count+k))
    (g28 : s.reg 28 = addr (header a)) :
    ∃ v t, Ready e a.preset (if weight a idx < quorum a then 268 else 220) v t ∧
      Segment e u s v t (weightLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (pay a (7 * idx)) ∧
      t.reg 12 = addr (slots a - idx) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (quorum a) ∧
      t.reg 15 = addr (entryAt a (a.count+k)) ∧
      t.reg 16 = addr (a.count+k) ∧
      t.reg 28 = addr (header a) := by
  let s212 := s
  have h212 : Ready e a.preset 212 u s212 := h
  have k212 : Held e s212 := keep
  have b212 : s212.mem = s.mem := rfl
  obtain ⟨u216,s216,h216,p212,z212⟩ := load8 h212 (by decide) (by decide)
    5 (by decide) 11 0 (by generalize a.preset = pr; cases pr <;> decide) (decode212 a.preset _ h212.board) (pay a (7 * idx)) (paySpan he (i:=7 * idx) (by omega)).fit (paySpan he (i:=7 * idx) (by omega)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((paySpan he (i:=7 * idx) (by omega)).rd q hq))
    (by rw [g11];exact BitVec.add_zero _)
  have x212 : s216.reg 5 = addr (weight a idx) :=
    z212.value.trans (congrArg addr (show readLE s212.mem (pay a (7 * idx)) 8 = weight a idx from by rw [b212];exact load))
  have m212 := z212.mem
  have k216 := k212.put z212 (by unfold Guard;decide)
  have b216 : s216.mem = s.mem := by rw [m212]
  obtain ⟨u220,s220,h220,p216,m216,r216⟩ := jump216 h216 (weight a idx < quorum a) (by rw [x212,z212.other 14 (by decide),g14,addrVal (show weight a idx < 2^64 from (a.words _).toNat_lt),addrVal (quorumLt a ok)])
  have k220 : Held e s220 := fun d hd ne => (r216 _).trans (k216 d hd ne)
  have b220 : s220.mem = s.mem := by rw [m216];exact b216
  exact ⟨_,
    _,
    h220,
    (p212.join p216),
    b220,
    k220,
    (by rw [r216 10, z212.other 10 (by decide), g10]),
    (by rw [r216 11, z212.other 11 (by decide), g11]),
    (by rw [r216 12, z212.other 12 (by decide), g12]),
    (by rw [r216 13, z212.other 13 (by decide), g13]),
    (by rw [r216 14, z212.other 14 (by decide), g14]),
    (by rw [r216 15, z212.other 15 (by decide), g15]),
    (by rw [r216 16, z212.other 16 (by decide), g16]),
    (by rw [r216 28, z212.other 28 (by decide), g28])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
