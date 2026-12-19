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
def rateLog (e : Env) (a : Args) : List Event := [
    rwEvent e 104 false (a.config+200) 8]


theorem runRate (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem 0)
    (h : Ready e a.preset 104 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.config+192))
    (g13 : s.reg 13 = addr (a.out))
    (g17 : s.reg 17 = addr (a.validators))
    (g7 : s.reg 7 = addr (field a))
    (g14 : s.reg 14 = addr (current a))
    (_g12 : s.reg 12 = addr (0))
    (g28 : s.reg 28 = addr (flagsField a)) :
    ∃ v t, Ready e a.preset 108 v t ∧
      Segment e u s v t (rateLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.config+192) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 17 = addr (a.validators) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 12 = addr (a.rate.toNat) ∧
      t.reg 28 = addr (flagsField a) := by
  let s104 := s
  have h104 : Ready e a.preset 104 u s104 := h
  have k104 : Held e s104 := keep
  have b104 : s104.mem = s.mem := rfl
  obtain ⟨u108,s108,h108,p104,z104⟩ := load8 h104 (by decide) (by decide)
    12 (by decide) 11 8 (by generalize a.preset = pr; cases pr <;> decide) (decode104 a.preset _ h104.board) (a.config+200) (configSpan he (off:=200) (by decide)).fit (configSpan he (off:=200) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((configSpan he (off:=200) (by decide)).rd q hq))
    (by rw [g11];exact (BitVec.ofNat_add (a.config+192) 8).symm)
  have x104 : s108.reg 12 = addr (a.rate.toNat) :=
    z104.value.trans (congrArg addr (show readLE s104.mem (a.config+200) 8 = a.rate.toNat from by rw [b104];exact (read.read (Nat.zero_le _) (configSpan he (off:=200) (by decide)).toInput).trans he.rate))
  have m104 := z104.mem
  have k108 := k104.put z104 (by unfold Guard;decide)
  have b108 : s108.mem = s.mem := by rw [m104]
  exact ⟨_,
    _,
    h108,
    p104,
    b108,
    k108,
    (by rw [z104.other 10 (by decide), g10]),
    (by rw [z104.other 11 (by decide), g11]),
    (by rw [z104.other 13 (by decide), g13]),
    (by rw [z104.other 17 (by decide), g17]),
    (by rw [z104.other 7 (by decide), g7]),
    (by rw [z104.other 14 (by decide), g14]),
    x104,
    (by rw [z104.other 28 (by decide), g28])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
