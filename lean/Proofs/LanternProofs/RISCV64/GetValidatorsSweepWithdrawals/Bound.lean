import LanternProofs.ValidatorSweepMatching
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetValidatorsSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def boundLog (e : Env) (a : Args) : List Event := [
    rwEvent e 104 false (a.out+8) 8,
    quiet e 108]


theorem runBound (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 104 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.validators))
    (g29 : s.reg 29 = addr (maximum a))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (idx)) :
    ∃ v t, Ready e a.mode (if maximum a ≤ k then 612 else 112) v t ∧
      Segment e u s v t (boundLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.validators) ∧
      t.reg 29 = addr (maximum a) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (idx) ∧
      t.reg 5 = addr (k) := by
  let s104 := s
  have h104 : Ready e a.mode 104 u s104 := h
  have k104 : Held e s104 := keep
  have b104 : s104.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u108,s108,h108,p104,z104⟩ := load8 h104 (by decide) (by decide)
    5 (by decide) 14 8 (by generalize a.mode = pr; cases pr <;> decide) (decode104 a.mode _ h104.board) (a.out+8) (outSpan he (off:=8) (by decide) (by decide)).fit ((outSpan he (off:=8) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=8) (by decide) (by decide)).wr q hq)).1)
    (by rw [g14];exact (BitVec.ofNat_add (a.out) 8).symm)
  have x104 : s108.reg 5 = addr (k) :=
    z104.value.trans (congrArg addr (show readLE s104.mem (a.out+8) 8 = k from by rw [b104];exact pub.done.2))
  have m104 := z104.mem
  have k108 := k104.put z104 (by unfold Guard;decide)
  have b108 : s108.mem = s.mem := by rw [m104]
  obtain ⟨u112,s112,h112,p108,m108,r108⟩ := jump108 h108 (maximum a ≤ k) (by rw [x104,addrVal hk,z104.other 29 (by decide),g29,addrVal (maxLt a)])
  have k112 : Held e s112 := fun d hd ne => (r108 _).trans (k108 d hd ne)
  have b112 : s112.mem = s.mem := by rw [m108];exact b108
  exact ⟨_,
    _,
    h112,
    (p104.join p108),
    b112,
    k112,
    (by rw [r108 10, z104.other 10 (by decide), g10]),
    (by rw [r108 12, z104.other 12 (by decide), g12]),
    (by rw [r108 14, z104.other 14 (by decide), g14]),
    (by rw [r108 28, z104.other 28 (by decide), g28]),
    (by rw [r108 31, z104.other 31 (by decide), g31]),
    (by rw [r108 6, z104.other 6 (by decide), g6]),
    (by rw [r108 7, z104.other 7 (by decide), g7]),
    (by rw [r108 29, z104.other 29 (by decide), g29]),
    (by rw [r108 30, z104.other 30 (by decide), g30]),
    (by rw [r108 15, z104.other 15 (by decide), g15]),
    (by rw [r108 5, x104])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
