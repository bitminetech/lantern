import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.RISCV64.GetPendingPartialWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetPendingPartialWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def bumpLog (e : Env) (a : Args) : List Event := [
    rwEvent e 556 false (a.out+32) 8,
    quiet e 560,
    rwEvent e 564 true (a.out+32) 8]


theorem runBump (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (count : u64At s.mem (a.out+32) = pos)
    (h : Ready e a.mode 556 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.validators))
    (g29 : s.reg 29 = addr (a.queued))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (pending a k)) :
    ∃ v t, Ready e a.mode 568 v t ∧
      Segment e u s v t (bumpLog e a) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem t.mem (a.out+32) 8 (pos+1) ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.validators) ∧
      t.reg 29 = addr (a.queued) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (pending a k) := by
  let s556 := s
  have h556 : Ready e a.mode 556 u s556 := h
  have k556 : Held e s556 := keep
  have b556 : s556.mem = s.mem := rfl
  obtain ⟨u560,s560,h560,p556,z556⟩ := load8 h556 (by decide) (by decide)
    5 (by decide) 14 32 (by generalize a.mode = pr; cases pr <;> decide) (decode556 a.mode _ h556.board) (a.out+32) (outSpan he (off:=32) (by decide) (by decide)).fit ((outSpan he (off:=32) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=32) (by decide) (by decide)).wr q hq)).1)
    (by rw [g14];exact (BitVec.ofNat_add (a.out) 32).symm)
  have x556 : s560.reg 5 = addr (pos) :=
    z556.value.trans (congrArg addr (show readLE s556.mem (a.out+32) 8 = pos from by rw [b556];exact count))
  have m556 := z556.mem
  have k560 := k556.put z556 (by unfold Guard;decide)
  have b560 : s560.mem = s.mem := by rw [m556]
  obtain ⟨u564,s564,h564,p560,z560⟩ := writeReg h560 (by decide) (by decide) (addi 5 5 1)
    (by generalize a.mode = pr; cases pr <;> decide) (decode560 a.mode _ h560.board) (lantern_store_size.retireAddi _ _ h560.agree h560.board 5 5 1) rfl 5 (by decide)
    (s560.reg 5 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h560.pc,h560.sp,rfl,rfl⟩)
  have x560 : s564.reg 5 = addr (pos+1) := by rw [z560.value,x556];exact (BitVec.ofNat_add pos 1).symm
  have m560 := z560.mem
  have k564 := k560.put z560 (by unfold Guard;decide)
  have b564 : s564.mem = s.mem := by rw [m560];exact b560
  obtain ⟨u568,s568,h568,p564,r564,wr564⟩ := storeOutput ha h564 (by decide) (by decide)
    5 14 32 (by generalize a.mode = pr; cases pr <;> decide) (decode564 a.mode _ h564.board)
    (outSpan he (off:=32) (by decide) (by decide)).fit ((outSpan he (off:=32) (by decide) (by decide)).aligned rfl) (by rw [z560.other 14 (by decide),z556.other 14 (by decide),g14];exact (BitVec.ofNat_add (a.out) 32).symm)
    (outSpan he (off:=32) (by decide) (by decide)).wr (x:=pos+1) x560 (by have := params a;omega)
  have k568 : Held e s568 := fun d hd ne => (r564 _).trans (k564 d hd ne)
  rw [b564] at wr564
  have b568 := wr564
  exact ⟨_,
    _,
    h568,
    ((p556.join p560).join p564),
    b568,
    k568,
    (by rw [r564 10, z560.other 10 (by decide), z556.other 10 (by decide), g10]),
    (by rw [r564 12, z560.other 12 (by decide), z556.other 12 (by decide), g12]),
    (by rw [r564 14, z560.other 14 (by decide), z556.other 14 (by decide), g14]),
    (by rw [r564 28, z560.other 28 (by decide), z556.other 28 (by decide), g28]),
    (by rw [r564 31, z560.other 31 (by decide), z556.other 31 (by decide), g31]),
    (by rw [r564 6, z560.other 6 (by decide), z556.other 6 (by decide), g6]),
    (by rw [r564 7, z560.other 7 (by decide), z556.other 7 (by decide), g7]),
    (by rw [r564 29, z560.other 29 (by decide), z556.other 29 (by decide), g29]),
    (by rw [r564 30, z560.other 30 (by decide), z556.other 30 (by decide), g30]),
    (by rw [r564 15, z560.other 15 (by decide), z556.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
