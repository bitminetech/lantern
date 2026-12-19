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

def wnLog (e : Env) (_a : Args) : List Event := [
    quiet e 228,
    quiet e 232,
    quiet e 236]


theorem runWN (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 228 u s)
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
    (g15 : s.reg 15 = addr (pending a k))
    (g17 : s.reg 17 = addr (idx))
    (g11 : s.reg 11 = addr (sum.toNat))
    (g13 : s.reg 13 = addr (dest a j))
    (g16 : s.reg 16 = addr (n+1)) :
    ∃ v t, Ready e a.mode 204 v t ∧
      Segment e u s v t (wnLog e a) ∧
      t.mem = s.mem ∧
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
      t.reg 15 = addr (pending a k) ∧
      t.reg 17 = addr (idx) ∧
      t.reg 11 = addr (sum.toNat) ∧
      t.reg 13 = addr (dest a (j+1)) ∧
      t.reg 16 = addr (n) := by
  let s228 := s
  have h228 : Ready e a.mode 228 u s228 := h
  have k228 : Held e s228 := keep
  have b228 : s228.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u232,s232,h232,p228,z228⟩ := writeReg h228 (by decide) (by decide) (addi 13 13 48)
    (by generalize a.mode = pr; cases pr <;> decide) (decode228 a.mode _ h228.board) (lantern_store_size.retireAddi _ _ h228.agree h228.board 13 13 48) rfl 13 (by decide)
    (s228.reg 13 + (48 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h228.pc,h228.sp,rfl,rfl⟩)
  have x228 : s232.reg 13 = addr (dest a (j+1)) := by rw [z228.value,g13];exact newCursor a.out j
  have m228 := z228.mem
  have k232 := k228.put z228 (by unfold Guard;decide)
  have b232 : s232.mem = s.mem := by rw [m228]
  obtain ⟨u236,s236,h236,p232,z232⟩ := writeReg h232 (by decide) (by decide) (addi 16 16 4095)
    (by generalize a.mode = pr; cases pr <;> decide) (decode232 a.mode _ h232.board) (lantern_store_size.retireAddi _ _ h232.agree h232.board 16 16 4095) rfl 16 (by decide)
    (s232.reg 16 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h232.pc,h232.sp,rfl,rfl⟩)
  have x232 : s236.reg 16 = addr (n) := by rw [z232.value,z228.other 16 (by decide),g16];rw [show addr (n+1) = addr n + addr 1 from BitVec.ofNat_add n 1,BitVec.add_assoc];exact BitVec.add_zero _
  have m232 := z232.mem
  have k236 := k232.put z232 (by unfold Guard;decide)
  have b236 : s236.mem = s.mem := by rw [m232];exact b232
  obtain ⟨u240,s240,h240,p236,m236,r236⟩ := jump236 h236
  have k240 : Held e s240 := fun d hd ne => (r236 _).trans (k236 d hd ne)
  have b240 : s240.mem = s.mem := by rw [m236];exact b236
  exact ⟨_,
    _,
    h240,
    ((p228.join p232).join p236),
    b240,
    k240,
    (by rw [r236 10, z232.other 10 (by decide), z228.other 10 (by decide), g10]),
    (by rw [r236 12, z232.other 12 (by decide), z228.other 12 (by decide), g12]),
    (by rw [r236 14, z232.other 14 (by decide), z228.other 14 (by decide), g14]),
    (by rw [r236 28, z232.other 28 (by decide), z228.other 28 (by decide), g28]),
    (by rw [r236 31, z232.other 31 (by decide), z228.other 31 (by decide), g31]),
    (by rw [r236 6, z232.other 6 (by decide), z228.other 6 (by decide), g6]),
    (by rw [r236 7, z232.other 7 (by decide), z228.other 7 (by decide), g7]),
    (by rw [r236 29, z232.other 29 (by decide), z228.other 29 (by decide), g29]),
    (by rw [r236 30, z232.other 30 (by decide), z228.other 30 (by decide), g30]),
    (by rw [r236 15, z232.other 15 (by decide), z228.other 15 (by decide), g15]),
    (by rw [r236 17, z232.other 17 (by decide), z228.other 17 (by decide), g17]),
    (by rw [r236 11, z232.other 11 (by decide), z228.other 11 (by decide), g11]),
    (by rw [r236 13, z232.other 13 (by decide), x228]),
    (by rw [r236 16, x232])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
