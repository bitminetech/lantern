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

def pnLog (e : Env) (_a : Args) : List Event := [
    quiet e 184,
    quiet e 188,
    quiet e 192]


theorem runPN (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 184 u s)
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
    (g13 : s.reg 13 = addr (cursor a j))
    (g16 : s.reg 16 = addr (n+1)) :
    ∃ v t, Ready e a.mode 160 v t ∧
      Segment e u s v t (pnLog e a) ∧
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
      t.reg 13 = addr (cursor a (j+1)) ∧
      t.reg 16 = addr (n) := by
  let s184 := s
  have h184 : Ready e a.mode 184 u s184 := h
  have k184 : Held e s184 := keep
  have b184 : s184.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u188,s188,h188,p184,z184⟩ := writeReg h184 (by decide) (by decide) (addi 13 13 48)
    (by generalize a.mode = pr; cases pr <;> decide) (decode184 a.mode _ h184.board) (lantern_store_size.retireAddi _ _ h184.agree h184.board 13 13 48) rfl 13 (by decide)
    (s184.reg 13 + (48 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h184.pc,h184.sp,rfl,rfl⟩)
  have x184 : s188.reg 13 = addr (cursor a (j+1)) := by rw [z184.value,g13];exact newCursor a.prior j
  have m184 := z184.mem
  have k188 := k184.put z184 (by unfold Guard;decide)
  have b188 : s188.mem = s.mem := by rw [m184]
  obtain ⟨u192,s192,h192,p188,z188⟩ := writeReg h188 (by decide) (by decide) (addi 16 16 4095)
    (by generalize a.mode = pr; cases pr <;> decide) (decode188 a.mode _ h188.board) (lantern_store_size.retireAddi _ _ h188.agree h188.board 16 16 4095) rfl 16 (by decide)
    (s188.reg 16 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h188.pc,h188.sp,rfl,rfl⟩)
  have x188 : s192.reg 16 = addr (n) := by rw [z188.value,z184.other 16 (by decide),g16];rw [show addr (n+1) = addr n + addr 1 from BitVec.ofNat_add n 1,BitVec.add_assoc];exact BitVec.add_zero _
  have m188 := z188.mem
  have k192 := k188.put z188 (by unfold Guard;decide)
  have b192 : s192.mem = s.mem := by rw [m188];exact b188
  obtain ⟨u196,s196,h196,p192,m192,r192⟩ := jump192 h192
  have k196 : Held e s196 := fun d hd ne => (r192 _).trans (k192 d hd ne)
  have b196 : s196.mem = s.mem := by rw [m192];exact b192
  exact ⟨_,
    _,
    h196,
    ((p184.join p188).join p192),
    b196,
    k196,
    (by rw [r192 10, z188.other 10 (by decide), z184.other 10 (by decide), g10]),
    (by rw [r192 12, z188.other 12 (by decide), z184.other 12 (by decide), g12]),
    (by rw [r192 14, z188.other 14 (by decide), z184.other 14 (by decide), g14]),
    (by rw [r192 28, z188.other 28 (by decide), z184.other 28 (by decide), g28]),
    (by rw [r192 31, z188.other 31 (by decide), z184.other 31 (by decide), g31]),
    (by rw [r192 6, z188.other 6 (by decide), z184.other 6 (by decide), g6]),
    (by rw [r192 7, z188.other 7 (by decide), z184.other 7 (by decide), g7]),
    (by rw [r192 29, z188.other 29 (by decide), z184.other 29 (by decide), g29]),
    (by rw [r192 30, z188.other 30 (by decide), z184.other 30 (by decide), g30]),
    (by rw [r192 15, z188.other 15 (by decide), z184.other 15 (by decide), g15]),
    (by rw [r192 17, z188.other 17 (by decide), z184.other 17 (by decide), g17]),
    (by rw [r192 11, z188.other 11 (by decide), z184.other 11 (by decide), g11]),
    (by rw [r192 13, z188.other 13 (by decide), x184]),
    (by rw [r192 16, x188])⟩

end Lantern.Proofs.RISCV64.GetPendingPartialWithdrawals
