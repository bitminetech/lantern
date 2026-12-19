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

def pnLog (e : Env) (_a : Args) : List Event := [
    quiet e 172,
    quiet e 176,
    quiet e 180]


theorem runPN (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.mode 172 u s)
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
    (g15 : s.reg 15 = addr (idx))
    (g17 : s.reg 17 = addr ((named idx).toNat))
    (g11 : s.reg 11 = addr (sum.toNat))
    (g13 : s.reg 13 = addr (cursor a j))
    (g16 : s.reg 16 = addr (n+1)) :
    ∃ v t, Ready e a.mode 148 v t ∧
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
      t.reg 29 = addr (maximum a) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (idx) ∧
      t.reg 17 = addr ((named idx).toNat) ∧
      t.reg 11 = addr (sum.toNat) ∧
      t.reg 13 = addr (cursor a (j+1)) ∧
      t.reg 16 = addr (n) := by
  let s172 := s
  have h172 : Ready e a.mode 172 u s172 := h
  have k172 : Held e s172 := keep
  have b172 : s172.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u176,s176,h176,p172,z172⟩ := writeReg h172 (by decide) (by decide) (addi 13 13 48)
    (by generalize a.mode = pr; cases pr <;> decide) (decode172 a.mode _ h172.board) (lantern_store_size.retireAddi _ _ h172.agree h172.board 13 13 48) rfl 13 (by decide)
    (s172.reg 13 + (48 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
  have x172 : s176.reg 13 = addr (cursor a (j+1)) := by rw [z172.value,g13];exact newCursor a.prior j
  have m172 := z172.mem
  have k176 := k172.put z172 (by unfold Guard;decide)
  have b176 : s176.mem = s.mem := by rw [m172]
  obtain ⟨u180,s180,h180,p176,z176⟩ := writeReg h176 (by decide) (by decide) (addi 16 16 4095)
    (by generalize a.mode = pr; cases pr <;> decide) (decode176 a.mode _ h176.board) (lantern_store_size.retireAddi _ _ h176.agree h176.board 16 16 4095) rfl 16 (by decide)
    (s176.reg 16 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h176.pc,h176.sp,rfl,rfl⟩)
  have x176 : s180.reg 16 = addr (n) := by rw [z176.value,z172.other 16 (by decide),g16];rw [show addr (n+1) = addr n + addr 1 from BitVec.ofNat_add n 1,BitVec.add_assoc];exact BitVec.add_zero _
  have m176 := z176.mem
  have k180 := k176.put z176 (by unfold Guard;decide)
  have b180 : s180.mem = s.mem := by rw [m176];exact b176
  obtain ⟨u184,s184,h184,p180,m180,r180⟩ := jump180 h180
  have k184 : Held e s184 := fun d hd ne => (r180 _).trans (k180 d hd ne)
  have b184 : s184.mem = s.mem := by rw [m180];exact b180
  exact ⟨_,
    _,
    h184,
    ((p172.join p176).join p180),
    b184,
    k184,
    (by rw [r180 10, z176.other 10 (by decide), z172.other 10 (by decide), g10]),
    (by rw [r180 12, z176.other 12 (by decide), z172.other 12 (by decide), g12]),
    (by rw [r180 14, z176.other 14 (by decide), z172.other 14 (by decide), g14]),
    (by rw [r180 28, z176.other 28 (by decide), z172.other 28 (by decide), g28]),
    (by rw [r180 31, z176.other 31 (by decide), z172.other 31 (by decide), g31]),
    (by rw [r180 6, z176.other 6 (by decide), z172.other 6 (by decide), g6]),
    (by rw [r180 7, z176.other 7 (by decide), z172.other 7 (by decide), g7]),
    (by rw [r180 29, z176.other 29 (by decide), z172.other 29 (by decide), g29]),
    (by rw [r180 30, z176.other 30 (by decide), z172.other 30 (by decide), g30]),
    (by rw [r180 15, z176.other 15 (by decide), z172.other 15 (by decide), g15]),
    (by rw [r180 17, z176.other 17 (by decide), z172.other 17 (by decide), g17]),
    (by rw [r180 11, z176.other 11 (by decide), z172.other 11 (by decide), g11]),
    (by rw [r180 13, z176.other 13 (by decide), x172]),
    (by rw [r180 16, x176])⟩

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
