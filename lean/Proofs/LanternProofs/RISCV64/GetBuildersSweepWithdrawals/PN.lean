import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.RISCV64.GetBuildersSweepWithdrawals.Flags

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuildersSweepWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def pnLog (e : Env) (_a : Args) : List Event := [
    quiet e 164,
    quiet e 168,
    quiet e 172]


theorem runPN (_ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.preset 164 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.prior))
    (g14 : s.reg 14 = addr (a.out))
    (g28 : s.reg 28 = addr (a.used))
    (g31 : s.reg 31 = addr (limit a))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (a.builders))
    (g29 : s.reg 29 = addr (maximum a))
    (g30 : s.reg 30 = addr (epoch a))
    (g15 : s.reg 15 = addr (idx))
    (g17 : s.reg 17 = addr ((named idx).toNat))
    (g11 : s.reg 11 = addr (sum.toNat))
    (g13 : s.reg 13 = addr (cursor a j))
    (g16 : s.reg 16 = addr (n+1)) :
    ∃ v t, Ready e a.preset 140 v t ∧
      Segment e u s v t (pnLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.prior) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 28 = addr (a.used) ∧
      t.reg 31 = addr (limit a) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (a.builders) ∧
      t.reg 29 = addr (maximum a) ∧
      t.reg 30 = addr (epoch a) ∧
      t.reg 15 = addr (idx) ∧
      t.reg 17 = addr ((named idx).toNat) ∧
      t.reg 11 = addr (sum.toNat) ∧
      t.reg 13 = addr (cursor a (j+1)) ∧
      t.reg 16 = addr (n) := by
  let s164 := s
  have h164 : Ready e a.preset 164 u s164 := h
  have k164 : Held e s164 := keep
  have b164 : s164.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u168,s168,h168,p164,z164⟩ := writeReg h164 (by decide) (by decide) (addi 13 13 48)
    (by generalize a.preset = pr; cases pr <;> decide) (decode164 a.preset _ h164.board) (lantern_store_size.retireAddi _ _ h164.agree h164.board 13 13 48) rfl 13 (by decide)
    (s164.reg 13 + (48 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  have x164 : s168.reg 13 = addr (cursor a (j+1)) := by rw [z164.value,g13];exact newCursor a.prior j
  have m164 := z164.mem
  have k168 := k164.put z164 (by unfold Guard;decide)
  have b168 : s168.mem = s.mem := by rw [m164]
  obtain ⟨u172,s172,h172,p168,z168⟩ := writeReg h168 (by decide) (by decide) (addi 16 16 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode168 a.preset _ h168.board) (lantern_store_size.retireAddi _ _ h168.agree h168.board 16 16 4095) rfl 16 (by decide)
    (s168.reg 16 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h168.pc,h168.sp,rfl,rfl⟩)
  have x168 : s172.reg 16 = addr (n) := by rw [z168.value,z164.other 16 (by decide),g16];rw [show addr (n+1) = addr n + addr 1 from BitVec.ofNat_add n 1,BitVec.add_assoc];exact BitVec.add_zero _
  have m168 := z168.mem
  have k172 := k168.put z168 (by unfold Guard;decide)
  have b172 : s172.mem = s.mem := by rw [m168];exact b168
  obtain ⟨u176,s176,h176,p172,m172,r172⟩ := jump172 h172
  have k176 : Held e s176 := fun d hd ne => (r172 _).trans (k172 d hd ne)
  have b176 : s176.mem = s.mem := by rw [m172];exact b172
  exact ⟨_,
    _,
    h176,
    ((p164.join p168).join p172),
    b176,
    k176,
    (by rw [r172 10, z168.other 10 (by decide), z164.other 10 (by decide), g10]),
    (by rw [r172 12, z168.other 12 (by decide), z164.other 12 (by decide), g12]),
    (by rw [r172 14, z168.other 14 (by decide), z164.other 14 (by decide), g14]),
    (by rw [r172 28, z168.other 28 (by decide), z164.other 28 (by decide), g28]),
    (by rw [r172 31, z168.other 31 (by decide), z164.other 31 (by decide), g31]),
    (by rw [r172 6, z168.other 6 (by decide), z164.other 6 (by decide), g6]),
    (by rw [r172 7, z168.other 7 (by decide), z164.other 7 (by decide), g7]),
    (by rw [r172 29, z168.other 29 (by decide), z164.other 29 (by decide), g29]),
    (by rw [r172 30, z168.other 30 (by decide), z164.other 30 (by decide), g30]),
    (by rw [r172 15, z168.other 15 (by decide), z164.other 15 (by decide), g15]),
    (by rw [r172 17, z168.other 17 (by decide), z164.other 17 (by decide), g17]),
    (by rw [r172 11, z168.other 11 (by decide), z164.other 11 (by decide), g11]),
    (by rw [r172 13, z168.other 13 (by decide), x164]),
    (by rw [r172 16, x168])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
