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

def switchLog (e : Env) (a : Args) : List Event := [
    rwEvent e 176 false (a.out+32) 8,
    quiet e 180]


theorem runSwitch (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a.preset 176 u s)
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
    (g11 : s.reg 11 = addr (sum.toNat)) :
    ∃ v t, Ready e a.preset 184 v t ∧
      Segment e u s v t (switchLog e a) ∧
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
      t.reg 13 = addr (a.out) ∧
      t.reg 16 = addr (ws.size) := by
  let s176 := s
  have h176 : Ready e a.preset 176 u s176 := h
  have k176 : Held e s176 := keep
  have b176 : s176.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u180,s180,h180,p176,z176⟩ := load8 h176 (by decide) (by decide)
    16 (by decide) 14 32 (by generalize a.preset = pr; cases pr <;> decide) (decode176 a.preset _ h176.board) (a.out+32) (outSpan he (off:=32) (by decide) (by decide)).fit ((outSpan he (off:=32) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=32) (by decide) (by decide)).wr q hq)).1)
    (by rw [g14];exact (BitVec.ofNat_add (a.out) 32).symm)
  have x176 : s180.reg 16 = addr (ws.size) :=
    z176.value.trans (congrArg addr (show readLE s176.mem (a.out+32) 8 = ws.size from by rw [b176];exact pub.count.2))
  have m176 := z176.mem
  have k180 := k176.put z176 (by unfold Guard;decide)
  have b180 : s180.mem = s.mem := by rw [m176]
  obtain ⟨u184,s184,h184,p180,z180⟩ := writeReg h180 (by decide) (by decide) (addi 13 14 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode180 a.preset _ h180.board) (lantern_store_size.retireAddi _ _ h180.agree h180.board 13 14 0) rfl 13 (by decide)
    (s180.reg 14 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  have x180 : s184.reg 13 = addr (a.out) := by rw [z180.value,z176.other 14 (by decide),g14];exact BitVec.add_zero _
  have m180 := z180.mem
  have k184 := k180.put z180 (by unfold Guard;decide)
  have b184 : s184.mem = s.mem := by rw [m180];exact b180
  exact ⟨_,
    _,
    h184,
    (p176.join p180),
    b184,
    k184,
    (by rw [z180.other 10 (by decide), z176.other 10 (by decide), g10]),
    (by rw [z180.other 12 (by decide), z176.other 12 (by decide), g12]),
    (by rw [z180.other 14 (by decide), z176.other 14 (by decide), g14]),
    (by rw [z180.other 28 (by decide), z176.other 28 (by decide), g28]),
    (by rw [z180.other 31 (by decide), z176.other 31 (by decide), g31]),
    (by rw [z180.other 6 (by decide), z176.other 6 (by decide), g6]),
    (by rw [z180.other 7 (by decide), z176.other 7 (by decide), g7]),
    (by rw [z180.other 29 (by decide), z176.other 29 (by decide), g29]),
    (by rw [z180.other 30 (by decide), z176.other 30 (by decide), g30]),
    (by rw [z180.other 15 (by decide), z176.other 15 (by decide), g15]),
    (by rw [z180.other 17 (by decide), z176.other 17 (by decide), g17]),
    (by rw [z180.other 11 (by decide), z176.other 11 (by decide), g11]),
    x180,
    (by rw [z180.other 16 (by decide), x176])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
