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

def fullLog (e : Env) (a : Args) : List Event := [
    rwEvent e 100 false (a.out+32) 8,
    quiet e 104,
    quiet e 108]


theorem runFull (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem ws next k) (small : ws.size ≤ limit a)
    (valid : a.used ≤ limit a)
    (h : Ready e a.preset 100 u s)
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
    (g15 : s.reg 15 = addr (idx)) :
    ∃ v t, Ready e a.preset (if limit a ≤ ws.size+a.used then 524 else 112) v t ∧
      Segment e u s v t (fullLog e a) ∧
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
      t.reg 15 = addr (idx) := by
  let s100 := s
  have h100 : Ready e a.preset 100 u s100 := h
  have k100 : Held e s100 := keep
  have b100 : s100.mem = s.mem := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨u104,s104,h104,p100,z100⟩ := load8 h100 (by decide) (by decide)
    5 (by decide) 14 32 (by generalize a.preset = pr; cases pr <;> decide) (decode100 a.preset _ h100.board) (a.out+32) (outSpan he (off:=32) (by decide) (by decide)).fit ((outSpan he (off:=32) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=32) (by decide) (by decide)).wr q hq)).1)
    (by rw [g14];exact (BitVec.ofNat_add (a.out) 32).symm)
  have x100 : s104.reg 5 = addr (ws.size) :=
    z100.value.trans (congrArg addr (show readLE s100.mem (a.out+32) 8 = ws.size from by rw [b100];exact pub.count.2))
  have m100 := z100.mem
  have k104 := k100.put z100 (by unfold Guard;decide)
  have b104 : s104.mem = s.mem := by rw [m100]
  obtain ⟨u108,s108,h108,p104,z104⟩ := writeReg h104 (by decide) (by decide) (alu 5 5 28 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode104 a.preset _ h104.board) (lantern_store_size.retireAdd _ _ h104.agree h104.board 5 5 28) rfl 5 (by decide)
    (s104.reg 5 + s104.reg 28) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h104.pc,h104.sp,rfl,rfl⟩)
  have x104 : s108.reg 5 = addr (ws.size+a.used) := by rw [z104.value,x100,z100.other 28 (by decide),g28];exact (BitVec.ofNat_add (ws.size) (a.used)).symm
  have m104 := z104.mem
  have k108 := k104.put z104 (by unfold Guard;decide)
  have b108 : s108.mem = s.mem := by rw [m104];exact b104
  obtain ⟨u112,s112,h112,p108,m108,r108⟩ := jump108 h108 (limit a ≤ ws.size+a.used) (by rw [x104,addrVal (bothLt small valid),z104.other 31 (by decide),z100.other 31 (by decide),g31,addrVal (limitLt a)])
  have k112 : Held e s112 := fun d hd ne => (r108 _).trans (k108 d hd ne)
  have b112 : s112.mem = s.mem := by rw [m108];exact b108
  exact ⟨_,
    _,
    h112,
    ((p100.join p104).join p108),
    b112,
    k112,
    (by rw [r108 10, z104.other 10 (by decide), z100.other 10 (by decide), g10]),
    (by rw [r108 12, z104.other 12 (by decide), z100.other 12 (by decide), g12]),
    (by rw [r108 14, z104.other 14 (by decide), z100.other 14 (by decide), g14]),
    (by rw [r108 28, z104.other 28 (by decide), z100.other 28 (by decide), g28]),
    (by rw [r108 31, z104.other 31 (by decide), z100.other 31 (by decide), g31]),
    (by rw [r108 6, z104.other 6 (by decide), z100.other 6 (by decide), g6]),
    (by rw [r108 7, z104.other 7 (by decide), z100.other 7 (by decide), g7]),
    (by rw [r108 29, z104.other 29 (by decide), z100.other 29 (by decide), g29]),
    (by rw [r108 30, z104.other 30 (by decide), z100.other 30 (by decide), g30]),
    (by rw [r108 15, z104.other 15 (by decide), z100.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
