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

def bumpLog (e : Env) (a : Args) : List Event := [
    rwEvent e 484 false (a.out+32) 8,
    quiet e 488,
    rwEvent e 492 true (a.out+32) 8]


theorem runBump (ha : admitted e m a) (he : Entry m a)
    {pos : Nat} (space : pos < limit a)
    (count : u64At s.mem (a.out+32) = pos)
    (h : Ready e a.preset 484 u s)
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
    ∃ v t, Ready e a.preset 496 v t ∧
      Segment e u s v t (bumpLog e a) ∧
      Lantern.Reference.ForkDataRoot.Wrote s.mem t.mem (a.out+32) 8 (pos+1) ∧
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
  let s484 := s
  have h484 : Ready e a.preset 484 u s484 := h
  have k484 : Held e s484 := keep
  have b484 : s484.mem = s.mem := rfl
  obtain ⟨u488,s488,h488,p484,z484⟩ := load8 h484 (by decide) (by decide)
    5 (by decide) 14 32 (by generalize a.preset = pr; cases pr <;> decide) (decode484 a.preset _ h484.board) (a.out+32) (outSpan he (off:=32) (by decide) (by decide)).fit ((outSpan he (off:=32) (by decide) (by decide)).aligned rfl)
    (fun q hq => by rw [← ha.1.read]; exact (ha.2.writePerm q ((outSpan he (off:=32) (by decide) (by decide)).wr q hq)).1)
    (by rw [g14];exact (BitVec.ofNat_add (a.out) 32).symm)
  have x484 : s488.reg 5 = addr (pos) :=
    z484.value.trans (congrArg addr (show readLE s484.mem (a.out+32) 8 = pos from by rw [b484];exact count))
  have m484 := z484.mem
  have k488 := k484.put z484 (by unfold Guard;decide)
  have b488 : s488.mem = s.mem := by rw [m484]
  obtain ⟨u492,s492,h492,p488,z488⟩ := writeReg h488 (by decide) (by decide) (addi 5 5 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode488 a.preset _ h488.board) (lantern_store_size.retireAddi _ _ h488.agree h488.board 5 5 1) rfl 5 (by decide)
    (s488.reg 5 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h488.pc,h488.sp,rfl,rfl⟩)
  have x488 : s492.reg 5 = addr (pos+1) := by rw [z488.value,x484];exact (BitVec.ofNat_add pos 1).symm
  have m488 := z488.mem
  have k492 := k488.put z488 (by unfold Guard;decide)
  have b492 : s492.mem = s.mem := by rw [m488];exact b488
  obtain ⟨u496,s496,h496,p492,r492,wr492⟩ := storeOutput ha h492 (by decide) (by decide)
    5 14 32 (by generalize a.preset = pr; cases pr <;> decide) (decode492 a.preset _ h492.board)
    (outSpan he (off:=32) (by decide) (by decide)).fit ((outSpan he (off:=32) (by decide) (by decide)).aligned rfl) (by rw [z488.other 14 (by decide),z484.other 14 (by decide),g14];exact (BitVec.ofNat_add (a.out) 32).symm)
    (outSpan he (off:=32) (by decide) (by decide)).wr (x:=pos+1) x488 (by have := params a;omega)
  have k496 : Held e s496 := fun d hd ne => (r492 _).trans (k492 d hd ne)
  rw [b492] at wr492
  have b496 := wr492
  exact ⟨_,
    _,
    h496,
    ((p484.join p488).join p492),
    b496,
    k496,
    (by rw [r492 10, z488.other 10 (by decide), z484.other 10 (by decide), g10]),
    (by rw [r492 12, z488.other 12 (by decide), z484.other 12 (by decide), g12]),
    (by rw [r492 14, z488.other 14 (by decide), z484.other 14 (by decide), g14]),
    (by rw [r492 28, z488.other 28 (by decide), z484.other 28 (by decide), g28]),
    (by rw [r492 31, z488.other 31 (by decide), z484.other 31 (by decide), g31]),
    (by rw [r492 6, z488.other 6 (by decide), z484.other 6 (by decide), g6]),
    (by rw [r492 7, z488.other 7 (by decide), z484.other 7 (by decide), g7]),
    (by rw [r492 29, z488.other 29 (by decide), z484.other 29 (by decide), g29]),
    (by rw [r492 30, z488.other 30 (by decide), z484.other 30 (by decide), g30]),
    (by rw [r492 15, z488.other 15 (by decide), z484.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetBuildersSweepWithdrawals
