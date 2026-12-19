import LanternProofs.GetBuilderWithdrawals
import LanternProofs.RISCV64.GetBuilderWithdrawals.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuilderWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuilderWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

def overflowLog (e : Env) (_a : Args) : List Event := [
    quiet e 192]


theorem runOverflow (_ha : admitted e m a)
    (h : Ready e a.preset 192 u s) (orig : s.mem = m)
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 196 v t ∧
      Segment e u s v t (overflowLog e a) ∧
      t.mem = m ∧
      Held e t ∧
      t.reg 10 = addr (4) := by
  let s192 := s
  have h192 : Ready e a.preset 192 u s192 := h
  have k192 : Held e s192 := keep
  have b192 : s192.mem = m := orig
  obtain ⟨u196,s196,h196,p192,z192⟩ := writeReg h192 (by decide) (by decide) (addi 10 0 4)
    (by generalize a.preset = pr; cases pr <;> decide) (decode192 a.preset _ h192.board) (lantern_store_size.retireAddi _ _ h192.agree h192.board 10 0 4) rfl 10 (by decide)
    (s192.reg 0 + (4 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,rfl⟩)
  have x192 : s196.reg 10 = addr (4) := by rw [z192.value,show s192.reg 0 = 0 from rfl];rfl
  have m192 := z192.mem
  have k196 := k192.put z192 (by unfold Guard;decide)
  have b196 : s196.mem = m := by rw [m192];exact b192
  exact ⟨_,
    _,
    h196,
    p192,
    b196,
    k196,
    x192⟩

end Lantern.Proofs.RISCV64.GetBuilderWithdrawals
