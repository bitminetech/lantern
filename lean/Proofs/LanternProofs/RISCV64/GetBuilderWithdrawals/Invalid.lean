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

def invalidLog (e : Env) (_a : Args) : List Event := [
    quiet e 184]


theorem runInvalid (_ha : admitted e m a)
    (h : Ready e a.preset 184 u s) (orig : s.mem = m)
    (keep : Held e s) :
    ∃ v t, Ready e a.preset 188 v t ∧
      Segment e u s v t (invalidLog e a) ∧
      t.mem = m ∧
      Held e t ∧
      t.reg 10 = addr (13) := by
  let s184 := s
  have h184 : Ready e a.preset 184 u s184 := h
  have k184 : Held e s184 := keep
  have b184 : s184.mem = m := orig
  obtain ⟨u188,s188,h188,p184,z184⟩ := writeReg h184 (by decide) (by decide) (addi 10 0 13)
    (by generalize a.preset = pr; cases pr <;> decide) (decode184 a.preset _ h184.board) (lantern_store_size.retireAddi _ _ h184.agree h184.board 10 0 13) rfl 10 (by decide)
    (s184.reg 0 + (13 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h184.pc,h184.sp,rfl,rfl⟩)
  have x184 : s188.reg 10 = addr (13) := by rw [z184.value,show s184.reg 0 = 0 from rfl];rfl
  have m184 := z184.mem
  have k188 := k184.put z184 (by unfold Guard;decide)
  have b188 : s188.mem = m := by rw [m184];exact b184
  exact ⟨_,
    _,
    h188,
    p184,
    b188,
    k188,
    x184⟩

end Lantern.Proofs.RISCV64.GetBuilderWithdrawals
