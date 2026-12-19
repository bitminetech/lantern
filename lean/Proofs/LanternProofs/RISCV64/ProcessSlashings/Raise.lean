import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.RISCV64.ProcessSlashings.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessSlashings

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def raiseLog (e : Env) (_a : Args) : List Event := [
    quiet e 112]


theorem runRaise (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.mode 112 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g5 : s.reg 5 = addr (1000000000)) :
    ∃ v t, Ready e a.mode 116 v t ∧
      Segment e u s v t (raiseLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 17 = addr (1000000000) := by
  let s112 := s
  have h112 : Ready e a.mode 112 u s112 := h
  have k112 : Held e s112 := keep
  have b112 : s112.mem = s.mem := rfl
  obtain ⟨u116,s116,h116,p112,z112⟩ := writeReg h112 (by decide) (by decide) (addi 17 5 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode112 a.mode _ h112.board) (lantern_store_size.retireAddi _ _ h112.agree h112.board 17 5 0) rfl 17 (by decide)
    (s112.reg 5 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h112.pc,h112.sp,rfl,rfl⟩)
  have x112 : s116.reg 17 = addr (1000000000) := by rw [z112.value,g5];exact BitVec.add_zero _
  have m112 := z112.mem
  have k116 := k112.put z112 (by unfold Guard;decide)
  have b116 : s116.mem = s.mem := by rw [m112]
  exact ⟨_,
    _,
    h116,
    p112,
    b116,
    k116,
    (by rw [z112.other 10 (by decide), g10]),
    (by rw [z112.other 13 (by decide), g13]),
    (by rw [z112.other 7 (by decide), g7]),
    x112⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
