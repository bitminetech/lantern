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
def commitLog (e : Env) (_a : Args) : List Event := [
    quiet e 84]


theorem runCommit (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.mode 84 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g11 : s.reg 11 = addr (record a idx))
    (g12 : s.reg 12 = addr (current a))
    (_g17 : s.reg 17 = addr (acc))
    (g6 : s.reg 6 = addr (acc+(a.effective idx).toNat)) :
    ∃ v t, Ready e a.mode 88 v t ∧
      Segment e u s v t (commitLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 12 = addr (current a) ∧
      t.reg 17 = addr (acc+(a.effective idx).toNat) := by
  let s84 := s
  have h84 : Ready e a.mode 84 u s84 := h
  have k84 : Held e s84 := keep
  have b84 : s84.mem = s.mem := rfl
  obtain ⟨u88,s88,h88,p84,z84⟩ := writeReg h84 (by decide) (by decide) (addi 17 6 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode84 a.mode _ h84.board) (lantern_store_size.retireAddi _ _ h84.agree h84.board 17 6 0) rfl 17 (by decide)
    (s84.reg 6 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)
  have x84 : s88.reg 17 = addr (acc+(a.effective idx).toNat) := by rw [z84.value,g6];exact BitVec.add_zero _
  have m84 := z84.mem
  have k88 := k84.put z84 (by unfold Guard;decide)
  have b88 : s88.mem = s.mem := by rw [m84]
  exact ⟨_,
    _,
    h88,
    p84,
    b88,
    k88,
    (by rw [z84.other 10 (by decide), g10]),
    (by rw [z84.other 13 (by decide), g13]),
    (by rw [z84.other 7 (by decide), g7]),
    (by rw [z84.other 14 (by decide), g14]),
    (by rw [z84.other 11 (by decide), g11]),
    (by rw [z84.other 12 (by decide), g12]),
    x84⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
