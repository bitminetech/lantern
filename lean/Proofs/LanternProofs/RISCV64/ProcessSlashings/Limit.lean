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
def limitLog (e : Env) (_a : Args) : List Event := [
    quiet e 188]


theorem runLimit (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.mode 188 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (stake a)) :
    ∃ v t, Ready e a.mode 192 v t ∧
      Segment e u s v t (limitLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 17 = addr (stake a) ∧
      t.reg 5 = addr (stake a) := by
  let s188 := s
  have h188 : Ready e a.mode 188 u s188 := h
  have k188 : Held e s188 := keep
  have b188 : s188.mem = s.mem := rfl
  obtain ⟨u192,s192,h192,p188,z188⟩ := writeReg h188 (by decide) (by decide) (addi 5 17 0)
    (by generalize a.mode = pr; cases pr <;> decide) (decode188 a.mode _ h188.board) (lantern_store_size.retireAddi _ _ h188.agree h188.board 5 17 0) rfl 5 (by decide)
    (s188.reg 17 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h188.pc,h188.sp,rfl,rfl⟩)
  have x188 : s192.reg 5 = addr (stake a) := by rw [z188.value,g17];exact BitVec.add_zero _
  have m188 := z188.mem
  have k192 := k188.put z188 (by unfold Guard;decide)
  have b192 : s192.mem = s.mem := by rw [m188]
  exact ⟨_,
    _,
    h192,
    p188,
    b192,
    k192,
    (by rw [z188.other 10 (by decide), g10]),
    (by rw [z188.other 13 (by decide), g13]),
    (by rw [z188.other 7 (by decide), g7]),
    (by rw [z188.other 17 (by decide), g17]),
    x188⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
