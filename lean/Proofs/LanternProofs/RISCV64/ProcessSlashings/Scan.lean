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
def scanLog (e : Env) (_a : Args) : List Event := [
    quiet e 264]


theorem runScan (_ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.mode 264 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (record a idx))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g10 : s.reg 10 = addr (due a))
    (g15 : s.reg 15 = addr (cell a idx))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000)) :
    ∃ v t, Ready e a.mode (if a.validators - idx = 0 then 364 else 268) v t ∧
      Segment e u s v t (scanLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 10 = addr (due a) ∧
      t.reg 15 = addr (cell a idx) ∧
      t.reg 16 = addr (rate a) ∧
      t.reg 17 = addr (divisor a) ∧
      t.reg 28 = addr (1000000000) := by
  let s264 := s
  have h264 : Ready e a.mode 264 u s264 := h
  have k264 : Held e s264 := keep
  have b264 : s264.mem = s.mem := rfl
  obtain ⟨u268,s268,h268,p264,m264,r264⟩ := jump264 h264 (a.validators - idx = 0) (by rw [g14,show s264.reg 0 = 0 from rfl];exact addrZero (leftLt he idx))
  have k268 : Held e s268 := fun d hd ne => (r264 _).trans (k264 d hd ne)
  have b268 : s268.mem = s.mem := by rw [m264]
  exact ⟨_,
    _,
    h268,
    p264,
    b268,
    k268,
    (by rw [r264 13, g13]),
    (by rw [r264 11, g11]),
    (by rw [r264 14, g14]),
    (by rw [r264 10, g10]),
    (by rw [r264 15, g15]),
    (by rw [r264 16, g16]),
    (by rw [r264 17, g17]),
    (by rw [r264 28, g28])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
