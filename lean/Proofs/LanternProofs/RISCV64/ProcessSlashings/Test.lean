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
def testLog (e : Env) (_a : Args) : List Event := [
    quiet e 52]


theorem runTest (_ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.mode 52 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g11 : s.reg 11 = addr (record a idx))
    (g12 : s.reg 12 = addr (current a))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.mode (if a.validators - idx = 0 then 100 else 56) v t ∧
      Segment e u s v t (testLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 12 = addr (current a) ∧
      t.reg 17 = addr (acc) := by
  let s52 := s
  have h52 : Ready e a.mode 52 u s52 := h
  have k52 : Held e s52 := keep
  have b52 : s52.mem = s.mem := rfl
  obtain ⟨u56,s56,h56,p52,m52,r52⟩ := jump52 h52 (a.validators - idx = 0) (by rw [g14,show s52.reg 0 = 0 from rfl];exact addrZero (leftLt he idx))
  have k56 : Held e s56 := fun d hd ne => (r52 _).trans (k52 d hd ne)
  have b56 : s56.mem = s.mem := by rw [m52]
  exact ⟨_,
    _,
    h56,
    p52,
    b56,
    k56,
    (by rw [r52 10, g10]),
    (by rw [r52 13, g13]),
    (by rw [r52 7, g7]),
    (by rw [r52 14, g14]),
    (by rw [r52 11, g11]),
    (by rw [r52 12, g12]),
    (by rw [r52 17, g17])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
