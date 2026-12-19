import LanternProofs.JustificationSpans
import LanternProofs.RISCV64.WeighJustificationAndFinalization.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def currenttestLog (e : Env) (_a : Args) : List Event := [
    quiet e 176]


theorem runCurrentTest (_ha : admitted e m a) (_he : Entry m a)
    (ok : (a.right.toNat+a.right.toNat)+a.right.toNat < 2^64 ∧ (a.total.toNat+a.total.toNat) < 2^64)
    (h : Ready e a.preset 176 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g12 : s.reg 12 = addr (prevPick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (before a))
    (g17 : s.reg 17 = addr (header a))
    (g5 : s.reg 5 = addr ((a.right.toNat+a.right.toNat)+a.right.toNat)) :
    ∃ v t, Ready e a.preset (if (a.right.toNat+a.right.toNat)+a.right.toNat < (a.total.toNat+a.total.toNat) then 228 else 180) v t ∧
      Segment e u s v t (currenttestLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (prevPick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (before a) ∧
      t.reg 17 = addr (header a) := by
  let s176 := s
  have h176 : Ready e a.preset 176 u s176 := h
  have k176 : Held e s176 := keep
  have b176 : s176.mem = s.mem := rfl
  obtain ⟨u180,s180,h180,p176,m176,r176⟩ := jump176 h176 ((a.right.toNat+a.right.toNat)+a.right.toNat < (a.total.toNat+a.total.toNat)) (by rw [g5,g11,addrVal ok.1,addrVal ok.2])
  have k180 : Held e s180 := fun d hd ne => (r176 _).trans (k176 d hd ne)
  have b180 : s180.mem = s.mem := by rw [m176]
  exact ⟨_,
    _,
    h180,
    p176,
    b180,
    k180,
    (by rw [r176 10, g10]),
    (by rw [r176 12, g12]),
    (by rw [r176 14, g14]),
    (by rw [r176 15, g15]),
    (by rw [r176 16, g16]),
    (by rw [r176 17, g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
