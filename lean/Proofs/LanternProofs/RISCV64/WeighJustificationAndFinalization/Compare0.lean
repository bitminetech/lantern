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

def compare0Log (e : Env) (_a : Args) : List Event := [
    quiet e 264]


theorem runCompare0 (_ha : admitted e m a) (_he : Entry m a)
    (ok : (a.words 1).toNat+3 < 2^64)
    (h : Ready e a.preset 264 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (src))
    (g12 : s.reg 12 = addr (pick a))
    (g13 : s.reg 13 = addr ((a.words 1).toNat+3))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (if (a.words 1).toNat+3 ≠ current a then 276 else 268) v t ∧
      Segment e u s v t (compare0Log e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (src) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s264 := s
  have h264 : Ready e a.preset 264 u s264 := h
  have k264 : Held e s264 := keep
  have b264 : s264.mem = s.mem := rfl
  obtain ⟨u268,s268,h268,p264,m264,r264⟩ := jump264 h264 ((a.words 1).toNat+3 ≠ current a) (by rw [g13,g15];exact not_congr (sameAddr ok (show current a < 2^64 by have := epochBound a;omega)))
  have k268 : Held e s268 := fun d hd ne => (r264 _).trans (k264 d hd ne)
  have b268 : s268.mem = s.mem := by rw [m264]
  exact ⟨_,
    _,
    h268,
    p264,
    b268,
    k268,
    (by rw [r264 10, g10]),
    (by rw [r264 11, g11]),
    (by rw [r264 12, g12]),
    (by rw [r264 14, g14]),
    (by rw [r264 15, g15]),
    (by rw [r264 16, g16]),
    (by rw [r264 17, g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
