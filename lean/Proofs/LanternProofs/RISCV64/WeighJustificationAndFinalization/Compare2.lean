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

def compare2Log (e : Env) (_a : Args) : List Event := [
    quiet e 352]


theorem runCompare2 (_ha : admitted e m a) (_he : Entry m a)
    (ok : (a.words 6).toNat+2 < 2^64)
    (h : Ready e a.preset 352 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (src))
    (g12 : s.reg 12 = addr (pick a))
    (g13 : s.reg 13 = addr ((a.words 6).toNat+2))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (if (a.words 6).toNat+2 ≠ current a then 364 else 356) v t ∧
      Segment e u s v t (compare2Log e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (src) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s352 := s
  have h352 : Ready e a.preset 352 u s352 := h
  have k352 : Held e s352 := keep
  have b352 : s352.mem = s.mem := rfl
  obtain ⟨u356,s356,h356,p352,m352,r352⟩ := jump352 h352 ((a.words 6).toNat+2 ≠ current a) (by rw [g13,g15];exact not_congr (sameAddr ok (show current a < 2^64 by have := epochBound a;omega)))
  have k356 : Held e s356 := fun d hd ne => (r352 _).trans (k352 d hd ne)
  have b356 : s356.mem = s.mem := by rw [m352]
  exact ⟨_,
    _,
    h356,
    p352,
    b356,
    k356,
    (by rw [r352 10, g10]),
    (by rw [r352 11, g11]),
    (by rw [r352 12, g12]),
    (by rw [r352 14, g14]),
    (by rw [r352 15, g15]),
    (by rw [r352 16, g16]),
    (by rw [r352 17, g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
