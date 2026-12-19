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

def finalLog (e : Env) (_a : Args) : List Event := [
    quiet e 408]


theorem runFinal (_ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 408 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (source a))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (_g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (if source a = 0 then 452 else 412) v t ∧
      Segment e u s v t (finalLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (source a) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s408 := s
  have h408 : Ready e a.preset 408 u s408 := h
  have k408 : Held e s408 := keep
  have b408 : s408.mem = s.mem := rfl
  obtain ⟨u412,s412,h412,p408,m408,r408⟩ := jump408 h408 (source a = 0) (by rw [g11,show s408.reg 0 = 0 from rfl];exact addrZero (srcSmall he))
  have k412 : Held e s412 := fun d hd ne => (r408 _).trans (k408 d hd ne)
  have b412 : s412.mem = s.mem := by rw [m408]
  exact ⟨_,
    _,
    h412,
    p408,
    b412,
    k412,
    (by rw [r408 10, g10]),
    (by rw [r408 11, g11]),
    (by rw [r408 12, g12]),
    (by rw [r408 14, g14]),
    (by rw [r408 16, g16]),
    (by rw [r408 17, g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
