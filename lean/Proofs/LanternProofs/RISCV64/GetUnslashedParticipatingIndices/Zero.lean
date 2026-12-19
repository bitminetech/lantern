import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetUnslashedParticipatingIndices

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)

def zeroLog (e : Env) (_a : Args) : List Event := [
    quiet e 80]


theorem runZero (_ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 80 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.epoch))
    (g13 : s.reg 13 = addr (a.bit))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (flagsField a))
    (g5 : s.reg 5 = addr (current a)) :
    ∃ v t, Ready e a.preset (if current a = 0 then 228 else 84) v t ∧
      Segment e u s v t (zeroLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.epoch) ∧
      t.reg 13 = addr (a.bit) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (flagsField a) ∧
      t.reg 5 = addr (current a) := by
  let s80 := s
  have h80 : Ready e a.preset 80 u s80 := h
  have k80 : Held e s80 := keep
  have b80 : s80.mem = s.mem := rfl
  obtain ⟨u84,s84,h84,p80,m80,r80⟩ := jump80 h80 (current a = 0) (by rw [g5,show s80.reg 0 = 0 from rfl];exact addrZero (currentLt he))
  have k84 : Held e s84 := fun d hd ne => (r80 _).trans (k80 d hd ne)
  have b84 : s84.mem = s.mem := by rw [m80]
  exact ⟨_,
    _,
    h84,
    p80,
    b84,
    k84,
    (by rw [r80 10, g10]),
    (by rw [r80 12, g12]),
    (by rw [r80 13, g13]),
    (by rw [r80 14, g14]),
    (by rw [r80 15, g15]),
    (by rw [r80 6, g6]),
    (by rw [r80 7, g7]),
    (by rw [r80 5, g5])⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
