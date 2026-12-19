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

def slashedLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 152 false (source a idx+88) 1,
    quiet e 156]


theorem runSlashed (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem)
    (hi : idx < a.validators)
    (h : Ready e a.preset 152 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (atFlag a idx))
    (g12 : s.reg 12 = addr (a.epoch))
    (g13 : s.reg 13 = addr (a.bit))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (j)) :
    ∃ v t, Ready e a.preset (if slashed m a idx ≠ 0 then 192 else 160) v t ∧
      Segment e u s v t (slashedLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (atFlag a idx) ∧
      t.reg 12 = addr (a.epoch) ∧
      t.reg 13 = addr (a.bit) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (j) := by
  let s152 := s
  have h152 : Ready e a.preset 152 u s152 := h
  have k152 : Held e s152 := keep
  have b152 : s152.mem = s.mem := rfl
  obtain ⟨u156,s156,h156,p152,z152⟩ := load1 h152 (by decide) (by decide)
    5 (by decide) 10 88 (by generalize a.preset = pr; cases pr <;> decide) (decode152 a.preset _ h152.board) (source a idx+88) (itemSpan he hi (off:=88) (n:=1) (by decide)).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=88) (n:=1) (by decide)).rd q hq))
    (by rw [g10];exact (BitVec.ofNat_add (source a idx) 88).symm)
  have x152 : s156.reg 5 = addr (slashed m a idx) :=
    z152.value.trans (congrArg addr (show readLE s152.mem (source a idx+88) 1 = slashed m a idx from by rw [b152];exact (read.read he (itemSpan he hi (off:=88) (n:=1) (by decide))).trans (byteEq _ _)))
  have m152 := z152.mem
  have k156 := k152.put z152 (by unfold Guard;decide)
  have b156 : s156.mem = s.mem := by rw [m152]
  obtain ⟨u160,s160,h160,p156,m156,r156⟩ := jump156 h156 (slashed m a idx ≠ 0) (by rw [x152,show s156.reg 0 = 0 from rfl];exact not_congr (addrZero (byteLt m (source a idx+88))))
  have k160 : Held e s160 := fun d hd ne => (r156 _).trans (k156 d hd ne)
  have b160 : s160.mem = s.mem := by rw [m156];exact b156
  exact ⟨_,
    _,
    h160,
    (p152.join p156),
    b160,
    k160,
    (by rw [r156 10, z152.other 10 (by decide), g10]),
    (by rw [r156 11, z152.other 11 (by decide), g11]),
    (by rw [r156 12, z152.other 12 (by decide), g12]),
    (by rw [r156 13, z152.other 13 (by decide), g13]),
    (by rw [r156 14, z152.other 14 (by decide), g14]),
    (by rw [r156 15, z152.other 15 (by decide), g15]),
    (by rw [r156 16, z152.other 16 (by decide), g16]),
    (by rw [r156 17, z152.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
