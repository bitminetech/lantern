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

def previousLog (e : Env) (_a : Args) : List Event := [
    quiet e 84,
    quiet e 88]


theorem runPrevious (_ha : admitted e m a) (he : Entry m a)
    (nz : current a ≠ 0)
    (h : Ready e a.preset 84 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.epoch))
    (g13 : s.reg 13 = addr (a.bit))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g6 : s.reg 6 = addr (field a))
    (g7 : s.reg 7 = addr (flagsField a))
    (g5 : s.reg 5 = addr (current a)) :
    ∃ v t, Ready e a.preset (if a.epoch ≠ current a-1 then 228 else 92) v t ∧
      Segment e u s v t (previousLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (a.epoch) ∧
      t.reg 13 = addr (a.bit) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 6 = addr (field a) ∧
      t.reg 7 = addr (flagsField a) := by
  let s84 := s
  have h84 : Ready e a.preset 84 u s84 := h
  have k84 : Held e s84 := keep
  have b84 : s84.mem = s.mem := rfl
  obtain ⟨u88,s88,h88,p84,z84⟩ := writeReg h84 (by decide) (by decide) (addi 5 5 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode84 a.preset _ h84.board) (lantern_store_size.retireAddi _ _ h84.agree h84.board 5 5 4095) rfl 5 (by decide)
    (s84.reg 5 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)
  have x84 : s88.reg 5 = addr (current a-1) := by rw [z84.value,g5];rw [← subOne nz,BitVec.sub_eq_add_neg];rfl
  have m84 := z84.mem
  have k88 := k84.put z84 (by unfold Guard;decide)
  have b88 : s88.mem = s.mem := by rw [m84]
  obtain ⟨u92,s92,h92,p88,m88,r88⟩ := jump88 h88 (a.epoch ≠ current a-1) (by rw [z84.other 12 (by decide),g12,x84];exact not_congr (sameAddr he.epochLt (show current a-1 < 2^64 by have := currentLt he;omega)))
  have k92 : Held e s92 := fun d hd ne => (r88 _).trans (k88 d hd ne)
  have b92 : s92.mem = s.mem := by rw [m88];exact b88
  exact ⟨_,
    _,
    h92,
    (p84.join p88),
    b92,
    k92,
    (by rw [r88 10, z84.other 10 (by decide), g10]),
    (by rw [r88 12, z84.other 12 (by decide), g12]),
    (by rw [r88 13, z84.other 13 (by decide), g13]),
    (by rw [r88 14, z84.other 14 (by decide), g14]),
    (by rw [r88 15, z84.other 15 (by decide), g15]),
    (by rw [r88 6, z84.other 6 (by decide), g6]),
    (by rw [r88 7, z84.other 7 (by decide), g7])⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
