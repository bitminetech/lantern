import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessInactivityUpdates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessInactivityUpdates

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def clampLog (e : Env) (_a : Args) : List Event := [
    quiet e 236,
    quiet e 240]


theorem runClamp (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 236 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g12 : s.reg 12 = addr (recovery a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (current a))
    (g15 : s.reg 15 = addr (atFlag a idx))
    (g16 : s.reg 16 = addr (dest a idx))
    (g17 : s.reg 17 = addr (a.validators - idx)) :
    ∃ v t, Ready e a.preset 248 v t ∧
      Segment e u s v t (clampLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (biasPtr a) ∧
      t.reg 12 = addr (recovery a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 15 = addr (atFlag a idx) ∧
      t.reg 16 = addr (dest a idx) ∧
      t.reg 17 = addr (a.validators - idx) ∧
      t.reg 5 = addr (0) := by
  let s236 := s
  have h236 : Ready e a.preset 236 u s236 := h
  have k236 : Held e s236 := keep
  have b236 : s236.mem = s.mem := rfl
  obtain ⟨u240,s240,h240,p236,z236⟩ := writeReg h236 (by decide) (by decide) (addi 5 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode236 a.preset _ h236.board) (lantern_store_size.retireAddi _ _ h236.agree h236.board 5 0 0) rfl 5 (by decide)
    (s236.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h236.pc,h236.sp,rfl,rfl⟩)
  have x236 : s240.reg 5 = addr (0) := by rw [z236.value,show s236.reg 0 = 0 from rfl];rfl
  have m236 := z236.mem
  have k240 := k236.put z236 (by unfold Guard;decide)
  have b240 : s240.mem = s.mem := by rw [m236]
  obtain ⟨u244,s244,h244,p240,m240,r240⟩ := jump240 h240
  have k244 : Held e s244 := fun d hd ne => (r240 _).trans (k240 d hd ne)
  have b244 : s244.mem = s.mem := by rw [m240];exact b240
  exact ⟨_,
    _,
    h244,
    (p236.join p240),
    b244,
    k244,
    (by rw [r240 10, z236.other 10 (by decide), g10]),
    (by rw [r240 11, z236.other 11 (by decide), g11]),
    (by rw [r240 12, z236.other 12 (by decide), g12]),
    (by rw [r240 13, z236.other 13 (by decide), g13]),
    (by rw [r240 14, z236.other 14 (by decide), g14]),
    (by rw [r240 15, z236.other 15 (by decide), g15]),
    (by rw [r240 16, z236.other 16 (by decide), g16]),
    (by rw [r240 17, z236.other 17 (by decide), g17]),
    (by rw [r240 5, x236])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
