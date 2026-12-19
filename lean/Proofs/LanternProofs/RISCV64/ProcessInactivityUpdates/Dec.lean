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
def decLog (e : Env) (_a : Args) : List Event := [
    quiet e 180,
    quiet e 184]


theorem runDec (_ha : admitted e m a) (_he : Entry m a)
    (nz : (a.scores idx).toNat ≠ 0)
    (h : Ready e a.preset 180 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g12 : s.reg 12 = addr (recovery a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (current a))
    (g15 : s.reg 15 = addr (atFlag a idx))
    (g16 : s.reg 16 = addr (dest a idx))
    (g17 : s.reg 17 = addr (a.validators - idx))
    (g5 : s.reg 5 = addr ((a.scores idx).toNat)) :
    ∃ v t, Ready e a.preset 228 v t ∧
      Segment e u s v t (decLog e a) ∧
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
      t.reg 5 = addr ((a.scores idx).toNat-1) := by
  let s180 := s
  have h180 : Ready e a.preset 180 u s180 := h
  have k180 : Held e s180 := keep
  have b180 : s180.mem = s.mem := rfl
  obtain ⟨u184,s184,h184,p180,z180⟩ := writeReg h180 (by decide) (by decide) (addi 5 5 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode180 a.preset _ h180.board) (lantern_store_size.retireAddi _ _ h180.agree h180.board 5 5 4095) rfl 5 (by decide)
    (s180.reg 5 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  have x180 : s184.reg 5 = addr ((a.scores idx).toNat-1) := by rw [z180.value,g5];rw [← subOne nz,BitVec.sub_eq_add_neg];rfl
  have m180 := z180.mem
  have k184 := k180.put z180 (by unfold Guard;decide)
  have b184 : s184.mem = s.mem := by rw [m180]
  obtain ⟨u188,s188,h188,p184,m184,r184⟩ := jump184 h184
  have k188 : Held e s188 := fun d hd ne => (r184 _).trans (k184 d hd ne)
  have b188 : s188.mem = s.mem := by rw [m184];exact b184
  exact ⟨_,
    _,
    h188,
    (p180.join p184),
    b188,
    k188,
    (by rw [r184 10, z180.other 10 (by decide), g10]),
    (by rw [r184 11, z180.other 11 (by decide), g11]),
    (by rw [r184 12, z180.other 12 (by decide), g12]),
    (by rw [r184 13, z180.other 13 (by decide), g13]),
    (by rw [r184 14, z180.other 14 (by decide), g14]),
    (by rw [r184 15, z180.other 15 (by decide), g15]),
    (by rw [r184 16, z180.other 16 (by decide), g16]),
    (by rw [r184 17, z180.other 17 (by decide), g17]),
    (by rw [r184 5, x180])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
