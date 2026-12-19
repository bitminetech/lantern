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
def invalidtimeLog (e : Env) (_a : Args) : List Event := [
    quiet e 84,
    quiet e 88]


theorem runInvalidTime (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 84 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (_g11 : s.reg 11 = addr (a.config))
    (g13 : s.reg 13 = addr (a.out))
    (g17 : s.reg 17 = addr (a.validators))
    (g7 : s.reg 7 = addr (field a))
    (g14 : s.reg 14 = addr (current a))
    (g12 : s.reg 12 = addr (0))
    (g28 : s.reg 28 = addr (flagsField a)) :
    ∃ v t, Ready e a.preset 108 v t ∧
      Segment e u s v t (invalidtimeLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (0) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 17 = addr (a.validators) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 12 = addr (0) ∧
      t.reg 28 = addr (flagsField a) := by
  let s84 := s
  have h84 : Ready e a.preset 84 u s84 := h
  have k84 : Held e s84 := keep
  have b84 : s84.mem = s.mem := rfl
  obtain ⟨u88,s88,h88,p84,z84⟩ := writeReg h84 (by decide) (by decide) (addi 11 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode84 a.preset _ h84.board) (lantern_store_size.retireAddi _ _ h84.agree h84.board 11 0 0) rfl 11 (by decide)
    (s84.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)
  have x84 : s88.reg 11 = addr (0) := by rw [z84.value,show s84.reg 0 = 0 from rfl];rfl
  have m84 := z84.mem
  have k88 := k84.put z84 (by unfold Guard;decide)
  have b88 : s88.mem = s.mem := by rw [m84]
  obtain ⟨u92,s92,h92,p88,m88,r88⟩ := jump88 h88
  have k92 : Held e s92 := fun d hd ne => (r88 _).trans (k88 d hd ne)
  have b92 : s92.mem = s.mem := by rw [m88];exact b88
  exact ⟨_,
    _,
    h92,
    (p84.join p88),
    b92,
    k92,
    (by rw [r88 10, z84.other 10 (by decide), g10]),
    (by rw [r88 11, x84]),
    (by rw [r88 13, z84.other 13 (by decide), g13]),
    (by rw [r88 17, z84.other 17 (by decide), g17]),
    (by rw [r88 7, z84.other 7 (by decide), g7]),
    (by rw [r88 14, z84.other 14 (by decide), g14]),
    (by rw [r88 12, z84.other 12 (by decide), g12]),
    (by rw [r88 28, z84.other 28 (by decide), g28])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
