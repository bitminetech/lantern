import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.RISCV64.ProcessBuilderPendingPayments.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderPendingPayments

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def rotateLog (e : Env) (_a : Args) : List Event := [
    quiet e 312,
    quiet e 316,
    quiet e 320,
    quiet e 324]


theorem runRotate (_ha : admitted e m a) (_he : Entry m a)
    (hi : idx < 7*slots a)
    (h : Ready e a.preset 312 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (pay a idx))
    (g11 : s.reg 11 = addr (pay a (7*slots a + idx)))
    (g12 : s.reg 12 = addr (7*slots a - idx))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset (if idx+1 < 7*slots a then 300 else 328) v t ∧
      Segment e u s v t (rotateLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (pay a (idx+1)) ∧
      t.reg 11 = addr (pay a (7*slots a+(idx+1))) ∧
      t.reg 12 = addr (7*slots a-(idx+1)) ∧
      t.reg 13 = addr (a.out) := by
  let s312 := s
  have h312 : Ready e a.preset 312 u s312 := h
  have k312 : Held e s312 := keep
  have b312 : s312.mem = s.mem := rfl
  obtain ⟨u316,s316,h316,p312,z312⟩ := writeReg h312 (by decide) (by decide) (addi 11 11 8)
    (by generalize a.preset = pr; cases pr <;> decide) (decode312 a.preset _ h312.board) (lantern_store_size.retireAddi _ _ h312.agree h312.board 11 11 8) rfl 11 (by decide)
    (s312.reg 11 + (8 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h312.pc,h312.sp,rfl,rfl⟩)
  have x312 : s316.reg 11 = addr (pay a (7*slots a+(idx+1))) := by rw [z312.value,g11];exact plusAddr (pay a (7*slots a + idx)) (8) (pay a (7*slots a+(idx+1))) (by unfold pay;omega)
  have m312 := z312.mem
  have k316 := k312.put z312 (by unfold Guard;decide)
  have b316 : s316.mem = s.mem := by rw [m312]
  obtain ⟨u320,s320,h320,p316,z316⟩ := writeReg h316 (by decide) (by decide) (addi 10 10 8)
    (by generalize a.preset = pr; cases pr <;> decide) (decode316 a.preset _ h316.board) (lantern_store_size.retireAddi _ _ h316.agree h316.board 10 10 8) rfl 10 (by decide)
    (s316.reg 10 + (8 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h316.pc,h316.sp,rfl,rfl⟩)
  have x316 : s320.reg 10 = addr (pay a (idx+1)) := by rw [z316.value,z312.other 10 (by decide),g10];exact plusAddr (pay a idx) (8) (pay a (idx+1)) (by unfold pay;omega)
  have m316 := z316.mem
  have k320 := k316.put z316 (by unfold Guard;decide)
  have b320 : s320.mem = s.mem := by rw [m316];exact b316
  obtain ⟨u324,s324,h324,p320,z320⟩ := writeReg h320 (by decide) (by decide) (addi 12 12 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode320 a.preset _ h320.board) (lantern_store_size.retireAddi _ _ h320.agree h320.board 12 12 4095) rfl 12 (by decide)
    (s320.reg 12 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h320.pc,h320.sp,rfl,rfl⟩)
  have x320 : s324.reg 12 = addr (7*slots a-(idx+1)) := by rw [z320.value,z316.other 12 (by decide),z312.other 12 (by decide),g12];rw [← decLeft hi,BitVec.sub_eq_add_neg];rfl
  have m320 := z320.mem
  have k324 := k320.put z320 (by unfold Guard;decide)
  have b324 : s324.mem = s.mem := by rw [m320];exact b320
  obtain ⟨u328,s328,h328,p324,m324,r324⟩ := jump324 h324 (idx+1 < 7*slots a) (by rw [x320,show s324.reg 0 = 0 from rfl];exact nonzero hi (by have := slotBounds a;omega))
  have k328 : Held e s328 := fun d hd ne => (r324 _).trans (k324 d hd ne)
  have b328 : s328.mem = s.mem := by rw [m324];exact b324
  exact ⟨_,
    _,
    h328,
    (((p312.join p316).join p320).join p324),
    b328,
    k328,
    (by rw [r324 10, z320.other 10 (by decide), x316]),
    (by rw [r324 11, z320.other 11 (by decide), z316.other 11 (by decide), x312]),
    (by rw [r324 12, x320]),
    (by rw [r324 13, z320.other 13 (by decide), z316.other 13 (by decide), z312.other 13 (by decide), g13])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
