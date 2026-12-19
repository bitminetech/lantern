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
def bumpLog (e : Env) (_a : Args) : List Event := [
    quiet e 268,
    quiet e 272,
    quiet e 276]


theorem runBump (_ha : admitted e m a) (_he : Entry m a)
    (hi : idx < slots a)
    (h : Ready e a.preset 268 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (pay a (7 * idx)))
    (g12 : s.reg 12 = addr (slots a - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (quorum a))
    (g15 : s.reg 15 = addr (entryAt a (a.count+k)))
    (g16 : s.reg 16 = addr (a.count+k))
    (g28 : s.reg 28 = addr (header a)) :
    ∃ v t, Ready e a.preset (if idx+1 < slots a then 212 else 280) v t ∧
      Segment e u s v t (bumpLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (pay a (7*(idx+1))) ∧
      t.reg 12 = addr (slots a-(idx+1)) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (quorum a) ∧
      t.reg 15 = addr (entryAt a (a.count+k)) ∧
      t.reg 16 = addr (a.count+k) ∧
      t.reg 28 = addr (header a) := by
  let s268 := s
  have h268 : Ready e a.preset 268 u s268 := h
  have k268 : Held e s268 := keep
  have b268 : s268.mem = s.mem := rfl
  obtain ⟨u272,s272,h272,p268,z268⟩ := writeReg h268 (by decide) (by decide) (addi 11 11 56)
    (by generalize a.preset = pr; cases pr <;> decide) (decode268 a.preset _ h268.board) (lantern_store_size.retireAddi _ _ h268.agree h268.board 11 11 56) rfl 11 (by decide)
    (s268.reg 11 + (56 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h268.pc,h268.sp,rfl,rfl⟩)
  have x268 : s272.reg 11 = addr (pay a (7*(idx+1))) := by rw [z268.value,g11];exact plusAddr (pay a (7 * idx)) (56) (pay a (7*(idx+1))) (by unfold pay;omega)
  have m268 := z268.mem
  have k272 := k268.put z268 (by unfold Guard;decide)
  have b272 : s272.mem = s.mem := by rw [m268]
  obtain ⟨u276,s276,h276,p272,z272⟩ := writeReg h272 (by decide) (by decide) (addi 12 12 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode272 a.preset _ h272.board) (lantern_store_size.retireAddi _ _ h272.agree h272.board 12 12 4095) rfl 12 (by decide)
    (s272.reg 12 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h272.pc,h272.sp,rfl,rfl⟩)
  have x272 : s276.reg 12 = addr (slots a-(idx+1)) := by rw [z272.value,z268.other 12 (by decide),g12];rw [← decLeft hi,BitVec.sub_eq_add_neg];rfl
  have m272 := z272.mem
  have k276 := k272.put z272 (by unfold Guard;decide)
  have b276 : s276.mem = s.mem := by rw [m272];exact b272
  obtain ⟨u280,s280,h280,p276,m276,r276⟩ := jump276 h276 (idx+1 < slots a) (by rw [x272,show s276.reg 0 = 0 from rfl];exact nonzero hi (by have := slotBounds a;omega))
  have k280 : Held e s280 := fun d hd ne => (r276 _).trans (k276 d hd ne)
  have b280 : s280.mem = s.mem := by rw [m276];exact b276
  exact ⟨_,
    _,
    h280,
    ((p268.join p272).join p276),
    b280,
    k280,
    (by rw [r276 10, z272.other 10 (by decide), z268.other 10 (by decide), g10]),
    (by rw [r276 11, z272.other 11 (by decide), x268]),
    (by rw [r276 12, x272]),
    (by rw [r276 13, z272.other 13 (by decide), z268.other 13 (by decide), g13]),
    (by rw [r276 14, z272.other 14 (by decide), z268.other 14 (by decide), g14]),
    (by rw [r276 15, z272.other 15 (by decide), z268.other 15 (by decide), g15]),
    (by rw [r276 16, z272.other 16 (by decide), z268.other 16 (by decide), g16]),
    (by rw [r276 28, z272.other 28 (by decide), z268.other 28 (by decide), g28])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
