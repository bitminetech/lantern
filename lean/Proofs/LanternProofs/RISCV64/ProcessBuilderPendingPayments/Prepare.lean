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
def prepareLog (e : Env) (_a : Args) : List Event := [
    quiet e 284,
    quiet e 288,
    quiet e 292,
    quiet e 296]


theorem runPrepare (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 284 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (pay a (7*slots a))) :
    ∃ v t, Ready e a.preset 300 v t ∧
      Segment e u s v t (prepareLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (pay a 0) ∧
      t.reg 11 = addr (pay a (7*slots a+0)) ∧
      t.reg 12 = addr (7*slots a-0) ∧
      t.reg 13 = addr (a.out) := by
  let s284 := s
  have h284 : Ready e a.preset 284 u s284 := h
  have k284 : Held e s284 := keep
  have b284 : s284.mem = s.mem := rfl
  obtain ⟨u288,s288,h288,p284,z284⟩ := writeReg h284 (by decide) (by decide) (high 5 (if a.preset = .mainnet then 669 else 3))
    (by generalize a.preset = pr; cases pr <;> decide) (decode284 a.preset _ h284.board) (lantern_validator_room.retireGpr h284.agree h284.board 4 _ 5 _ (run_UTYPE_LUI _ (if a.preset = .mainnet then 669 else 3) 5)) rfl 5 (by decide)
    ((((if a.preset = .mainnet then 669 else 3) : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h284.pc,h284.sp,rfl,rfl⟩)
  have x284 : s288.reg 5 = addr ((((if a.preset = .mainnet then 669 else 3) : BitVec 20).toNat * 4096)) := by rw [z284.value];generalize a.preset = pr;cases pr <;> rfl
  have m284 := z284.mem
  have k288 := k284.put z284 (by unfold Guard;decide)
  have b288 : s288.mem = s.mem := by rw [m284]
  obtain ⟨u292,s292,h292,p288,z288⟩ := writeReg h288 (by decide) (by decide) (addi 5 5 (if a.preset = .mainnet then 2320 else 2456))
    (by generalize a.preset = pr; cases pr <;> decide) (decode288 a.preset _ h288.board) (lantern_store_size.retireAddi _ _ h288.agree h288.board 5 5 (if a.preset = .mainnet then 2320 else 2456)) rfl 5 (by decide)
    (s288.reg 5 + ((if a.preset = .mainnet then 2320 else 2456) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h288.pc,h288.sp,rfl,rfl⟩)
  have x288 : s292.reg 5 = addr (payOffset a.preset) := by rw [z288.value,x284];generalize a.preset = pr;cases pr <;> rfl
  have m288 := z288.mem
  have k292 := k288.put z288 (by unfold Guard;decide)
  have b292 : s292.mem = s.mem := by rw [m288];exact b288
  obtain ⟨u296,s296,h296,p292,z292⟩ := writeReg h292 (by decide) (by decide) (alu 10 10 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode292 a.preset _ h292.board) (lantern_store_size.retireAdd _ _ h292.agree h292.board 10 10 5) rfl 10 (by decide)
    (s292.reg 10 + s292.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h292.pc,h292.sp,rfl,rfl⟩)
  have x292 : s296.reg 10 = addr (pay a 0) := by rw [z292.value,z288.other 10 (by decide),z284.other 10 (by decide),g10,x288];exact plusAddr (a.state) (payOffset a.preset) (pay a 0) (by unfold pay;omega)
  have m292 := z292.mem
  have k296 := k292.put z292 (by unfold Guard;decide)
  have b296 : s296.mem = s.mem := by rw [m292];exact b292
  obtain ⟨u300,s300,h300,p296,z296⟩ := writeReg h296 (by decide) (by decide) (addi 12 0 (if a.preset = .mainnet then 224 else 56))
    (by generalize a.preset = pr; cases pr <;> decide) (decode296 a.preset _ h296.board) (lantern_store_size.retireAddi _ _ h296.agree h296.board 12 0 (if a.preset = .mainnet then 224 else 56)) rfl 12 (by decide)
    (s296.reg 0 + ((if a.preset = .mainnet then 224 else 56) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h296.pc,h296.sp,rfl,rfl⟩)
  have x296 : s300.reg 12 = addr (7*slots a) := by rw [z296.value,show s296.reg 0 = 0 from rfl];unfold slots;generalize a.preset = pr;cases pr <;> rfl
  have m296 := z296.mem
  have k300 := k296.put z296 (by unfold Guard;decide)
  have b300 : s300.mem = s.mem := by rw [m296];exact b296
  exact ⟨_,
    _,
    h300,
    (((p284.join p288).join p292).join p296),
    b300,
    k300,
    (by rw [z296.other 10 (by decide), x292]),
    (by rw [z296.other 11 (by decide),z292.other 11 (by decide),z288.other 11 (by decide),z284.other 11 (by decide),g11];rfl),
    (by rw [x296];rfl),
    (by rw [z296.other 13 (by decide), z292.other 13 (by decide), z288.other 13 (by decide), z284.other 13 (by decide), g13])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderPendingPayments
