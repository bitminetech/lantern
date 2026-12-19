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

def locateLog (e : Env) (_a : Args) : List Event := [
    quiet e 508,
    quiet e 512,
    quiet e 516,
    quiet e 520,
    quiet e 524,
    quiet e 528,
    quiet e 532]


theorem runLocate (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 508 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (chosen a))
    (g14 : s.reg 14 = addr (a.out))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset 536 v t ∧
      Segment e u s v t (locateLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 12 = addr (rowBase a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 17 = addr (header a) := by
  let s508 := s
  have h508 : Ready e a.preset 508 u s508 := h
  have k508 : Held e s508 := keep
  have b508 : s508.mem = s.mem := rfl
  obtain ⟨u512,s512,h512,p508,z508⟩ := writeReg h508 (by decide) (by decide) (shift 12 12 (if a.preset = .mainnet then 5 else 3) .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode508 a.preset _ h508.board) (lantern_store_size.retireSll _ _ h508.agree h508.board 12 12 ((if a.preset = .mainnet then 5 else 3) : BitVec 6)) rfl 12 (by decide)
    (s508.reg 12 <<< ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h508.pc,h508.sp,rfl,rfl⟩)
  have x508 : s512.reg 12 = addr (firstSlot a (chosen a)) := by rw [z508.value,g12,show ((if a.preset = .mainnet then 5 else 3) : BitVec 6).toNat = GetIndexForNewBuilder.log2SlotsPerEpoch a.preset by generalize a.preset = pr;cases pr <;> rfl,shiftStart]
  have m508 := z508.mem
  have k512 := k508.put z508 (by unfold Guard;decide)
  have b512 : s512.mem = s.mem := by rw [m508]
  obtain ⟨u516,s516,h516,p512,z512⟩ := writeReg h512 (by decide) (by decide) (addi 28 0 (if a.preset = .mainnet then 512 else 4))
    (by generalize a.preset = pr; cases pr <;> decide) (decode512 a.preset _ h512.board) (lantern_store_size.retireAddi _ _ h512.agree h512.board 28 0 (if a.preset = .mainnet then 512 else 4)) rfl 28 (by decide)
    (s512.reg 0 + ((if a.preset = .mainnet then 512 else 4) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h512.pc,h512.sp,rfl,rfl⟩)
  have x512 : s516.reg 28 = addr (history a / 16) := by rw [z512.value,show s512.reg 0 = 0 from rfl];unfold history;generalize a.preset = pr;cases pr <;> rfl
  have m512 := z512.mem
  have k516 := k512.put z512 (by unfold Guard;decide)
  have b516 : s516.mem = s.mem := by rw [m512];exact b512
  obtain ⟨u520,s520,h520,p516,z516⟩ := writeReg h516 (by decide) (by decide) (shift 28 28 4 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode516 a.preset _ h516.board) (lantern_store_size.retireSll _ _ h516.agree h516.board 28 28 4) rfl 28 (by decide)
    (s516.reg 28 <<< (4:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h516.pc,h516.sp,rfl,rfl⟩)
  have x516 : s520.reg 28 = addr (history a) := by rw [z516.value,x512];unfold history;generalize a.preset = pr;cases pr <;> rfl
  have m516 := z516.mem
  have k520 := k516.put z516 (by unfold Guard;decide)
  have b520 : s520.mem = s.mem := by rw [m516];exact b516
  obtain ⟨u524,s524,h524,p520,z520⟩ := writeReg h520 (by decide) (by decide) (addi 28 28 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode520 a.preset _ h520.board) (lantern_store_size.retireAddi _ _ h520.agree h520.board 28 28 4095) rfl 28 (by decide)
    (s520.reg 28 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h520.pc,h520.sp,rfl,rfl⟩)
  have x520 : s524.reg 28 = addr (history a-1) := by rw [z520.value,x516];rw [← addrDiff (by have := params a;omega : 1 ≤ history a),BitVec.sub_eq_add_neg];rfl
  have m520 := z520.mem
  have k524 := k520.put z520 (by unfold Guard;decide)
  have b524 : s524.mem = s.mem := by rw [m520];exact b520
  obtain ⟨u528,s528,h528,p524,z524⟩ := writeReg h524 (by decide) (by decide) (alu 12 12 28 .AND)
    (by generalize a.preset = pr; cases pr <;> decide) (decode524 a.preset _ h524.board) (lantern_validator_room.retireAnd _ _ h524.agree h524.board 12 12 28) rfl 12 (by decide)
    (s524.reg 12 &&& s524.reg 28) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h524.pc,h524.sp,rfl,rfl⟩)
  have x524 : s528.reg 12 = addr (rowIndex a) := by rw [z524.value,z520.other 12 (by decide),z516.other 12 (by decide),z512.other 12 (by decide),x508,x520];exact ring a
  have m524 := z524.mem
  have k528 := k524.put z524 (by unfold Guard;decide)
  have b528 : s528.mem = s.mem := by rw [m524];exact b524
  obtain ⟨u532,s532,h532,p528,z528⟩ := writeReg h528 (by decide) (by decide) (shift 12 12 5 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode528 a.preset _ h528.board) (lantern_store_size.retireSll _ _ h528.agree h528.board 12 12 5) rfl 12 (by decide)
    (s528.reg 12 <<< (5:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h528.pc,h528.sp,rfl,rfl⟩)
  have x528 : s532.reg 12 = addr (rowIndex a*32) := by rw [z528.value,x524,leftShift]
  have m528 := z528.mem
  have k532 := k528.put z528 (by unfold Guard;decide)
  have b532 : s532.mem = s.mem := by rw [m528];exact b528
  obtain ⟨u536,s536,h536,p532,z532⟩ := writeReg h532 (by decide) (by decide) (alu 12 12 10 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode532 a.preset _ h532.board) (lantern_store_size.retireAdd _ _ h532.agree h532.board 12 12 10) rfl 12 (by decide)
    (s532.reg 12 + s532.reg 10) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h532.pc,h532.sp,rfl,rfl⟩)
  have x532 : s536.reg 12 = addr (rowBase a) := by rw [z532.value,x528,z528.other 10 (by decide),z524.other 10 (by decide),z520.other 10 (by decide),z516.other 10 (by decide),z512.other 10 (by decide),z508.other 10 (by decide),g10];exact plusAddr (rowIndex a*32) (a.state) (rowBase a) (by unfold rowBase;omega)
  have m532 := z532.mem
  have k536 := k532.put z532 (by unfold Guard;decide)
  have b536 : s536.mem = s.mem := by rw [m532];exact b532
  exact ⟨_,
    _,
    h536,
    ((((((p508.join p512).join p516).join p520).join p524).join p528).join p532),
    b536,
    k536,
    x532,
    (by rw [z532.other 14 (by decide), z528.other 14 (by decide), z524.other 14 (by decide), z520.other 14 (by decide), z516.other 14 (by decide), z512.other 14 (by decide), z508.other 14 (by decide), g14]),
    (by rw [z532.other 17 (by decide), z528.other 17 (by decide), z524.other 17 (by decide), z520.other 17 (by decide), z516.other 17 (by decide), z512.other 17 (by decide), z508.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
