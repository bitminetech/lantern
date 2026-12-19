import LanternProofs.StoreResizeArithmetic
import LanternProofs.RISCV64.StoreCopy.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.StoreCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.StoreCopy

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def votesetupLog (e : Env) (a : Args) : List Event := [
    rwEvent e 288 false (a.store+280) 8,
    quiet e 292,
    quiet e 296,
    rwEvent e 300 false (a.store+288) 8,
    quiet e 304,
    quiet e 308]


theorem runVoteSetup (ha : admitted e m a) (he : Entry m a)
    (read : Unchanged m a s.mem)
    (en : sufficient a)
    (h : Ready e a.preset 288 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.store))
    (g12 : s.reg 12 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (offsetOf a))
    (_g5 : s.reg 5 = addr (nodeStride a.preset))
    (g30 : s.reg 30 = addr (32)) :
    ∃ v t, Ready e a.preset 312 v t ∧
      Segment e u s v t (votesetupLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 11 = addr (votesAt a) ∧
      t.reg 17 = addr (a.out+offsetOf a) ∧
      t.reg 13 = addr (used a) ∧
      t.reg 15 = addr (a.validators-a.count) ∧
      t.reg 30 = addr (32) := by
  let s288 := s
  have h288 : Ready e a.preset 288 u s288 := h
  have k288 : Held e s288 := keep
  have b288 : s288.mem = s.mem := rfl
  obtain ⟨u292,s292,h292,p288,z288⟩ := load8 h288 (by decide) (by decide)
    11 (by decide) 10 280 (by generalize a.preset = pr; cases pr <;> decide) (decode288 a.preset _ h288.board) (a.store+280) (storeSpan he (off:=280) (by decide) (by decide)).fit (storeSpan he (off:=280) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((storeSpan he (off:=280) (by decide) (by decide)).rd q hq))
    (by rw [g10];apply plusAddr (y:=280);omega)
  have x288 : s292.reg 11 = addr (a.validatorOffset) :=
    z288.value.trans (congrArg addr (show readLE s288.mem (a.store+280) 8 = a.validatorOffset from by rw [b288];exact (read.read he (by omega) (by have := bounds he;omega)).trans he.validatorOffset))
  have m288 := z288.mem
  have k292 := k288.put z288 (by unfold Guard;decide)
  have b292 : s292.mem = s.mem := by rw [m288]
  obtain ⟨u296,s296,h296,p292,z292⟩ := writeReg h292 (by decide) (by decide) (alu 11 10 11 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode292 a.preset _ h292.board) (lantern_store_size.retireAdd _ _ h292.agree h292.board 11 10 11) rfl 11 (by decide)
    (s292.reg 10 + s292.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h292.pc,h292.sp,rfl,rfl⟩)
  have x292 : s296.reg 11 = addr (votesAt a) := by rw [z292.value,z288.other 10 (by decide),g10,x288];exact plusAddr _ _ _ rfl
  have m292 := z292.mem
  have k296 := k292.put z292 (by unfold Guard;decide)
  have b296 : s296.mem = s.mem := by rw [m292];exact b292
  obtain ⟨u300,s300,h300,p296,z296⟩ := writeReg h296 (by decide) (by decide) (alu 17 12 16 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode296 a.preset _ h296.board) (lantern_store_size.retireAdd _ _ h296.agree h296.board 17 12 16) rfl 17 (by decide)
    (s296.reg 12 + s296.reg 16) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h296.pc,h296.sp,rfl,rfl⟩)
  have x296 : s300.reg 17 = addr (a.out+offsetOf a) := by rw [z296.value,z292.other 12 (by decide),z288.other 12 (by decide),g12,z292.other 16 (by decide),z288.other 16 (by decide),g16];exact plusAddr _ _ _ rfl
  have m296 := z296.mem
  have k300 := k296.put z296 (by unfold Guard;decide)
  have b300 : s300.mem = s.mem := by rw [m296];exact b296
  obtain ⟨u304,s304,h304,p300,z300⟩ := load8 h300 (by decide) (by decide)
    14 (by decide) 10 288 (by generalize a.preset = pr; cases pr <;> decide) (decode300 a.preset _ h300.board) (a.store+288) (storeSpan he (off:=288) (by decide) (by decide)).fit (storeSpan he (off:=288) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((storeSpan he (off:=288) (by decide) (by decide)).rd q hq))
    (by rw [z296.other 10 (by decide),z292.other 10 (by decide),z288.other 10 (by decide),g10];apply plusAddr (y:=288);omega)
  have x300 : s304.reg 14 = addr (a.count) :=
    z300.value.trans (congrArg addr (show readLE s300.mem (a.store+288) 8 = a.count from by rw [b300];exact (read.read he (by omega) (by have := bounds he;omega)).trans he.count))
  have m300 := z300.mem
  have k304 := k300.put z300 (by unfold Guard;decide)
  have b304 : s304.mem = s.mem := by rw [m300];exact b300
  obtain ⟨u308,s308,h308,p304,z304⟩ := writeReg h304 (by decide) (by decide) (alu 15 15 14 .SUB)
    (by generalize a.preset = pr; cases pr <;> decide) (decode304 a.preset _ h304.board) (lantern_validator_room.retireGpr h304.agree h304.board 4 _ 15 _ (exec_RTYPE _ s304 (h304.agree.regs.next _) 14 15 15 .SUB)) rfl 15 (by decide)
    (s304.reg 15 - s304.reg 14) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h304.pc,h304.sp,rfl,rfl⟩)
  have x304 : s308.reg 15 = addr (a.validators-a.count) := by rw [z304.value,z300.other 15 (by decide),z296.other 15 (by decide),z292.other 15 (by decide),z288.other 15 (by decide),g15,x300,addrDiff en.2.1]
  have m304 := z304.mem
  have k308 := k304.put z304 (by unfold Guard;decide)
  have b308 : s308.mem = s.mem := by rw [m304];exact b304
  obtain ⟨u312,s312,h312,p308,z308⟩ := writeReg h308 (by decide) (by decide) (shift 13 14 5 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode308 a.preset _ h308.board) (lantern_store_size.retireSll _ _ h308.agree h308.board 13 14 5) rfl 13 (by decide)
    (s308.reg 14 <<< (5 : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h308.pc,h308.sp,rfl,rfl⟩)
  have x308 : s312.reg 13 = addr (used a) := by rw [z308.value,z304.other 14 (by decide),x300];exact Eq.trans (show _ = addr (a.count) <<< (5:Nat) by generalize a.preset = pr;cases pr <;> rfl) (leftShift a.count 5)
  have m308 := z308.mem
  have k312 := k308.put z308 (by unfold Guard;decide)
  have b312 : s312.mem = s.mem := by rw [m308];exact b308
  exact ⟨_,
    _,
    h312,
    (((((p288.join p292).join p296).join p300).join p304).join p308),
    b312,
    k312,
    (by rw [z308.other 11 (by decide), z304.other 11 (by decide), z300.other 11 (by decide), z296.other 11 (by decide), x292]),
    (by rw [z308.other 17 (by decide), z304.other 17 (by decide), z300.other 17 (by decide), x296]),
    x308,
    (by rw [z308.other 15 (by decide), x304]),
    (by rw [z308.other 30 (by decide), z304.other 30 (by decide), z300.other 30 (by decide), z296.other 30 (by decide), z292.other 30 (by decide), z288.other 30 (by decide), g30])⟩

end Lantern.Proofs.RISCV64.StoreCopy
