import LanternProofs.RISCV64.ShuffledIndex.Seed
import LanternProofs.RISCV64.ShuffledIndex.Link
import LanternProofs.RISCV64.ShuffledIndex.Decode5
import LanternProofs.RISCV64.ShuffledIndex.Decode6
import LanternProofs.RISCV64.ShuffledIndex.Common

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


theorem setup37 (ha : admitted e m a) (h216 : Ready e a.preset 216 u s) (first : s.reg 10 = addr (low e)) :
    ∃ v t, Call e a 37 v t ∧ Segment e u s v t (setupEvents e 216) ∧ t.mem = s.mem ∧ Same s t := by
  let s216 := s
  obtain ⟨u220,s220,h220,w216,z216⟩ := writeReg h216 (by decide) (by decide) (addi 11 2 72) (by cases a.preset <;> decide) (decode216 a.preset _ h216.board)
    (lantern_store_size.retireAddi _ _ h216.agree h216.board 11 2 72) rfl 11 (by decide) (s216.reg 2 + (72#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h216.pc,h216.sp,rfl,rfl⟩)
  obtain ⟨u224,s224,h224,w220,z220⟩ := writeReg h220 (by decide) (by decide) (addi 12 2 40) (by cases a.preset <;> decide) (decode220 a.preset _ h220.board)
    (lantern_store_size.retireAddi _ _ h220.agree h220.board 12 2 40) rfl 12 (by decide) (s220.reg 2 + (40#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
  obtain ⟨u228,s228,h228,w224,z224⟩ := writeReg h224 (by decide) (by decide) high (by cases a.preset <;> decide) (decode224 a.preset _ h224.board)
    (secondHighRetire h224) rfl 1 (by decide) (s224.pc + 0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h224.pc,h224.sp,rfl,rfl⟩)
  have dest : s228.reg 1 + (-288#12).signExtend 64 = e.base := by
    rw [z224.value,BitVec.add_zero,h224.pc,start,BitVec.add_assoc,BitVec.add_assoc];exact BitVec.add_zero _
  have al : (s228.reg 1 + (-288#12).signExtend 64).toNat % 2 = 0 := by
    rw [dest]
    have := ha.1.base
    omega
  have target := (lantern_store_size.evenMask _ al).trans dest
  let t := cpuPut {s228 with pc := e.base} 1 (start e + addr 232)
  have eq : effect s228 bucketInvoke = t := by
    change cpuPut {s228 with pc := (s228.reg 1 + (-288#12).signExtend 64) &&& ~~~1#64} 1 (cpuAdvance s228 4).pc = _
    rw [target,StateCopySize.advanceAt h228.pc 4]
  obtain ⟨v,live,w228⟩ := execute h228 (by decide) (by decide) _ (by cases a.preset <;> decide) (decode228 a.preset _ h228.board)
    (secondJumpRetire h228 al) rfl eq (by unfold t;rw [cpuPut_mem];exact h228.code) (linkEvent e 228)
    (Event.mk.injEq .. |>.mpr ⟨h228.pc,h228.sp,rfl,congrArg some target⟩)
  have same (d : Reg) (hd : d ≠ 1) : t.reg d = s228.reg d :=
    by
      unfold t
      rw [cpuPut_reg,ite_eq_right hd]
      by_cases hz : d = 0
      · subst d;rfl
      · rw [ite_eq_right hz];rfl
  have mm : t.mem = s.mem := by
    unfold t;rw [cpuPut_mem];exact z224.mem.trans (z220.mem.trans z216.mem)
  have keep : Same s s228 := (show Same s s from fun _ _ => rfl) |>.put z216 (by decide) |>.put z220 (by decide) |>.put z224 (by decide)
  refine ⟨_,_,⟨by unfold t;rw [cpuPut_pc],(same 2 (by decide)).trans h228.sp,live,?_,?_,?_,
    by unfold t;rw [cpuPut_reg,ite_eq_left rfl,ite_eq_right (by decide)];rfl⟩,(((w216.join w220).join w224).join w228),mm,
    fun d hd => (same _ (by intro eq;subst d;exact (by decide : ¬Keep 1) hd)).trans (keep d hd)⟩
  · rw [same _ (by decide),z224.other _ (by decide),z220.other _ (by decide),z216.other _ (by decide),first]
  · rw [same _ (by decide),z224.other _ (by decide),z220.other _ (by decide),z216.value,h216.sp]
    exact (BitVec.ofNat_add (low e) 72).symm
  · rw [same _ (by decide),z224.other _ (by decide),z220.value,h220.sp]
    exact (BitVec.ofNat_add (low e) 40).symm

end Lantern.Proofs.RISCV64.ShuffledIndex
