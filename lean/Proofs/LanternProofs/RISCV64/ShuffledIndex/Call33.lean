import LanternProofs.RISCV64.ShuffledIndex.Seed
import LanternProofs.RISCV64.ShuffledIndex.Link
import LanternProofs.RISCV64.ShuffledIndex.Decode3
import LanternProofs.RISCV64.ShuffledIndex.Decode4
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


theorem setup33 (ha : admitted e m a) (h140 : Ready e a.preset 140 u s) (first : s.reg 10 = addr (low e)) :
    ∃ v t, Call e a 33 v t ∧ Segment e u s v t (setupEvents e 140) ∧ t.mem = s.mem ∧ Same s t := by
  let s140 := s
  obtain ⟨u144,s144,h144,w140,z140⟩ := writeReg h140 (by decide) (by decide) (addi 11 2 72) (by cases a.preset <;> decide) (decode140 a.preset _ h140.board)
    (lantern_store_size.retireAddi _ _ h140.agree h140.board 11 2 72) rfl 11 (by decide) (s140.reg 2 + (72#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h140.pc,h140.sp,rfl,rfl⟩)
  obtain ⟨u148,s148,h148,w144,z144⟩ := writeReg h144 (by decide) (by decide) (addi 12 2 40) (by cases a.preset <;> decide) (decode144 a.preset _ h144.board)
    (lantern_store_size.retireAddi _ _ h144.agree h144.board 12 2 40) rfl 12 (by decide) (s144.reg 2 + (40#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h144.pc,h144.sp,rfl,rfl⟩)
  obtain ⟨u152,s152,h152,w148,z148⟩ := writeReg h148 (by decide) (by decide) high (by cases a.preset <;> decide) (decode148 a.preset _ h148.board)
    (highRetire h148) rfl 1 (by decide) (s148.pc + 0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)
  have dest : s152.reg 1 + (-212#12).signExtend 64 = e.base := by
    rw [z148.value,BitVec.add_zero,h148.pc,start,BitVec.add_assoc,BitVec.add_assoc];exact BitVec.add_zero _
  have al : (s152.reg 1 + (-212#12).signExtend 64).toNat % 2 = 0 := by
    rw [dest]
    have := ha.1.base
    omega
  have target := (lantern_store_size.evenMask _ al).trans dest
  let t := cpuPut {s152 with pc := e.base} 1 (start e + addr 156)
  have eq : effect s152 invoke = t := by
    change cpuPut {s152 with pc := (s152.reg 1 + (-212#12).signExtend 64) &&& ~~~1#64} 1 (cpuAdvance s152 4).pc = _
    rw [target,StateCopySize.advanceAt h152.pc 4]
  obtain ⟨v,live,w152⟩ := execute h152 (by decide) (by decide) _ (by cases a.preset <;> decide) (decode152 a.preset _ h152.board)
    (jumpRetire h152 al) rfl eq (by unfold t;rw [cpuPut_mem];exact h152.code) (linkEvent e 152)
    (Event.mk.injEq .. |>.mpr ⟨h152.pc,h152.sp,rfl,congrArg some target⟩)
  have same (d : Reg) (hd : d ≠ 1) : t.reg d = s152.reg d :=
    by
      unfold t
      rw [cpuPut_reg,ite_eq_right hd]
      by_cases hz : d = 0
      · subst d;rfl
      · rw [ite_eq_right hz];rfl
  have mm : t.mem = s.mem := by
    unfold t;rw [cpuPut_mem];exact z148.mem.trans (z144.mem.trans z140.mem)
  have keep : Same s s152 := (show Same s s from fun _ _ => rfl) |>.put z140 (by decide) |>.put z144 (by decide) |>.put z148 (by decide)
  refine ⟨_,_,⟨by unfold t;rw [cpuPut_pc],(same 2 (by decide)).trans h152.sp,live,?_,?_,?_,
    by unfold t;rw [cpuPut_reg,ite_eq_left rfl,ite_eq_right (by decide)];rfl⟩,(((w140.join w144).join w148).join w152),mm,
    fun d hd => (same _ (by intro eq;subst d;exact (by decide : ¬Keep 1) hd)).trans (keep d hd)⟩
  · rw [same _ (by decide),z148.other _ (by decide),z144.other _ (by decide),z140.other _ (by decide),first]
  · rw [same _ (by decide),z148.other _ (by decide),z144.other _ (by decide),z140.value,h140.sp]
    exact (BitVec.ofNat_add (low e) 72).symm
  · rw [same _ (by decide),z148.other _ (by decide),z144.value,h144.sp]
    exact (BitVec.ofNat_add (low e) 40).symm

end Lantern.Proofs.RISCV64.ShuffledIndex
