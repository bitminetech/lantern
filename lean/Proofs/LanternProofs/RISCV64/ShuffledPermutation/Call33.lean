import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.RISCV64.ShuffledPermutation.Common
import LanternProofs.RISCV64.ShuffledPermutation.Link

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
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


theorem setup33 (ha : admitted e m a) (h228 : Ready e a.preset 228 u s) (first : s.reg 10 = addr (low e))
    :
    ∃ v t, Call e a 33 (low e+40) v t ∧ Segment e u s v t (setupEvents e 228) ∧
      t.mem = s.mem ∧ Same s t := by
  let s228 := s
  obtain ⟨u232,s232,h232,w228,z228⟩ := writeReg h228 (by decide) (by decide) (addi 11 2 72) (by cases a.preset <;> decide) (decode228 a.preset _ h228.board)
    (lantern_store_size.retireAddi _ _ h228.agree h228.board 11 2 72) rfl 11 (by decide) (s228.reg 2 + (72#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h228.pc,h228.sp,rfl,rfl⟩)
  obtain ⟨u236,s236,h236,w232,z232⟩ := writeReg h232 (by decide) (by decide) (addi 12 2 40) (by cases a.preset <;> decide) (decode232 a.preset _ h232.board)
    (lantern_store_size.retireAddi _ _ h232.agree h232.board 12 2 40) rfl 12 (by decide) (s232.reg 2 + (40#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h232.pc,h232.sp,rfl,rfl⟩)
  obtain ⟨u240,s240,h240,w236,z236⟩ := writeReg h236 (by decide) (by decide) high (by cases a.preset <;> decide) (decode236 a.preset _ h236.board)
    (highRetire h236) rfl 1 (by decide) (s236.pc + 0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h236.pc,h236.sp,rfl,rfl⟩)
  have dest : s240.reg 1 + (-700#12).signExtend 64 = e.base := by
    rw [z236.value,BitVec.add_zero,h236.pc,start,BitVec.add_assoc,BitVec.add_assoc];exact BitVec.add_zero _
  have al : (s240.reg 1 + (-700#12).signExtend 64).toNat % 2 = 0 := by
    rw [dest]
    have := ha.1.base
    omega
  have target := (lantern_store_size.evenMask _ al).trans dest
  let t := cpuPut {s240 with pc := e.base} 1 (start e + addr 244)
  have eq : effect s240 invoke = t := by
    change cpuPut {s240 with pc := (s240.reg 1 + (-700#12).signExtend 64) &&& ~~~1#64} 1 (cpuAdvance s240 4).pc = _
    rw [target,StateCopySize.advanceAt h240.pc 4]
  obtain ⟨v,live,w240⟩ := execute h240 (by decide) (by decide) _ (by cases a.preset <;> decide) (decode240 a.preset _ h240.board)
    (jumpRetire h240 al) rfl eq (by unfold t;rw [cpuPut_mem];exact h240.code) (linkEvent e 240)
    (Event.mk.injEq .. |>.mpr ⟨h240.pc,h240.sp,rfl,congrArg some target⟩)
  have same (d : Reg) (hd : d ≠ 1) : t.reg d = s240.reg d :=
    by
      unfold t
      rw [cpuPut_reg,ite_eq_right hd]
      by_cases hz : d = 0
      · subst d;rfl
      · rw [ite_eq_right hz];rfl
  have mm : t.mem = s.mem := by
    unfold t;rw [cpuPut_mem];exact z236.mem.trans (z232.mem.trans z228.mem)
  have keep : Same s s240 := (show Same s s from fun _ _ => rfl) |>.put z228 (by decide) |>.put z232 (by decide) |>.put z236 (by decide)
  refine ⟨_,_,⟨by unfold t;rw [cpuPut_pc],(same 2 (by decide)).trans h240.sp,live,?_,?_,?_,
    by unfold t;rw [cpuPut_reg,ite_eq_left rfl,ite_eq_right (by decide)];rfl⟩,(((w228.join w232).join w236).join w240),mm,
    fun d hd => (same _ (by intro eq;subst d;exact (by decide : ¬Keep 1) hd)).trans (keep d hd)⟩
  · rw [same _ (by decide),z236.other _ (by decide),z232.other _ (by decide),z228.other _ (by decide),first]
  · rw [same _ (by decide),z236.other _ (by decide),z232.other _ (by decide),z228.value,h228.sp]
    exact (BitVec.ofNat_add (low e) 72).symm
  · rw [same _ (by decide),z236.other _ (by decide),z232.value,h232.sp]
    exact (BitVec.ofNat_add (low e) 40).symm

end Lantern.Proofs.RISCV64.ShuffledPermutation
