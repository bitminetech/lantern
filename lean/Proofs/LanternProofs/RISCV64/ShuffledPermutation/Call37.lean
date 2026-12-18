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


theorem setup37 (ha : admitted e m a) (h288 : Ready e a.preset 288 u s) (first : s.reg 10 = addr (low e))
    (cnt : s.reg 11 = addr (low e+72)) (data : s.reg 25 = addr (a.work+8)) (idx : s.reg 26 = addr j) :
    ∃ v t, Call e a 37 (digest a j) v t ∧ Segment e u s v t (setupEvents e 288) ∧
      t.mem = s.mem ∧ Same s t := by
  let s288 := s
  obtain ⟨u292,s292,h292,w288,z288⟩ := writeReg h288 (by decide) (by decide) (shift 12 26 5 .SLLI) (by cases a.preset <;> decide) (decode288 a.preset _ h288.board)
    (lantern_store_size.retireSll _ _ h288.agree h288.board 12 26 5) rfl 12 (by decide) (s288.reg 26 <<< 5) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h288.pc,h288.sp,rfl,rfl⟩)
  obtain ⟨u296,s296,h296,w292,z292⟩ := writeReg h292 (by decide) (by decide) (alu 12 25 12 .ADD) (by cases a.preset <;> decide) (decode292 a.preset _ h292.board)
    (lantern_validator_room.retireAdd _ _ h292.agree h292.board 12 25 12) rfl 12 (by decide) (s292.reg 25 + s292.reg 12) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h292.pc,h292.sp,rfl,rfl⟩)
  obtain ⟨u300,s300,h300,w296,z296⟩ := writeReg h296 (by decide) (by decide) high (by cases a.preset <;> decide) (decode296 a.preset _ h296.board)
    (secondHighRetire h296) rfl 1 (by decide) (s296.pc + 0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h296.pc,h296.sp,rfl,rfl⟩)
  have dest : s300.reg 1 + (-760#12).signExtend 64 = e.base := by
    rw [z296.value,BitVec.add_zero,h296.pc,start,BitVec.add_assoc,BitVec.add_assoc];exact BitVec.add_zero _
  have al : (s300.reg 1 + (-760#12).signExtend 64).toNat % 2 = 0 := by
    rw [dest]
    have := ha.1.base
    omega
  have target := (lantern_store_size.evenMask _ al).trans dest
  let t := cpuPut {s300 with pc := e.base} 1 (start e + addr 304)
  have eq : effect s300 bucketInvoke = t := by
    change cpuPut {s300 with pc := (s300.reg 1 + (-760#12).signExtend 64) &&& ~~~1#64} 1 (cpuAdvance s300 4).pc = _
    rw [target,StateCopySize.advanceAt h300.pc 4]
  obtain ⟨v,live,w300⟩ := execute h300 (by decide) (by decide) _ (by cases a.preset <;> decide) (decode300 a.preset _ h300.board)
    (secondJumpRetire h300 al) rfl eq (by unfold t;rw [cpuPut_mem];exact h300.code) (linkEvent e 300)
    (Event.mk.injEq .. |>.mpr ⟨h300.pc,h300.sp,rfl,congrArg some target⟩)
  have same (d : Reg) (hd : d ≠ 1) : t.reg d = s300.reg d :=
    by
      unfold t
      rw [cpuPut_reg,ite_eq_right hd]
      by_cases hz : d = 0
      · subst d;rfl
      · rw [ite_eq_right hz];rfl
  have mm : t.mem = s.mem := by
    unfold t;rw [cpuPut_mem];exact z296.mem.trans (z292.mem.trans z288.mem)
  have keep : Same s s300 := (show Same s s from fun _ _ => rfl) |>.put z288 (by decide) |>.put z292 (by decide) |>.put z296 (by decide)
  refine ⟨_,_,⟨by unfold t;rw [cpuPut_pc],(same 2 (by decide)).trans h300.sp,live,?_,?_,?_,
    by unfold t;rw [cpuPut_reg,ite_eq_left rfl,ite_eq_right (by decide)];rfl⟩,(((w288.join w292).join w296).join w300),mm,
    fun d hd => (same _ (by intro eq;subst d;exact (by decide : ¬Keep 1) hd)).trans (keep d hd)⟩
  · rw [same _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.other _ (by decide),first]
  · rw [same _ (by decide),z296.other _ (by decide),z292.other _ (by decide),z288.other _ (by decide),cnt]
  · rw [same _ (by decide),z296.other _ (by decide),z292.value,z288.value,z288.other _ (by decide),data,idx]
    rw [digest,show addr j <<< 5 = addr (32*j) by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
        Nat.mod_mul_mod,Nat.mul_comm]]
    exact (BitVec.ofNat_add _ _).symm

end Lantern.Proofs.RISCV64.ShuffledPermutation
