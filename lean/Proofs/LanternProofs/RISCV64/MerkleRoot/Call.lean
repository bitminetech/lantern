import LanternProofs.RISCV64.MerkleRoot.Link
import LanternProofs.RISCV64.MerkleRoot.Decode6
import LanternProofs.RISCV64.MerkleRoot.Copy

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
def linkEvent (e : Env) : Event :=
  ⟨start e + addr 212,addr (low e),[],some e.base⟩

def setupEvents (e : Env) :=
  [quiet e 192,quiet e 196,quiet e 200,quiet e 204,quiet e 208,linkEvent e]

structure Call (e : Env) (v : SailMachine) (s : CPU) : Prop where
  pc : s.pc = e.base
  sp : s.reg 2 = addr (low e)
  live : Live e v s
  first : s.reg 10 = addr (low e+24)
  count : s.reg 11 = addr (low e+88)
  header : s.reg 12 = addr (low e)
  out : s.reg 13 = addr (low e+96)
  ra : s.reg 1 = start e + addr 216

theorem setup (ha : admitted e m a) (h192 : Ready e 192 u s) :
    ∃ v t, Call e v t ∧ Segment e u s v t (setupEvents e) ∧ t.mem = s.mem ∧ Same s t := by
  let s192 := s
  obtain ⟨u196,s196,h196,w192,z192⟩ := writeReg h192 (by decide) (by decide) (addi 10 2 (24)) (by decide) (decode192 _ h192.board)
    (lantern_store_size.retireAddi _ _ h192.agree h192.board 10 2 (24)) rfl 10 (by decide) (s192.reg 2 + 24#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,rfl⟩)
  obtain ⟨u200,s200,h200,w196,z196⟩ := writeReg h196 (by decide) (by decide) (addi 11 2 (88)) (by decide) (decode196 _ h196.board)
    (lantern_store_size.retireAddi _ _ h196.agree h196.board 11 2 (88)) rfl 11 (by decide) (s196.reg 2 + 88#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h196.pc,h196.sp,rfl,rfl⟩)
  obtain ⟨u204,s204,h204,w200,z200⟩ := writeReg h200 (by decide) (by decide) (addi 12 2 (0)) (by decide) (decode200 _ h200.board)
    (lantern_store_size.retireAddi _ _ h200.agree h200.board 12 2 (0)) rfl 12 (by decide) (s200.reg 2 + 0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h200.pc,h200.sp,rfl,rfl⟩)
  obtain ⟨u208,s208,h208,w204,z204⟩ := writeReg h204 (by decide) (by decide) (addi 13 2 (96)) (by decide) (decode204 _ h204.board)
    (lantern_store_size.retireAddi _ _ h204.agree h204.board 13 2 (96)) rfl 13 (by decide) (s204.reg 2 + 96#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h204.pc,h204.sp,rfl,rfl⟩)
  obtain ⟨u212,s212,h212,w208,z208⟩ := writeReg h208 (by decide) (by decide) (high) (by decide) (decode208 _ h208.board)
    (highRetire h208) rfl 1 (by decide) (s208.pc + 0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h208.pc,h208.sp,rfl,rfl⟩)
  have dest : s212.reg 1 + (-944#12).signExtend 64 = e.base := by
    rw [z208.value,BitVec.add_zero,h208.pc,start,BitVec.add_assoc,BitVec.add_assoc];exact BitVec.add_zero _
  have al : (s212.reg 1 + (-944#12).signExtend 64).toNat % 2 = 0 := by
    rw [dest]
    have := ha.1.base
    omega
  have target := (lantern_store_size.evenMask _ al).trans dest
  let t := cpuPut {s212 with pc := e.base} 1 (start e + addr 216)
  have eq : effect s212 invoke = t := by
    change cpuPut {s212 with pc := (s212.reg 1 + (-944#12).signExtend 64) &&& ~~~1#64} 1 (cpuAdvance s212 4).pc = _
    rw [target,StateCopySize.advanceAt h212.pc 4]
  obtain ⟨v,live,w212⟩ := execute h212 (by decide) (by decide) _ (by decide) (decode212 _ h212.board)
    (jumpRetire h212 al) rfl eq (by unfold t;rw [cpuPut_mem];exact h212.code) (linkEvent e)
    (Event.mk.injEq .. |>.mpr ⟨h212.pc,h212.sp,rfl,congrArg some target⟩)
  have same (d : Reg) (hd : d ≠ 1) : t.reg d = s212.reg d :=
    by
      unfold t
      rw [cpuPut_reg,ite_eq_right hd]
      by_cases hz : d = 0
      · subst d;rfl
      · rw [ite_eq_right hz];rfl
  have mm : t.mem = s.mem := by
    unfold t;rw [cpuPut_mem];exact z208.mem.trans (z204.mem.trans (z200.mem.trans (z196.mem.trans z192.mem)))
  have keep : Same s s212 := (show Same s s from fun _ _ => rfl)
    |>.put z192 (by decide) |>.put z196 (by decide) |>.put z200 (by decide)
    |>.put z204 (by decide) |>.put z208 (by decide)
  refine ⟨_,_,⟨by unfold t;rw [cpuPut_pc],(same 2 (by decide)).trans h212.sp,live,?_,?_,?_,?_,
    by unfold t;rw [cpuPut_reg,ite_eq_left rfl,ite_eq_right (by decide)]⟩,(((((w192.join w196).join w200).join w204).join w208).join w212),mm,
    fun d hd => (same _ (by intro eq;subst d;exact (by decide : ¬Keep 1) hd)).trans (keep d hd)⟩
  · rw [same _ (by decide),z208.other _ (by decide),z204.other _ (by decide),z200.other _ (by decide),z196.other _ (by decide),z192.value,h192.sp]
    exact (BitVec.ofNat_add (low e) 24).symm
  · rw [same _ (by decide),z208.other _ (by decide),z204.other _ (by decide),z200.other _ (by decide),z196.value,h196.sp]
    exact (BitVec.ofNat_add (low e) 88).symm
  · rw [same _ (by decide),z208.other _ (by decide),z204.other _ (by decide),z200.value,h200.sp]
    exact (BitVec.ofNat_add (low e) 0).symm
  · rw [same _ (by decide),z208.other _ (by decide),z204.value,h204.sp]
    exact (BitVec.ofNat_add (low e) 96).symm

end Lantern.Proofs.RISCV64.MerkleRoot
