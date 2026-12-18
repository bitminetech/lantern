import LanternProofs.RISCV64.MerkleBranch.Link
import LanternProofs.RISCV64.MerkleBranch.Decode6
import LanternProofs.RISCV64.MerkleBranch.Copy

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleBranch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleBranch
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
  ⟨start e + addr 192,addr (low e),[],some e.base⟩

def setupEvents (e : Env) :=
  [quiet e 172,quiet e 176,quiet e 180,quiet e 184,quiet e 188,linkEvent e]

structure Call (e : Env) (v : SailMachine) (s : CPU) : Prop where
  pc : s.pc = e.base
  sp : s.reg 2 = addr (low e)
  live : Live e v s
  first : s.reg 10 = addr (low e+24)
  count : s.reg 11 = addr (low e+88)
  header : s.reg 12 = addr (low e)
  out : s.reg 13 = addr (low e+96)
  ra : s.reg 1 = start e + addr 196

theorem setup (ha : admitted e m a) (h172 : Ready e 172 u s) :
    ∃ v t, Call e v t ∧ Segment e u s v t (setupEvents e) ∧ t.mem = s.mem ∧ Same s t := by
  let s172 := s
  obtain ⟨u176,s176,h176,w172,z172⟩ := writeReg h172 (by decide) (by decide) (addi 10 2 (24)) (by decide) (decode172 _ h172.board)
    (lantern_store_size.retireAddi _ _ h172.agree h172.board 10 2 (24)) rfl 10 (by decide) (s172.reg 2 + 24#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
  obtain ⟨u180,s180,h180,w176,z176⟩ := writeReg h176 (by decide) (by decide) (addi 11 2 (88)) (by decide) (decode176 _ h176.board)
    (lantern_store_size.retireAddi _ _ h176.agree h176.board 11 2 (88)) rfl 11 (by decide) (s176.reg 2 + 88#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h176.pc,h176.sp,rfl,rfl⟩)
  obtain ⟨u184,s184,h184,w180,z180⟩ := writeReg h180 (by decide) (by decide) (addi 12 2 (0)) (by decide) (decode180 _ h180.board)
    (lantern_store_size.retireAddi _ _ h180.agree h180.board 12 2 (0)) rfl 12 (by decide) (s180.reg 2 + 0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  obtain ⟨u188,s188,h188,w184,z184⟩ := writeReg h184 (by decide) (by decide) (addi 13 2 (96)) (by decide) (decode184 _ h184.board)
    (lantern_store_size.retireAddi _ _ h184.agree h184.board 13 2 (96)) rfl 13 (by decide) (s184.reg 2 + 96#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h184.pc,h184.sp,rfl,rfl⟩)
  obtain ⟨u192,s192,h192,w188,z188⟩ := writeReg h188 (by decide) (by decide) (high) (by decide) (decode188 _ h188.board)
    (highRetire h188) rfl 1 (by decide) (s188.pc + 0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h188.pc,h188.sp,rfl,rfl⟩)
  have dest : s192.reg 1 + (-572#12).signExtend 64 = e.base := by
    rw [z188.value,BitVec.add_zero,h188.pc,start,BitVec.add_assoc,BitVec.add_assoc];exact BitVec.add_zero _
  have al : (s192.reg 1 + (-572#12).signExtend 64).toNat % 2 = 0 := by
    rw [dest]
    have := ha.1.base
    omega
  have target := (lantern_store_size.evenMask _ al).trans dest
  let t := cpuPut {s192 with pc := e.base} 1 (start e + addr 196)
  have eq : effect s192 invoke = t := by
    change cpuPut {s192 with pc := (s192.reg 1 + (-572#12).signExtend 64) &&& ~~~1#64} 1 (cpuAdvance s192 4).pc = _
    rw [target,StateCopySize.advanceAt h192.pc 4]
  obtain ⟨v,live,w192⟩ := execute h192 (by decide) (by decide) _ (by decide) (decode192 _ h192.board)
    (jumpRetire h192 al) rfl eq (by unfold t;rw [cpuPut_mem];exact h192.code) (linkEvent e)
    (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,congrArg some target⟩)
  have same (d : Reg) (hd : d ≠ 1) : t.reg d = s192.reg d :=
    by
      unfold t
      rw [cpuPut_reg,ite_eq_right hd]
      by_cases hz : d = 0
      · subst d;rfl
      · rw [ite_eq_right hz];rfl
  have mm : t.mem = s.mem := by
    unfold t;rw [cpuPut_mem];exact z188.mem.trans (z184.mem.trans (z180.mem.trans (z176.mem.trans z172.mem)))
  have keep : Same s s192 := (show Same s s from fun _ _ => rfl)
    |>.put z172 (by decide) |>.put z176 (by decide) |>.put z180 (by decide)
    |>.put z184 (by decide) |>.put z188 (by decide)
  refine ⟨_,_,⟨by unfold t;rw [cpuPut_pc],(same 2 (by decide)).trans h192.sp,live,?_,?_,?_,?_,
    by unfold t;rw [cpuPut_reg,ite_eq_left rfl,ite_eq_right (by decide)]⟩,(((((w172.join w176).join w180).join w184).join w188).join w192),mm,
    fun d hd => (same _ (by intro eq;subst d;exact (by decide : ¬Keep 1) hd)).trans (keep d hd)⟩
  · rw [same _ (by decide),z188.other _ (by decide),z184.other _ (by decide),z180.other _ (by decide),z176.other _ (by decide),z172.value,h172.sp]
    exact (BitVec.ofNat_add (low e) 24).symm
  · rw [same _ (by decide),z188.other _ (by decide),z184.other _ (by decide),z180.other _ (by decide),z176.value,h176.sp]
    exact (BitVec.ofNat_add (low e) 88).symm
  · rw [same _ (by decide),z188.other _ (by decide),z184.other _ (by decide),z180.value,h180.sp]
    exact (BitVec.ofNat_add (low e) 0).symm
  · rw [same _ (by decide),z188.other _ (by decide),z184.value,h184.sp]
    exact (BitVec.ofNat_add (low e) 96).symm

end Lantern.Proofs.RISCV64.MerkleBranch
