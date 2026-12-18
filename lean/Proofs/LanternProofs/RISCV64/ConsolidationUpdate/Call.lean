import LanternProofs.RISCV64.MerkleBranch.Link
import LanternProofs.RISCV64.ConsolidationUpdate.Enter

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}
private theorem and_not_one_eq_self (v : Addr) (hv : v.toNat % 2 = 0) :
    v &&& (~~~1#64) = v := by
  have h0 : v[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [h0]
  · have hmaskBit : (18446744073709551614#64 : BitVec 64)[i] = true := by revert hi hne; revert i; decide
    simp [hmaskBit]

theorem jumpRetire (h : Ready e pr 40 u s) (al : (s.reg 1 + (if pr.later then 204#12 else 204#12).signExtend 64).toNat % 2 = 0) :
    Retired u s (invoke pr) := by
  have eq : effect s (invoke pr) = cpuPut {s with pc := s.reg 1 + (if pr.later then 204#12 else 204#12).signExtend 64} 1 (cpuAdvance s 4).pc := by
    change cpuPut {s with pc := (s.reg 1 + (if pr.later then 204#12 else 204#12).signExtend 64) &&& ~~~1#64} 1 _ = _
    rw [and_not_one_eq_self _ al]
  unfold Retired
  rw [eq]
  exact MerkleBranch.retire_jalr_system _ _ h.agree h.board (if pr.later then 204 else 204) 1 1 al

theorem highRetire (h : Ready e pr 36 u s) : Retired u s high :=
  lantern_validator_room.retireGpr h.agree h.board 4 _ 1 _
    (run_UTYPE_AUIPC (setNextPC u (cpuAdvance s 4).pc) s (h.agree.regs.next _) 1 0)


def off (pr : Mode) := if pr.later then 240 else 240
def target (e : Env) (a : Args) := e.base + addr (off (mode a))
def linkEvent (e : Env) (a : Args) : Event := ⟨start e + addr 40,addr (low e),[],some (target e a)⟩
def before (e : Env) (a : Args) := prep e ++ [quiet e 36,linkEvent e a]
structure Call (e : Env) (m : Reference.Memory) (a : Args) (v : SailMachine) (s : CPU) : Prop where
  pc : s.pc = target e a
  sp : s.reg 2 = addr (low e)
  live : Live e (mode a) v s
  state : s.reg 10 = addr a.state
  cfg : s.reg 11 = addr a.config
  scratch : s.reg 12 = addr a.scratch
  dest : s.reg 13 = addr (tmp e)
  ra : s.reg 1 = start e + addr 44
  held : Held e s
  saved : Saved e s.mem
  original : Original e m s.mem
  upperRegs : ∀ j : Reg, 14 ≤ j.toNat → s.reg j = e.cpu.reg j
  path : Segment e e.sail e.cpu v s (before e a)

theorem beginCall (ha : admitted e m a) : ∃ v t, Call e m a v t := by
  obtain ⟨u,s36,h⟩ := prepare ha
  have h36 := h.ready
  obtain ⟨u40,s40,h40,w36,z36⟩ := writeReg h36 (by decide) (by decide) high (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode36 (mode a) _ h36.board)
    (highRetire h36) rfl 1 (by decide) (s36.pc + 0#64) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  let disp := if (mode a).later then 204#12 else 204#12
  have dest : s40.reg 1 + disp.signExtend 64 = target e a := by
    rw [z36.value,BitVec.add_zero,h36.pc,BitVec.add_assoc]
    unfold target off disp
    split <;> rfl
  have al : (s40.reg 1 + disp.signExtend 64).toNat % 2 = 0 := by
    rw [dest,target,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have := h36.code.aligned
    unfold start at this
    unfold off
    split <;> simp only [BitVec.toNat_ofNat] <;> omega
  have hit := (lantern_store_size.evenMask _ al).trans dest
  let t := cpuPut {s40 with pc := target e a} 1 (start e + addr 44)
  have eq : effect s40 (invoke (mode a)) = t := by
    change cpuPut {s40 with pc := (s40.reg 1 + disp.signExtend 64) &&& ~~~1#64} 1 (cpuAdvance s40 4).pc = _
    rw [hit,StateCopySize.advanceAt h40.pc 4]
  obtain ⟨v,live,w40⟩ := execute h40 (by decide) (by decide) _ (by generalize mode a = pr;rcases pr with ⟨pr,l⟩;cases pr <;> cases l <;> decide) (decode40 (mode a) _ h40.board)
    (jumpRetire h40 al) (by unfold invoke;split <;> rfl) eq (by unfold t;rw [cpuPut_mem];exact h40.code) (linkEvent e a)
    (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,congrArg some hit⟩)
  have same (d : Reg) (hd : d ≠ 1) : t.reg d = s40.reg d :=
    by
      unfold t
      rw [cpuPut_reg,ite_eq_right hd]
      by_cases hz : d = 0
      · subst d;rfl
      · rw [ite_eq_right hz];rfl
  have mm : t.mem = s36.mem := by
    unfold t;rw [cpuPut_mem];exact z36.mem

  have saved := h.held.put z36 (by unfold Guard;decide)
  have g : Guard 1 := by unfold Guard;decide
  refine ⟨_,_,by unfold t;rw [cpuPut_pc],(same 2 (by decide)).trans h40.sp,live,?_,?_,?_,?_,
    by unfold t;rw [cpuPut_reg,ite_eq_left rfl,ite_eq_right (by decide)],
    fun d hd nd => (same _ (g d hd nd)).trans (saved d hd nd),
    mm.symm ▸ h.saved,mm.symm ▸ h.original,?_,h.path.join (w36.join w40)⟩
  · rw [same _ (by decide),z36.other _ (by decide),h.state]
  · rw [same _ (by decide),z36.other _ (by decide),h.cfg]
  · rw [same _ (by decide),z36.other _ (by decide),h.scratch]
  · rw [same _ (by decide),z36.other _ (by decide),h.dest]
  · intro j hj
    rw [same j (by bv_omega),z36.other j (by bv_omega),h.upperRegs j hj]

end Lantern.Proofs.RISCV64.ConsolidationUpdate
