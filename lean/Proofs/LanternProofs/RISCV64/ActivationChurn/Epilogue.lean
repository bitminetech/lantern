import LanternProofs.RISCV64.ActivationChurn.Store

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.ActivationChurn

open Lantern.Proofs.RISCV64.BalanceChurn (SailDWalk cpuPut_reg_eq cpuPut_reg_ne cpuStep iAddi16spAdd iJrRa iLdsp4_1 mkEvent pc_step)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.ActivationChurn

variable {k : Kind} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

private theorem and_not1_of_even {x : Addr} (hx : x.toNat % 2 = 0) : x &&& ~~~(1 : Addr) = x := by
  have hmask : ~~~(1 : Addr) = 18446744073709551614#64 := by decide
  rw [hmask]; apply BitVec.eq_of_getElem_eq; intro i hi
  rw [BitVec.getElem_and]
  cases i with
  | zero =>
    have hx0 : x[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hx]
    have hm0 : (18446744073709551614#64 : BitVec 64)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]; decide
    rw [hx0, hm0]; rfl
  | succ k =>
    have hm : (18446744073709551614#64 : BitVec 64)[k + 1] = true := by
      rw [← hmask, BitVec.getElem_not, BitVec.getElem_eq_testBit_toNat]
      simp [Nat.testBit_succ]
    rw [hm, Bool.and_true]


def epiEv (k : Kind) (e : Env) : List Event :=
  [⟨e.base + BitVec.ofNat 64 (body k + 32),frame e,[⟨false,cell e 32,8⟩],none⟩,⟨e.base + BitVec.ofNat 64 (body k + 34),frame e,[],none⟩,⟨e.base + BitVec.ofNat 64 (body k + 36),sp e,[],none⟩]

theorem leaveFrame (h : Layout k e a l) (v : Valid k e m a) (ready : Ready k e l u0 s0 (body k + 32)) (post : Post k e m a s0) :
    ∃ u s, SailDWalk e.canRead 0 u0 s0 u s (epiEv k e) ∧ Returned e ⟨u,s⟩ ∧ ScalarBoard u ∧ Post k e m a s := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  obtain ⟨b0,a0,pc0,sp0,save0,ld0⟩ := ready
  obtain ⟨u1,hs0,b1,a1⟩ := step_ldsp4_1 u0 s0 e.base k l.hi l.lo b0 a0 win al read ld0 pc0
    (by rw [sp0]; exact cellWin v 32 (by decide))
    (by rw [sp0]; exact cellAligned v 32 (by decide) (by decide))
    (by rw [sp0]; exact cellSpan v 32 (by decide))
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 iLdsp4_1 := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 iLdsp4_1 = ⟨e.base + BitVec.ofNat 64 (body k + 32),frame e,[⟨false,cell e 32,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc0,sp0]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp0] <;> rfl
  have p0 := Segment.one (e := e) (i := iLdsp4_1) (s := s0) rfl rfl hs0 eq0 a1
  rw [event0] at p0
  have reg1 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s1.reg x = s0.reg x := by
    intro x nz ne
    rw [eq0]
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (read64Mem s0.mem (s0.reg 2#5 + 32#64))
  have save1 := regKept (r := 1#5) (by decide) save0 reg1
  have val1 : s1.reg 1#5 = read64Mem s0.mem (s0.reg 2#5 + 32#64) := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 1#5) (by decide) (read64Mem s0.mem (s0.reg 2#5 + 32#64))
  have sp1 : s1.reg 2#5 = frame e := by rw [reg1 _ (by decide) (by decide),sp0]
  have mem1 : s1.mem = s0.mem := by rw [eq0]; rfl
  have pc1 : s1.pc = e.base + BitVec.ofNat 64 (body k + 34) := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 2 = _
    rw [pc0,pc_step] <;> rfl
  have ld1 : Loaded k e l s1 := by unfold Loaded; rw [mem1]; exact ld0
  have ra1 : s1.reg 1#5 = e.cpu.reg 1#5 := by rw [val1,sp0]; exact post.caller
  obtain ⟨u2,hs1,b2,a2⟩ := step_addi16sp_add u1 s1 e.base k l.hi l.lo b1 a1 win al read ld1 pc1
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 iAddi16spAdd := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 iAddi16spAdd = ⟨e.base + BitVec.ofNat 64 (body k + 34),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc1,sp1]
    rfl
  have p1 := Segment.one (e := e) (i := iAddi16spAdd) (s := s1) rfl rfl hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, x ≠ 0#5 → x ≠ 2#5 → s2.reg x = s1.reg x := by
    intro x nz ne
    rw [eq1]
    exact cpuPut_reg_ne (cpuAdvance s1 2) nz ne (s1.reg 2#5 + 48#64)
  have save2 := regKept (r := 2#5) (by decide) save1 reg2
  have val2 : s2.reg 2#5 = s1.reg 2#5 + 48#64 := by
    rw [eq1]
    exact cpuPut_reg_eq (cpuAdvance s1 2) (r := 2#5) (by decide) (s1.reg 2#5 + 48#64)
  have mem2 : s2.mem = s1.mem := by rw [eq1]; rfl
  have pc2 : s2.pc = e.base + BitVec.ofNat 64 (body k + 36) := by
    rw [eq1]
    change s1.pc + BitVec.ofNat 64 2 = _
    rw [pc1,pc_step] <;> rfl
  have ld2 : Loaded k e l s2 := by unfold Loaded; rw [mem2]; exact ld1
  have sp2 : s2.reg 2#5 = sp e := by rw [val2,sp1,frame,BitVec.sub_add_cancel]
  have ra2 : s2.reg 1#5 = e.cpu.reg 1#5 := by rw [reg2 _ (by decide) (by decide),ra1]
  have even : (s2.reg 1#5).toNat % 2 = 0 := ra2.symm ▸ v.raEven
  obtain ⟨u3,hs2,b3,a3⟩ := step_jr_ra u2 s2 e.base k l.hi l.lo b2 a2 win al read ld2 pc2 even
  obtain ⟨s3,eq2⟩ : ∃ x, x = cpuStep s2 iJrRa := ⟨_,rfl⟩
  rw [← eq2] at a3
  have event2 : mkEvent s2 iJrRa = ⟨e.base + BitVec.ofNat 64 (body k + 36),sp e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc2,sp2]
    rfl
  have last : SailDWalk e.canRead 0 u2 s2 u3 s3 [mkEvent s2 iJrRa] := .done rfl hs2 eq2 a3
  rw [event2] at last
  have done : s3 = { s2 with pc := e.cpu.reg 1#5 } := by
    rw [eq2]
    change { s2 with pc := s2.reg 1#5 &&& ~~~(1 : Addr) } = _
    rw [and_not1_of_even even,ra2]
  refine ⟨_,_,p0 (p1 last),⟨?_,?_⟩,b3,?_,?_,?_⟩
  · rw [done]; rfl
  · intro x hx
    rw [done]
    by_cases hx2 : x = 2
    · subst x; exact sp2
    exact save2 _ hx hx2
  · rw [done]; change read64Mem s2.mem _ = _
    rw [mem2,mem1]; exact post.caller
  · rw [done]; change ∀ p, _ → _ → s2.mem p = _
    rw [mem2,mem1]; exact post.outside
  · rw [done]; change result k m a (s2.reg 10#5).toNat s2.mem
    rw [mem2,mem1,reg2 _ (by decide) (by decide),reg1 _ (by decide) (by decide)]
    with_reducible exact post.result

end Lantern.Proofs.RISCV64.ActivationChurn
