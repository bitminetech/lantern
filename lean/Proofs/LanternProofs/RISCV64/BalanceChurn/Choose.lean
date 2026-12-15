import LanternProofs.RISCV64.BalanceChurn.Divide

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BalanceChurn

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

open Lantern.Reference.BalanceChurn

variable {k : Kind} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def chooseEv (k : Kind) (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  if minimum m a < quota k m a then [⟨e.base + BitVec.ofNat 64 (body k + 14),frame e,[],none⟩]
  else [⟨e.base + BitVec.ofNat 64 (body k + 14),frame e,[],none⟩,⟨e.base + BitVec.ofNat 64 (body k + 18),frame e,[],none⟩]

theorem chooseMax (h : Layout k e a l) (v : Valid k e m a) (ready : Ready k e l u0 s0 (body k + 14))
    (d0 : Dest k a s0) (q : (s0.reg 5#5).toNat = quota k m a) (low : (s0.reg 6#5).toNat = minimum m a) :
    ∃ u s, Segment e u0 s0 u s (chooseEv k e m a) ∧ Ready k e l u s (body k + 20) ∧
      s.mem = s0.mem ∧ Dest k a s ∧ (s.reg 5#5).toNat = amount k m a := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  obtain ⟨b0,a0,pc0,sp0,save0,ld0⟩ := ready
  obtain ⟨u1,hs0,b1,a1⟩ := step_bltu u0 s0 e.base k l.hi l.lo b0 a0 win al read ld0 pc0
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 iBltu := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 iBltu = ⟨e.base + BitVec.ofNat 64 (body k + 14),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc0,sp0]
    rfl
  have p0 := Segment.one (e := e) (i := iBltu) (s := s0) rfl rfl hs0 eq0 a1
  rw [event0] at p0
  have reg1 : ∀ x, s1.reg x = s0.reg x := by intro x; rw [eq0]; rfl
  have save1 : Saved e s1 := by intro x hx nx; rw [reg1]; exact save0 x hx nx
  have sp1 : s1.reg 2#5 = frame e := by rw [reg1,sp0]
  have mem1 : s1.mem = s0.mem := by rw [eq0]; rfl
  have d1 : Dest k a s1 := by intro hk; rw [reg1]; exact d0 hk
  have next : s1.pc = if minimum m a < quota k m a then e.base + BitVec.ofNat 64 (body k + 20)
      else e.base + BitVec.ofNat 64 (body k + 18) := by
    rw [eq0]
    change (if (s0.reg 6#5).toNat < (s0.reg 5#5).toNat then s0.pc + BitVec.ofNat 64 6
      else s0.pc + BitVec.ofNat 64 4) = _
    rw [pc0,pc_step,pc_step,q,low]
  have ld1 : Loaded k e l s1 := by unfold Loaded; rw [mem1]; exact ld0
  unfold chooseEv amount
  by_cases ht : minimum m a < quota k m a
  · rw [ite_eq_left ht] at next ⊢
    refine ⟨_,_,p0,⟨b1,a1,next,sp1,save1,ld1⟩,mem1,d1,?_⟩
    rw [reg1,q]
    exact (Nat.max_eq_right (Nat.le_of_lt ht)).symm
  rw [ite_eq_right ht] at next ⊢
  have pc1 := next
  obtain ⟨u2,hs1,b2,a2⟩ := step_cmv5_6 u1 s1 e.base k l.hi l.lo b1 a1 win al read ld1 pc1
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 iCmv5_6 := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 iCmv5_6 = ⟨e.base + BitVec.ofNat 64 (body k + 18),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc1,sp1]
    rfl
  have p1 := Segment.one (e := e) (i := iCmv5_6) (s := s1) rfl rfl hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, x ≠ 0#5 → x ≠ 5#5 → s2.reg x = s1.reg x := by
    intro x nz ne
    rw [eq1]
    exact cpuPut_reg_ne (cpuAdvance s1 2) nz ne (s1.reg 6#5)
  have save2 := regKept (r := 5#5) (by decide) save1 reg2
  have val2 : s2.reg 5#5 = s1.reg 6#5 := by
    rw [eq1]
    exact cpuPut_reg_eq (cpuAdvance s1 2) (r := 5#5) (by decide) (s1.reg 6#5)
  have sp2 : s2.reg 2#5 = frame e := by rw [reg2 _ (by decide) (by decide),sp1]
  have mem2 : s2.mem = s1.mem := by rw [eq1]; rfl
  have pc2 : s2.pc = e.base + BitVec.ofNat 64 (body k + 20) := by
    rw [eq1]
    change s1.pc + BitVec.ofNat 64 2 = _
    rw [pc1,pc_step] <;> rfl
  have ld2 : Loaded k e l s2 := by unfold Loaded; rw [mem2]; exact ld1
  have d2 : Dest k a s2 := by intro hk; rw [reg2 _ (by decide) (by decide)]; exact d1 hk
  refine ⟨_,_,p0.join p1,⟨b2,a2,pc2,sp2,save2,ld2⟩,mem2.trans mem1,d2,?_⟩
  rw [val2,reg1,low]
  exact (Nat.max_eq_left (Nat.le_of_not_gt ht)).symm

end Lantern.Proofs.RISCV64.BalanceChurn
