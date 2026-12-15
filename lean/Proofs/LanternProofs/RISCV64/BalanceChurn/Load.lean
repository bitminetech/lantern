import LanternProofs.RISCV64.BalanceChurn.Read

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


def loadEv (k : Kind) (e : Env) (a : Args) : List Event :=
  [⟨e.base + BitVec.ofNat 64 (body k),frame e,[⟨false,cell e 16,8⟩],none⟩,
   ⟨e.base + BitVec.ofNat 64 (body k + 2),frame e,[⟨false,addr (a.config + divisorOffset k),8⟩],none⟩]

theorem readPair (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (r : Resume e m a t) (ok : good m a) (ready : Ready k e l u0 s0 (body k))
    (mem0 : s0.mem = t.mem) (cfg : s0.reg 11#5 = addr a.config) (d0 : Dest k a s0) :
    ∃ u s, Segment e u0 s0 u s (loadEv k e a) ∧ Ready k e l u s (body k + 6) ∧
      s.mem = t.mem ∧ s.reg 11#5 = addr a.config ∧ Dest k a s ∧
      (s.reg 5#5).toNat = Lantern.Reference.GetTotalActiveBalance.expectedTotalActiveBalance m a.toBalance ∧
      (s.reg 6#5).toNat = divisor k m a := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  obtain ⟨b0,a0,pc0,sp0,save0,ld0⟩ := ready
  obtain ⟨u1,hs0,b1,a1⟩ := step_ldsp2_5 u0 s0 e.base k l.hi l.lo b0 a0 win al read ld0 pc0
    (by rw [sp0]; exact cellWin v 16 (by decide))
    (by rw [sp0]; exact cellAligned v 16 (by decide) (by decide))
    (by rw [sp0]; exact cellSpan v 16 (by decide))
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 iLdsp2_5 := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 iLdsp2_5 = ⟨e.base + BitVec.ofNat 64 (body k),frame e,[⟨false,cell e 16,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc0,sp0]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp0] <;> rfl
  have p0 := Segment.one (e := e) (i := iLdsp2_5) (s := s0) rfl rfl hs0 eq0 a1
  rw [event0] at p0
  have reg1 : ∀ x, x ≠ 0#5 → x ≠ 5#5 → s1.reg x = s0.reg x := by
    intro x nz ne
    rw [eq0]
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (read64Mem s0.mem (s0.reg 2#5 + 16#64))
  have save1 := regKept (r := 5#5) (by decide) save0 reg1
  have val1 : s1.reg 5#5 = read64Mem s0.mem (s0.reg 2#5 + 16#64) := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 5#5) (by decide) (read64Mem s0.mem (s0.reg 2#5 + 16#64))
  have sp1 : s1.reg 2#5 = frame e := by rw [reg1 _ (by decide) (by decide),sp0]
  have mem1 : s1.mem = s0.mem := by rw [eq0]; rfl
  have pc1 : s1.pc = e.base + BitVec.ofNat 64 (body k + 2) := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 2 = _
    rw [pc0,pc_step] <;> rfl
  have ld1 : Loaded k e l s1 := by unfold Loaded; rw [mem1]; exact ld0
  have d1 : Dest k a s1 := by intro hk; rw [reg1 _ (by decide) (by decide)]; exact d0 hk
  have cfg1 := (reg1 11#5 (by decide) (by decide)).trans cfg
  have sum : (s1.reg 5#5).toNat = Lantern.Reference.GetTotalActiveBalance.expectedTotalActiveBalance m a.toBalance := by
    have he := read64Mem_eq_u64At t.mem (tmp e) (cellFits v 16 (by decide))
    unfold tmp at he
    rw [addrNat] at he
    rw [val1,sp0,mem0,he]
    exact (r.result ok).2
  obtain ⟨hw,ha,hr,value⟩ := cfgRead h v ent r (divisorOffset k) (.inl rfl)
  have atCfg : s1.reg 11#5 + (BitVec.ofNat 12 (divisorOffset k)).signExtend 64 =
      addr (a.config + divisorOffset k) := by
    rw [cfg1]
    unfold addr
    rw [BitVec.ofNat_add]
    cases k <;> rfl
  obtain ⟨u2,hs1,b2,a2⟩ := step_divisor h v (s := s1) (u := u1) ⟨b1,a1,pc1,sp1,save1,ld1⟩ cfg1 hw ha hr
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 (iDivisor k) := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 (iDivisor k) = ⟨e.base + BitVec.ofNat 64 (body k + 2),frame e,[⟨false,addr (a.config + divisorOffset k),8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc1,sp1]
    simp only [iDivisor,_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,atCfg] <;> rfl
  have p1 := Segment.one (e := e) (i := (iDivisor k)) (s := s1) rfl rfl hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, x ≠ 0#5 → x ≠ 6#5 → s2.reg x = s1.reg x := by
    intro x nz ne
    rw [eq1]
    exact cpuPut_reg_ne (cpuAdvance s1 4) nz ne (read64Mem s1.mem (s1.reg 11#5 + (BitVec.ofNat 12 (divisorOffset k)).signExtend 64))
  have save2 := regKept (r := 6#5) (by decide) save1 reg2
  have val2 : s2.reg 6#5 = read64Mem s1.mem (s1.reg 11#5 + (BitVec.ofNat 12 (divisorOffset k)).signExtend 64) := by
    rw [eq1]
    exact cpuPut_reg_eq (cpuAdvance s1 4) (r := 6#5) (by decide) (read64Mem s1.mem (s1.reg 11#5 + (BitVec.ofNat 12 (divisorOffset k)).signExtend 64))
  have sp2 : s2.reg 2#5 = frame e := by rw [reg2 _ (by decide) (by decide),sp1]
  have mem2 : s2.mem = s1.mem := by rw [eq1]; rfl
  have pc2 : s2.pc = e.base + BitVec.ofNat 64 (body k + 6) := by
    rw [eq1]
    change s1.pc + BitVec.ofNat 64 4 = _
    rw [pc1,pc_step] <;> rfl
  have ld2 : Loaded k e l s2 := by unfold Loaded; rw [mem2]; exact ld1
  have d2 : Dest k a s2 := by intro hk; rw [reg2 _ (by decide) (by decide)]; exact d1 hk
  refine ⟨_,_,p0.join p1,⟨b2,a2,pc2,sp2,save2,ld2⟩,mem2.trans (mem1.trans mem0),?_,d2,?_,?_⟩
  · rw [reg2 _ (by decide) (by decide),cfg1]
  · rw [reg2 _ (by decide) (by decide),sum]
  · rw [val2,atCfg,mem1,mem0]; exact value

end Lantern.Proofs.RISCV64.BalanceChurn
