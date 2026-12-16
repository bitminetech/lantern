import LanternProofs.RISCV64.BuilderPaymentQuorum.Store

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BuilderPaymentQuorum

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

open Lantern.Reference.BuilderPaymentQuorum

variable {k : Preset} {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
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


def epiEv (e : Env) : List Event :=
  [⟨e.base + BitVec.ofNat 64 (70),frame e,[⟨false,cell e 16,8⟩],none⟩,
   ⟨e.base + BitVec.ofNat 64 (72),frame e,[⟨false,cell e 24,8⟩],none⟩,
   ⟨e.base + BitVec.ofNat 64 (74),frame e,[⟨false,cell e 32,8⟩],none⟩,
   ⟨e.base + BitVec.ofNat 64 (76),frame e,[⟨false,cell e 40,8⟩],none⟩,
   ⟨e.base + BitVec.ofNat 64 (78),frame e,[⟨false,cell e 48,8⟩],none⟩,
   ⟨e.base + BitVec.ofNat 64 (80),frame e,[⟨false,cell e 56,8⟩],none⟩,
   ⟨e.base + BitVec.ofNat 64 (82),frame e,[⟨false,cell e 64,8⟩],none⟩,
   ⟨e.base + BitVec.ofNat 64 (84),frame e,[⟨false,cell e 72,8⟩],none⟩,
   ⟨e.base + BitVec.ofNat 64 (86),frame e,[⟨false,cell e 80,8⟩],none⟩,
   ⟨e.base + BitVec.ofNat 64 (88),frame e,[⟨false,cell e 88,8⟩],none⟩,
   ⟨e.base + BitVec.ofNat 64 (90),frame e,[⟨false,cell e 96,8⟩],none⟩,
   ⟨e.base + 92#64,frame e,[],none⟩,⟨e.base + 94#64,sp e,[],none⟩]

set_option maxHeartbeats 1800000 in
theorem leaveFrame (h : Layout k e a l) (v : Valid k e m a) (ready : Ready k e l u0 s0 70) (post : Post k e m a s0) :
    ∃ u s, SailDWalk e.canRead 0 u0 s0 u s (epiEv e) ∧ Returned e ⟨u,s⟩ ∧ ScalarBoard u ∧ Post k e m a s := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  obtain ⟨b0,a0,pc0,sp0,save0,ld0⟩ := ready
  obtain ⟨u1,hs0,b1,a1⟩ := step_ldsp2_1 u0 s0 e.base k l.hi l.lo b0 a0 win al read ld0 pc0
    (by rw [sp0]; exact cellWin v 16 (by decide))
    (by rw [sp0]; exact cellAligned v 16 (by decide) (by decide))
    (by rw [sp0]; exact cellSpan v 16 (by decide))
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 iLdsp2_1 := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 iLdsp2_1 = ⟨e.base + BitVec.ofNat 64 (70),frame e,[⟨false,cell e 16,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc0,sp0]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp0] <;> rfl
  have p0 := Segment.one (e := e) (i := iLdsp2_1) (s := s0) rfl rfl hs0 eq0 a1
  rw [event0] at p0
  have reg1 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s1.reg x = s0.reg x := by
    intro x nz ne
    rw [eq0]
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (read64Mem s0.mem (s0.reg 2#5 + 16#64))
  have val1 : s1.reg 1#5 = read64Mem s0.mem (s0.reg 2#5 + 16#64) := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 1#5) (by decide) (read64Mem s0.mem (s0.reg 2#5 + 16#64))
  have sp1 : s1.reg 2#5 = frame e := by rw [reg1 _ (by decide) (by decide),sp0]
  have mem1 : s1.mem = s0.mem := by rw [eq0]; rfl
  have pc1 : s1.pc = e.base + BitVec.ofNat 64 (72) := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 2 = _
    rw [pc0,pc_step] <;> rfl
  have ld1 : Loaded k e l s1 := by unfold Loaded; rw [mem1]; exact ld0
  have back1 : s1.reg 1#5 = e.cpu.reg 1#5 := by
    rw [val1,sp0]; exact post.spills.r1
  obtain ⟨u2,hs1,b2,a2⟩ := step_ldsp3_9 u1 s1 e.base k l.hi l.lo b1 a1 win al read ld1 pc1
    (by rw [sp1]; exact cellWin v 24 (by decide))
    (by rw [sp1]; exact cellAligned v 24 (by decide) (by decide))
    (by rw [sp1]; exact cellSpan v 24 (by decide))
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 iLdsp3_9 := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 iLdsp3_9 = ⟨e.base + BitVec.ofNat 64 (72),frame e,[⟨false,cell e 24,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc1,sp1]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp1] <;> rfl
  have p1 := Segment.one (e := e) (i := iLdsp3_9) (s := s1) rfl rfl hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, x ≠ 0#5 → x ≠ 9#5 → s2.reg x = s1.reg x := by
    intro x nz ne
    rw [eq1]
    exact cpuPut_reg_ne (cpuAdvance s1 2) nz ne (read64Mem s1.mem (s1.reg 2#5 + 24#64))
  have val2 : s2.reg 9#5 = read64Mem s1.mem (s1.reg 2#5 + 24#64) := by
    rw [eq1]
    exact cpuPut_reg_eq (cpuAdvance s1 2) (r := 9#5) (by decide) (read64Mem s1.mem (s1.reg 2#5 + 24#64))
  have sp2 : s2.reg 2#5 = frame e := by rw [reg2 _ (by decide) (by decide),sp1]
  have mem2 : s2.mem = s1.mem := by rw [eq1]; rfl
  have pc2 : s2.pc = e.base + BitVec.ofNat 64 (74) := by
    rw [eq1]
    change s1.pc + BitVec.ofNat 64 2 = _
    rw [pc1,pc_step] <;> rfl
  have ld2 : Loaded k e l s2 := by unfold Loaded; rw [mem2]; exact ld1
  have back2 : s2.reg 9#5 = e.cpu.reg 9#5 := by
    rw [val2,sp1,mem1]; exact post.spills.r9
  obtain ⟨u3,hs2,b3,a3⟩ := step_ldsp4_18 u2 s2 e.base k l.hi l.lo b2 a2 win al read ld2 pc2
    (by rw [sp2]; exact cellWin v 32 (by decide))
    (by rw [sp2]; exact cellAligned v 32 (by decide) (by decide))
    (by rw [sp2]; exact cellSpan v 32 (by decide))
  obtain ⟨s3,eq2⟩ : ∃ x, x = cpuStep s2 iLdsp4_18 := ⟨_,rfl⟩
  rw [← eq2] at a3
  have event2 : mkEvent s2 iLdsp4_18 = ⟨e.base + BitVec.ofNat 64 (74),frame e,[⟨false,cell e 32,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc2,sp2]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp2] <;> rfl
  have p2 := Segment.one (e := e) (i := iLdsp4_18) (s := s2) rfl rfl hs2 eq2 a3
  rw [event2] at p2
  have reg3 : ∀ x, x ≠ 0#5 → x ≠ 18#5 → s3.reg x = s2.reg x := by
    intro x nz ne
    rw [eq2]
    exact cpuPut_reg_ne (cpuAdvance s2 2) nz ne (read64Mem s2.mem (s2.reg 2#5 + 32#64))
  have val3 : s3.reg 18#5 = read64Mem s2.mem (s2.reg 2#5 + 32#64) := by
    rw [eq2]
    exact cpuPut_reg_eq (cpuAdvance s2 2) (r := 18#5) (by decide) (read64Mem s2.mem (s2.reg 2#5 + 32#64))
  have sp3 : s3.reg 2#5 = frame e := by rw [reg3 _ (by decide) (by decide),sp2]
  have mem3 : s3.mem = s2.mem := by rw [eq2]; rfl
  have pc3 : s3.pc = e.base + BitVec.ofNat 64 (76) := by
    rw [eq2]
    change s2.pc + BitVec.ofNat 64 2 = _
    rw [pc2,pc_step] <;> rfl
  have ld3 : Loaded k e l s3 := by unfold Loaded; rw [mem3]; exact ld2
  have back3 : s3.reg 18#5 = e.cpu.reg 18#5 := by
    rw [val3,sp2,mem2,mem1]; exact post.spills.r18
  obtain ⟨u4,hs3,b4,a4⟩ := step_ldsp5_19 u3 s3 e.base k l.hi l.lo b3 a3 win al read ld3 pc3
    (by rw [sp3]; exact cellWin v 40 (by decide))
    (by rw [sp3]; exact cellAligned v 40 (by decide) (by decide))
    (by rw [sp3]; exact cellSpan v 40 (by decide))
  obtain ⟨s4,eq3⟩ : ∃ x, x = cpuStep s3 iLdsp5_19 := ⟨_,rfl⟩
  rw [← eq3] at a4
  have event3 : mkEvent s3 iLdsp5_19 = ⟨e.base + BitVec.ofNat 64 (76),frame e,[⟨false,cell e 40,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc3,sp3]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp3] <;> rfl
  have p3 := Segment.one (e := e) (i := iLdsp5_19) (s := s3) rfl rfl hs3 eq3 a4
  rw [event3] at p3
  have reg4 : ∀ x, x ≠ 0#5 → x ≠ 19#5 → s4.reg x = s3.reg x := by
    intro x nz ne
    rw [eq3]
    exact cpuPut_reg_ne (cpuAdvance s3 2) nz ne (read64Mem s3.mem (s3.reg 2#5 + 40#64))
  have val4 : s4.reg 19#5 = read64Mem s3.mem (s3.reg 2#5 + 40#64) := by
    rw [eq3]
    exact cpuPut_reg_eq (cpuAdvance s3 2) (r := 19#5) (by decide) (read64Mem s3.mem (s3.reg 2#5 + 40#64))
  have sp4 : s4.reg 2#5 = frame e := by rw [reg4 _ (by decide) (by decide),sp3]
  have mem4 : s4.mem = s3.mem := by rw [eq3]; rfl
  have pc4 : s4.pc = e.base + BitVec.ofNat 64 (78) := by
    rw [eq3]
    change s3.pc + BitVec.ofNat 64 2 = _
    rw [pc3,pc_step] <;> rfl
  have ld4 : Loaded k e l s4 := by unfold Loaded; rw [mem4]; exact ld3
  have back4 : s4.reg 19#5 = e.cpu.reg 19#5 := by
    rw [val4,sp3,mem3,mem2,mem1]; exact post.spills.r19
  obtain ⟨u5,hs4,b5,a5⟩ := step_ldsp6_20 u4 s4 e.base k l.hi l.lo b4 a4 win al read ld4 pc4
    (by rw [sp4]; exact cellWin v 48 (by decide))
    (by rw [sp4]; exact cellAligned v 48 (by decide) (by decide))
    (by rw [sp4]; exact cellSpan v 48 (by decide))
  obtain ⟨s5,eq4⟩ : ∃ x, x = cpuStep s4 iLdsp6_20 := ⟨_,rfl⟩
  rw [← eq4] at a5
  have event4 : mkEvent s4 iLdsp6_20 = ⟨e.base + BitVec.ofNat 64 (78),frame e,[⟨false,cell e 48,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc4,sp4]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp4] <;> rfl
  have p4 := Segment.one (e := e) (i := iLdsp6_20) (s := s4) rfl rfl hs4 eq4 a5
  rw [event4] at p4
  have reg5 : ∀ x, x ≠ 0#5 → x ≠ 20#5 → s5.reg x = s4.reg x := by
    intro x nz ne
    rw [eq4]
    exact cpuPut_reg_ne (cpuAdvance s4 2) nz ne (read64Mem s4.mem (s4.reg 2#5 + 48#64))
  have val5 : s5.reg 20#5 = read64Mem s4.mem (s4.reg 2#5 + 48#64) := by
    rw [eq4]
    exact cpuPut_reg_eq (cpuAdvance s4 2) (r := 20#5) (by decide) (read64Mem s4.mem (s4.reg 2#5 + 48#64))
  have sp5 : s5.reg 2#5 = frame e := by rw [reg5 _ (by decide) (by decide),sp4]
  have mem5 : s5.mem = s4.mem := by rw [eq4]; rfl
  have pc5 : s5.pc = e.base + BitVec.ofNat 64 (80) := by
    rw [eq4]
    change s4.pc + BitVec.ofNat 64 2 = _
    rw [pc4,pc_step] <;> rfl
  have ld5 : Loaded k e l s5 := by unfold Loaded; rw [mem5]; exact ld4
  have back5 : s5.reg 20#5 = e.cpu.reg 20#5 := by
    rw [val5,sp4,mem4,mem3,mem2,mem1]; exact post.spills.r20
  obtain ⟨u6,hs5,b6,a6⟩ := step_ldsp7_21 u5 s5 e.base k l.hi l.lo b5 a5 win al read ld5 pc5
    (by rw [sp5]; exact cellWin v 56 (by decide))
    (by rw [sp5]; exact cellAligned v 56 (by decide) (by decide))
    (by rw [sp5]; exact cellSpan v 56 (by decide))
  obtain ⟨s6,eq5⟩ : ∃ x, x = cpuStep s5 iLdsp7_21 := ⟨_,rfl⟩
  rw [← eq5] at a6
  have event5 : mkEvent s5 iLdsp7_21 = ⟨e.base + BitVec.ofNat 64 (80),frame e,[⟨false,cell e 56,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc5,sp5]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp5] <;> rfl
  have p5 := Segment.one (e := e) (i := iLdsp7_21) (s := s5) rfl rfl hs5 eq5 a6
  rw [event5] at p5
  have reg6 : ∀ x, x ≠ 0#5 → x ≠ 21#5 → s6.reg x = s5.reg x := by
    intro x nz ne
    rw [eq5]
    exact cpuPut_reg_ne (cpuAdvance s5 2) nz ne (read64Mem s5.mem (s5.reg 2#5 + 56#64))
  have val6 : s6.reg 21#5 = read64Mem s5.mem (s5.reg 2#5 + 56#64) := by
    rw [eq5]
    exact cpuPut_reg_eq (cpuAdvance s5 2) (r := 21#5) (by decide) (read64Mem s5.mem (s5.reg 2#5 + 56#64))
  have sp6 : s6.reg 2#5 = frame e := by rw [reg6 _ (by decide) (by decide),sp5]
  have mem6 : s6.mem = s5.mem := by rw [eq5]; rfl
  have pc6 : s6.pc = e.base + BitVec.ofNat 64 (82) := by
    rw [eq5]
    change s5.pc + BitVec.ofNat 64 2 = _
    rw [pc5,pc_step] <;> rfl
  have ld6 : Loaded k e l s6 := by unfold Loaded; rw [mem6]; exact ld5
  have back6 : s6.reg 21#5 = e.cpu.reg 21#5 := by
    rw [val6,sp5,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r21
  obtain ⟨u7,hs6,b7,a7⟩ := step_ldsp8_22 u6 s6 e.base k l.hi l.lo b6 a6 win al read ld6 pc6
    (by rw [sp6]; exact cellWin v 64 (by decide))
    (by rw [sp6]; exact cellAligned v 64 (by decide) (by decide))
    (by rw [sp6]; exact cellSpan v 64 (by decide))
  obtain ⟨s7,eq6⟩ : ∃ x, x = cpuStep s6 iLdsp8_22 := ⟨_,rfl⟩
  rw [← eq6] at a7
  have event6 : mkEvent s6 iLdsp8_22 = ⟨e.base + BitVec.ofNat 64 (82),frame e,[⟨false,cell e 64,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc6,sp6]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp6] <;> rfl
  have p6 := Segment.one (e := e) (i := iLdsp8_22) (s := s6) rfl rfl hs6 eq6 a7
  rw [event6] at p6
  have reg7 : ∀ x, x ≠ 0#5 → x ≠ 22#5 → s7.reg x = s6.reg x := by
    intro x nz ne
    rw [eq6]
    exact cpuPut_reg_ne (cpuAdvance s6 2) nz ne (read64Mem s6.mem (s6.reg 2#5 + 64#64))
  have val7 : s7.reg 22#5 = read64Mem s6.mem (s6.reg 2#5 + 64#64) := by
    rw [eq6]
    exact cpuPut_reg_eq (cpuAdvance s6 2) (r := 22#5) (by decide) (read64Mem s6.mem (s6.reg 2#5 + 64#64))
  have sp7 : s7.reg 2#5 = frame e := by rw [reg7 _ (by decide) (by decide),sp6]
  have mem7 : s7.mem = s6.mem := by rw [eq6]; rfl
  have pc7 : s7.pc = e.base + BitVec.ofNat 64 (84) := by
    rw [eq6]
    change s6.pc + BitVec.ofNat 64 2 = _
    rw [pc6,pc_step] <;> rfl
  have ld7 : Loaded k e l s7 := by unfold Loaded; rw [mem7]; exact ld6
  have back7 : s7.reg 22#5 = e.cpu.reg 22#5 := by
    rw [val7,sp6,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r22
  obtain ⟨u8,hs7,b8,a8⟩ := step_ldsp9_23 u7 s7 e.base k l.hi l.lo b7 a7 win al read ld7 pc7
    (by rw [sp7]; exact cellWin v 72 (by decide))
    (by rw [sp7]; exact cellAligned v 72 (by decide) (by decide))
    (by rw [sp7]; exact cellSpan v 72 (by decide))
  obtain ⟨s8,eq7⟩ : ∃ x, x = cpuStep s7 iLdsp9_23 := ⟨_,rfl⟩
  rw [← eq7] at a8
  have event7 : mkEvent s7 iLdsp9_23 = ⟨e.base + BitVec.ofNat 64 (84),frame e,[⟨false,cell e 72,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc7,sp7]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp7] <;> rfl
  have p7 := Segment.one (e := e) (i := iLdsp9_23) (s := s7) rfl rfl hs7 eq7 a8
  rw [event7] at p7
  have reg8 : ∀ x, x ≠ 0#5 → x ≠ 23#5 → s8.reg x = s7.reg x := by
    intro x nz ne
    rw [eq7]
    exact cpuPut_reg_ne (cpuAdvance s7 2) nz ne (read64Mem s7.mem (s7.reg 2#5 + 72#64))
  have val8 : s8.reg 23#5 = read64Mem s7.mem (s7.reg 2#5 + 72#64) := by
    rw [eq7]
    exact cpuPut_reg_eq (cpuAdvance s7 2) (r := 23#5) (by decide) (read64Mem s7.mem (s7.reg 2#5 + 72#64))
  have sp8 : s8.reg 2#5 = frame e := by rw [reg8 _ (by decide) (by decide),sp7]
  have mem8 : s8.mem = s7.mem := by rw [eq7]; rfl
  have pc8 : s8.pc = e.base + BitVec.ofNat 64 (86) := by
    rw [eq7]
    change s7.pc + BitVec.ofNat 64 2 = _
    rw [pc7,pc_step] <;> rfl
  have ld8 : Loaded k e l s8 := by unfold Loaded; rw [mem8]; exact ld7
  have back8 : s8.reg 23#5 = e.cpu.reg 23#5 := by
    rw [val8,sp7,mem7,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r23
  obtain ⟨u9,hs8,b9,a9⟩ := step_ldsp10_24 u8 s8 e.base k l.hi l.lo b8 a8 win al read ld8 pc8
    (by rw [sp8]; exact cellWin v 80 (by decide))
    (by rw [sp8]; exact cellAligned v 80 (by decide) (by decide))
    (by rw [sp8]; exact cellSpan v 80 (by decide))
  obtain ⟨s9,eq8⟩ : ∃ x, x = cpuStep s8 iLdsp10_24 := ⟨_,rfl⟩
  rw [← eq8] at a9
  have event8 : mkEvent s8 iLdsp10_24 = ⟨e.base + BitVec.ofNat 64 (86),frame e,[⟨false,cell e 80,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc8,sp8]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp8] <;> rfl
  have p8 := Segment.one (e := e) (i := iLdsp10_24) (s := s8) rfl rfl hs8 eq8 a9
  rw [event8] at p8
  have reg9 : ∀ x, x ≠ 0#5 → x ≠ 24#5 → s9.reg x = s8.reg x := by
    intro x nz ne
    rw [eq8]
    exact cpuPut_reg_ne (cpuAdvance s8 2) nz ne (read64Mem s8.mem (s8.reg 2#5 + 80#64))
  have val9 : s9.reg 24#5 = read64Mem s8.mem (s8.reg 2#5 + 80#64) := by
    rw [eq8]
    exact cpuPut_reg_eq (cpuAdvance s8 2) (r := 24#5) (by decide) (read64Mem s8.mem (s8.reg 2#5 + 80#64))
  have sp9 : s9.reg 2#5 = frame e := by rw [reg9 _ (by decide) (by decide),sp8]
  have mem9 : s9.mem = s8.mem := by rw [eq8]; rfl
  have pc9 : s9.pc = e.base + BitVec.ofNat 64 (88) := by
    rw [eq8]
    change s8.pc + BitVec.ofNat 64 2 = _
    rw [pc8,pc_step] <;> rfl
  have ld9 : Loaded k e l s9 := by unfold Loaded; rw [mem9]; exact ld8
  have back9 : s9.reg 24#5 = e.cpu.reg 24#5 := by
    rw [val9,sp8,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r24
  obtain ⟨u10,hs9,b10,a10⟩ := step_ldsp11_25 u9 s9 e.base k l.hi l.lo b9 a9 win al read ld9 pc9
    (by rw [sp9]; exact cellWin v 88 (by decide))
    (by rw [sp9]; exact cellAligned v 88 (by decide) (by decide))
    (by rw [sp9]; exact cellSpan v 88 (by decide))
  obtain ⟨s10,eq9⟩ : ∃ x, x = cpuStep s9 iLdsp11_25 := ⟨_,rfl⟩
  rw [← eq9] at a10
  have event9 : mkEvent s9 iLdsp11_25 = ⟨e.base + BitVec.ofNat 64 (88),frame e,[⟨false,cell e 88,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc9,sp9]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp9] <;> rfl
  have p9 := Segment.one (e := e) (i := iLdsp11_25) (s := s9) rfl rfl hs9 eq9 a10
  rw [event9] at p9
  have reg10 : ∀ x, x ≠ 0#5 → x ≠ 25#5 → s10.reg x = s9.reg x := by
    intro x nz ne
    rw [eq9]
    exact cpuPut_reg_ne (cpuAdvance s9 2) nz ne (read64Mem s9.mem (s9.reg 2#5 + 88#64))
  have val10 : s10.reg 25#5 = read64Mem s9.mem (s9.reg 2#5 + 88#64) := by
    rw [eq9]
    exact cpuPut_reg_eq (cpuAdvance s9 2) (r := 25#5) (by decide) (read64Mem s9.mem (s9.reg 2#5 + 88#64))
  have sp10 : s10.reg 2#5 = frame e := by rw [reg10 _ (by decide) (by decide),sp9]
  have mem10 : s10.mem = s9.mem := by rw [eq9]; rfl
  have pc10 : s10.pc = e.base + BitVec.ofNat 64 (90) := by
    rw [eq9]
    change s9.pc + BitVec.ofNat 64 2 = _
    rw [pc9,pc_step] <;> rfl
  have ld10 : Loaded k e l s10 := by unfold Loaded; rw [mem10]; exact ld9
  have back10 : s10.reg 25#5 = e.cpu.reg 25#5 := by
    rw [val10,sp9,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r25
  obtain ⟨u11,hs10,b11,a11⟩ := step_ldsp12_26 u10 s10 e.base k l.hi l.lo b10 a10 win al read ld10 pc10
    (by rw [sp10]; exact cellWin v 96 (by decide))
    (by rw [sp10]; exact cellAligned v 96 (by decide) (by decide))
    (by rw [sp10]; exact cellSpan v 96 (by decide))
  obtain ⟨s11,eq10⟩ : ∃ x, x = cpuStep s10 iLdsp12_26 := ⟨_,rfl⟩
  rw [← eq10] at a11
  have event10 : mkEvent s10 iLdsp12_26 = ⟨e.base + BitVec.ofNat 64 (90),frame e,[⟨false,cell e 96,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc10,sp10]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp10] <;> rfl
  have p10 := Segment.one (e := e) (i := iLdsp12_26) (s := s10) rfl rfl hs10 eq10 a11
  rw [event10] at p10
  have reg11 : ∀ x, x ≠ 0#5 → x ≠ 26#5 → s11.reg x = s10.reg x := by
    intro x nz ne
    rw [eq10]
    exact cpuPut_reg_ne (cpuAdvance s10 2) nz ne (read64Mem s10.mem (s10.reg 2#5 + 96#64))
  have val11 : s11.reg 26#5 = read64Mem s10.mem (s10.reg 2#5 + 96#64) := by
    rw [eq10]
    exact cpuPut_reg_eq (cpuAdvance s10 2) (r := 26#5) (by decide) (read64Mem s10.mem (s10.reg 2#5 + 96#64))
  have sp11 : s11.reg 2#5 = frame e := by rw [reg11 _ (by decide) (by decide),sp10]
  have mem11 : s11.mem = s10.mem := by rw [eq10]; rfl
  have pc11 : s11.pc = e.base + BitVec.ofNat 64 (92) := by
    rw [eq10]
    change s10.pc + BitVec.ofNat 64 2 = _
    rw [pc10,pc_step] <;> rfl
  have ld11 : Loaded k e l s11 := by unfold Loaded; rw [mem11]; exact ld10
  have back11 : s11.reg 26#5 = e.cpu.reg 26#5 := by
    rw [val11,sp10,mem10,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r26
  obtain ⟨u12,hs11,b12,a12⟩ := step_addi16sp_add u11 s11 e.base k l.hi l.lo b11 a11 win al read ld11 pc11
  obtain ⟨s12,eq11⟩ : ∃ x, x = cpuStep s11 iAddi16spAdd := ⟨_,rfl⟩
  rw [← eq11] at a12
  have event11 : mkEvent s11 iAddi16spAdd = ⟨e.base + BitVec.ofNat 64 (92),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc11,sp11]
    rfl
  have p11 := Segment.one (e := e) (i := iAddi16spAdd) (s := s11) rfl rfl hs11 eq11 a12
  rw [event11] at p11
  have reg12 : ∀ x, x ≠ 0#5 → x ≠ 2#5 → s12.reg x = s11.reg x := by
    intro x nz ne
    rw [eq11]
    exact cpuPut_reg_ne (cpuAdvance s11 2) nz ne (s11.reg 2#5 + 112#64)
  have val12 : s12.reg 2#5 = s11.reg 2#5 + 112#64 := by
    rw [eq11]
    exact cpuPut_reg_eq (cpuAdvance s11 2) (r := 2#5) (by decide) (s11.reg 2#5 + 112#64)
  have mem12 : s12.mem = s11.mem := by rw [eq11]; rfl
  have pc12 : s12.pc = e.base + BitVec.ofNat 64 (94) := by
    rw [eq11]
    change s11.pc + BitVec.ofNat 64 2 = _
    rw [pc11,pc_step] <;> rfl
  have ld12 : Loaded k e l s12 := by unfold Loaded; rw [mem12]; exact ld11
  have sp12 : s12.reg 2#5 = sp e := by rw [val12,sp11,frame,BitVec.sub_add_cancel]
  have ra12 : s12.reg 1#5 = e.cpu.reg 1#5 := by rw [reg12 _ (by decide) (by decide),reg11 _ (by decide) (by decide),reg10 _ (by decide) (by decide),reg9 _ (by decide) (by decide),reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5 _ (by decide) (by decide),reg4 _ (by decide) (by decide),reg3 _ (by decide) (by decide),reg2 _ (by decide) (by decide),back1]
  have even : (s12.reg 1#5).toNat % 2 = 0 := ra12.symm ▸ v.raEven
  obtain ⟨u13,hs12,b13,a13⟩ := step_jr_ra u12 s12 e.base k l.hi l.lo b12 a12 win al read ld12 pc12 even
  obtain ⟨s13,eq12⟩ : ∃ x, x = cpuStep s12 iJrRa := ⟨_,rfl⟩
  rw [← eq12] at a13
  have event12 : mkEvent s12 iJrRa = ⟨e.base + BitVec.ofNat 64 (94),sp e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc12,sp12]
    rfl
  have last : SailDWalk e.canRead 0 u12 s12 u13 s13 [mkEvent s12 iJrRa] := .done rfl hs12 eq12 a13
  rw [event12] at last
  have done : s13 = { s12 with pc := e.cpu.reg 1#5 } := by
    rw [eq12]
    change { s12 with pc := s12.reg 1#5 &&& ~~~(1 : Addr) } = _
    rw [and_not1_of_even even,ra12]
  refine ⟨_,_,(((((((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7).join p8).join p9).join p10).join p11) last,⟨?_,?_⟩,b13,?_,?_,?_⟩
  · rw [done]; rfl
  · intro x hx
    rw [done]
    simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change s12.reg 2#5 = e.cpu.reg 2#5
      exact sp12
    · change s12.reg 3#5 = e.cpu.reg 3#5
      rw [reg12 _ (by decide) (by decide),reg11 _ (by decide) (by decide),reg10 _ (by decide) (by decide),reg9 _ (by decide) (by decide),reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5 _ (by decide) (by decide),reg4 _ (by decide) (by decide),reg3 _ (by decide) (by decide),reg2 _ (by decide) (by decide),reg1 _ (by decide) (by decide),save0 3 (by decide) (by decide) (by decide)]
    · change s12.reg 4#5 = e.cpu.reg 4#5
      rw [reg12 _ (by decide) (by decide),reg11 _ (by decide) (by decide),reg10 _ (by decide) (by decide),reg9 _ (by decide) (by decide),reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5 _ (by decide) (by decide),reg4 _ (by decide) (by decide),reg3 _ (by decide) (by decide),reg2 _ (by decide) (by decide),reg1 _ (by decide) (by decide),save0 4 (by decide) (by decide) (by decide)]
    · change s12.reg 8#5 = e.cpu.reg 8#5
      rw [reg12 _ (by decide) (by decide),reg11 _ (by decide) (by decide),reg10 _ (by decide) (by decide),reg9 _ (by decide) (by decide),reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5 _ (by decide) (by decide),reg4 _ (by decide) (by decide),reg3 _ (by decide) (by decide),reg2 _ (by decide) (by decide),reg1 _ (by decide) (by decide),save0 8 (by decide) (by decide) (by decide)]
    · change s12.reg 9#5 = e.cpu.reg 9#5
      rw [reg12 _ (by decide) (by decide),reg11 _ (by decide) (by decide),reg10 _ (by decide) (by decide),reg9 _ (by decide) (by decide),reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5 _ (by decide) (by decide),reg4 _ (by decide) (by decide),reg3 _ (by decide) (by decide),back2]
    · change s12.reg 18#5 = e.cpu.reg 18#5
      rw [reg12 _ (by decide) (by decide),reg11 _ (by decide) (by decide),reg10 _ (by decide) (by decide),reg9 _ (by decide) (by decide),reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5 _ (by decide) (by decide),reg4 _ (by decide) (by decide),back3]
    · change s12.reg 19#5 = e.cpu.reg 19#5
      rw [reg12 _ (by decide) (by decide),reg11 _ (by decide) (by decide),reg10 _ (by decide) (by decide),reg9 _ (by decide) (by decide),reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5 _ (by decide) (by decide),back4]
    · change s12.reg 20#5 = e.cpu.reg 20#5
      rw [reg12 _ (by decide) (by decide),reg11 _ (by decide) (by decide),reg10 _ (by decide) (by decide),reg9 _ (by decide) (by decide),reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),back5]
    · change s12.reg 21#5 = e.cpu.reg 21#5
      rw [reg12 _ (by decide) (by decide),reg11 _ (by decide) (by decide),reg10 _ (by decide) (by decide),reg9 _ (by decide) (by decide),reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),back6]
    · change s12.reg 22#5 = e.cpu.reg 22#5
      rw [reg12 _ (by decide) (by decide),reg11 _ (by decide) (by decide),reg10 _ (by decide) (by decide),reg9 _ (by decide) (by decide),reg8 _ (by decide) (by decide),back7]
    · change s12.reg 23#5 = e.cpu.reg 23#5
      rw [reg12 _ (by decide) (by decide),reg11 _ (by decide) (by decide),reg10 _ (by decide) (by decide),reg9 _ (by decide) (by decide),back8]
    · change s12.reg 24#5 = e.cpu.reg 24#5
      rw [reg12 _ (by decide) (by decide),reg11 _ (by decide) (by decide),reg10 _ (by decide) (by decide),back9]
    · change s12.reg 25#5 = e.cpu.reg 25#5
      rw [reg12 _ (by decide) (by decide),reg11 _ (by decide) (by decide),back10]
    · change s12.reg 26#5 = e.cpu.reg 26#5
      rw [reg12 _ (by decide) (by decide),back11]
    · change s12.reg 27#5 = e.cpu.reg 27#5
      rw [reg12 _ (by decide) (by decide),reg11 _ (by decide) (by decide),reg10 _ (by decide) (by decide),reg9 _ (by decide) (by decide),reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5 _ (by decide) (by decide),reg4 _ (by decide) (by decide),reg3 _ (by decide) (by decide),reg2 _ (by decide) (by decide),reg1 _ (by decide) (by decide),save0 27 (by decide) (by decide) (by decide)]
  · constructor
    · rw [done]; change read64Mem s12.mem _ = _
      rw [mem12,mem11,mem10,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r1
    · rw [done]; change read64Mem s12.mem _ = _
      rw [mem12,mem11,mem10,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r9
    · rw [done]; change read64Mem s12.mem _ = _
      rw [mem12,mem11,mem10,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r18
    · rw [done]; change read64Mem s12.mem _ = _
      rw [mem12,mem11,mem10,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r19
    · rw [done]; change read64Mem s12.mem _ = _
      rw [mem12,mem11,mem10,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r20
    · rw [done]; change read64Mem s12.mem _ = _
      rw [mem12,mem11,mem10,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r21
    · rw [done]; change read64Mem s12.mem _ = _
      rw [mem12,mem11,mem10,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r22
    · rw [done]; change read64Mem s12.mem _ = _
      rw [mem12,mem11,mem10,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r23
    · rw [done]; change read64Mem s12.mem _ = _
      rw [mem12,mem11,mem10,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r24
    · rw [done]; change read64Mem s12.mem _ = _
      rw [mem12,mem11,mem10,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r25
    · rw [done]; change read64Mem s12.mem _ = _
      rw [mem12,mem11,mem10,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.spills.r26
  · rw [done]; change ∀ p, _ → _ → s12.mem p = _
    rw [mem12,mem11,mem10,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]; exact post.outside
  · rw [done]; change result m a (s12.reg 10#5).toNat s12.mem
    rw [mem12,mem11,mem10,mem9,mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1,reg12 _ (by decide) (by decide),reg11 _ (by decide) (by decide),reg10 _ (by decide) (by decide),reg9 _ (by decide) (by decide),reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5 _ (by decide) (by decide),reg4 _ (by decide) (by decide),reg3 _ (by decide) (by decide),reg2 _ (by decide) (by decide),reg1 _ (by decide) (by decide)]
    with_reducible exact post.result

end Lantern.Proofs.RISCV64.BuilderPaymentQuorum
