import LanternProofs.RISCV64.BaseReward.Epilogue

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.BaseReward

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

open Lantern.Reference.GetBaseRewardPerIncrement

variable {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def mathTrace (e : Env) : List Event :=
  [⟨e.base+30#64,frame e,[⟨false,cell e 16,8⟩],none⟩,⟨e.base+32#64,frame e,[],none⟩,
   ⟨e.base+36#64,frame e,[],none⟩,⟨e.base+40#64,frame e,[],none⟩,
   ⟨e.base+42#64,frame e,[],none⟩,⟨e.base+46#64,frame e,[⟨false,cell e 0,8⟩],none⟩]

set_option maxHeartbeats 1100000 in
theorem compute {s0 : CPU} {u0 : SailMachine} (h : Layout e a l) (v : Valid e m a)
    (r : RootDone e m a l u0 s0) :
    ∃ u s, Segment e u0 s0 u s (mathTrace e) ∧ Ready e l u s 48 ∧
      s.mem = s0.mem ∧ s.reg 7#5 = addr a.out ∧ (s.reg 6#5).toNat = reward (total m a) := by
  have ready := r.ready
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  obtain ⟨b0,a0,pc0,sp0,save0,ld0⟩ := ready
  obtain ⟨u1,hs0,b1,a1⟩ := step_ldsp2_5 u0 s0 e.base l.hi l.lo l.rh l.rl b0 a0 win al read ld0 pc0
    (by rw [sp0]; exact cellWin v 16 (by decide))
    (by rw [sp0]; exact cellAligned v 16 (by decide) (by decide))
    (by rw [sp0]; exact cellSpan v 16 (by decide))
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 iLdsp2_5 := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 iLdsp2_5 = ⟨e.base + BitVec.ofNat 64 30,frame e,[⟨false,cell e 16,8⟩],none⟩ := by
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
  have pc1 : s1.pc = e.base + BitVec.ofNat 64 32 := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 2 = _
    rw [pc0,pc_step] <;> rfl
  have ld1 : Loaded e l s1 := by unfold Loaded; rw [mem1]; exact ld0
  have div1 : (s1.reg 5#5).toNat = divisor m a := by
    have he := read64Mem_eq_u64At s0.mem (cell e 16).toNat (cellFits v 16 (by decide))
    rw [addrNat] at he
    rw [val1,sp0]; exact he.trans r.root.2
  obtain ⟨u2,hs1,b2,a2⟩ := step_lui u1 s1 e.base l.hi l.lo l.rh l.rl b1 a1 win al read ld1 pc1
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 iLui := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 iLui = ⟨e.base + BitVec.ofNat 64 32,frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc1,sp1]
    rfl
  have p1 := Segment.one (e := e) (i := iLui) (s := s1) rfl rfl hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, x ≠ 0#5 → x ≠ 6#5 → s2.reg x = s1.reg x := by
    intro x nz ne
    rw [eq1]
    exact cpuPut_reg_ne (cpuAdvance s1 4) nz ne (1953792#64)
  have save2 := regKept (r := 6#5) (by decide) save1 reg2
  have val2 : s2.reg 6#5 = 1953792#64 := by
    rw [eq1]
    exact cpuPut_reg_eq (cpuAdvance s1 4) (r := 6#5) (by decide) (1953792#64)
  have sp2 : s2.reg 2#5 = frame e := by rw [reg2 _ (by decide) (by decide),sp1]
  have mem2 : s2.mem = s1.mem := by rw [eq1]; rfl
  have pc2 : s2.pc = e.base + BitVec.ofNat 64 36 := by
    rw [eq1]
    change s1.pc + BitVec.ofNat 64 4 = _
    rw [pc1,pc_step] <;> rfl
  have ld2 : Loaded e l s2 := by unfold Loaded; rw [mem2]; exact ld1
  obtain ⟨u3,hs2,b3,a3⟩ := step_addi u2 s2 e.base l.hi l.lo l.rh l.rl b2 a2 win al read ld2 pc2
  obtain ⟨s3,eq2⟩ : ∃ x, x = cpuStep s2 iAddi := ⟨_,rfl⟩
  rw [← eq2] at a3
  have event2 : mkEvent s2 iAddi = ⟨e.base + BitVec.ofNat 64 36,frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc2,sp2]
    rfl
  have p2 := Segment.one (e := e) (i := iAddi) (s := s2) rfl rfl hs2 eq2 a3
  rw [event2] at p2
  have reg3 : ∀ x, x ≠ 0#5 → x ≠ 6#5 → s3.reg x = s2.reg x := by
    intro x nz ne
    rw [eq2]
    exact cpuPut_reg_ne (cpuAdvance s2 4) nz ne (s2.reg 6#5 + (0xd65#12 : BitVec 12).signExtend 64)
  have save3 := regKept (r := 6#5) (by decide) save2 reg3
  have val3 : s3.reg 6#5 = s2.reg 6#5 + (0xd65#12 : BitVec 12).signExtend 64 := by
    rw [eq2]
    exact cpuPut_reg_eq (cpuAdvance s2 4) (r := 6#5) (by decide) (s2.reg 6#5 + (0xd65#12 : BitVec 12).signExtend 64)
  have sp3 : s3.reg 2#5 = frame e := by rw [reg3 _ (by decide) (by decide),sp2]
  have mem3 : s3.mem = s2.mem := by rw [eq2]; rfl
  have pc3 : s3.pc = e.base + BitVec.ofNat 64 40 := by
    rw [eq2]
    change s2.pc + BitVec.ofNat 64 4 = _
    rw [pc2,pc_step] <;> rfl
  have ld3 : Loaded e l s3 := by unfold Loaded; rw [mem3]; exact ld2
  obtain ⟨u4,hs3,b4,a4⟩ := step_shift u3 s3 e.base l.hi l.lo l.rh l.rl b3 a3 win al read ld3 pc3
  obtain ⟨s4,eq3⟩ : ∃ x, x = cpuStep s3 iShift := ⟨_,rfl⟩
  rw [← eq3] at a4
  have event3 : mkEvent s3 iShift = ⟨e.base + BitVec.ofNat 64 40,frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc3,sp3]
    rfl
  have p3 := Segment.one (e := e) (i := iShift) (s := s3) rfl rfl hs3 eq3 a4
  rw [event3] at p3
  have reg4 : ∀ x, x ≠ 0#5 → x ≠ 6#5 → s4.reg x = s3.reg x := by
    intro x nz ne
    rw [eq3]
    exact cpuPut_reg_ne (cpuAdvance s3 2) nz ne (s3.reg 6#5 <<< 15)
  have save4 := regKept (r := 6#5) (by decide) save3 reg4
  have val4 : s4.reg 6#5 = s3.reg 6#5 <<< 15 := by
    rw [eq3]
    exact cpuPut_reg_eq (cpuAdvance s3 2) (r := 6#5) (by decide) (s3.reg 6#5 <<< 15)
  have sp4 : s4.reg 2#5 = frame e := by rw [reg4 _ (by decide) (by decide),sp3]
  have mem4 : s4.mem = s3.mem := by rw [eq3]; rfl
  have pc4 : s4.pc = e.base + BitVec.ofNat 64 42 := by
    rw [eq3]
    change s3.pc + BitVec.ofNat 64 2 = _
    rw [pc3,pc_step] <;> rfl
  have ld4 : Loaded e l s4 := by unfold Loaded; rw [mem4]; exact ld3
  have sum : (s4.reg 6#5).toNat = 64000000000 := by
    rw [val4,val3,val2]; rfl
  have div : (s4.reg 5#5).toNat = divisor m a := by
    rw [reg4 _ (by decide) (by decide),reg3 _ (by decide) (by decide),reg2 _ (by decide) (by decide),div1]
  have nz : s4.reg 5#5 ≠ 0#64 := by
    intro bad; rw [bad] at div; exact (Nat.ne_of_gt r.lower) div.symm
  obtain ⟨u5,hs4,b5,a5⟩ := step_div6 u4 s4 e.base l.hi l.lo l.rh l.rl b4 a4 win al read ld4 pc4 nz
  obtain ⟨s5,eq4⟩ : ∃ x, x = cpuStep s4 iDiv6 := ⟨_,rfl⟩
  rw [← eq4] at a5
  have event4 : mkEvent s4 iDiv6 = ⟨e.base + BitVec.ofNat 64 42,frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc4,sp4]
    rfl
  have p4 := Segment.one (e := e) (i := iDiv6) (s := s4) rfl rfl hs4 eq4 a5
  rw [event4] at p4
  have reg5 : ∀ x, x ≠ 0#5 → x ≠ 6#5 → s5.reg x = s4.reg x := by
    intro x nz ne
    rw [eq4]
    exact cpuPut_reg_ne (cpuAdvance s4 4) nz ne ((if s4.reg 5#5 = 0#64 then 0xffffffffffffffff#64 else BitVec.ofNat 64 ((s4.reg 6#5).toNat / (s4.reg 5#5).toNat)))
  have save5 := regKept (r := 6#5) (by decide) save4 reg5
  have val5 : s5.reg 6#5 = (if s4.reg 5#5 = 0#64 then 0xffffffffffffffff#64 else BitVec.ofNat 64 ((s4.reg 6#5).toNat / (s4.reg 5#5).toNat)) := by
    rw [eq4]
    exact cpuPut_reg_eq (cpuAdvance s4 4) (r := 6#5) (by decide) ((if s4.reg 5#5 = 0#64 then 0xffffffffffffffff#64 else BitVec.ofNat 64 ((s4.reg 6#5).toNat / (s4.reg 5#5).toNat)))
  have sp5 : s5.reg 2#5 = frame e := by rw [reg5 _ (by decide) (by decide),sp4]
  have mem5 : s5.mem = s4.mem := by rw [eq4]; rfl
  have pc5 : s5.pc = e.base + BitVec.ofNat 64 46 := by
    rw [eq4]
    change s4.pc + BitVec.ofNat 64 4 = _
    rw [pc4,pc_step] <;> rfl
  have ld5 : Loaded e l s5 := by unfold Loaded; rw [mem5]; exact ld4
  have q : (s5.reg 6#5).toNat = reward (total m a) := by
    rw [val5,ite_eq_right nz,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s4.reg 6#5).isLt),sum,div]
    rfl
  obtain ⟨u6,hs5,b6,a6⟩ := step_ldsp0_7 u5 s5 e.base l.hi l.lo l.rh l.rl b5 a5 win al read ld5 pc5
    (by rw [sp5,← BitVec.add_zero (frame e)]; exact cellWin v 0 (by decide))
    (by rw [sp5,← BitVec.add_zero (frame e)]; exact cellAligned v 0 (by decide) (by decide))
    (by rw [sp5,← BitVec.add_zero (frame e)]; exact cellSpan v 0 (by decide))
  obtain ⟨s6,eq5⟩ : ∃ x, x = cpuStep s5 iLdsp0_7 := ⟨_,rfl⟩
  rw [← eq5] at a6
  have event5 : mkEvent s5 iLdsp0_7 = ⟨e.base + BitVec.ofNat 64 46,frame e,[⟨false,cell e 0,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc5,sp5]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp5] <;> rfl
  have p5 := Segment.one (e := e) (i := iLdsp0_7) (s := s5) rfl rfl hs5 eq5 a6
  rw [event5] at p5
  have reg6 : ∀ x, x ≠ 0#5 → x ≠ 7#5 → s6.reg x = s5.reg x := by
    intro x nz ne
    rw [eq5]
    exact cpuPut_reg_ne (cpuAdvance s5 2) nz ne (read64Mem s5.mem (s5.reg 2#5 + 0#64))
  have save6 := regKept (r := 7#5) (by decide) save5 reg6
  have val6 : s6.reg 7#5 = read64Mem s5.mem (s5.reg 2#5 + 0#64) := by
    rw [eq5]
    exact cpuPut_reg_eq (cpuAdvance s5 2) (r := 7#5) (by decide) (read64Mem s5.mem (s5.reg 2#5 + 0#64))
  have sp6 : s6.reg 2#5 = frame e := by rw [reg6 _ (by decide) (by decide),sp5]
  have mem6 : s6.mem = s5.mem := by rw [eq5]; rfl
  have ld6 : Loaded e l s6 := by unfold Loaded; rw [mem6]; exact ld5

  have pc6 : s6.pc = e.base + BitVec.ofNat 64 48 := by
    rw [eq5]
    change s5.pc + BitVec.ofNat 64 2 = _
    rw [pc5,pc_step]
  refine ⟨_,_,((((p0.join p1).join p2).join p3).join p4).join p5,
    ⟨b6,a6,pc6,sp6,save6,ld6⟩,?_,?_,?_⟩
  · rw [mem6,mem5,mem4,mem3,mem2,mem1]
  · rw [val6,mem5,mem4,mem3,mem2,mem1,sp5]; exact r.out
  · rw [reg6 _ (by decide) (by decide),q]

end Lantern.Proofs.RISCV64.BaseReward
