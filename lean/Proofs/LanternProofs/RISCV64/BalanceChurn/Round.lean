import LanternProofs.RISCV64.BalanceChurn.Choose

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


def roundEv (k : Kind) (e : Env) : List Event :=
  [⟨e.base + BitVec.ofNat 64 (body k + 20),frame e,[],none⟩,⟨e.base + BitVec.ofNat 64 (body k + 24),frame e,[],none⟩,⟨e.base + BitVec.ofNat 64 (body k + 28),frame e,[],none⟩,⟨e.base + BitVec.ofNat 64 (body k + 32),frame e,[],none⟩]

theorem roundDown (h : Layout k e a l) (v : Valid k e m a) (ready : Ready k e l u0 s0 (body k + 20))
    (d0 : Dest k a s0) (amt : (s0.reg 5#5).toNat = amount k m a) :
    ∃ u s, Segment e u0 s0 u s (roundEv k e) ∧ Ready k e l u s (body k + 36) ∧
      s.mem = s0.mem ∧ Dest k a s ∧ (s.reg 5#5).toNat = rounded k m a := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  obtain ⟨b0,a0,pc0,sp0,save0,ld0⟩ := ready
  obtain ⟨u1,hs0,b1,a1⟩ := step_lui u0 s0 e.base k l.hi l.lo b0 a0 win al read ld0 pc0
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 iLui := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 iLui = ⟨e.base + BitVec.ofNat 64 (body k + 20),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc0,sp0]
    rfl
  have p0 := Segment.one (e := e) (i := iLui) (s := s0) rfl rfl hs0 eq0 a1
  rw [event0] at p0
  have reg1 : ∀ x, x ≠ 0#5 → x ≠ 6#5 → s1.reg x = s0.reg x := by
    intro x nz ne
    rw [eq0]
    exact cpuPut_reg_ne (cpuAdvance s0 4) nz ne (1000001536#64)
  have save1 := regKept (r := 6#5) (by decide) save0 reg1
  have val1 : s1.reg 6#5 = 1000001536#64 := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 4) (r := 6#5) (by decide) (1000001536#64)
  have sp1 : s1.reg 2#5 = frame e := by rw [reg1 _ (by decide) (by decide),sp0]
  have mem1 : s1.mem = s0.mem := by rw [eq0]; rfl
  have pc1 : s1.pc = e.base + BitVec.ofNat 64 (body k + 24) := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 4 = _
    rw [pc0,pc_step] <;> rfl
  have ld1 : Loaded k e l s1 := by unfold Loaded; rw [mem1]; exact ld0
  have d1 : Dest k a s1 := by intro hk; rw [reg1 _ (by decide) (by decide)]; exact d0 hk
  obtain ⟨u2,hs1,b2,a2⟩ := step_addi u1 s1 e.base k l.hi l.lo b1 a1 win al read ld1 pc1
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 iAddi := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 iAddi = ⟨e.base + BitVec.ofNat 64 (body k + 24),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc1,sp1]
    rfl
  have p1 := Segment.one (e := e) (i := iAddi) (s := s1) rfl rfl hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, x ≠ 0#5 → x ≠ 6#5 → s2.reg x = s1.reg x := by
    intro x nz ne
    rw [eq1]
    exact cpuPut_reg_ne (cpuAdvance s1 4) nz ne (s1.reg 6#5 + (0xa00#12 : BitVec 12).signExtend 64)
  have save2 := regKept (r := 6#5) (by decide) save1 reg2
  have val2 : s2.reg 6#5 = s1.reg 6#5 + (0xa00#12 : BitVec 12).signExtend 64 := by
    rw [eq1]
    exact cpuPut_reg_eq (cpuAdvance s1 4) (r := 6#5) (by decide) (s1.reg 6#5 + (0xa00#12 : BitVec 12).signExtend 64)
  have sp2 : s2.reg 2#5 = frame e := by rw [reg2 _ (by decide) (by decide),sp1]
  have mem2 : s2.mem = s1.mem := by rw [eq1]; rfl
  have pc2 : s2.pc = e.base + BitVec.ofNat 64 (body k + 28) := by
    rw [eq1]
    change s1.pc + BitVec.ofNat 64 4 = _
    rw [pc1,pc_step] <;> rfl
  have ld2 : Loaded k e l s2 := by unfold Loaded; rw [mem2]; exact ld1
  have d2 : Dest k a s2 := by intro hk; rw [reg2 _ (by decide) (by decide)]; exact d1 hk
  have inc : s2.reg 6#5 = 1000000000#64 := by rw [val2,val1]; rfl
  have nz : s2.reg 6#5 ≠ 0#64 := by rw [inc]; decide
  have au : amount k m a < 2^64 := amt ▸ (s0.reg 5#5).isLt
  have bound : rounded k m a < 2^64 := Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) au
  obtain ⟨u3,hs2,b3,a3⟩ := step_div7 u2 s2 e.base k l.hi l.lo b2 a2 win al read ld2 pc2 nz
  obtain ⟨s3,eq2⟩ : ∃ x, x = cpuStep s2 iDiv7 := ⟨_,rfl⟩
  rw [← eq2] at a3
  have event2 : mkEvent s2 iDiv7 = ⟨e.base + BitVec.ofNat 64 (body k + 28),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc2,sp2]
    rfl
  have p2 := Segment.one (e := e) (i := iDiv7) (s := s2) rfl rfl hs2 eq2 a3
  rw [event2] at p2
  have reg3 : ∀ x, x ≠ 0#5 → x ≠ 7#5 → s3.reg x = s2.reg x := by
    intro x nz ne
    rw [eq2]
    exact cpuPut_reg_ne (cpuAdvance s2 4) nz ne ((if s2.reg 6#5 = 0#64 then 0xffffffffffffffff#64 else BitVec.ofNat 64 ((s2.reg 5#5).toNat / (s2.reg 6#5).toNat)))
  have save3 := regKept (r := 7#5) (by decide) save2 reg3
  have val3 : s3.reg 7#5 = (if s2.reg 6#5 = 0#64 then 0xffffffffffffffff#64 else BitVec.ofNat 64 ((s2.reg 5#5).toNat / (s2.reg 6#5).toNat)) := by
    rw [eq2]
    exact cpuPut_reg_eq (cpuAdvance s2 4) (r := 7#5) (by decide) ((if s2.reg 6#5 = 0#64 then 0xffffffffffffffff#64 else BitVec.ofNat 64 ((s2.reg 5#5).toNat / (s2.reg 6#5).toNat)))
  have sp3 : s3.reg 2#5 = frame e := by rw [reg3 _ (by decide) (by decide),sp2]
  have mem3 : s3.mem = s2.mem := by rw [eq2]; rfl
  have pc3 : s3.pc = e.base + BitVec.ofNat 64 (body k + 32) := by
    rw [eq2]
    change s2.pc + BitVec.ofNat 64 4 = _
    rw [pc2,pc_step] <;> rfl
  have ld3 : Loaded k e l s3 := by unfold Loaded; rw [mem3]; exact ld2
  have d3 : Dest k a s3 := by intro hk; rw [reg3 _ (by decide) (by decide)]; exact d2 hk
  have div : (s3.reg 7#5).toNat = amount k m a / 1000000000 := by
    rw [val3,ite_eq_right nz,reg2 _ (by decide) (by decide),reg1 _ (by decide) (by decide),amt,inc,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) au)]
    rfl
  obtain ⟨u4,hs3,b4,a4⟩ := step_mul u3 s3 e.base k l.hi l.lo b3 a3 win al read ld3 pc3
  obtain ⟨s4,eq3⟩ : ∃ x, x = cpuStep s3 iMul := ⟨_,rfl⟩
  rw [← eq3] at a4
  have event3 : mkEvent s3 iMul = ⟨e.base + BitVec.ofNat 64 (body k + 32),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc3,sp3]
    rfl
  have p3 := Segment.one (e := e) (i := iMul) (s := s3) rfl rfl hs3 eq3 a4
  rw [event3] at p3
  have reg4 : ∀ x, x ≠ 0#5 → x ≠ 5#5 → s4.reg x = s3.reg x := by
    intro x nz ne
    rw [eq3]
    exact cpuPut_reg_ne (cpuAdvance s3 4) nz ne (BitVec.ofNat 64 (((s3.reg 7#5).toNat * (s3.reg 6#5).toNat) % 2^64))
  have save4 := regKept (r := 5#5) (by decide) save3 reg4
  have val4 : s4.reg 5#5 = BitVec.ofNat 64 (((s3.reg 7#5).toNat * (s3.reg 6#5).toNat) % 2^64) := by
    rw [eq3]
    exact cpuPut_reg_eq (cpuAdvance s3 4) (r := 5#5) (by decide) (BitVec.ofNat 64 (((s3.reg 7#5).toNat * (s3.reg 6#5).toNat) % 2^64))
  have sp4 : s4.reg 2#5 = frame e := by rw [reg4 _ (by decide) (by decide),sp3]
  have mem4 : s4.mem = s3.mem := by rw [eq3]; rfl
  have pc4 : s4.pc = e.base + BitVec.ofNat 64 (body k + 36) := by
    rw [eq3]
    change s3.pc + BitVec.ofNat 64 4 = _
    rw [pc3,pc_step] <;> rfl
  have ld4 : Loaded k e l s4 := by unfold Loaded; rw [mem4]; exact ld3
  have d4 : Dest k a s4 := by intro hk; rw [reg4 _ (by decide) (by decide)]; exact d3 hk
  refine ⟨_,_,(((p0.join p1).join p2).join p3),⟨b4,a4,pc4,sp4,save4,ld4⟩,mem4.trans (mem3.trans (mem2.trans mem1)),d4,?_⟩
  rw [val4,div,reg3 _ (by decide) (by decide),inc,BitVec.toNat_ofNat]
  change rounded k m a % 2^64 % 2^64 = _
  rw [Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt bound]

end Lantern.Proofs.RISCV64.BalanceChurn
