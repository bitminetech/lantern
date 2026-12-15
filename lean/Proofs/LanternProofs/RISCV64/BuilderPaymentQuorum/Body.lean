import LanternProofs.RISCV64.BuilderPaymentQuorum.Epilogue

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



def calcEv (e : Env) : List Event :=
  [⟨e.base + BitVec.ofNat 64 (38),frame e,[⟨false,cell e 0,8⟩],none⟩,
   ⟨e.base + 40#64,frame e,[],none⟩,
   ⟨e.base + 44#64,frame e,[],none⟩,
   ⟨e.base + 46#64,frame e,[],none⟩,
   ⟨e.base + 50#64,frame e,[],none⟩,
   ⟨e.base + 54#64,frame e,[],none⟩,
   ⟨e.base + 58#64,frame e,[],none⟩,
   ⟨e.base + 60#64,frame e,[],none⟩]

def successEv (_k : Preset) (e : Env) (_m : Lantern.Reference.Memory) (a : Args) : List Event :=
  calcEv e ++ storeEv e a

set_option maxHeartbeats 1200000 in
theorem success (h : Layout k e a l) (v : Valid k e m a) (ent : Entry m a)
    (r : Resume e m a s0) (ok : good m a) (ready : Ready k e l u0 s0 38) :
    ∃ w s, Segment e u0 s0 w s (successEv k e m a) ∧ Ready k e l w s 70 ∧ Post k e m a s := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  obtain ⟨b0,a0,pc0,sp0,save0,ld0⟩ := ready
  let z := GetTotalActiveBalance.expectedTotalActiveBalance m a
  have bound : z < 2^64 := (r.result ok).1
  have fit := fitsProduct a.preset bound
  have zero : cell e 0 = frame e := BitVec.add_zero _
  obtain ⟨u1,hs0,b1,a1⟩ := step_ldsp0_5 u0 s0 e.base k l.hi l.lo b0 a0 win al read ld0 pc0
    (by rw [sp0]; simpa only [zero] using cellWin v 0 (by decide))
    (by rw [sp0]; simpa only [zero] using cellAligned v 0 (by decide) (by decide))
    (by rw [sp0]; simpa only [zero] using cellSpan v 0 (by decide))
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 iLdsp0_5 := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 iLdsp0_5 = ⟨e.base + BitVec.ofNat 64 (38),frame e,[⟨false,cell e 0,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc0,sp0]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp0] <;> rfl
  have p0 := Segment.one (e := e) (i := iLdsp0_5) (s := s0) rfl rfl hs0 eq0 a1
  rw [event0] at p0
  have reg1 : ∀ x, x ≠ 0#5 → x ≠ 5#5 → s1.reg x = s0.reg x := by
    intro x nz ne
    rw [eq0]
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (read64Mem s0.mem (s0.reg 2#5 + 0#64))
  have save1 := keepReg (r := 5#5) (by decide) save0 reg1
  have val1 : s1.reg 5#5 = read64Mem s0.mem (s0.reg 2#5 + 0#64) := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 5#5) (by decide) (read64Mem s0.mem (s0.reg 2#5 + 0#64))
  have sp1 : s1.reg 2#5 = frame e := by rw [reg1 _ (by decide) (by decide),sp0]
  have mem1 : s1.mem = s0.mem := by rw [eq0]; rfl
  have pc1 : s1.pc = e.base + BitVec.ofNat 64 (40) := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 2 = _
    rw [pc0,pc_step] <;> rfl
  have ld1 : Loaded k e l s1 := by unfold Loaded; rw [mem1]; exact ld0

  have sum : (s1.reg 5#5).toNat = z := by
    have he := read64Mem_eq_u64At s0.mem (tmp e) (by unfold tmp;rw [← zero]; exact cellFits v 0 (by decide))
    unfold tmp at he
    rw [addrNat] at he
    rw [val1,sp0,BitVec.add_zero,he]
    exact (r.result ok).2
  obtain ⟨u2,hs1,b2,a2⟩ := step_shift u1 s1 e.base k l.hi l.lo b1 a1 win al read ld1 pc1
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 (iShift k) := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 (iShift k) = ⟨e.base + BitVec.ofNat 64 (40),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc1,sp1]
    rfl
  have p1 := Segment.one (e := e) (i := (iShift k)) (s := s1) rfl rfl hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, x ≠ 0#5 → x ≠ 5#5 → s2.reg x = s1.reg x := by
    intro x nz ne
    rw [eq1]
    exact cpuPut_reg_ne (cpuAdvance s1 4) nz ne ((s1.reg 5#5 >>> (if k = .mainnet then 5#6 else 3#6 : BitVec 6).toNat))
  have save2 := keepReg (r := 5#5) (by decide) save1 reg2
  have val2 : s2.reg 5#5 = (s1.reg 5#5 >>> (if k = .mainnet then 5#6 else 3#6 : BitVec 6).toNat) := by
    rw [eq1]
    exact cpuPut_reg_eq (cpuAdvance s1 4) (r := 5#5) (by decide) ((s1.reg 5#5 >>> (if k = .mainnet then 5#6 else 3#6 : BitVec 6).toNat))
  have sp2 : s2.reg 2#5 = frame e := by rw [reg2 _ (by decide) (by decide),sp1]
  have mem2 : s2.mem = s1.mem := by rw [eq1]; rfl
  have pc2 : s2.pc = e.base + BitVec.ofNat 64 (44) := by
    rw [eq1]
    change s1.pc + BitVec.ofNat 64 4 = _
    rw [pc1,pc_step] <;> rfl
  have ld2 : Loaded k e l s2 := by unfold Loaded; rw [mem2]; exact ld1

  have per : (s2.reg 5#5).toNat = z / slots a.preset := by
    rw [val2,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,sum,← h.chosen]
    cases k <;> rfl
  obtain ⟨u3,hs2,b3,a3⟩ := step_cli6_6 u2 s2 e.base k l.hi l.lo b2 a2 win al read ld2 pc2
  obtain ⟨s3,eq2⟩ : ∃ x, x = cpuStep s2 iCli6_6 := ⟨_,rfl⟩
  rw [← eq2] at a3
  have event2 : mkEvent s2 iCli6_6 = ⟨e.base + BitVec.ofNat 64 (44),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc2,sp2]
    rfl
  have p2 := Segment.one (e := e) (i := iCli6_6) (s := s2) rfl rfl hs2 eq2 a3
  rw [event2] at p2
  have reg3 : ∀ x, x ≠ 0#5 → x ≠ 6#5 → s3.reg x = s2.reg x := by
    intro x nz ne
    rw [eq2]
    exact cpuPut_reg_ne (cpuAdvance s2 2) nz ne (6#64)
  have save3 := keepReg (r := 6#5) (by decide) save2 reg3
  have val3 : s3.reg 6#5 = 6#64 := by
    rw [eq2]
    exact cpuPut_reg_eq (cpuAdvance s2 2) (r := 6#5) (by decide) (6#64)
  have sp3 : s3.reg 2#5 = frame e := by rw [reg3 _ (by decide) (by decide),sp2]
  have mem3 : s3.mem = s2.mem := by rw [eq2]; rfl
  have pc3 : s3.pc = e.base + BitVec.ofNat 64 (46) := by
    rw [eq2]
    change s2.pc + BitVec.ofNat 64 2 = _
    rw [pc2,pc_step] <;> rfl
  have ld3 : Loaded k e l s3 := by unfold Loaded; rw [mem3]; exact ld2
  obtain ⟨u4,hs3,b4,a4⟩ := step_mulhu u3 s3 e.base k l.hi l.lo b3 a3 win al read ld3 pc3
  obtain ⟨s4,eq3⟩ : ∃ x, x = cpuStep s3 iMulhu := ⟨_,rfl⟩
  rw [← eq3] at a4
  have event3 : mkEvent s3 iMulhu = ⟨e.base + BitVec.ofNat 64 (46),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc3,sp3]
    rfl
  have p3 := Segment.one (e := e) (i := iMulhu) (s := s3) rfl rfl hs3 eq3 a4
  rw [event3] at p3
  have reg4 : ∀ x, x ≠ 0#5 → x ≠ 7#5 → s4.reg x = s3.reg x := by
    intro x nz ne
    rw [eq3]
    exact cpuPut_reg_ne (cpuAdvance s3 4) nz ne ((mult_to_bits_half (l := 64) .Unsigned .Unsigned (s3.reg 5#5) (s3.reg 6#5) .High))
  have save4 := keepReg (r := 7#5) (by decide) save3 reg4
  have val4 : s4.reg 7#5 = (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s3.reg 5#5) (s3.reg 6#5) .High) := by
    rw [eq3]
    exact cpuPut_reg_eq (cpuAdvance s3 4) (r := 7#5) (by decide) ((mult_to_bits_half (l := 64) .Unsigned .Unsigned (s3.reg 5#5) (s3.reg 6#5) .High))
  have sp4 : s4.reg 2#5 = frame e := by rw [reg4 _ (by decide) (by decide),sp3]
  have mem4 : s4.mem = s3.mem := by rw [eq3]; rfl
  have pc4 : s4.pc = e.base + BitVec.ofNat 64 (50) := by
    rw [eq3]
    change s3.pc + BitVec.ofNat 64 4 = _
    rw [pc3,pc_step] <;> rfl
  have ld4 : Loaded k e l s4 := by unfold Loaded; rw [mem4]; exact ld3

  have prod : (s3.reg 5#5).toNat * (s3.reg 6#5).toNat = z / slots a.preset * 6 := by
    rw [reg3 _ (by decide) (by decide),per,val3];rfl
  have high : s4.reg 7#5 = 0#64 := by
    rw [val4,mult_unsigned_high,prod,Nat.div_eq_of_lt fit]
  obtain ⟨u5,hs4,b5,a5⟩ := step_overflow u4 s4 e.base k l.hi l.lo b4 a4 win al read ld4 pc4
  obtain ⟨s5,eq4⟩ : ∃ x, x = cpuStep s4 iOverflow := ⟨_,rfl⟩
  rw [← eq4] at a5
  have event4 : mkEvent s4 iOverflow = ⟨e.base + BitVec.ofNat 64 (50),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc4,sp4]
    rfl
  have p4 := Segment.one (e := e) (i := iOverflow) (s := s4) rfl rfl hs4 eq4 a5
  rw [event4] at p4
  have reg5 : ∀ x, s5.reg x = s4.reg x := by intro x; rw [eq4]; rfl
  have save5 : Kept e s5 := by intro x hx nx n9; rw [reg5]; exact save4 x hx nx n9
  have sp5 : s5.reg 2#5 = frame e := by rw [reg5,sp4]
  have mem5 : s5.mem = s4.mem := by rw [eq4]; rfl
  have pc5 : s5.pc = e.base + 54#64 := by
    rw [eq4]
    change (if s4.reg 7#5 ≠ 0#64 then s4.pc + 46#64 else s4.pc + 4#64) = _
    rw [high,ite_eq_right (by simp),pc4,BitVec.add_assoc];rfl
  have ld5 : Loaded k e l s5 := by unfold Loaded; rw [mem5]; exact ld4
  obtain ⟨u6,hs5,b6,a6⟩ := step_mul u5 s5 e.base k l.hi l.lo b5 a5 win al read ld5 pc5
  obtain ⟨s6,eq5⟩ : ∃ x, x = cpuStep s5 iMul := ⟨_,rfl⟩
  rw [← eq5] at a6
  have event5 : mkEvent s5 iMul = ⟨e.base + BitVec.ofNat 64 (54),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc5,sp5]
    rfl
  have p5 := Segment.one (e := e) (i := iMul) (s := s5) rfl rfl hs5 eq5 a6
  rw [event5] at p5
  have reg6 : ∀ x, x ≠ 0#5 → x ≠ 5#5 → s6.reg x = s5.reg x := by
    intro x nz ne
    rw [eq5]
    exact cpuPut_reg_ne (cpuAdvance s5 4) nz ne ((mult_to_bits_half (l := 64) .Signed .Signed (s5.reg 5#5) (s5.reg 6#5) .Low))
  have save6 := keepReg (r := 5#5) (by decide) save5 reg6
  have val6 : s6.reg 5#5 = (mult_to_bits_half (l := 64) .Signed .Signed (s5.reg 5#5) (s5.reg 6#5) .Low) := by
    rw [eq5]
    exact cpuPut_reg_eq (cpuAdvance s5 4) (r := 5#5) (by decide) ((mult_to_bits_half (l := 64) .Signed .Signed (s5.reg 5#5) (s5.reg 6#5) .Low))
  have sp6 : s6.reg 2#5 = frame e := by rw [reg6 _ (by decide) (by decide),sp5]
  have mem6 : s6.mem = s5.mem := by rw [eq5]; rfl
  have pc6 : s6.pc = e.base + BitVec.ofNat 64 (58) := by
    rw [eq5]
    change s5.pc + BitVec.ofNat 64 4 = _
    rw [pc5,pc_step] <;> rfl
  have ld6 : Loaded k e l s6 := by unfold Loaded; rw [mem6]; exact ld5

  have low : (s6.reg 5#5).toNat = z / slots a.preset * 6 := by
    rw [val6,mult_signed_low,reg5,reg5,reg4 _ (by decide) (by decide),reg4 _ (by decide) (by decide),
      prod,Nat.mod_eq_of_lt fit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  obtain ⟨u7,hs6,b7,a7⟩ := step_cli6_10 u6 s6 e.base k l.hi l.lo b6 a6 win al read ld6 pc6
  obtain ⟨s7,eq6⟩ : ∃ x, x = cpuStep s6 iCli6_10 := ⟨_,rfl⟩
  rw [← eq6] at a7
  have event6 : mkEvent s6 iCli6_10 = ⟨e.base + BitVec.ofNat 64 (58),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc6,sp6]
    rfl
  have p6 := Segment.one (e := e) (i := iCli6_10) (s := s6) rfl rfl hs6 eq6 a7
  rw [event6] at p6
  have reg7 : ∀ x, x ≠ 0#5 → x ≠ 6#5 → s7.reg x = s6.reg x := by
    intro x nz ne
    rw [eq6]
    exact cpuPut_reg_ne (cpuAdvance s6 2) nz ne (10#64)
  have save7 := keepReg (r := 6#5) (by decide) save6 reg7
  have val7 : s7.reg 6#5 = 10#64 := by
    rw [eq6]
    exact cpuPut_reg_eq (cpuAdvance s6 2) (r := 6#5) (by decide) (10#64)
  have sp7 : s7.reg 2#5 = frame e := by rw [reg7 _ (by decide) (by decide),sp6]
  have mem7 : s7.mem = s6.mem := by rw [eq6]; rfl
  have pc7 : s7.pc = e.base + BitVec.ofNat 64 (60) := by
    rw [eq6]
    change s6.pc + BitVec.ofNat 64 2 = _
    rw [pc6,pc_step] <;> rfl
  have ld7 : Loaded k e l s7 := by unfold Loaded; rw [mem7]; exact ld6
  obtain ⟨u8,hs7,b8,a8⟩ := step_div5 u7 s7 e.base k l.hi l.lo b7 a7 win al read ld7 pc7 (by rw [val7];decide)
  obtain ⟨s8,eq7⟩ : ∃ x, x = cpuStep s7 iDiv5 := ⟨_,rfl⟩
  rw [← eq7] at a8
  have event7 : mkEvent s7 iDiv5 = ⟨e.base + BitVec.ofNat 64 (60),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc7,sp7]
    rfl
  have p7 := Segment.one (e := e) (i := iDiv5) (s := s7) rfl rfl hs7 eq7 a8
  rw [event7] at p7
  have reg8 : ∀ x, x ≠ 0#5 → x ≠ 5#5 → s8.reg x = s7.reg x := by
    intro x nz ne
    rw [eq7]
    exact cpuPut_reg_ne (cpuAdvance s7 4) nz ne ((if s7.reg 6#5 = 0#64 then 0xffffffffffffffff#64 else BitVec.ofNat 64 ((s7.reg 5#5).toNat / (s7.reg 6#5).toNat)))
  have save8 := keepReg (r := 5#5) (by decide) save7 reg8
  have val8 : s8.reg 5#5 = (if s7.reg 6#5 = 0#64 then 0xffffffffffffffff#64 else BitVec.ofNat 64 ((s7.reg 5#5).toNat / (s7.reg 6#5).toNat)) := by
    rw [eq7]
    exact cpuPut_reg_eq (cpuAdvance s7 4) (r := 5#5) (by decide) ((if s7.reg 6#5 = 0#64 then 0xffffffffffffffff#64 else BitVec.ofNat 64 ((s7.reg 5#5).toNat / (s7.reg 6#5).toNat)))
  have sp8 : s8.reg 2#5 = frame e := by rw [reg8 _ (by decide) (by decide),sp7]
  have mem8 : s8.mem = s7.mem := by rw [eq7]; rfl
  have pc8 : s8.pc = e.base + BitVec.ofNat 64 (64) := by
    rw [eq7]
    change s7.pc + BitVec.ofNat 64 4 = _
    rw [pc7,pc_step] <;> rfl
  have ld8 : Loaded k e l s8 := by unfold Loaded; rw [mem8]; exact ld7

  have amt : (s8.reg 5#5).toNat = quorum a.preset z := by
    rw [val8,ite_eq_right (by rw [val7];decide),reg7 _ (by decide) (by decide),low,val7,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (fitsQuorum _ bound)
  have dst : s8.reg 9#5 = addr a.out := by
    rw [reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5,reg4 _ (by decide) (by decide),reg3 _ (by decide) (by decide),reg2 _ (by decide) (by decide),reg1 _ (by decide) (by decide),r.out]
  obtain ⟨_,_,st,finish,post⟩ := storeResult h v ent r ok ⟨b8,a8,pc8,sp8,save8,ld8⟩
    (by rw [mem8,mem7,mem6,mem5,mem4,mem3,mem2,mem1]) dst amt
  exact ⟨_,_,(((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7).join st,finish,post⟩

def restEv (k : Preset) (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  [⟨e.base + BitVec.ofNat 64 (36),frame e,[],none⟩] ++ (if good m a then successEv k e m a else []) ++ epiEv e

theorem afterCall (h : Layout k e a l) (v : Valid k e m a) (ent : Entry m a)
    (r : Resume e m a t) (ready : Ready k e l u t 36) :
    ∃ w s, SailDWalk e.canRead 0 u t w s (restEv k e m a) ∧ Returned e ⟨w,s⟩ ∧ ScalarBoard w ∧ Post k e m a s := by
  obtain ⟨u1,s1,p,f,r1⟩ := testStatus h v ready r
  unfold restEv
  unfold branchPC at f
  by_cases ok : good m a
  · rw [ite_eq_left ok] at f ⊢
    obtain ⟨_,_,seg,f',post⟩ := success h v ent r1 ok f
    obtain ⟨_,_,walk,ret,board,done⟩ := leaveFrame h v f' post
    exact ⟨_,_,(p.join seg) walk,ret,board,done⟩
  rw [ite_eq_right ok] at f ⊢
  have post : Post k e m a s1 := by
    refine ⟨r1.spills,fun p _ ns => (r1.outside p ns).trans (v.memory _),?_⟩
    with_reducible refine Lantern.Reference.BuilderPaymentQuorum.finish (f := s1.mem) r1.status ?_ ?_
    · intro _ p hp
      exact (r1.outside _ (fun st => (v.stackApart p st).2.2 hp)).trans (v.memory _)
    · exact fun eq => (ok (r1.status.symm.trans eq)).elim
  obtain ⟨_,_,walk,ret,board,done⟩ := leaveFrame h v f post
  exact ⟨_,_,p walk,ret,board,done⟩

end Lantern.Proofs.RISCV64.BuilderPaymentQuorum
