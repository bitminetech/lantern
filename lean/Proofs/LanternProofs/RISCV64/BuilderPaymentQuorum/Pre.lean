import LanternProofs.RISCV64.BuilderPaymentQuorum.Frame
import LanternProofs.RISCV64.BuilderPaymentQuorum.Compressed
import LanternProofs.RISCV64.BuilderPaymentQuorum.Transfers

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

variable {k : Preset} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}



def Kept (e : Env) (s : CPU) :=
  ∀ r ∈ lp64dPreservedRegs, r ≠ 2 → r ≠ 9 → s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)

structure Spills (e : Env) (s : CPU) : Prop where
  r1 : read64Mem s.mem (cell e 16) = e.cpu.reg 1#5
  r9 : read64Mem s.mem (cell e 24) = e.cpu.reg 9#5
  r18 : read64Mem s.mem (cell e 32) = e.cpu.reg 18#5
  r19 : read64Mem s.mem (cell e 40) = e.cpu.reg 19#5
  r20 : read64Mem s.mem (cell e 48) = e.cpu.reg 20#5
  r21 : read64Mem s.mem (cell e 56) = e.cpu.reg 21#5
  r22 : read64Mem s.mem (cell e 64) = e.cpu.reg 22#5
  r23 : read64Mem s.mem (cell e 72) = e.cpu.reg 23#5
  r24 : read64Mem s.mem (cell e 80) = e.cpu.reg 24#5
  r25 : read64Mem s.mem (cell e 88) = e.cpu.reg 25#5
  r26 : read64Mem s.mem (cell e 96) = e.cpu.reg 26#5

def firstTrace (e : Env) (l : Site) : List Event :=
  [⟨e.base + 0#64,sp e,[],none⟩,
   ⟨e.base + 2#64,frame e,[⟨true,cell e 16,8⟩],none⟩,
   ⟨e.base + 4#64,frame e,[⟨true,cell e 24,8⟩],none⟩,
   ⟨e.base + 6#64,frame e,[⟨true,cell e 32,8⟩],none⟩,
   ⟨e.base + 8#64,frame e,[⟨true,cell e 40,8⟩],none⟩,
   ⟨e.base + 10#64,frame e,[⟨true,cell e 48,8⟩],none⟩,
   ⟨e.base + 12#64,frame e,[⟨true,cell e 56,8⟩],none⟩,
   ⟨e.base + 14#64,frame e,[⟨true,cell e 64,8⟩],none⟩,
   ⟨e.base + 16#64,frame e,[⟨true,cell e 72,8⟩],none⟩,
   ⟨e.base + 18#64,frame e,[⟨true,cell e 80,8⟩],none⟩,
   ⟨e.base + 20#64,frame e,[⟨true,cell e 88,8⟩],none⟩,
   ⟨e.base + 22#64,frame e,[⟨true,cell e 96,8⟩],none⟩,
   ⟨e.base + 24#64,frame e,[],none⟩,
   ⟨e.base + 26#64,frame e,[],none⟩,
   ⟨e.base + 28#64,frame e,[],none⟩,
   ⟨e.base + 32#64,frame e,[],some l.callee⟩]

structure Pre (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = l.callee
  stack : s.reg 2#5 = frame e
  kept : Kept e s
  ra : s.reg 1#5 = e.base + 36#64
  state : s.reg 10#5 = addr a.state
  scratch : s.reg 11#5 = addr a.scratch
  dest : s.reg 12#5 = addr (tmp e)
  outside : Outside e s
  out : s.reg 9#5 = addr a.out
  spills : Spills e s
  lift : ∀ {w t xs}, SailDWalk e.canRead 1 u s w t xs →
    SailDWalk e.canRead 0 e.sail e.cpu w t (firstTrace e l ++ xs)

set_option maxHeartbeats 2400000 in
theorem beginCall (h : Layout k e a l) (v : Valid k e m a) : ∃ u s, Pre e a l u s := by
  obtain ⟨win,al,code⟩ := placed h v
  have read := imageReads h v

  let s0 := e.cpu
  let u0 := e.sail
  have b0 : ScalarBoard u0 := h.board ▸ v.board
  have a0 : StateAgrees e.canRead u0 s0 := h.view ▸ v.view
  have ld0 : Loaded k e l s0 := code
  have pc0 : s0.pc = e.base + 0#64 := by have q := v.pc; rw [h.entry] at q; exact q
  have sp0 : s0.reg 2#5 = sp e := rfl
  have save0 : Saved e s0 := fun _ _ _ => rfl
  have state : s0.reg 10#5 = addr a.state := v.argRegs 0 (by simp [argsList])
  have scr : s0.reg 11#5 = addr a.scratch := v.argRegs 1 (by simp [argsList])
  have dst : s0.reg 12#5 = addr a.out := v.argRegs 2 (by simp [argsList])
  obtain ⟨u1,hs0,b1,a1⟩ := step_addi16sp_sub u0 s0 e.base k l.hi l.lo b0 a0 win al read ld0 pc0
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 iAddi16spSub := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 iAddi16spSub = ⟨e.base + BitVec.ofNat 64 (0),sp e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc0,sp0]
    rfl
  have p0 := Segment.one (e := e) (i := iAddi16spSub) (s := s0) rfl rfl hs0 eq0 a1
  rw [event0] at p0
  have reg1 : ∀ x, x ≠ 0#5 → x ≠ 2#5 → s1.reg x = s0.reg x := by
    intro x nz ne
    rw [eq0]
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (s0.reg 2#5 + 0xffffffffffffff90#64)
  have save1 := regKept (r := 2#5) (by decide) save0 reg1
  have val1 : s1.reg 2#5 = s0.reg 2#5 + 0xffffffffffffff90#64 := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 2#5) (by decide) (s0.reg 2#5 + 0xffffffffffffff90#64)
  have mem1 : s1.mem = s0.mem := by rw [eq0]; rfl
  have pc1 : s1.pc = e.base + BitVec.ofNat 64 (2) := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 2 = _
    rw [pc0,pc_step] <;> rfl

  have sp1 : s1.reg 2#5 = frame e := by rw [val1,sp0]; unfold frame; bv_omega
  have out1 : Outside e s1 := by intro p _; rw [mem1]
  have ld1 := textOf h v out1
  obtain ⟨u2,hs1,b2,a2⟩ := step_sdsp2_1 u1 s1 e.base k l.hi l.lo b1 a1 win al read ld1 pc1
    (by rw [sp1]; exact cellWin v 16 (by decide))
    (by rw [sp1]; exact cellAligned v 16 (by decide) (by decide))
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 iSdsp2_1 := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 iSdsp2_1 = ⟨e.base + BitVec.ofNat 64 (2),frame e,[⟨true,cell e 16,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc1,sp1]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp1] <;> rfl
  have p1 := Segment.one (e := e) (i := iSdsp2_1) (s := s1) rfl rfl hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, s2.reg x = s1.reg x := by intro x; rw [eq1]; rfl
  have save2 : Saved e s2 := by intro x hx nx; rw [reg2]; exact save1 x hx nx
  have sp2 : s2.reg 2#5 = frame e := by rw [reg2,sp1]
  have pc2 : s2.pc = e.base + BitVec.ofNat 64 (4) := by
    rw [eq1]
    change s1.pc + BitVec.ofNat 64 2 = _
    rw [pc1,pc_step] <;> rfl
  have mem2 : s2.mem = store64Mem s1.mem (cell e 16) (e.cpu.reg 1#5) := by
    rw [eq1]
    change store64Mem s1.mem (s1.reg 2#5 + 16#64) (s1.reg 1#5) = _
    rw [sp1,reg1 _ (by decide) (by decide)] <;> rfl
  have out2 := frameWrite (t := s2) v out1 16 (by decide) _ mem2
  have ld2 := textOf h v out2
  obtain ⟨u3,hs2,b3,a3⟩ := step_sdsp3_9 u2 s2 e.base k l.hi l.lo b2 a2 win al read ld2 pc2
    (by rw [sp2]; exact cellWin v 24 (by decide))
    (by rw [sp2]; exact cellAligned v 24 (by decide) (by decide))
  obtain ⟨s3,eq2⟩ : ∃ x, x = cpuStep s2 iSdsp3_9 := ⟨_,rfl⟩
  rw [← eq2] at a3
  have event2 : mkEvent s2 iSdsp3_9 = ⟨e.base + BitVec.ofNat 64 (4),frame e,[⟨true,cell e 24,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc2,sp2]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp2] <;> rfl
  have p2 := Segment.one (e := e) (i := iSdsp3_9) (s := s2) rfl rfl hs2 eq2 a3
  rw [event2] at p2
  have reg3 : ∀ x, s3.reg x = s2.reg x := by intro x; rw [eq2]; rfl
  have save3 : Saved e s3 := by intro x hx nx; rw [reg3]; exact save2 x hx nx
  have sp3 : s3.reg 2#5 = frame e := by rw [reg3,sp2]
  have pc3 : s3.pc = e.base + BitVec.ofNat 64 (6) := by
    rw [eq2]
    change s2.pc + BitVec.ofNat 64 2 = _
    rw [pc2,pc_step] <;> rfl
  have mem3 : s3.mem = store64Mem s2.mem (cell e 24) (e.cpu.reg 9#5) := by
    rw [eq2]
    change store64Mem s2.mem (s2.reg 2#5 + 24#64) (s2.reg 9#5) = _
    rw [sp2,reg2,reg1 _ (by decide) (by decide)] <;> rfl
  have out3 := frameWrite (t := s3) v out2 24 (by decide) _ mem3
  have ld3 := textOf h v out3
  obtain ⟨u4,hs3,b4,a4⟩ := step_sdsp4_18 u3 s3 e.base k l.hi l.lo b3 a3 win al read ld3 pc3
    (by rw [sp3]; exact cellWin v 32 (by decide))
    (by rw [sp3]; exact cellAligned v 32 (by decide) (by decide))
  obtain ⟨s4,eq3⟩ : ∃ x, x = cpuStep s3 iSdsp4_18 := ⟨_,rfl⟩
  rw [← eq3] at a4
  have event3 : mkEvent s3 iSdsp4_18 = ⟨e.base + BitVec.ofNat 64 (6),frame e,[⟨true,cell e 32,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc3,sp3]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp3] <;> rfl
  have p3 := Segment.one (e := e) (i := iSdsp4_18) (s := s3) rfl rfl hs3 eq3 a4
  rw [event3] at p3
  have reg4 : ∀ x, s4.reg x = s3.reg x := by intro x; rw [eq3]; rfl
  have save4 : Saved e s4 := by intro x hx nx; rw [reg4]; exact save3 x hx nx
  have sp4 : s4.reg 2#5 = frame e := by rw [reg4,sp3]
  have pc4 : s4.pc = e.base + BitVec.ofNat 64 (8) := by
    rw [eq3]
    change s3.pc + BitVec.ofNat 64 2 = _
    rw [pc3,pc_step] <;> rfl
  have mem4 : s4.mem = store64Mem s3.mem (cell e 32) (e.cpu.reg 18#5) := by
    rw [eq3]
    change store64Mem s3.mem (s3.reg 2#5 + 32#64) (s3.reg 18#5) = _
    rw [sp3,reg3,reg2,reg1 _ (by decide) (by decide)] <;> rfl
  have out4 := frameWrite (t := s4) v out3 32 (by decide) _ mem4
  have ld4 := textOf h v out4
  obtain ⟨u5,hs4,b5,a5⟩ := step_sdsp5_19 u4 s4 e.base k l.hi l.lo b4 a4 win al read ld4 pc4
    (by rw [sp4]; exact cellWin v 40 (by decide))
    (by rw [sp4]; exact cellAligned v 40 (by decide) (by decide))
  obtain ⟨s5,eq4⟩ : ∃ x, x = cpuStep s4 iSdsp5_19 := ⟨_,rfl⟩
  rw [← eq4] at a5
  have event4 : mkEvent s4 iSdsp5_19 = ⟨e.base + BitVec.ofNat 64 (8),frame e,[⟨true,cell e 40,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc4,sp4]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp4] <;> rfl
  have p4 := Segment.one (e := e) (i := iSdsp5_19) (s := s4) rfl rfl hs4 eq4 a5
  rw [event4] at p4
  have reg5 : ∀ x, s5.reg x = s4.reg x := by intro x; rw [eq4]; rfl
  have save5 : Saved e s5 := by intro x hx nx; rw [reg5]; exact save4 x hx nx
  have sp5 : s5.reg 2#5 = frame e := by rw [reg5,sp4]
  have pc5 : s5.pc = e.base + BitVec.ofNat 64 (10) := by
    rw [eq4]
    change s4.pc + BitVec.ofNat 64 2 = _
    rw [pc4,pc_step] <;> rfl
  have mem5 : s5.mem = store64Mem s4.mem (cell e 40) (e.cpu.reg 19#5) := by
    rw [eq4]
    change store64Mem s4.mem (s4.reg 2#5 + 40#64) (s4.reg 19#5) = _
    rw [sp4,reg4,reg3,reg2,reg1 _ (by decide) (by decide)] <;> rfl
  have out5 := frameWrite (t := s5) v out4 40 (by decide) _ mem5
  have ld5 := textOf h v out5
  obtain ⟨u6,hs5,b6,a6⟩ := step_sdsp6_20 u5 s5 e.base k l.hi l.lo b5 a5 win al read ld5 pc5
    (by rw [sp5]; exact cellWin v 48 (by decide))
    (by rw [sp5]; exact cellAligned v 48 (by decide) (by decide))
  obtain ⟨s6,eq5⟩ : ∃ x, x = cpuStep s5 iSdsp6_20 := ⟨_,rfl⟩
  rw [← eq5] at a6
  have event5 : mkEvent s5 iSdsp6_20 = ⟨e.base + BitVec.ofNat 64 (10),frame e,[⟨true,cell e 48,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc5,sp5]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp5] <;> rfl
  have p5 := Segment.one (e := e) (i := iSdsp6_20) (s := s5) rfl rfl hs5 eq5 a6
  rw [event5] at p5
  have reg6 : ∀ x, s6.reg x = s5.reg x := by intro x; rw [eq5]; rfl
  have save6 : Saved e s6 := by intro x hx nx; rw [reg6]; exact save5 x hx nx
  have sp6 : s6.reg 2#5 = frame e := by rw [reg6,sp5]
  have pc6 : s6.pc = e.base + BitVec.ofNat 64 (12) := by
    rw [eq5]
    change s5.pc + BitVec.ofNat 64 2 = _
    rw [pc5,pc_step] <;> rfl
  have mem6 : s6.mem = store64Mem s5.mem (cell e 48) (e.cpu.reg 20#5) := by
    rw [eq5]
    change store64Mem s5.mem (s5.reg 2#5 + 48#64) (s5.reg 20#5) = _
    rw [sp5,reg5,reg4,reg3,reg2,reg1 _ (by decide) (by decide)] <;> rfl
  have out6 := frameWrite (t := s6) v out5 48 (by decide) _ mem6
  have ld6 := textOf h v out6
  obtain ⟨u7,hs6,b7,a7⟩ := step_sdsp7_21 u6 s6 e.base k l.hi l.lo b6 a6 win al read ld6 pc6
    (by rw [sp6]; exact cellWin v 56 (by decide))
    (by rw [sp6]; exact cellAligned v 56 (by decide) (by decide))
  obtain ⟨s7,eq6⟩ : ∃ x, x = cpuStep s6 iSdsp7_21 := ⟨_,rfl⟩
  rw [← eq6] at a7
  have event6 : mkEvent s6 iSdsp7_21 = ⟨e.base + BitVec.ofNat 64 (12),frame e,[⟨true,cell e 56,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc6,sp6]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp6] <;> rfl
  have p6 := Segment.one (e := e) (i := iSdsp7_21) (s := s6) rfl rfl hs6 eq6 a7
  rw [event6] at p6
  have reg7 : ∀ x, s7.reg x = s6.reg x := by intro x; rw [eq6]; rfl
  have save7 : Saved e s7 := by intro x hx nx; rw [reg7]; exact save6 x hx nx
  have sp7 : s7.reg 2#5 = frame e := by rw [reg7,sp6]
  have pc7 : s7.pc = e.base + BitVec.ofNat 64 (14) := by
    rw [eq6]
    change s6.pc + BitVec.ofNat 64 2 = _
    rw [pc6,pc_step] <;> rfl
  have mem7 : s7.mem = store64Mem s6.mem (cell e 56) (e.cpu.reg 21#5) := by
    rw [eq6]
    change store64Mem s6.mem (s6.reg 2#5 + 56#64) (s6.reg 21#5) = _
    rw [sp6,reg6,reg5,reg4,reg3,reg2,reg1 _ (by decide) (by decide)] <;> rfl
  have out7 := frameWrite (t := s7) v out6 56 (by decide) _ mem7
  have ld7 := textOf h v out7
  obtain ⟨u8,hs7,b8,a8⟩ := step_sdsp8_22 u7 s7 e.base k l.hi l.lo b7 a7 win al read ld7 pc7
    (by rw [sp7]; exact cellWin v 64 (by decide))
    (by rw [sp7]; exact cellAligned v 64 (by decide) (by decide))
  obtain ⟨s8,eq7⟩ : ∃ x, x = cpuStep s7 iSdsp8_22 := ⟨_,rfl⟩
  rw [← eq7] at a8
  have event7 : mkEvent s7 iSdsp8_22 = ⟨e.base + BitVec.ofNat 64 (14),frame e,[⟨true,cell e 64,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc7,sp7]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp7] <;> rfl
  have p7 := Segment.one (e := e) (i := iSdsp8_22) (s := s7) rfl rfl hs7 eq7 a8
  rw [event7] at p7
  have reg8 : ∀ x, s8.reg x = s7.reg x := by intro x; rw [eq7]; rfl
  have save8 : Saved e s8 := by intro x hx nx; rw [reg8]; exact save7 x hx nx
  have sp8 : s8.reg 2#5 = frame e := by rw [reg8,sp7]
  have pc8 : s8.pc = e.base + BitVec.ofNat 64 (16) := by
    rw [eq7]
    change s7.pc + BitVec.ofNat 64 2 = _
    rw [pc7,pc_step] <;> rfl
  have mem8 : s8.mem = store64Mem s7.mem (cell e 64) (e.cpu.reg 22#5) := by
    rw [eq7]
    change store64Mem s7.mem (s7.reg 2#5 + 64#64) (s7.reg 22#5) = _
    rw [sp7,reg7,reg6,reg5,reg4,reg3,reg2,reg1 _ (by decide) (by decide)] <;> rfl
  have out8 := frameWrite (t := s8) v out7 64 (by decide) _ mem8
  have ld8 := textOf h v out8
  obtain ⟨u9,hs8,b9,a9⟩ := step_sdsp9_23 u8 s8 e.base k l.hi l.lo b8 a8 win al read ld8 pc8
    (by rw [sp8]; exact cellWin v 72 (by decide))
    (by rw [sp8]; exact cellAligned v 72 (by decide) (by decide))
  obtain ⟨s9,eq8⟩ : ∃ x, x = cpuStep s8 iSdsp9_23 := ⟨_,rfl⟩
  rw [← eq8] at a9
  have event8 : mkEvent s8 iSdsp9_23 = ⟨e.base + BitVec.ofNat 64 (16),frame e,[⟨true,cell e 72,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc8,sp8]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp8] <;> rfl
  have p8 := Segment.one (e := e) (i := iSdsp9_23) (s := s8) rfl rfl hs8 eq8 a9
  rw [event8] at p8
  have reg9 : ∀ x, s9.reg x = s8.reg x := by intro x; rw [eq8]; rfl
  have save9 : Saved e s9 := by intro x hx nx; rw [reg9]; exact save8 x hx nx
  have sp9 : s9.reg 2#5 = frame e := by rw [reg9,sp8]
  have pc9 : s9.pc = e.base + BitVec.ofNat 64 (18) := by
    rw [eq8]
    change s8.pc + BitVec.ofNat 64 2 = _
    rw [pc8,pc_step] <;> rfl
  have mem9 : s9.mem = store64Mem s8.mem (cell e 72) (e.cpu.reg 23#5) := by
    rw [eq8]
    change store64Mem s8.mem (s8.reg 2#5 + 72#64) (s8.reg 23#5) = _
    rw [sp8,reg8,reg7,reg6,reg5,reg4,reg3,reg2,reg1 _ (by decide) (by decide)] <;> rfl
  have out9 := frameWrite (t := s9) v out8 72 (by decide) _ mem9
  have ld9 := textOf h v out9
  obtain ⟨u10,hs9,b10,a10⟩ := step_sdsp10_24 u9 s9 e.base k l.hi l.lo b9 a9 win al read ld9 pc9
    (by rw [sp9]; exact cellWin v 80 (by decide))
    (by rw [sp9]; exact cellAligned v 80 (by decide) (by decide))
  obtain ⟨s10,eq9⟩ : ∃ x, x = cpuStep s9 iSdsp10_24 := ⟨_,rfl⟩
  rw [← eq9] at a10
  have event9 : mkEvent s9 iSdsp10_24 = ⟨e.base + BitVec.ofNat 64 (18),frame e,[⟨true,cell e 80,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc9,sp9]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp9] <;> rfl
  have p9 := Segment.one (e := e) (i := iSdsp10_24) (s := s9) rfl rfl hs9 eq9 a10
  rw [event9] at p9
  have reg10 : ∀ x, s10.reg x = s9.reg x := by intro x; rw [eq9]; rfl
  have save10 : Saved e s10 := by intro x hx nx; rw [reg10]; exact save9 x hx nx
  have sp10 : s10.reg 2#5 = frame e := by rw [reg10,sp9]
  have pc10 : s10.pc = e.base + BitVec.ofNat 64 (20) := by
    rw [eq9]
    change s9.pc + BitVec.ofNat 64 2 = _
    rw [pc9,pc_step] <;> rfl
  have mem10 : s10.mem = store64Mem s9.mem (cell e 80) (e.cpu.reg 24#5) := by
    rw [eq9]
    change store64Mem s9.mem (s9.reg 2#5 + 80#64) (s9.reg 24#5) = _
    rw [sp9,reg9,reg8,reg7,reg6,reg5,reg4,reg3,reg2,reg1 _ (by decide) (by decide)] <;> rfl
  have out10 := frameWrite (t := s10) v out9 80 (by decide) _ mem10
  have ld10 := textOf h v out10
  obtain ⟨u11,hs10,b11,a11⟩ := step_sdsp11_25 u10 s10 e.base k l.hi l.lo b10 a10 win al read ld10 pc10
    (by rw [sp10]; exact cellWin v 88 (by decide))
    (by rw [sp10]; exact cellAligned v 88 (by decide) (by decide))
  obtain ⟨s11,eq10⟩ : ∃ x, x = cpuStep s10 iSdsp11_25 := ⟨_,rfl⟩
  rw [← eq10] at a11
  have event10 : mkEvent s10 iSdsp11_25 = ⟨e.base + BitVec.ofNat 64 (20),frame e,[⟨true,cell e 88,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc10,sp10]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp10] <;> rfl
  have p10 := Segment.one (e := e) (i := iSdsp11_25) (s := s10) rfl rfl hs10 eq10 a11
  rw [event10] at p10
  have reg11 : ∀ x, s11.reg x = s10.reg x := by intro x; rw [eq10]; rfl
  have save11 : Saved e s11 := by intro x hx nx; rw [reg11]; exact save10 x hx nx
  have sp11 : s11.reg 2#5 = frame e := by rw [reg11,sp10]
  have pc11 : s11.pc = e.base + BitVec.ofNat 64 (22) := by
    rw [eq10]
    change s10.pc + BitVec.ofNat 64 2 = _
    rw [pc10,pc_step] <;> rfl
  have mem11 : s11.mem = store64Mem s10.mem (cell e 88) (e.cpu.reg 25#5) := by
    rw [eq10]
    change store64Mem s10.mem (s10.reg 2#5 + 88#64) (s10.reg 25#5) = _
    rw [sp10,reg10,reg9,reg8,reg7,reg6,reg5,reg4,reg3,reg2,reg1 _ (by decide) (by decide)] <;> rfl
  have out11 := frameWrite (t := s11) v out10 88 (by decide) _ mem11
  have ld11 := textOf h v out11
  obtain ⟨u12,hs11,b12,a12⟩ := step_sdsp12_26 u11 s11 e.base k l.hi l.lo b11 a11 win al read ld11 pc11
    (by rw [sp11]; exact cellWin v 96 (by decide))
    (by rw [sp11]; exact cellAligned v 96 (by decide) (by decide))
  obtain ⟨s12,eq11⟩ : ∃ x, x = cpuStep s11 iSdsp12_26 := ⟨_,rfl⟩
  rw [← eq11] at a12
  have event11 : mkEvent s11 iSdsp12_26 = ⟨e.base + BitVec.ofNat 64 (22),frame e,[⟨true,cell e 96,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc11,sp11]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp11] <;> rfl
  have p11 := Segment.one (e := e) (i := iSdsp12_26) (s := s11) rfl rfl hs11 eq11 a12
  rw [event11] at p11
  have reg12 : ∀ x, s12.reg x = s11.reg x := by intro x; rw [eq11]; rfl
  have save12 : Saved e s12 := by intro x hx nx; rw [reg12]; exact save11 x hx nx
  have sp12 : s12.reg 2#5 = frame e := by rw [reg12,sp11]
  have pc12 : s12.pc = e.base + BitVec.ofNat 64 (24) := by
    rw [eq11]
    change s11.pc + BitVec.ofNat 64 2 = _
    rw [pc11,pc_step] <;> rfl
  have mem12 : s12.mem = store64Mem s11.mem (cell e 96) (e.cpu.reg 26#5) := by
    rw [eq11]
    change store64Mem s11.mem (s11.reg 2#5 + 96#64) (s11.reg 26#5) = _
    rw [sp11,reg11,reg10,reg9,reg8,reg7,reg6,reg5,reg4,reg3,reg2,reg1 _ (by decide) (by decide)] <;> rfl
  have out12 := frameWrite (t := s12) v out11 96 (by decide) _ mem12
  have ld12 := textOf h v out12
  obtain ⟨u13,hs12,b13,a13⟩ := step_cmv9_12 u12 s12 e.base k l.hi l.lo b12 a12 win al read ld12 pc12
  obtain ⟨s13,eq12⟩ : ∃ x, x = cpuStep s12 iCmv9_12 := ⟨_,rfl⟩
  rw [← eq12] at a13
  have event12 : mkEvent s12 iCmv9_12 = ⟨e.base + BitVec.ofNat 64 (24),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc12,sp12]
    rfl
  have p12 := Segment.one (e := e) (i := iCmv9_12) (s := s12) rfl rfl hs12 eq12 a13
  rw [event12] at p12
  have reg13 : ∀ x, x ≠ 0#5 → x ≠ 9#5 → s13.reg x = s12.reg x := by
    intro x nz ne
    rw [eq12]
    exact cpuPut_reg_ne (cpuAdvance s12 2) nz ne (s12.reg 12#5)
  have val13 : s13.reg 9#5 = s12.reg 12#5 := by
    rw [eq12]
    exact cpuPut_reg_eq (cpuAdvance s12 2) (r := 9#5) (by decide) (s12.reg 12#5)
  have sp13 : s13.reg 2#5 = frame e := by rw [reg13 _ (by decide) (by decide),sp12]
  have mem13 : s13.mem = s12.mem := by rw [eq12]; rfl
  have pc13 : s13.pc = e.base + BitVec.ofNat 64 (26) := by
    rw [eq12]
    change s12.pc + BitVec.ofNat 64 2 = _
    rw [pc12,pc_step] <;> rfl
  have ld13 : Loaded k e l s13 := by unfold Loaded at *; rw [mem13]; exact ld12
  obtain ⟨u14,hs13,b14,a14⟩ := step_cmv12_2 u13 s13 e.base k l.hi l.lo b13 a13 win al read ld13 pc13
  obtain ⟨s14,eq13⟩ : ∃ x, x = cpuStep s13 iCmv12_2 := ⟨_,rfl⟩
  rw [← eq13] at a14
  have event13 : mkEvent s13 iCmv12_2 = ⟨e.base + BitVec.ofNat 64 (26),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc13,sp13]
    rfl
  have p13 := Segment.one (e := e) (i := iCmv12_2) (s := s13) rfl rfl hs13 eq13 a14
  rw [event13] at p13
  have reg14 : ∀ x, x ≠ 0#5 → x ≠ 12#5 → s14.reg x = s13.reg x := by
    intro x nz ne
    rw [eq13]
    exact cpuPut_reg_ne (cpuAdvance s13 2) nz ne (s13.reg 2#5)
  have val14 : s14.reg 12#5 = s13.reg 2#5 := by
    rw [eq13]
    exact cpuPut_reg_eq (cpuAdvance s13 2) (r := 12#5) (by decide) (s13.reg 2#5)
  have sp14 : s14.reg 2#5 = frame e := by rw [reg14 _ (by decide) (by decide),sp13]
  have mem14 : s14.mem = s13.mem := by rw [eq13]; rfl
  have pc14 : s14.pc = e.base + BitVec.ofNat 64 (28) := by
    rw [eq13]
    change s13.pc + BitVec.ofNat 64 2 = _
    rw [pc13,pc_step] <;> rfl
  have ld14 : Loaded k e l s14 := by unfold Loaded at *; rw [mem14]; exact ld13
  obtain ⟨u15,hs14,b15,a15⟩ := step_auipc u14 s14 e.base k l.hi l.lo b14 a14 win al read ld14 pc14
  obtain ⟨s15,eq14⟩ : ∃ x, x = cpuStep s14 (iAuipc l.hi) := ⟨_,rfl⟩
  rw [← eq14] at a15
  have event14 : mkEvent s14 (iAuipc l.hi) = ⟨e.base + BitVec.ofNat 64 (28),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc14,sp14]
    rfl
  have p14 := Segment.one (e := e) (i := (iAuipc l.hi)) (s := s14) rfl rfl hs14 eq14 a15
  rw [event14] at p14
  have reg15 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s15.reg x = s14.reg x := by
    intro x nz ne
    rw [eq14]
    exact cpuPut_reg_ne (cpuAdvance s14 4) nz ne (s14.pc + (l.hi +++ 0#12).signExtend 64)
  have val15 : s15.reg 1#5 = s14.pc + (l.hi +++ 0#12).signExtend 64 := by
    rw [eq14]
    exact cpuPut_reg_eq (cpuAdvance s14 4) (r := 1#5) (by decide) (s14.pc + (l.hi +++ 0#12).signExtend 64)
  have sp15 : s15.reg 2#5 = frame e := by rw [reg15 _ (by decide) (by decide),sp14]
  have mem15 : s15.mem = s14.mem := by rw [eq14]; rfl
  have pc15 : s15.pc = e.base + BitVec.ofNat 64 (32) := by
    rw [eq14]
    change s14.pc + BitVec.ofNat 64 4 = _
    rw [pc14,pc_step] <;> rfl
  have ld15 : Loaded k e l s15 := by unfold Loaded at *; rw [mem15]; exact ld14

  have target : s15.reg 1#5 + l.lo.signExtend 64 = l.callee := by
    rw [val15,pc14,signExtend_auipc_shift]; exact h.reachable
  have even : (s15.reg 1#5 + l.lo.signExtend 64).toNat % 2 = 0 := by
    rw [target]; have := h.aligned; omega
  obtain ⟨u16,hs15,b16,a16⟩ := step_jalr u15 s15 e.base k l.hi l.lo b15 a15 win al read ld15 pc15 even
  obtain ⟨s16,eq15⟩ : ∃ x, x = cpuStep s15 (iJalr l.lo) := ⟨_,rfl⟩
  rw [← eq15] at a16
  have event15 : mkEvent s15 (iJalr l.lo) = ⟨e.base + BitVec.ofNat 64 (32),frame e,[],(some l.callee)⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc15,sp15]
    change Event.mk _ _ [] (some (Sail.BitVec.update (s15.reg 1#5 + l.lo.signExtend 64) 0 0#1)) = _
    rw [sail_update_even _ even,target]
  have reg16 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s16.reg x = s15.reg x := by
    intro x nz ne
    rw [eq15]
    exact cpuPut_reg_ne s15 nz ne ((cpuAdvance s15 4).pc)
  have val16 : s16.reg 1#5 = (cpuAdvance s15 4).pc := by
    rw [eq15]
    exact cpuPut_reg_eq s15 (r := 1#5) (by decide) ((cpuAdvance s15 4).pc)
  have sp16 : s16.reg 2#5 = frame e := by rw [reg16 _ (by decide) (by decide),sp15]
  have mem16 : s16.mem = s15.mem := by rw [eq15]; rfl

  refine ⟨u16,s16,b16,a16,?_,sp16,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [eq15]
    change Sail.BitVec.update (s15.reg 1#5 + l.lo.signExtend 64) 0 0#1 = _
    rw [sail_update_even _ even,target]

  · intro r hr n2 n9
    have ok : BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 1#5 ∧
        BitVec.ofNat 5 r ≠ 12#5 ∧ BitVec.ofNat 5 r ≠ 9#5 := by
      simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
      refine ⟨?_,?_,?_,?_⟩ <;> intro bad <;> have := congrArg BitVec.toNat bad <;>
        simp only [BitVec.toNat_ofNat] at this <;> omega
    rw [reg16 _ ok.1 ok.2.1,reg15 _ ok.1 ok.2.1,reg14 _ ok.1 ok.2.2.1,reg13 _ ok.1 ok.2.2.2,save12 _ hr n2]
  · rw [val16]; change s15.pc + 4#64 = _; rw [pc15,BitVec.add_assoc] <;> rfl
  · rw [reg16 _ (by decide) (by decide),reg15 _ (by decide) (by decide),reg14 _ (by decide) (by decide),reg13 _ (by decide) (by decide),reg12,reg11,reg10,reg9,reg8,reg7,reg6,reg5,reg4,reg3,reg2,reg1 _ (by decide) (by decide),state]
  · rw [reg16 _ (by decide) (by decide),reg15 _ (by decide) (by decide),reg14 _ (by decide) (by decide),reg13 _ (by decide) (by decide),reg12,reg11,reg10,reg9,reg8,reg7,reg6,reg5,reg4,reg3,reg2,reg1 _ (by decide) (by decide),scr]
  · rw [reg16 _ (by decide) (by decide),reg15 _ (by decide) (by decide),val14,sp13,addrNat]
  · intro p np; rw [mem16,mem15,mem14,mem13]; exact out12 p np
  · rw [reg16 _ (by decide) (by decide),reg15 _ (by decide) (by decide),reg14 _ (by decide) (by decide),val13,reg12,reg11,reg10,reg9,reg8,reg7,reg6,reg5,reg4,reg3,reg2,reg1 _ (by decide) (by decide),dst]
  · constructor
    · rw [mem16,
        mem15,
        mem14,
        mem13,
        mem12,
        otherRead v _ 96 16 (by decide) (by decide) (by decide),
        mem11,
        otherRead v _ 88 16 (by decide) (by decide) (by decide),
        mem10,
        otherRead v _ 80 16 (by decide) (by decide) (by decide),
        mem9,
        otherRead v _ 72 16 (by decide) (by decide) (by decide),
        mem8,
        otherRead v _ 64 16 (by decide) (by decide) (by decide),
        mem7,
        otherRead v _ 56 16 (by decide) (by decide) (by decide),
        mem6,
        otherRead v _ 48 16 (by decide) (by decide) (by decide),
        mem5,
        otherRead v _ 40 16 (by decide) (by decide) (by decide),
        mem4,
        otherRead v _ 32 16 (by decide) (by decide) (by decide),
        mem3,
        otherRead v _ 24 16 (by decide) (by decide) (by decide),
        mem2,
        selfRead v _ 16 (by decide)]
    · rw [mem16,
        mem15,
        mem14,
        mem13,
        mem12,
        otherRead v _ 96 24 (by decide) (by decide) (by decide),
        mem11,
        otherRead v _ 88 24 (by decide) (by decide) (by decide),
        mem10,
        otherRead v _ 80 24 (by decide) (by decide) (by decide),
        mem9,
        otherRead v _ 72 24 (by decide) (by decide) (by decide),
        mem8,
        otherRead v _ 64 24 (by decide) (by decide) (by decide),
        mem7,
        otherRead v _ 56 24 (by decide) (by decide) (by decide),
        mem6,
        otherRead v _ 48 24 (by decide) (by decide) (by decide),
        mem5,
        otherRead v _ 40 24 (by decide) (by decide) (by decide),
        mem4,
        otherRead v _ 32 24 (by decide) (by decide) (by decide),
        mem3,
        selfRead v _ 24 (by decide)]
    · rw [mem16,
        mem15,
        mem14,
        mem13,
        mem12,
        otherRead v _ 96 32 (by decide) (by decide) (by decide),
        mem11,
        otherRead v _ 88 32 (by decide) (by decide) (by decide),
        mem10,
        otherRead v _ 80 32 (by decide) (by decide) (by decide),
        mem9,
        otherRead v _ 72 32 (by decide) (by decide) (by decide),
        mem8,
        otherRead v _ 64 32 (by decide) (by decide) (by decide),
        mem7,
        otherRead v _ 56 32 (by decide) (by decide) (by decide),
        mem6,
        otherRead v _ 48 32 (by decide) (by decide) (by decide),
        mem5,
        otherRead v _ 40 32 (by decide) (by decide) (by decide),
        mem4,
        selfRead v _ 32 (by decide)]
    · rw [mem16,
        mem15,
        mem14,
        mem13,
        mem12,
        otherRead v _ 96 40 (by decide) (by decide) (by decide),
        mem11,
        otherRead v _ 88 40 (by decide) (by decide) (by decide),
        mem10,
        otherRead v _ 80 40 (by decide) (by decide) (by decide),
        mem9,
        otherRead v _ 72 40 (by decide) (by decide) (by decide),
        mem8,
        otherRead v _ 64 40 (by decide) (by decide) (by decide),
        mem7,
        otherRead v _ 56 40 (by decide) (by decide) (by decide),
        mem6,
        otherRead v _ 48 40 (by decide) (by decide) (by decide),
        mem5,
        selfRead v _ 40 (by decide)]
    · rw [mem16,
        mem15,
        mem14,
        mem13,
        mem12,
        otherRead v _ 96 48 (by decide) (by decide) (by decide),
        mem11,
        otherRead v _ 88 48 (by decide) (by decide) (by decide),
        mem10,
        otherRead v _ 80 48 (by decide) (by decide) (by decide),
        mem9,
        otherRead v _ 72 48 (by decide) (by decide) (by decide),
        mem8,
        otherRead v _ 64 48 (by decide) (by decide) (by decide),
        mem7,
        otherRead v _ 56 48 (by decide) (by decide) (by decide),
        mem6,
        selfRead v _ 48 (by decide)]
    · rw [mem16,
        mem15,
        mem14,
        mem13,
        mem12,
        otherRead v _ 96 56 (by decide) (by decide) (by decide),
        mem11,
        otherRead v _ 88 56 (by decide) (by decide) (by decide),
        mem10,
        otherRead v _ 80 56 (by decide) (by decide) (by decide),
        mem9,
        otherRead v _ 72 56 (by decide) (by decide) (by decide),
        mem8,
        otherRead v _ 64 56 (by decide) (by decide) (by decide),
        mem7,
        selfRead v _ 56 (by decide)]
    · rw [mem16,
        mem15,
        mem14,
        mem13,
        mem12,
        otherRead v _ 96 64 (by decide) (by decide) (by decide),
        mem11,
        otherRead v _ 88 64 (by decide) (by decide) (by decide),
        mem10,
        otherRead v _ 80 64 (by decide) (by decide) (by decide),
        mem9,
        otherRead v _ 72 64 (by decide) (by decide) (by decide),
        mem8,
        selfRead v _ 64 (by decide)]
    · rw [mem16,
        mem15,
        mem14,
        mem13,
        mem12,
        otherRead v _ 96 72 (by decide) (by decide) (by decide),
        mem11,
        otherRead v _ 88 72 (by decide) (by decide) (by decide),
        mem10,
        otherRead v _ 80 72 (by decide) (by decide) (by decide),
        mem9,
        selfRead v _ 72 (by decide)]
    · rw [mem16,
        mem15,
        mem14,
        mem13,
        mem12,
        otherRead v _ 96 80 (by decide) (by decide) (by decide),
        mem11,
        otherRead v _ 88 80 (by decide) (by decide) (by decide),
        mem10,
        selfRead v _ 80 (by decide)]
    · rw [mem16,
        mem15,
        mem14,
        mem13,
        mem12,
        otherRead v _ 96 88 (by decide) (by decide) (by decide),
        mem11,
        selfRead v _ 88 (by decide)]
    · rw [mem16,
        mem15,
        mem14,
        mem13,
        mem12,
        selfRead v _ 96 (by decide)]
  · intro w t xs rest
    have call : SailDWalk e.canRead 0 u15 s15 w t (mkEvent s15 (iJalr l.lo) :: xs) :=
      .call rfl hs15 eq15 a16 rest
    rw [event15] at call
    exact ((((((((((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7).join p8).join p9).join p10).join p11).join p12).join p13).join p14) call

end Lantern.Proofs.RISCV64.BuilderPaymentQuorum
