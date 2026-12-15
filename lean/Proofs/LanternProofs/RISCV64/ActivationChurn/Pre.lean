import LanternProofs.RISCV64.ActivationChurn.Frame
import LanternProofs.RISCV64.ActivationChurn.Compressed
import LanternProofs.RISCV64.ActivationChurn.Transfers

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.ActivationChurn

open Lantern.Proofs.RISCV64.BalanceChurn (SailDWalk cpuPut_reg_eq cpuPut_reg_ne cpuStep iAddi16spSub iAuipc iJalr iSdsp0_11 iSdsp1_13 iSdsp4_1 mkEvent pc_step sail_update_even signExtend_auipc_shift)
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


def firstTrace (k : Kind) (e : Env) (l : Site) : List Event :=
  match k with
  | .balance =>
    [⟨e.base + 0#64,sp e,[],none⟩,
   ⟨e.base + 2#64,frame e,[⟨true,cell e 32,8⟩],none⟩,
   ⟨e.base + 4#64,frame e,[⟨true,cell e 0,8⟩],none⟩,
   ⟨e.base + 6#64,frame e,[⟨true,cell e 8,8⟩],none⟩,
   ⟨e.base + 8#64,frame e,[⟨true,cell e 16,8⟩],none⟩,
   ⟨e.base + 10#64,frame e,[],none⟩,
   ⟨e.base + 12#64,frame e,[],none⟩,
   ⟨e.base + 16#64,frame e,[],some l.target⟩]

  | .exit =>
    [⟨e.base + 0#64,sp e,[],none⟩,
   ⟨e.base + 2#64,frame e,[⟨true,cell e 32,8⟩],none⟩,
   ⟨e.base + 4#64,frame e,[⟨true,cell e 0,8⟩],none⟩,
   ⟨e.base + 6#64,frame e,[⟨true,cell e 8,8⟩],none⟩,
   ⟨e.base + 8#64,frame e,[],none⟩,
   ⟨e.base + 10#64,frame e,[],none⟩,
   ⟨e.base + 14#64,frame e,[],some l.target⟩]

structure Pre (k : Kind) (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = l.target
  stack : s.reg 2#5 = frame e
  saved : Saved e s
  ra : s.reg 1#5 = e.base + BitVec.ofNat 64 (body k + 8)
  state : s.reg 10#5 = addr a.state
  config : s.reg 11#5 = addr a.config
  scratch : s.reg 12#5 = addr a.scratch
  dest : s.reg 13#5 = addr (tmp k e)
  outside : Outside e s
  cfg : read64Mem s.mem (cell e (bias k)) = addr a.config
  out : read64Mem s.mem (cell e (bias k + 8)) = addr a.out
  caller : read64Mem s.mem (cell e 32) = e.cpu.reg 1#5
  lift : ∀ {w t xs}, SailDWalk e.canRead 1 u s w t xs →
    SailDWalk e.canRead 0 e.sail e.cpu w t (firstTrace k e l ++ xs)

set_option maxHeartbeats 900000 in
theorem beginBalance (h : Layout .balance e a l) (v : Valid .balance e m a) : ∃ u s, Pre .balance e a l u s := by
  obtain ⟨win,al,code⟩ := placed h v
  have read := imageReads h v

  let s0 := e.cpu
  let u0 := e.sail
  have b0 : ScalarBoard u0 := h.board ▸ v.board
  have a0 : StateAgrees e.canRead u0 s0 := h.view ▸ v.view
  have ld0 : Loaded .balance e l s0 := code
  have pc0 : s0.pc = e.base + 0#64 := by have q := v.pc; rw [h.entry] at q; exact q
  have sp0 : s0.reg 2#5 = sp e := rfl
  have save0 : Saved e s0 := fun _ _ _ => rfl
  have state : s0.reg 10#5 = addr a.state := v.argRegs 0 (by simp [argsList,Lantern.Reference.BalanceChurn.argsList])
  have cfg : s0.reg 11#5 = addr a.config := v.argRegs 1 (by simp [argsList,Lantern.Reference.BalanceChurn.argsList])
  have scr : s0.reg 12#5 = addr a.scratch := v.argRegs 2 (by simp [argsList,Lantern.Reference.BalanceChurn.argsList])
  have dst : s0.reg 13#5 = addr a.out := v.argRegs 3 (by simp [argsList,Lantern.Reference.BalanceChurn.argsList])
  obtain ⟨u1,hs0,b1,a1⟩ := step_addi16sp_sub u0 s0 e.base .balance l.hi l.lo b0 a0 win al read ld0 pc0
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
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (s0.reg 2#5 + 0xffffffffffffffd0#64)
  have save1 := regKept (r := 2#5) (by decide) save0 reg1
  have val1 : s1.reg 2#5 = s0.reg 2#5 + 0xffffffffffffffd0#64 := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 2#5) (by decide) (s0.reg 2#5 + 0xffffffffffffffd0#64)
  have mem1 : s1.mem = s0.mem := by rw [eq0]; rfl
  have pc1 : s1.pc = e.base + BitVec.ofNat 64 (2) := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 2 = _
    rw [pc0,pc_step] <;> rfl

  have sp1 : s1.reg 2#5 = frame e := by rw [val1,sp0]; unfold frame; bv_omega
  have out1 : Outside e s1 := by intro p _; rw [mem1]
  have ld1 := textOf h v out1
  obtain ⟨u2,hs1,b2,a2⟩ := step_sdsp4_1 u1 s1 e.base .balance l.hi l.lo b1 a1 win al read ld1 pc1
    (by rw [sp1]; exact cellWin v 32 (by decide))
    (by rw [sp1]; exact cellAligned v 32 (by decide) (by decide))
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 iSdsp4_1 := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 iSdsp4_1 = ⟨e.base + BitVec.ofNat 64 (2),frame e,[⟨true,cell e 32,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc1,sp1]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp1] <;> rfl
  have p1 := Segment.one (e := e) (i := iSdsp4_1) (s := s1) rfl rfl hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, s2.reg x = s1.reg x := by intro x; rw [eq1]; rfl
  have save2 : Saved e s2 := by intro x hx nx; rw [reg2]; exact save1 x hx nx
  have sp2 : s2.reg 2#5 = frame e := by rw [reg2,sp1]
  have pc2 : s2.pc = e.base + BitVec.ofNat 64 (4) := by
    rw [eq1]
    change s1.pc + BitVec.ofNat 64 2 = _
    rw [pc1,pc_step] <;> rfl
  have mem2 : s2.mem = store64Mem s1.mem (cell e 32) (e.cpu.reg 1#5) := by
    rw [eq1]
    change store64Mem s1.mem (s1.reg 2#5 + 32#64) (s1.reg 1#5) = _
    rw [sp1,reg1 _ (by decide) (by decide)] <;> rfl
  have out2 := frameWrite (t := s2) v out1 32 (by decide) _ mem2
  have ld2 := textOf h v out2
  obtain ⟨u3,hs2,b3,a3⟩ := step_sdsp0_10 u2 s2 e.base l.hi l.lo b2 a2 win al read ld2 pc2
    (by rw [sp2]; simpa [cell] using cellWin v 0 (by decide))
    (by rw [sp2]; simpa [cell] using cellAligned v 0 (by decide) (by decide))
  obtain ⟨s3,eq2⟩ : ∃ x, x = cpuStep s2 iSdsp0_10 := ⟨_,rfl⟩
  rw [← eq2] at a3
  have event2 : mkEvent s2 iSdsp0_10 = ⟨e.base + BitVec.ofNat 64 (4),frame e,[⟨true,cell e 0,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc2,sp2]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp2] <;> rfl
  have p2 := Segment.one (e := e) (i := iSdsp0_10) (s := s2) rfl rfl hs2 eq2 a3
  rw [event2] at p2
  have reg3 : ∀ x, s3.reg x = s2.reg x := by intro x; rw [eq2]; rfl
  have save3 : Saved e s3 := by intro x hx nx; rw [reg3]; exact save2 x hx nx
  have sp3 : s3.reg 2#5 = frame e := by rw [reg3,sp2]
  have pc3 : s3.pc = e.base + BitVec.ofNat 64 (6) := by
    rw [eq2]
    change s2.pc + BitVec.ofNat 64 2 = _
    rw [pc2,pc_step] <;> rfl
  have mem3 : s3.mem = store64Mem s2.mem (cell e 0) (addr a.state) := by
    rw [eq2]
    change store64Mem s2.mem (s2.reg 2#5 + 0#64) (s2.reg 10#5) = _
    rw [sp2,reg2,reg1 _ (by decide) (by decide),state] <;> rfl
  have out3 := frameWrite (t := s3) v out2 0 (by decide) _ mem3
  have ld3 := textOf h v out3
  obtain ⟨u4,hs3,b4,a4⟩ := step_sdsp1_11 u3 s3 e.base l.hi l.lo b3 a3 win al read ld3 pc3
    (by rw [sp3]; exact cellWin v 8 (by decide))
    (by rw [sp3]; exact cellAligned v 8 (by decide) (by decide))
  obtain ⟨s4,eq3⟩ : ∃ x, x = cpuStep s3 iSdsp1_11 := ⟨_,rfl⟩
  rw [← eq3] at a4
  have event3 : mkEvent s3 iSdsp1_11 = ⟨e.base + BitVec.ofNat 64 (6),frame e,[⟨true,cell e 8,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc3,sp3]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp3] <;> rfl
  have p3 := Segment.one (e := e) (i := iSdsp1_11) (s := s3) rfl rfl hs3 eq3 a4
  rw [event3] at p3
  have reg4 : ∀ x, s4.reg x = s3.reg x := by intro x; rw [eq3]; rfl
  have save4 : Saved e s4 := by intro x hx nx; rw [reg4]; exact save3 x hx nx
  have sp4 : s4.reg 2#5 = frame e := by rw [reg4,sp3]
  have pc4 : s4.pc = e.base + BitVec.ofNat 64 (8) := by
    rw [eq3]
    change s3.pc + BitVec.ofNat 64 2 = _
    rw [pc3,pc_step] <;> rfl
  have mem4 : s4.mem = store64Mem s3.mem (cell e 8) (addr a.config) := by
    rw [eq3]
    change store64Mem s3.mem (s3.reg 2#5 + 8#64) (s3.reg 11#5) = _
    rw [sp3,reg3,reg2,reg1 _ (by decide) (by decide),cfg] <;> rfl
  have out4 := frameWrite (t := s4) v out3 8 (by decide) _ mem4
  have ld4 := textOf h v out4
  obtain ⟨u5,hs4,b5,a5⟩ := step_sdsp2_13 u4 s4 e.base l.hi l.lo b4 a4 win al read ld4 pc4
    (by rw [sp4]; exact cellWin v 16 (by decide))
    (by rw [sp4]; exact cellAligned v 16 (by decide) (by decide))
  obtain ⟨s5,eq4⟩ : ∃ x, x = cpuStep s4 iSdsp2_13 := ⟨_,rfl⟩
  rw [← eq4] at a5
  have event4 : mkEvent s4 iSdsp2_13 = ⟨e.base + BitVec.ofNat 64 (8),frame e,[⟨true,cell e 16,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc4,sp4]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp4] <;> rfl
  have p4 := Segment.one (e := e) (i := iSdsp2_13) (s := s4) rfl rfl hs4 eq4 a5
  rw [event4] at p4
  have reg5 : ∀ x, s5.reg x = s4.reg x := by intro x; rw [eq4]; rfl
  have save5 : Saved e s5 := by intro x hx nx; rw [reg5]; exact save4 x hx nx
  have sp5 : s5.reg 2#5 = frame e := by rw [reg5,sp4]
  have pc5 : s5.pc = e.base + BitVec.ofNat 64 (10) := by
    rw [eq4]
    change s4.pc + BitVec.ofNat 64 2 = _
    rw [pc4,pc_step] <;> rfl
  have mem5 : s5.mem = store64Mem s4.mem (cell e 16) (addr a.out) := by
    rw [eq4]
    change store64Mem s4.mem (s4.reg 2#5 + 16#64) (s4.reg 13#5) = _
    rw [sp4,reg4,reg3,reg2,reg1 _ (by decide) (by decide),dst] <;> rfl
  have out5 := frameWrite (t := s5) v out4 16 (by decide) _ mem5
  have ld5 := textOf h v out5
  obtain ⟨u6,hs5,b6,a6⟩ := step_addi4spn13_6 u5 s5 e.base l.hi l.lo b5 a5 win al read ld5 pc5
  obtain ⟨s6,eq5⟩ : ∃ x, x = cpuStep s5 iAddi4spn13_6 := ⟨_,rfl⟩
  rw [← eq5] at a6
  have event5 : mkEvent s5 iAddi4spn13_6 = ⟨e.base + BitVec.ofNat 64 (10),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc5,sp5]
    rfl
  have p5 := Segment.one (e := e) (i := iAddi4spn13_6) (s := s5) rfl rfl hs5 eq5 a6
  rw [event5] at p5
  have reg6 : ∀ x, x ≠ 0#5 → x ≠ 13#5 → s6.reg x = s5.reg x := by
    intro x nz ne
    rw [eq5]
    exact cpuPut_reg_ne (cpuAdvance s5 2) nz ne (s5.reg 2#5 + 24#64)
  have save6 := regKept (r := 13#5) (by decide) save5 reg6
  have val6 : s6.reg 13#5 = s5.reg 2#5 + 24#64 := by
    rw [eq5]
    exact cpuPut_reg_eq (cpuAdvance s5 2) (r := 13#5) (by decide) (s5.reg 2#5 + 24#64)
  have sp6 : s6.reg 2#5 = frame e := by rw [reg6 _ (by decide) (by decide),sp5]
  have mem6 : s6.mem = s5.mem := by rw [eq5]; rfl
  have pc6 : s6.pc = e.base + BitVec.ofNat 64 (12) := by
    rw [eq5]
    change s5.pc + BitVec.ofNat 64 2 = _
    rw [pc5,pc_step] <;> rfl
  have ld6 : Loaded .balance e l s6 := by unfold Loaded at *; rw [mem6]; exact ld5
  obtain ⟨u7,hs6,b7,a7⟩ := step_auipc u6 s6 e.base .balance l.hi l.lo b6 a6 win al read ld6 pc6
  obtain ⟨s7,eq6⟩ : ∃ x, x = cpuStep s6 (iAuipc l.hi) := ⟨_,rfl⟩
  rw [← eq6] at a7
  have event6 : mkEvent s6 (iAuipc l.hi) = ⟨e.base + BitVec.ofNat 64 (12),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc6,sp6]
    rfl
  have p6 := Segment.one (e := e) (i := (iAuipc l.hi)) (s := s6) rfl rfl hs6 eq6 a7
  rw [event6] at p6
  have reg7 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s7.reg x = s6.reg x := by
    intro x nz ne
    rw [eq6]
    exact cpuPut_reg_ne (cpuAdvance s6 4) nz ne (s6.pc + (l.hi +++ 0#12).signExtend 64)
  have save7 := regKept (r := 1#5) (by decide) save6 reg7
  have val7 : s7.reg 1#5 = s6.pc + (l.hi +++ 0#12).signExtend 64 := by
    rw [eq6]
    exact cpuPut_reg_eq (cpuAdvance s6 4) (r := 1#5) (by decide) (s6.pc + (l.hi +++ 0#12).signExtend 64)
  have sp7 : s7.reg 2#5 = frame e := by rw [reg7 _ (by decide) (by decide),sp6]
  have mem7 : s7.mem = s6.mem := by rw [eq6]; rfl
  have pc7 : s7.pc = e.base + BitVec.ofNat 64 (16) := by
    rw [eq6]
    change s6.pc + BitVec.ofNat 64 4 = _
    rw [pc6,pc_step] <;> rfl
  have ld7 : Loaded .balance e l s7 := by unfold Loaded at *; rw [mem7]; exact ld6

  have target : s7.reg 1#5 + l.lo.signExtend 64 = l.target := by
    rw [val7,pc6,signExtend_auipc_shift]; exact h.reachable
  have even : (s7.reg 1#5 + l.lo.signExtend 64).toNat % 2 = 0 := by
    rw [target]; have := h.aligned; omega
  obtain ⟨u8,hs7,b8,a8⟩ := step_jalr u7 s7 e.base .balance l.hi l.lo b7 a7 win al read ld7 pc7 even
  obtain ⟨s8,eq7⟩ : ∃ x, x = cpuStep s7 (iJalr l.lo) := ⟨_,rfl⟩
  rw [← eq7] at a8
  have event7 : mkEvent s7 (iJalr l.lo) = ⟨e.base + BitVec.ofNat 64 (16),frame e,[],(some l.target)⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc7,sp7]
    change Event.mk _ _ [] (some (Sail.BitVec.update (s7.reg 1#5 + l.lo.signExtend 64) 0 0#1)) = _
    rw [sail_update_even _ even,target]
  have reg8 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s8.reg x = s7.reg x := by
    intro x nz ne
    rw [eq7]
    exact cpuPut_reg_ne s7 nz ne ((cpuAdvance s7 4).pc)
  have save8 := regKept (r := 1#5) (by decide) save7 reg8
  have val8 : s8.reg 1#5 = (cpuAdvance s7 4).pc := by
    rw [eq7]
    exact cpuPut_reg_eq s7 (r := 1#5) (by decide) ((cpuAdvance s7 4).pc)
  have sp8 : s8.reg 2#5 = frame e := by rw [reg8 _ (by decide) (by decide),sp7]
  have mem8 : s8.mem = s7.mem := by rw [eq7]; rfl

  refine ⟨u8,s8,b8,a8,?_,sp8,save8,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [eq7]
    change Sail.BitVec.update (s7.reg 1#5 + l.lo.signExtend 64) 0 0#1 = _
    rw [sail_update_even _ even,target]
  · rw [val8]; change s7.pc + 4#64 = _; rw [pc7,BitVec.add_assoc] <;> rfl
  · rw [reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5,reg4,reg3,reg2,reg1 _ (by decide) (by decide),state]
  · rw [reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5,reg4,reg3,reg2,reg1 _ (by decide) (by decide),cfg]
  · rw [reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5,reg4,reg3,reg2,reg1 _ (by decide) (by decide),scr]
  · rw [reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),val6,sp5,addrNat]; rfl

  · intro p np; rw [mem8,mem7,mem6]; exact out5 p np
  · change read64Mem s8.mem (cell e 8) = _
    rw [mem8,mem7,mem6,mem5,otherRead v _ 16 8 (by decide) (by decide) (by decide),
      mem4,selfRead v _ 8 (by decide)]
  · change read64Mem s8.mem (cell e 16) = _
    rw [mem8,mem7,mem6,mem5,selfRead v _ 16 (by decide)]
  · rw [mem8,mem7,mem6,mem5,otherRead v _ 16 32 (by decide) (by decide) (by decide),
      mem4,otherRead v _ 8 32 (by decide) (by decide) (by decide),
      mem3,otherRead v _ 0 32 (by decide) (by decide) (by decide),
      mem2,selfRead v _ 32 (by decide)]
  · intro w t xs rest
    have call : SailDWalk e.canRead 0 u7 s7 w t (mkEvent s7 (iJalr l.lo) :: xs) :=
      .call rfl hs7 eq7 a8 rest
    rw [event7] at call
    exact ((((((p0.join p1).join p2).join p3).join p4).join p5).join p6) call

set_option maxHeartbeats 900000 in
theorem beginExit (h : Layout .exit e a l) (v : Valid .exit e m a) : ∃ u s, Pre .exit e a l u s := by
  obtain ⟨win,al,code⟩ := placed h v
  have read := imageReads h v

  let s0 := e.cpu
  let u0 := e.sail
  have b0 : ScalarBoard u0 := h.board ▸ v.board
  have a0 : StateAgrees e.canRead u0 s0 := h.view ▸ v.view
  have ld0 : Loaded .exit e l s0 := code
  have pc0 : s0.pc = e.base + 0#64 := by have q := v.pc; rw [h.entry] at q; exact q
  have sp0 : s0.reg 2#5 = sp e := rfl
  have save0 : Saved e s0 := fun _ _ _ => rfl
  have state : s0.reg 10#5 = addr a.state := v.argRegs 0 (by simp [argsList,Lantern.Reference.BalanceChurn.argsList])
  have cfg : s0.reg 11#5 = addr a.config := v.argRegs 1 (by simp [argsList,Lantern.Reference.BalanceChurn.argsList])
  have scr : s0.reg 12#5 = addr a.scratch := v.argRegs 2 (by simp [argsList,Lantern.Reference.BalanceChurn.argsList])
  have dst : s0.reg 13#5 = addr a.out := v.argRegs 3 (by simp [argsList,Lantern.Reference.BalanceChurn.argsList])
  obtain ⟨u1,hs0,b1,a1⟩ := step_addi16sp_sub u0 s0 e.base .exit l.hi l.lo b0 a0 win al read ld0 pc0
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
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (s0.reg 2#5 + 0xffffffffffffffd0#64)
  have save1 := regKept (r := 2#5) (by decide) save0 reg1
  have val1 : s1.reg 2#5 = s0.reg 2#5 + 0xffffffffffffffd0#64 := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 2#5) (by decide) (s0.reg 2#5 + 0xffffffffffffffd0#64)
  have mem1 : s1.mem = s0.mem := by rw [eq0]; rfl
  have pc1 : s1.pc = e.base + BitVec.ofNat 64 (2) := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 2 = _
    rw [pc0,pc_step] <;> rfl

  have sp1 : s1.reg 2#5 = frame e := by rw [val1,sp0]; unfold frame; bv_omega
  have out1 : Outside e s1 := by intro p _; rw [mem1]
  have ld1 := textOf h v out1
  obtain ⟨u2,hs1,b2,a2⟩ := step_sdsp4_1 u1 s1 e.base .exit l.hi l.lo b1 a1 win al read ld1 pc1
    (by rw [sp1]; exact cellWin v 32 (by decide))
    (by rw [sp1]; exact cellAligned v 32 (by decide) (by decide))
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 iSdsp4_1 := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 iSdsp4_1 = ⟨e.base + BitVec.ofNat 64 (2),frame e,[⟨true,cell e 32,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc1,sp1]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp1] <;> rfl
  have p1 := Segment.one (e := e) (i := iSdsp4_1) (s := s1) rfl rfl hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, s2.reg x = s1.reg x := by intro x; rw [eq1]; rfl
  have save2 : Saved e s2 := by intro x hx nx; rw [reg2]; exact save1 x hx nx
  have sp2 : s2.reg 2#5 = frame e := by rw [reg2,sp1]
  have pc2 : s2.pc = e.base + BitVec.ofNat 64 (4) := by
    rw [eq1]
    change s1.pc + BitVec.ofNat 64 2 = _
    rw [pc1,pc_step] <;> rfl
  have mem2 : s2.mem = store64Mem s1.mem (cell e 32) (e.cpu.reg 1#5) := by
    rw [eq1]
    change store64Mem s1.mem (s1.reg 2#5 + 32#64) (s1.reg 1#5) = _
    rw [sp1,reg1 _ (by decide) (by decide)] <;> rfl
  have out2 := frameWrite (t := s2) v out1 32 (by decide) _ mem2
  have ld2 := textOf h v out2
  obtain ⟨u3,hs2,b3,a3⟩ := step_sdsp0_11 u2 s2 e.base l.hi l.lo b2 a2 win al read ld2 pc2
    (by rw [sp2]; simpa [cell] using cellWin v 0 (by decide))
    (by rw [sp2]; simpa [cell] using cellAligned v 0 (by decide) (by decide))
  obtain ⟨s3,eq2⟩ : ∃ x, x = cpuStep s2 iSdsp0_11 := ⟨_,rfl⟩
  rw [← eq2] at a3
  have event2 : mkEvent s2 iSdsp0_11 = ⟨e.base + BitVec.ofNat 64 (4),frame e,[⟨true,cell e 0,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc2,sp2]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp2] <;> rfl
  have p2 := Segment.one (e := e) (i := iSdsp0_11) (s := s2) rfl rfl hs2 eq2 a3
  rw [event2] at p2
  have reg3 : ∀ x, s3.reg x = s2.reg x := by intro x; rw [eq2]; rfl
  have save3 : Saved e s3 := by intro x hx nx; rw [reg3]; exact save2 x hx nx
  have sp3 : s3.reg 2#5 = frame e := by rw [reg3,sp2]
  have pc3 : s3.pc = e.base + BitVec.ofNat 64 (6) := by
    rw [eq2]
    change s2.pc + BitVec.ofNat 64 2 = _
    rw [pc2,pc_step] <;> rfl
  have mem3 : s3.mem = store64Mem s2.mem (cell e 0) (addr a.config) := by
    rw [eq2]
    change store64Mem s2.mem (s2.reg 2#5 + 0#64) (s2.reg 11#5) = _
    rw [sp2,reg2,reg1 _ (by decide) (by decide),cfg] <;> rfl
  have out3 := frameWrite (t := s3) v out2 0 (by decide) _ mem3
  have ld3 := textOf h v out3
  obtain ⟨u4,hs3,b4,a4⟩ := step_sdsp1_13 u3 s3 e.base l.hi l.lo b3 a3 win al read ld3 pc3
    (by rw [sp3]; exact cellWin v 8 (by decide))
    (by rw [sp3]; exact cellAligned v 8 (by decide) (by decide))
  obtain ⟨s4,eq3⟩ : ∃ x, x = cpuStep s3 iSdsp1_13 := ⟨_,rfl⟩
  rw [← eq3] at a4
  have event3 : mkEvent s3 iSdsp1_13 = ⟨e.base + BitVec.ofNat 64 (6),frame e,[⟨true,cell e 8,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc3,sp3]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp3] <;> rfl
  have p3 := Segment.one (e := e) (i := iSdsp1_13) (s := s3) rfl rfl hs3 eq3 a4
  rw [event3] at p3
  have reg4 : ∀ x, s4.reg x = s3.reg x := by intro x; rw [eq3]; rfl
  have save4 : Saved e s4 := by intro x hx nx; rw [reg4]; exact save3 x hx nx
  have sp4 : s4.reg 2#5 = frame e := by rw [reg4,sp3]
  have pc4 : s4.pc = e.base + BitVec.ofNat 64 (8) := by
    rw [eq3]
    change s3.pc + BitVec.ofNat 64 2 = _
    rw [pc3,pc_step] <;> rfl
  have mem4 : s4.mem = store64Mem s3.mem (cell e 8) (addr a.out) := by
    rw [eq3]
    change store64Mem s3.mem (s3.reg 2#5 + 8#64) (s3.reg 13#5) = _
    rw [sp3,reg3,reg2,reg1 _ (by decide) (by decide),dst] <;> rfl
  have out4 := frameWrite (t := s4) v out3 8 (by decide) _ mem4
  have ld4 := textOf h v out4
  obtain ⟨u5,hs4,b5,a5⟩ := step_addi4spn13_4 u4 s4 e.base l.hi l.lo b4 a4 win al read ld4 pc4
  obtain ⟨s5,eq4⟩ : ∃ x, x = cpuStep s4 iAddi4spn13_4 := ⟨_,rfl⟩
  rw [← eq4] at a5
  have event4 : mkEvent s4 iAddi4spn13_4 = ⟨e.base + BitVec.ofNat 64 (8),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc4,sp4]
    rfl
  have p4 := Segment.one (e := e) (i := iAddi4spn13_4) (s := s4) rfl rfl hs4 eq4 a5
  rw [event4] at p4
  have reg5 : ∀ x, x ≠ 0#5 → x ≠ 13#5 → s5.reg x = s4.reg x := by
    intro x nz ne
    rw [eq4]
    exact cpuPut_reg_ne (cpuAdvance s4 2) nz ne (s4.reg 2#5 + 16#64)
  have save5 := regKept (r := 13#5) (by decide) save4 reg5
  have val5 : s5.reg 13#5 = s4.reg 2#5 + 16#64 := by
    rw [eq4]
    exact cpuPut_reg_eq (cpuAdvance s4 2) (r := 13#5) (by decide) (s4.reg 2#5 + 16#64)
  have sp5 : s5.reg 2#5 = frame e := by rw [reg5 _ (by decide) (by decide),sp4]
  have mem5 : s5.mem = s4.mem := by rw [eq4]; rfl
  have pc5 : s5.pc = e.base + BitVec.ofNat 64 (10) := by
    rw [eq4]
    change s4.pc + BitVec.ofNat 64 2 = _
    rw [pc4,pc_step] <;> rfl
  have ld5 : Loaded .exit e l s5 := by unfold Loaded at *; rw [mem5]; exact ld4
  obtain ⟨u6,hs5,b6,a6⟩ := step_auipc u5 s5 e.base .exit l.hi l.lo b5 a5 win al read ld5 pc5
  obtain ⟨s6,eq5⟩ : ∃ x, x = cpuStep s5 (iAuipc l.hi) := ⟨_,rfl⟩
  rw [← eq5] at a6
  have event5 : mkEvent s5 (iAuipc l.hi) = ⟨e.base + BitVec.ofNat 64 (10),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc5,sp5]
    rfl
  have p5 := Segment.one (e := e) (i := (iAuipc l.hi)) (s := s5) rfl rfl hs5 eq5 a6
  rw [event5] at p5
  have reg6 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s6.reg x = s5.reg x := by
    intro x nz ne
    rw [eq5]
    exact cpuPut_reg_ne (cpuAdvance s5 4) nz ne (s5.pc + (l.hi +++ 0#12).signExtend 64)
  have save6 := regKept (r := 1#5) (by decide) save5 reg6
  have val6 : s6.reg 1#5 = s5.pc + (l.hi +++ 0#12).signExtend 64 := by
    rw [eq5]
    exact cpuPut_reg_eq (cpuAdvance s5 4) (r := 1#5) (by decide) (s5.pc + (l.hi +++ 0#12).signExtend 64)
  have sp6 : s6.reg 2#5 = frame e := by rw [reg6 _ (by decide) (by decide),sp5]
  have mem6 : s6.mem = s5.mem := by rw [eq5]; rfl
  have pc6 : s6.pc = e.base + BitVec.ofNat 64 (14) := by
    rw [eq5]
    change s5.pc + BitVec.ofNat 64 4 = _
    rw [pc5,pc_step] <;> rfl
  have ld6 : Loaded .exit e l s6 := by unfold Loaded at *; rw [mem6]; exact ld5

  have target : s6.reg 1#5 + l.lo.signExtend 64 = l.target := by
    rw [val6,pc5,signExtend_auipc_shift]; exact h.reachable
  have even : (s6.reg 1#5 + l.lo.signExtend 64).toNat % 2 = 0 := by
    rw [target]; have := h.aligned; omega
  obtain ⟨u7,hs6,b7,a7⟩ := step_jalr u6 s6 e.base .exit l.hi l.lo b6 a6 win al read ld6 pc6 even
  obtain ⟨s7,eq6⟩ : ∃ x, x = cpuStep s6 (iJalr l.lo) := ⟨_,rfl⟩
  rw [← eq6] at a7
  have event6 : mkEvent s6 (iJalr l.lo) = ⟨e.base + BitVec.ofNat 64 (14),frame e,[],(some l.target)⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc6,sp6]
    change Event.mk _ _ [] (some (Sail.BitVec.update (s6.reg 1#5 + l.lo.signExtend 64) 0 0#1)) = _
    rw [sail_update_even _ even,target]
  have reg7 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s7.reg x = s6.reg x := by
    intro x nz ne
    rw [eq6]
    exact cpuPut_reg_ne s6 nz ne ((cpuAdvance s6 4).pc)
  have save7 := regKept (r := 1#5) (by decide) save6 reg7
  have val7 : s7.reg 1#5 = (cpuAdvance s6 4).pc := by
    rw [eq6]
    exact cpuPut_reg_eq s6 (r := 1#5) (by decide) ((cpuAdvance s6 4).pc)
  have sp7 : s7.reg 2#5 = frame e := by rw [reg7 _ (by decide) (by decide),sp6]
  have mem7 : s7.mem = s6.mem := by rw [eq6]; rfl

  refine ⟨u7,s7,b7,a7,?_,sp7,save7,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [eq6]
    change Sail.BitVec.update (s6.reg 1#5 + l.lo.signExtend 64) 0 0#1 = _
    rw [sail_update_even _ even,target]
  · rw [val7]; change s6.pc + 4#64 = _; rw [pc6,BitVec.add_assoc] <;> rfl
  · rw [reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5 _ (by decide) (by decide),reg4,reg3,reg2,reg1 _ (by decide) (by decide),state]
  · rw [reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5 _ (by decide) (by decide),reg4,reg3,reg2,reg1 _ (by decide) (by decide),cfg]
  · rw [reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5 _ (by decide) (by decide),reg4,reg3,reg2,reg1 _ (by decide) (by decide),scr]
  · rw [reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),val5,sp4,addrNat]; rfl

  · intro p np; rw [mem7,mem6,mem5]; exact out4 p np
  · change read64Mem s7.mem (cell e 0) = _
    rw [mem7,mem6,mem5,mem4,otherRead v _ 8 0 (by decide) (by decide) (by decide),
      mem3,selfRead v _ 0 (by decide)]
  · change read64Mem s7.mem (cell e 8) = _
    rw [mem7,mem6,mem5,mem4,selfRead v _ 8 (by decide)]
  · rw [mem7,mem6,mem5,mem4,otherRead v _ 8 32 (by decide) (by decide) (by decide),
      mem3,otherRead v _ 0 32 (by decide) (by decide) (by decide),
      mem2,selfRead v _ 32 (by decide)]
  · intro w t xs rest
    have call : SailDWalk e.canRead 0 u6 s6 w t (mkEvent s6 (iJalr l.lo) :: xs) :=
      .call rfl hs6 eq6 a7 rest
    rw [event6] at call
    exact (((((p0.join p1).join p2).join p3).join p4).join p5) call

theorem beginCall (h : Layout k e a l) (v : Valid k e m a) : ∃ u s, Pre k e a l u s := by
  cases k
  · exact beginBalance h v
  · exact beginExit h v

end Lantern.Proofs.RISCV64.ActivationChurn
