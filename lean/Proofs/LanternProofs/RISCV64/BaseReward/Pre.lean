import LanternProofs.RISCV64.BaseReward.Frame
import LanternProofs.RISCV64.BaseReward.Compressed
import LanternProofs.RISCV64.BaseReward.Transfers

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

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def firstTrace (e : Env) (l : Site) : List Event :=
  [⟨e.base + 0#64,sp e,[],none⟩,
   ⟨e.base + 2#64,frame e,[⟨true,cell e 32,8⟩],none⟩,
   ⟨e.base + 4#64,frame e,[⟨true,cell e 0,8⟩],none⟩,
   ⟨e.base + 6#64,frame e,[],none⟩,
   ⟨e.base + 8#64,frame e,[],none⟩,
   ⟨e.base + 12#64,frame e,[],some l.callee⟩]

structure Pre (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = l.callee
  stack : s.reg 2#5 = frame e
  saved : Saved e s
  ra : s.reg 1#5 = e.base + 16#64
  state : s.reg 10#5 = addr a.state
  scratch : s.reg 11#5 = addr a.scratch
  dest : s.reg 12#5 = addr (tmp e)
  outside : Outside e s
  out : read64Mem s.mem (cell e 0) = addr a.out
  caller : read64Mem s.mem (cell e 32) = e.cpu.reg 1#5
  lift : ∀ {w t xs}, SailDWalk e.canRead 1 u s w t xs →
    SailDWalk e.canRead 0 e.sail e.cpu w t (firstTrace e l ++ xs)

set_option maxHeartbeats 850000 in
theorem beginCall (h : Layout e a l) (v : Valid e m a) : ∃ u s, Pre e a l u s := by
  obtain ⟨win,al,code⟩ := placed h v
  have read := imageReads h v

  let s0 := e.cpu
  let u0 := e.sail
  have b0 : ScalarBoard u0 := h.board ▸ v.board
  have a0 : StateAgrees e.canRead u0 s0 := h.view ▸ v.view
  have ld0 : Loaded e l s0 := code
  have pc0 : s0.pc = e.base + 0#64 := by have q := v.pc; rw [h.entry] at q; exact q
  have sp0 : s0.reg 2#5 = sp e := rfl
  have save0 : Saved e s0 := fun _ _ _ => rfl
  have state : s0.reg 10#5 = addr a.state := v.argRegs 0 (by simp [argsList])
  have scr : s0.reg 11#5 = addr a.scratch := v.argRegs 1 (by simp [argsList])
  have dst : s0.reg 12#5 = addr a.out := v.argRegs 2 (by simp [argsList])
  obtain ⟨u1,hs0,b1,a1⟩ := step_addi16sp_sub u0 s0 e.base l.hi l.lo l.rh l.rl b0 a0 win al read ld0 pc0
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
  obtain ⟨u2,hs1,b2,a2⟩ := step_sdsp4_1 u1 s1 e.base l.hi l.lo l.rh l.rl b1 a1 win al read ld1 pc1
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
  obtain ⟨u3,hs2,b3,a3⟩ := step_sdsp0_12 u2 s2 e.base l.hi l.lo l.rh l.rl b2 a2 win al read ld2 pc2
    (by rw [sp2]; simpa [cell] using cellWin v 0 (by decide))
    (by rw [sp2]; simpa [cell] using cellAligned v 0 (by decide) (by decide))
  obtain ⟨s3,eq2⟩ : ∃ x, x = cpuStep s2 iSdsp0_12 := ⟨_,rfl⟩
  rw [← eq2] at a3
  have event2 : mkEvent s2 iSdsp0_12 = ⟨e.base + BitVec.ofNat 64 (4),frame e,[⟨true,cell e 0,8⟩],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc2,sp2]
    simp only [_root_.Lantern.RISCV64.lantern_get_total_active_balance.dataAccessesAt,sp2] <;> rfl
  have p2 := Segment.one (e := e) (i := iSdsp0_12) (s := s2) rfl rfl hs2 eq2 a3
  rw [event2] at p2
  have reg3 : ∀ x, s3.reg x = s2.reg x := by intro x; rw [eq2]; rfl
  have save3 : Saved e s3 := by intro x hx nx; rw [reg3]; exact save2 x hx nx
  have sp3 : s3.reg 2#5 = frame e := by rw [reg3,sp2]
  have pc3 : s3.pc = e.base + BitVec.ofNat 64 (6) := by
    rw [eq2]
    change s2.pc + BitVec.ofNat 64 2 = _
    rw [pc2,pc_step] <;> rfl
  have mem3 : s3.mem = store64Mem s2.mem (cell e 0) (addr a.out) := by
    rw [eq2]
    change store64Mem s2.mem (s2.reg 2#5 + 0#64) (s2.reg 12#5) = _
    rw [sp2,reg2,reg1 _ (by decide) (by decide),dst] <;> rfl
  have out3 := frameWrite (t := s3) v out2 0 (by decide) _ mem3
  have ld3 := textOf h v out3
  obtain ⟨u6,hs3,b6,a6⟩ := step_addi4spn12 u3 s3 e.base l.hi l.lo l.rh l.rl b3 a3 win al read ld3 pc3
  obtain ⟨s6,eq5⟩ : ∃ x, x = cpuStep s3 iAddi4spn12 := ⟨_,rfl⟩
  rw [← eq5] at a6
  have event5 : mkEvent s3 iAddi4spn12 = ⟨e.base + BitVec.ofNat 64 (6),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc3,sp3]
    rfl
  have p5 := Segment.one (e := e) (i := iAddi4spn12) (s := s3) rfl rfl hs3 eq5 a6
  rw [event5] at p5
  have reg6 : ∀ x, x ≠ 0#5 → x ≠ 12#5 → s6.reg x = s3.reg x := by
    intro x nz ne
    rw [eq5]
    exact cpuPut_reg_ne (cpuAdvance s3 2) nz ne (s3.reg 2#5 + 8#64)
  have save6 := regKept (r := 12#5) (by decide) save3 reg6
  have val6 : s6.reg 12#5 = s3.reg 2#5 + 8#64 := by
    rw [eq5]
    exact cpuPut_reg_eq (cpuAdvance s3 2) (r := 12#5) (by decide) (s3.reg 2#5 + 8#64)
  have sp6 : s6.reg 2#5 = frame e := by rw [reg6 _ (by decide) (by decide),sp3]
  have mem6 : s6.mem = s3.mem := by rw [eq5]; rfl
  have pc6 : s6.pc = e.base + BitVec.ofNat 64 (8) := by
    rw [eq5]
    change s3.pc + BitVec.ofNat 64 2 = _
    rw [pc3,pc_step] <;> rfl
  have ld6 : Loaded e l s6 := by unfold Loaded at *; rw [mem6]; exact ld3
  obtain ⟨u7,hs6,b7,a7⟩ := step_auipc u6 s6 e.base l.hi l.lo l.rh l.rl b6 a6 win al read ld6 pc6
  obtain ⟨s7,eq6⟩ : ∃ x, x = cpuStep s6 (iAuipc l.hi) := ⟨_,rfl⟩
  rw [← eq6] at a7
  have event6 : mkEvent s6 (iAuipc l.hi) = ⟨e.base + BitVec.ofNat 64 (8),frame e,[],none⟩ := by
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
  have pc7 : s7.pc = e.base + BitVec.ofNat 64 (12) := by
    rw [eq6]
    change s6.pc + BitVec.ofNat 64 4 = _
    rw [pc6,pc_step] <;> rfl
  have ld7 : Loaded e l s7 := by unfold Loaded at *; rw [mem7]; exact ld6

  have target : s7.reg 1#5 + l.lo.signExtend 64 = l.callee := by
    rw [val7,pc6,signExtend_auipc_shift]; exact h.reachable
  have even : (s7.reg 1#5 + l.lo.signExtend 64).toNat % 2 = 0 := by
    rw [target]; have := h.aligned; omega
  obtain ⟨u8,hs7,b8,a8⟩ := step_jalr u7 s7 e.base l.hi l.lo l.rh l.rl b7 a7 win al read ld7 pc7 even
  obtain ⟨s8,eq7⟩ : ∃ x, x = cpuStep s7 (iJalr l.lo) := ⟨_,rfl⟩
  rw [← eq7] at a8
  have event7 : mkEvent s7 (iJalr l.lo) = ⟨e.base + BitVec.ofNat 64 (12),frame e,[],(some l.callee)⟩ := by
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

  refine ⟨u8,s8,b8,a8,?_,sp8,save8,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [eq7]
    change Sail.BitVec.update (s7.reg 1#5 + l.lo.signExtend 64) 0 0#1 = _
    rw [sail_update_even _ even,target]
  · rw [val8]; change s7.pc + 4#64 = _; rw [pc7,BitVec.add_assoc] <;> rfl
  · rw [reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg3,reg2,reg1 _ (by decide) (by decide),state]
  · rw [reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg3,reg2,reg1 _ (by decide) (by decide),scr]
  · rw [reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),val6,sp3,addrNat]

  · intro p np; rw [mem8,mem7,mem6]; exact out3 p np
  · rw [mem8,mem7,mem6,mem3,selfRead v _ 0 (by decide)]
  · rw [mem8,mem7,mem6,mem3,otherRead v _ 0 32 (by decide) (by decide) (by decide),mem2,selfRead v _ 32 (by decide)]
  · intro w t xs rest
    have call : SailDWalk e.canRead 0 u7 s7 w t (mkEvent s7 (iJalr l.lo) :: xs) :=
      .call rfl hs7 eq7 a8 rest
    rw [event7] at call
    exact ((((p0.join p1).join p2).join p5).join p6) call

end Lantern.Proofs.RISCV64.BaseReward
