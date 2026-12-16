import LanternProofs.RISCV64.ProposerReward.Execute

noncomputable section
namespace Lantern.Proofs.RISCV64.ProposerReward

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

open Lantern.Reference.GetProposerReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def firstTrace (e : Env) (a : Args) (l : Site) : List Event :=
  [⟨e.base + 0#64,sp e,[],none⟩,
   ⟨e.base + 2#64,frame e a,[⟨true,cell e a 16,8⟩],none⟩,
   ⟨e.base + 4#64,frame e a,[⟨true,cell e a 0,8⟩],none⟩,
   ⟨e.base + 6#64,frame e a,[],none⟩,
   ⟨e.base + 8#64,frame e a,[],none⟩,
   ⟨e.base + 12#64,frame e a,[],some l.target⟩]

structure Pre (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = l.target
  stack : s.reg 2#5 = frame e a
  saved : Saved e s
  ra : s.reg 1#5 = e.base + 16#64
  state : s.reg 10#5 = addr a.state
  index : s.reg 11#5 = addr a.index
  scratch : s.reg 12#5 = addr a.scratch
  dest : s.reg 13#5 = addr (tmp e a)
  outside : Outside e s
  out : read64Mem s.mem (cell e a 0) = addr a.out
  caller : read64Mem s.mem (cell e a (save a)) = e.cpu.reg 1#5
  lift : ∀ {w t xs z f ys}, ValidatorReward.Walk e.canRead u s w t xs → Walk e.canRead w t z f ys →
    Walk e.canRead e.sail e.cpu z f (firstTrace e a l ++ (xs ++ ys))

theorem beginCall (h : Layout e a l) (v : Valid e m a) : ∃ u s, Pre e a l u s := by
  let s0 := e.cpu
  let u0 := e.sail
  have b0 : ScalarBoard u0 := h.board ▸ v.board
  have a0 : StateAgrees e.canRead u0 s0 := h.view ▸ v.view
  have ld0 : Loaded e l s0 := (placed h v).2.2
  have pc0 : s0.pc = e.base + 0#64 := by have q := v.pc; rw [h.entry] at q; exact q
  have sp0 : s0.reg 2#5 = sp e := rfl
  have save0 : Saved e s0 := fun _ _ _ => rfl
  have state : s0.reg 10#5 = addr a.state := v.argRegs 0 (by simp [argsList,GetBaseReward.argsList])
  have ix : s0.reg 11#5 = addr a.index := v.argRegs 1 (by simp [argsList,GetBaseReward.argsList])
  have scr : s0.reg 12#5 = addr a.scratch := v.argRegs 2 (by simp [argsList,GetBaseReward.argsList])
  have dst : s0.reg 13#5 = addr a.out := v.argRegs 3 (by simp [argsList,GetBaseReward.argsList])
  have dim := dims a
  have ra : save a + 16 = own a := by rfl
  have H0 := active h v b0 a0 ld0
  obtain ⟨u1,hs0,b1,a1⟩ := execute H0 pc0 (at0 l) (retire_1101 H0)
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 op1101 := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 op1101 = ⟨e.base + 0#64,sp e,[],none⟩ := by
    change Event.mk s0.pc (s0.reg 2#5) [] none = _
    rw [pc0,sp0]
  have p0 := Segment.one (e := e) (i := op1101) (s := s0) rfl rfl hs0 eq0 a1
  rw [event0] at p0
  have reg1 : ∀ x, x ≠ 0#5 → x ≠ 2#5 → s1.reg x = s0.reg x := by
    intro x nz ne
    rw [eq0]
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (s0.reg 2#5 + (-addr (own a)))
  have save1 := regKept (r := 2#5) (by decide) save0 reg1
  have val1 : s1.reg 2#5 = s0.reg 2#5 + (-addr (own a)) := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 2#5) (by decide) (s0.reg 2#5 + (-addr (own a)))
  have mem1 : s1.mem = s0.mem := by rw [eq0];rfl
  have pc1 : s1.pc = e.base + 2#64 := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 2 = _
    rw [pc0,BitVec.add_assoc] <;> rfl
  have sp1 : s1.reg 2#5 = frame e a := by rw [val1,sp0];unfold frame;bv_omega
  have out1 : Outside e s1 := by intro p _;rw [mem1]
  have H1 := active h v b1 a1 (textOf h v out1)
  obtain ⟨u2,hs1,b2,a2⟩ := execute H1 pc1 (at2 l) (retire_e806 H1 (by rw [sp1];exact cellWin v 16 (by omega)) (by rw [sp1];exact cellAligned v 16 (by omega) (by decide)))
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 ope806 := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 ope806 = ⟨e.base + 2#64,frame e a,[⟨true,cell e a 16,8⟩],none⟩ := by
    change Event.mk s1.pc (s1.reg 2#5) [⟨true,s1.reg 2#5 + addr 16,8⟩] none = _
    rw [pc1,sp1]
  have p1 := Segment.one (e := e) (i := ope806) (s := s1) rfl rfl hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, s2.reg x = s1.reg x := by intro x;rw [eq1];rfl
  have save2 : Saved e s2 := by intro x hx nx;rw [reg2];exact save1 x hx nx
  have sp2 : s2.reg 2#5 = frame e a := by rw [reg2,sp1]
  have mem2 : s2.mem = store64Mem s1.mem (cell e a 16) (e.cpu.reg 1#5) := by
    rw [eq1]
    change store64Mem s1.mem (s1.reg 2#5 + addr 16) (s1.reg 1#5) = _
    rw [sp1,reg1 _ (by decide) (by decide)] <;> rfl
  have pc2 : s2.pc = e.base + 4#64 := by
    rw [eq1]
    change s1.pc + BitVec.ofNat 64 2 = _
    rw [pc1,BitVec.add_assoc] <;> rfl
  have out2 := frameWrite (t := s2) v out1 16 (by omega) _ mem2
  have H2 := active h v b2 a2 (textOf h v out2)
  obtain ⟨u3,hs2,b3,a3⟩ := execute H2 pc2 (at4 l) (retire_e036 H2 (by rw [sp2];exact cellWin v 0 (by omega)) (by rw [sp2];exact cellAligned v 0 (by omega) (by decide)))
  obtain ⟨s3,eq2⟩ : ∃ x, x = cpuStep s2 ope036 := ⟨_,rfl⟩
  rw [← eq2] at a3
  have event2 : mkEvent s2 ope036 = ⟨e.base + 4#64,frame e a,[⟨true,cell e a 0,8⟩],none⟩ := by
    change Event.mk s2.pc (s2.reg 2#5) [⟨true,s2.reg 2#5 + addr 0,8⟩] none = _
    rw [pc2,sp2]
  have p2 := Segment.one (e := e) (i := ope036) (s := s2) rfl rfl hs2 eq2 a3
  rw [event2] at p2
  have reg3 : ∀ x, s3.reg x = s2.reg x := by intro x;rw [eq2];rfl
  have save3 : Saved e s3 := by intro x hx nx;rw [reg3];exact save2 x hx nx
  have sp3 : s3.reg 2#5 = frame e a := by rw [reg3,sp2]
  have mem3 : s3.mem = store64Mem s2.mem (cell e a 0) (addr a.out) := by
    rw [eq2]
    change store64Mem s2.mem (s2.reg 2#5 + addr 0) (s2.reg 13#5) = _
    rw [sp2,reg2,reg1 _ (by decide) (by decide),dst] <;> rfl
  have pc3 : s3.pc = e.base + 6#64 := by
    rw [eq2]
    change s2.pc + BitVec.ofNat 64 2 = _
    rw [pc2,BitVec.add_assoc] <;> rfl
  have out3 := frameWrite (t := s3) v out2 0 (by omega) _ mem3
  have H3 := active h v b3 a3 (textOf h v out3)
  obtain ⟨u4,hs3,b4,a4⟩ := execute H3 pc3 (at6 l) (retire_0034 H3)
  obtain ⟨s4,eq3⟩ : ∃ x, x = cpuStep s3 op0034 := ⟨_,rfl⟩
  rw [← eq3] at a4
  have event3 : mkEvent s3 op0034 = ⟨e.base + 6#64,frame e a,[],none⟩ := by
    change Event.mk s3.pc (s3.reg 2#5) [] none = _
    rw [pc3,sp3]
  have p3 := Segment.one (e := e) (i := op0034) (s := s3) rfl rfl hs3 eq3 a4
  rw [event3] at p3
  have reg4 : ∀ x, x ≠ 0#5 → x ≠ 13#5 → s4.reg x = s3.reg x := by
    intro x nz ne
    rw [eq3]
    exact cpuPut_reg_ne (cpuAdvance s3 2) nz ne (s3.reg 2#5 + 8#64)
  have save4 := regKept (r := 13#5) (by decide) save3 reg4
  have val4 : s4.reg 13#5 = s3.reg 2#5 + 8#64 := by
    rw [eq3]
    exact cpuPut_reg_eq (cpuAdvance s3 2) (r := 13#5) (by decide) (s3.reg 2#5 + 8#64)
  have sp4 : s4.reg 2#5 = frame e a := by rw [reg4 _ (by decide) (by decide),sp3]
  have mem4 : s4.mem = s3.mem := by rw [eq3];rfl
  have pc4 : s4.pc = e.base + 8#64 := by
    rw [eq3]
    change s3.pc + BitVec.ofNat 64 2 = _
    rw [pc3,BitVec.add_assoc] <;> rfl
  have out4 : Outside e s4 := by intro p np;rw [mem4];exact out3 p np
  have H4 := active h v b4 a4 (textOf h v out4)
  obtain ⟨u5,hs4,b5,a5⟩ := execute H4 pc4 (at8 l) (retireUpper H4 l.high)
  obtain ⟨s5,eq4⟩ : ∃ x, x = cpuStep s4 (iAuipc l.high) := ⟨_,rfl⟩
  rw [← eq4] at a5
  have event4 : mkEvent s4 (iAuipc l.high) = ⟨e.base + 8#64,frame e a,[],none⟩ := by
    change Event.mk s4.pc (s4.reg 2#5) [] none = _
    rw [pc4,sp4]
  have p4 := Segment.one (e := e) (i := (iAuipc l.high)) (s := s4) rfl rfl hs4 eq4 a5
  rw [event4] at p4
  have reg5 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s5.reg x = s4.reg x := by
    intro x nz ne
    rw [eq4]
    exact cpuPut_reg_ne (cpuAdvance s4 4) nz ne (s4.pc + (l.high +++ 0#12).signExtend 64)
  have save5 := regKept (r := 1#5) (by decide) save4 reg5
  have val5 : s5.reg 1#5 = s4.pc + (l.high +++ 0#12).signExtend 64 := by
    rw [eq4]
    exact cpuPut_reg_eq (cpuAdvance s4 4) (r := 1#5) (by decide) (s4.pc + (l.high +++ 0#12).signExtend 64)
  have sp5 : s5.reg 2#5 = frame e a := by rw [reg5 _ (by decide) (by decide),sp4]
  have mem5 : s5.mem = s4.mem := by rw [eq4];rfl
  have pc5 : s5.pc = e.base + 12#64 := by
    rw [eq4]
    change s4.pc + BitVec.ofNat 64 4 = _
    rw [pc4,BitVec.add_assoc] <;> rfl
  have out5 : Outside e s5 := by intro p np;rw [mem5];exact out4 p np
  have H5 := active h v b5 a5 (textOf h v out5)
  have land : s5.reg 1#5 + l.low.signExtend 64 = l.target := by
    rw [val5,pc4,signExtend_auipc_shift];exact h.reachable
  have even : (s5.reg 1#5 + l.low.signExtend 64).toNat % 2 = 0 := by
    rw [land];have := h.aligned;omega
  obtain ⟨u6,hs5,b6,a6⟩ := execute H5 pc5 (at12 l) (retireLower H5 l.low even)
  obtain ⟨s6,eq5⟩ : ∃ x, x = cpuStep s5 (iJalr l.low) := ⟨_,rfl⟩
  rw [← eq5] at a6
  have event5 : mkEvent s5 (iJalr l.low) = ⟨e.base + 12#64,frame e a,[],some (l.target)⟩ := by
    change Event.mk s5.pc (s5.reg 2#5) [] (some (Sail.BitVec.update (s5.reg 1#5 + l.low.signExtend 64) 0 0#1)) = _
    rw [pc5,sp5,sail_update_even _ even,land]
  have reg6 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s6.reg x = s5.reg x := by
    intro x nz ne
    rw [eq5]
    exact cpuPut_reg_ne s5 nz ne ((cpuAdvance s5 4).pc)
  have save6 := regKept (r := 1#5) (by decide) save5 reg6
  have val6 : s6.reg 1#5 = (cpuAdvance s5 4).pc := by
    rw [eq5]
    exact cpuPut_reg_eq s5 (r := 1#5) (by decide) ((cpuAdvance s5 4).pc)
  have sp6 : s6.reg 2#5 = frame e a := by rw [reg6 _ (by decide) (by decide),sp5]
  have mem6 : s6.mem = s5.mem := by rw [eq5];rfl
  refine ⟨u6,s6,b6,a6,?_,sp6,save6,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [eq5];change Sail.BitVec.update (s5.reg 1#5 + l.low.signExtend 64) 0 0#1 = _
    rw [sail_update_even _ even,land]
  · rw [val6];change s5.pc + 4#64 = _;rw [pc5,BitVec.add_assoc];rfl
  · rw [reg6 _ (by decide) (by decide),reg5 _ (by decide) (by decide),reg4 _ (by decide) (by decide),reg3,reg2,reg1 _ (by decide) (by decide),state]
  · rw [reg6 _ (by decide) (by decide),reg5 _ (by decide) (by decide),reg4 _ (by decide) (by decide),reg3,reg2,reg1 _ (by decide) (by decide),ix]
  · rw [reg6 _ (by decide) (by decide),reg5 _ (by decide) (by decide),reg4 _ (by decide) (by decide),reg3,reg2,reg1 _ (by decide) (by decide),scr]
  · rw [reg6 _ (by decide) (by decide),reg5 _ (by decide) (by decide),val4,sp3,addrNat]
  · intro p np;rw [mem6];exact out5 p np
  · rw [mem6,mem5,mem4,mem3,selfRead v _ 0 (by omega)]
  · change read64Mem s6.mem (cell e a 16) = _
    rw [mem6,mem5,mem4,mem3,otherRead v _ 0 16 (by omega) (by omega) (by omega),
      mem2,selfRead v _ 16 (by omega)]
  · intro w t xs z f ys call tail
    have go : Walk e.canRead u5 s5 z f (mkEvent s5 (iJalr l.low) :: xs ++ ys) :=
      .call rfl hs5 eq5 a6 call tail
    rw [event5] at go
    exact ((((p0.join p1).join p2).join p3).join p4) go

end Lantern.Proofs.RISCV64.ProposerReward
