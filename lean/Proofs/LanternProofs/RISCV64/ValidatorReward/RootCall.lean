import LanternProofs.RISCV64.ValidatorReward.RootEnter

noncomputable section
namespace Lantern.Proofs.RISCV64.ValidatorReward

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

open Lantern.Reference.GetBaseReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)
variable {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

open _root_.Lantern.Proofs.RISCV64.BaseReward (visible span8 readsAt activeReadsEq mem_stackUse_le_of_foldl agreed)

open BalanceCall (Inputs inputs status)

def rootTrace (e : Env) (a : Args) (l : Site) : List Event :=
  [⟨e.base + addr (off24 l),frame e a,[],none⟩,
   ⟨e.base + addr (off26 l),frame e a,[],none⟩,
   ⟨e.base + 28#64,frame e a,[],none⟩,
   ⟨e.base + 32#64,frame e a,[],some l.root⟩]

theorem callRoot {u0 : SailMachine} {s0 : CPU}
    (h : Layout e a l) (v : Valid e m a) (hk : l.k = true)
    (ready : Ready e a l u0 s0 24) (out0 : Outside e s0) :
    ∃ u s, AtRoot e a l u s ∧ s.mem = s0.mem ∧
      ∀ {w t xs}, SailDWalk e.canRead 0 u s w t xs →
        Segment e u0 s0 w t (rootTrace e a l ++ xs) := by
  obtain ⟨b0,a0,pc0,sp0,save0,ld0⟩ := ready
  have H0 := active h v b0 a0 ld0
  obtain ⟨u1,hs0,b1,a1⟩ := execute H0 pc0 (at24 l hk) (retire_0828 H0)
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 (i24 l) := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 (i24 l) = ⟨e.base + addr (off24 l),frame e a,[],none⟩ := by
    change Event.mk s0.pc (s0.reg 2#5) [] none = _
    rw [pc0,sp0];rfl
  have p0 := Segment.one (e := e) (i := (i24 l)) (s := s0) rfl rfl hs0 eq0 a1
  rw [event0] at p0
  have reg1 : ∀ x, x ≠ 0#5 → x ≠ 10#5 → s1.reg x = s0.reg x := by
    intro x nz ne
    rw [eq0]
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (s0.reg 2#5 + 24#64)
  have save1 := regKept (r := 10#5) (by decide) save0 reg1
  have val1 : s1.reg 10#5 = s0.reg 2#5 + 24#64 := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 10#5) (by decide) (s0.reg 2#5 + 24#64)
  have sp1 : s1.reg 2#5 = frame e a := by rw [reg1 _ (by decide) (by decide),sp0]
  have mem1 : s1.mem = s0.mem := by rw [eq0];rfl
  have pc1 : s1.pc = e.base + addr (off26 l) := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 2 = _
    rw [pc0,BitVec.add_assoc] <;> rfl
  have out1 : Outside e s1 := by intro p np;rw [mem1];exact out0 p np
  have H1 := active h v b1 a1 (textOf h v out1)
  obtain ⟨u2,hs1,b2,a2⟩ := execute H1 pc1 (at26 l hk) (retire_100c H1)
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 (i26 l) := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 (i26 l) = ⟨e.base + addr (off26 l),frame e a,[],none⟩ := by
    change Event.mk s1.pc (s1.reg 2#5) [] none = _
    rw [pc1,sp1]
  have p1 := Segment.one (e := e) (i := (i26 l)) (s := s1) rfl rfl hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, x ≠ 0#5 → x ≠ 11#5 → s2.reg x = s1.reg x := by
    intro x nz ne
    rw [eq1]
    exact cpuPut_reg_ne (cpuAdvance s1 2) nz ne (s1.reg 2#5 + 32#64)
  have save2 := regKept (r := 11#5) (by decide) save1 reg2
  have val2 : s2.reg 11#5 = s1.reg 2#5 + 32#64 := by
    rw [eq1]
    exact cpuPut_reg_eq (cpuAdvance s1 2) (r := 11#5) (by decide) (s1.reg 2#5 + 32#64)
  have sp2 : s2.reg 2#5 = frame e a := by rw [reg2 _ (by decide) (by decide),sp1]
  have mem2 : s2.mem = s1.mem := by rw [eq1];rfl
  have pc2 : s2.pc = e.base + 28#64 := by
    rw [eq1]
    change s1.pc + BitVec.ofNat 64 2 = _
    rw [pc1,BitVec.add_assoc] <;> rfl
  have out2 : Outside e s2 := by intro p np;rw [mem2];exact out1 p np
  have H2 := active h v b2 a2 (textOf h v out2)
  obtain ⟨u3,hs2,b3,a3⟩ := execute H2 pc2 (at28 l hk) (retireUpper H2 l.sh)
  obtain ⟨s3,eq2⟩ : ∃ x, x = cpuStep s2 (iAuipc l.sh) := ⟨_,rfl⟩
  rw [← eq2] at a3
  have event2 : mkEvent s2 (iAuipc l.sh) = ⟨e.base + 28#64,frame e a,[],none⟩ := by
    change Event.mk s2.pc (s2.reg 2#5) [] none = _
    rw [pc2,sp2]
  have p2 := Segment.one (e := e) (i := (iAuipc l.sh)) (s := s2) rfl rfl hs2 eq2 a3
  rw [event2] at p2
  have reg3 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s3.reg x = s2.reg x := by
    intro x nz ne
    rw [eq2]
    exact cpuPut_reg_ne (cpuAdvance s2 4) nz ne (s2.pc + (l.sh +++ 0#12).signExtend 64)
  have save3 := regKept (r := 1#5) (by decide) save2 reg3
  have val3 : s3.reg 1#5 = s2.pc + (l.sh +++ 0#12).signExtend 64 := by
    rw [eq2]
    exact cpuPut_reg_eq (cpuAdvance s2 4) (r := 1#5) (by decide) (s2.pc + (l.sh +++ 0#12).signExtend 64)
  have sp3 : s3.reg 2#5 = frame e a := by rw [reg3 _ (by decide) (by decide),sp2]
  have mem3 : s3.mem = s2.mem := by rw [eq2];rfl
  have pc3 : s3.pc = e.base + 32#64 := by
    rw [eq2]
    change s2.pc + BitVec.ofNat 64 4 = _
    rw [pc2,BitVec.add_assoc] <;> rfl
  have out3 : Outside e s3 := by intro p np;rw [mem3];exact out2 p np
  have H3 := active h v b3 a3 (textOf h v out3)
  have land : s3.reg 1#5 + l.sl.signExtend 64 = l.root := by
    rw [val3,pc2,signExtend_auipc_shift];exact h.rootReach hk
  have even : (s3.reg 1#5 + l.sl.signExtend 64).toNat % 2 = 0 := by
    rw [land];have := h.rootAlign;omega
  obtain ⟨u4,hs3,b4,a4⟩ := execute H3 pc3 (at32 l hk) (retireLower H3 l.sl even)
  obtain ⟨s4,eq3⟩ : ∃ x, x = cpuStep s3 (iJalr l.sl) := ⟨_,rfl⟩
  rw [← eq3] at a4
  have event3 : mkEvent s3 (iJalr l.sl) = ⟨e.base + 32#64,frame e a,[],some l.root⟩ := by
    change Event.mk s3.pc (s3.reg 2#5) [] (some (Sail.BitVec.update (s3.reg 1#5 + l.sl.signExtend 64) 0 0#1)) = _
    rw [pc3,sp3,sail_update_even _ even,land]
  have reg4 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s4.reg x = s3.reg x := by
    intro x nz ne
    rw [eq3]
    exact cpuPut_reg_ne s3 nz ne ((cpuAdvance s3 4).pc)
  have save4 := regKept (r := 1#5) (by decide) save3 reg4
  have val4 : s4.reg 1#5 = (cpuAdvance s3 4).pc := by
    rw [eq3]
    exact cpuPut_reg_eq s3 (r := 1#5) (by decide) ((cpuAdvance s3 4).pc)
  have sp4 : s4.reg 2#5 = frame e a := by rw [reg4 _ (by decide) (by decide),sp3]
  have mem4 : s4.mem = s3.mem := by rw [eq3];rfl
  refine ⟨u4,s4,⟨b4,a4,?_,sp4,save4,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [eq3];change Sail.BitVec.update (s3.reg 1#5 + l.sl.signExtend 64) 0 0#1 = _
    rw [sail_update_even _ even,land]
  · rw [val4];change s3.pc + 4#64 = _;rw [pc3,BitVec.add_assoc];rfl
  · rw [reg4 _ (by decide) (by decide),reg3 _ (by decide) (by decide),reg2 _ (by decide) (by decide),val1,sp0]
  · rw [reg4 _ (by decide) (by decide),reg3 _ (by decide) (by decide),val2,sp1]
  · unfold Outside;rw [mem4];exact out3
  · rw [mem4,mem3,mem2,mem1]
  · intro w t xs leaf z f ys tail
    have run : Walk e.canRead u3 s3 z f (mkEvent s3 (iJalr l.sl) :: xs ++ ys) :=
      .call rfl hs3 eq3 a4 leaf tail
    rw [event3] at run
    exact ((p0.join p1).join p2) run

end Lantern.Proofs.RISCV64.ValidatorReward
