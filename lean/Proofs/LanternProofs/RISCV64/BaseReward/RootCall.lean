import LanternProofs.RISCV64.BaseReward.RootEnter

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

def rootTrace (e : Env) (l : Site) : List Event :=
  [⟨e.base+18#64,frame e,[],none⟩,⟨e.base+20#64,frame e,[],none⟩,
   ⟨e.base+22#64,frame e,[],none⟩,⟨e.base+26#64,frame e,[],some l.root⟩]

theorem callRoot {u0 : SailMachine} {s0 : CPU}
    (h : Layout e a l) (v : Valid e m a) (ready : Ready e l u0 s0 18) (out : Outside e s0) :
    ∃ u s, AtRoot e l u s ∧ s.mem = s0.mem ∧
      ∀ {w t xs}, SailDWalk e.canRead 1 u s w t xs →
        SailDWalk e.canRead 0 u0 s0 w t (rootTrace e l ++ xs) := by
  obtain ⟨win,al,_⟩ := placed h v
  have read := imageReads h v
  obtain ⟨b0,a0,pc0,sp0,save0,ld0⟩ := ready
  obtain ⟨u1,hs0,b1,a1⟩ := step_addi4spn10 u0 s0 e.base l.hi l.lo l.rh l.rl b0 a0 win al read ld0 pc0
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 iAddi4spn10 := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 iAddi4spn10 = ⟨e.base + BitVec.ofNat 64 (18),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc0,sp0]
    rfl
  have p0 := Segment.one (e := e) (i := iAddi4spn10) (s := s0) rfl rfl hs0 eq0 a1
  rw [event0] at p0
  have reg1 : ∀ x, x ≠ 0#5 → x ≠ 10#5 → s1.reg x = s0.reg x := by
    intro x nz ne
    rw [eq0]
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (s0.reg 2#5 + 8#64)
  have save1 := regKept (r := 10#5) (by decide) save0 reg1
  have val1 : s1.reg 10#5 = s0.reg 2#5 + 8#64 := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 10#5) (by decide) (s0.reg 2#5 + 8#64)
  have sp1 : s1.reg 2#5 = frame e := by rw [reg1 _ (by decide) (by decide),sp0]
  have mem1 : s1.mem = s0.mem := by rw [eq0]; rfl
  have pc1 : s1.pc = e.base + BitVec.ofNat 64 (20) := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 2 = _
    rw [pc0,pc_step] <;> rfl
  have ld1 : Loaded e l s1 := by unfold Loaded at *; rw [mem1]; exact ld0
  obtain ⟨u6,hs3,b6,a6⟩ := step_addi4spn11 u1 s1 e.base l.hi l.lo l.rh l.rl b1 a1 win al read ld1 pc1
  obtain ⟨s6,eq3⟩ : ∃ x, x = cpuStep s1 iAddi4spn11 := ⟨_,rfl⟩
  rw [← eq3] at a6
  have event3 : mkEvent s1 iAddi4spn11 = ⟨e.base + BitVec.ofNat 64 (20),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc1,sp1]
    rfl
  have p3 := Segment.one (e := e) (i := iAddi4spn11) (s := s1) rfl rfl hs3 eq3 a6
  rw [event3] at p3
  have reg6 : ∀ x, x ≠ 0#5 → x ≠ 11#5 → s6.reg x = s1.reg x := by
    intro x nz ne
    rw [eq3]
    exact cpuPut_reg_ne (cpuAdvance s1 2) nz ne (s1.reg 2#5 + 16#64)
  have save6 := regKept (r := 11#5) (by decide) save1 reg6
  have val6 : s6.reg 11#5 = s1.reg 2#5 + 16#64 := by
    rw [eq3]
    exact cpuPut_reg_eq (cpuAdvance s1 2) (r := 11#5) (by decide) (s1.reg 2#5 + 16#64)
  have sp6 : s6.reg 2#5 = frame e := by rw [reg6 _ (by decide) (by decide),sp1]
  have mem6 : s6.mem = s1.mem := by rw [eq3]; rfl
  have pc6 : s6.pc = e.base + BitVec.ofNat 64 (22) := by
    rw [eq3]
    change s1.pc + BitVec.ofNat 64 2 = _
    rw [pc1,pc_step] <;> rfl
  have ld6 : Loaded e l s6 := by unfold Loaded at *; rw [mem6]; exact ld1
  obtain ⟨u7,hs6,b7,a7⟩ := step_root_auipc u6 s6 e.base l.hi l.lo l.rh l.rl b6 a6 win al read ld6 pc6
  obtain ⟨s7,eq6⟩ : ∃ x, x = cpuStep s6 (iAuipc l.rh) := ⟨_,rfl⟩
  rw [← eq6] at a7
  have event6 : mkEvent s6 (iAuipc l.rh) = ⟨e.base + BitVec.ofNat 64 (22),frame e,[],none⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc6,sp6]
    rfl
  have p6 := Segment.one (e := e) (i := (iAuipc l.rh)) (s := s6) rfl rfl hs6 eq6 a7
  rw [event6] at p6
  have reg7 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s7.reg x = s6.reg x := by
    intro x nz ne
    rw [eq6]
    exact cpuPut_reg_ne (cpuAdvance s6 4) nz ne (s6.pc + (l.rh +++ 0#12).signExtend 64)
  have save7 := regKept (r := 1#5) (by decide) save6 reg7
  have val7 : s7.reg 1#5 = s6.pc + (l.rh +++ 0#12).signExtend 64 := by
    rw [eq6]
    exact cpuPut_reg_eq (cpuAdvance s6 4) (r := 1#5) (by decide) (s6.pc + (l.rh +++ 0#12).signExtend 64)
  have sp7 : s7.reg 2#5 = frame e := by rw [reg7 _ (by decide) (by decide),sp6]
  have mem7 : s7.mem = s6.mem := by rw [eq6]; rfl
  have pc7 : s7.pc = e.base + BitVec.ofNat 64 (26) := by
    rw [eq6]
    change s6.pc + BitVec.ofNat 64 4 = _
    rw [pc6,pc_step] <;> rfl
  have ld7 : Loaded e l s7 := by unfold Loaded at *; rw [mem7]; exact ld6

  have target : s7.reg 1#5 + l.rl.signExtend 64 = l.root := by
    rw [val7,pc6,signExtend_auipc_shift]; exact h.rootReach
  have even : (s7.reg 1#5 + l.rl.signExtend 64).toNat % 2 = 0 := by
    rw [target]; have := h.rootAlign; omega
  obtain ⟨u8,hs7,b8,a8⟩ := step_root_jalr u7 s7 e.base l.hi l.lo l.rh l.rl b7 a7 win al read ld7 pc7 even
  obtain ⟨s8,eq7⟩ : ∃ x, x = cpuStep s7 (iJalr l.rl) := ⟨_,rfl⟩
  rw [← eq7] at a8
  have event7 : mkEvent s7 (iJalr l.rl) = ⟨e.base + BitVec.ofNat 64 (26),frame e,[],(some l.root)⟩ := by
    unfold mkEvent _root_.Lantern.RISCV64.lantern_get_total_active_balance.mkEvent
    rw [pc7,sp7]
    change Event.mk _ _ [] (some (Sail.BitVec.update (s7.reg 1#5 + l.rl.signExtend 64) 0 0#1)) = _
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

  have mem : s8.mem = s0.mem := by rw [mem8,mem7,mem6,mem1]
  refine ⟨u8,s8,⟨b8,a8,?_,sp8,save8,?_,?_,?_,?_⟩,mem,?_⟩
  · rw [eq7]
    change Sail.BitVec.update (s7.reg 1#5 + l.rl.signExtend 64) 0 0#1 = _
    rw [sail_update_even _ even,target]
  · rw [val8]; change s7.pc + 4#64 = _; rw [pc7,BitVec.add_assoc] <;> rfl
  · rw [reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),val1,sp0]
  · rw [reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),val6,sp1]
  · intro p np; rw [mem]; exact out p np
  · intro w t xs rest
    have call : SailDWalk e.canRead 0 u7 s7 w t (mkEvent s7 (iJalr l.rl) :: xs) :=
      .call rfl hs7 eq7 a8 rest
    rw [event7] at call
    exact ((p0.join p3).join p6) call

end Lantern.Proofs.RISCV64.BaseReward
