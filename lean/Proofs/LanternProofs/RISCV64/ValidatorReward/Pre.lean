import LanternProofs.RISCV64.ValidatorReward.Addresses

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
variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def firstTrace (e : Env) (a : Args) (l : Site) : List Event :=
  [⟨e.base + addr (off0 l),sp e,[],none⟩,
   ⟨e.base + addr (off2 l),frame e a,[⟨true,cell e a (save a),8⟩],none⟩,
   ⟨e.base + addr (off4 l),frame e a,[⟨true,cell e a 0,8⟩],none⟩,
   ⟨e.base + addr (off6 l),frame e a,[⟨true,cell e a 8,8⟩],none⟩,
   ⟨e.base + addr (off8 l),frame e a,[⟨true,cell e a 16,8⟩],none⟩,
   ⟨e.base + addr (off10 l),frame e a,[],none⟩,
   ⟨e.base + addr (off12 l),frame e a,[],none⟩,
   ⟨e.base + 14#64,frame e a,[],none⟩,
   ⟨e.base + 18#64,frame e a,[],some (target l)⟩]

structure Pre (e : Env) (a : Args) (l : Site) (u : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = target l
  stack : s.reg 2#5 = frame e a
  saved : Saved e s
  ra : s.reg 1#5 = e.base + 22#64
  state : s.reg 10#5 = addr a.state
  scratch : s.reg 11#5 = addr a.scratch
  dest : s.reg 12#5 = addr (tmp e a)
  outside : Outside e s
  out : read64Mem s.mem (cell e a 16) = addr a.out
  arg0 : read64Mem s.mem (cell e a 0) = addr a.state
  arg1 : read64Mem s.mem (cell e a 8) = addr a.index
  caller : read64Mem s.mem (cell e a (save a)) = e.cpu.reg 1#5
  lift : ∀ {w t xs z f ys}, SailDWalk e.canRead 0 u s w t xs → Walk e.canRead w t z f ys →
    Walk e.canRead e.sail e.cpu z f (firstTrace e a l ++ (xs ++ ys))

theorem beginCall (h : Layout e a l) (v : Valid e m a) : ∃ u s, Pre e a l u s := by
  let s0 := e.cpu
  let u0 := e.sail
  have b0 : ScalarBoard u0 := h.board ▸ v.board
  have a0 : StateAgrees e.canRead u0 s0 := h.view ▸ v.view
  have ld0 : Loaded e l s0 := (placed h v).2.2
  have pc0 : s0.pc = e.base + addr (off0 l) := by have q := v.pc; rw [h.entry] at q; exact q
  have sp0 : s0.reg 2#5 = sp e := rfl
  have save0 : Saved e s0 := fun _ _ _ => rfl
  have state : s0.reg 10#5 = addr a.state := v.argRegs 0 (by simp [argsList])
  have ix : s0.reg 11#5 = addr a.index := v.argRegs 1 (by simp [argsList])
  have scr : s0.reg 12#5 = addr a.scratch := v.argRegs 2 (by simp [argsList])
  have dst : s0.reg 13#5 = addr a.out := v.argRegs 3 (by simp [argsList])
  have dim := dims a
  have ra : save a + 16 = own a := by unfold save;omega
  have H0 := active h v b0 a0 ld0
  have ret0 : Retires e 2 (i0 l) u0 s0 := by
    unfold i0;split
    · exact retire_7139 H0
    · exact retire_7179 H0
  obtain ⟨u1,hs0,b1,a1⟩ := execute H0 pc0 (at0 l) ret0
  obtain ⟨s1,eq0⟩ : ∃ x, x = cpuStep s0 (i0 l) := ⟨_,rfl⟩
  rw [← eq0] at a1
  have event0 : mkEvent s0 (i0 l) = ⟨e.base + addr (off0 l),sp e,[],none⟩ := by
    unfold i0;split <;> change Event.mk s0.pc (s0.reg 2#5) [] none = _ <;> rw [pc0,sp0]
  have p0 := Segment.one (e := e) (i := (i0 l)) (s := s0) (by unfold i0;split <;> first | rfl | split <;> rfl) (by unfold i0;split <;> first | rfl | split <;> rfl) hs0 eq0 a1
  rw [event0] at p0
  have step0 : cpuStep s0 (i0 l) = cpuPut (cpuAdvance s0 2) 2#5 (s0.reg 2#5 + (-addr (own a))) := by
    unfold i0 own;rw [← h.fork];cases l.k <;> rfl
  have reg1 : ∀ x, x ≠ 0#5 → x ≠ 2#5 → s1.reg x = s0.reg x := by
    intro x nz ne
    rw [eq0,step0]
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (s0.reg 2#5 + (-addr (own a)))
  have save1 := regKept (r := 2#5) (by decide) save0 reg1
  have val1 : s1.reg 2#5 = s0.reg 2#5 + (-addr (own a)) := by
    rw [eq0,step0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r := 2#5) (by decide) (s0.reg 2#5 + (-addr (own a)))
  have mem1 : s1.mem = s0.mem := by rw [eq0,step0];rfl
  have pc1 : s1.pc = e.base + addr (off2 l) := by
    rw [eq0,step0]
    change s0.pc + BitVec.ofNat 64 2 = _
    rw [pc0,BitVec.add_assoc] <;> rfl
  have sp1 : s1.reg 2#5 = frame e a := by rw [val1,sp0];unfold frame;bv_omega
  have out1 : Outside e s1 := by intro p _;rw [mem1]
  have H1 := active h v b1 a1 (textOf h v out1)
  have ret1 : Retires e 2 (i2 l) u1 s1 := by
    unfold i2
    split
    next old =>
      have eq : save a = 48 := by unfold save own;rw [← h.fork,old];rfl
      exact retire_f806 H1 (by rw [sp1];exact cellWin v 48 (by omega))
        (by rw [sp1];exact cellAligned v 48 (by omega) (by decide))
    next late =>
      exact retire_f006 H1 (by rw [sp1];exact cellWin v 32 (by omega))
        (by rw [sp1];exact cellAligned v 32 (by omega) (by decide))
  have step1 : cpuStep s1 (i2 l) = {cpuAdvance s1 2 with mem := store64Mem s1.mem (s1.reg 2#5 + addr (save a)) (s1.reg 1#5)} := by
    unfold i2 save own;rw [← h.fork];cases l.k <;> rfl
  obtain ⟨u2,hs1,b2,a2⟩ := execute H1 pc1 (at2 l) ret1
  obtain ⟨s2,eq1⟩ : ∃ x, x = cpuStep s1 (i2 l) := ⟨_,rfl⟩
  rw [← eq1] at a2
  have event1 : mkEvent s1 (i2 l) = ⟨e.base + addr (off2 l),frame e a,[⟨true,cell e a (save a),8⟩],none⟩ := by
    have ev : mkEvent s1 (i2 l) = Event.mk s1.pc (s1.reg 2#5) [⟨true,s1.reg 2#5 + addr (save a),8⟩] none := by
      unfold i2 save own;rw [← h.fork];cases l.k <;> rfl
    rw [ev,pc1,sp1]
  have p1 := Segment.one (e := e) (i := (i2 l)) (s := s1) (by unfold i2;split <;> first | rfl | split <;> rfl) (by unfold i2;split <;> first | rfl | split <;> rfl) hs1 eq1 a2
  rw [event1] at p1
  have reg2 : ∀ x, s2.reg x = s1.reg x := by intro x;rw [eq1,step1];rfl
  have save2 : Saved e s2 := by intro x hx nx;rw [reg2];exact save1 x hx nx
  have sp2 : s2.reg 2#5 = frame e a := by rw [reg2,sp1]
  have mem2 : s2.mem = store64Mem s1.mem (cell e a (save a)) (e.cpu.reg 1#5) := by
    rw [eq1,step1]
    change store64Mem s1.mem (s1.reg 2#5 + addr (save a)) (s1.reg 1#5) = _
    rw [sp1,reg1 _ (by decide) (by decide)] <;> rfl
  have pc2 : s2.pc = e.base + addr (off4 l) := by
    rw [eq1,step1]
    change s1.pc + BitVec.ofNat 64 2 = _
    rw [pc1,BitVec.add_assoc] <;> rfl
  have out2 := frameWrite (t := s2) v out1 (save a) (by omega) _ mem2
  have H2 := active h v b2 a2 (textOf h v out2)
  obtain ⟨u3,hs2,b3,a3⟩ := execute H2 pc2 (at4 l) (retire_e02a H2 (by rw [sp2];exact cellWin v 0 (by omega)) (by rw [sp2];exact cellAligned v 0 (by omega) (by decide)))
  obtain ⟨s3,eq2⟩ : ∃ x, x = cpuStep s2 (i4 l) := ⟨_,rfl⟩
  rw [← eq2] at a3
  have event2 : mkEvent s2 (i4 l) = ⟨e.base + addr (off4 l),frame e a,[⟨true,cell e a 0,8⟩],none⟩ := by
    change Event.mk s2.pc (s2.reg 2#5) [⟨true,s2.reg 2#5 + addr 0,8⟩] none = _
    rw [pc2,sp2]
  have p2 := Segment.one (e := e) (i := (i4 l)) (s := s2) rfl rfl hs2 eq2 a3
  rw [event2] at p2
  have reg3 : ∀ x, s3.reg x = s2.reg x := by intro x;rw [eq2];rfl
  have save3 : Saved e s3 := by intro x hx nx;rw [reg3];exact save2 x hx nx
  have sp3 : s3.reg 2#5 = frame e a := by rw [reg3,sp2]
  have mem3 : s3.mem = store64Mem s2.mem (cell e a 0) (addr a.state) := by
    rw [eq2]
    change store64Mem s2.mem (s2.reg 2#5 + addr 0) (s2.reg 10#5) = _
    rw [sp2,reg2,reg1 _ (by decide) (by decide),state] <;> rfl
  have pc3 : s3.pc = e.base + addr (off6 l) := by
    rw [eq2]
    change s2.pc + BitVec.ofNat 64 2 = _
    rw [pc2,BitVec.add_assoc] <;> rfl
  have out3 := frameWrite (t := s3) v out2 0 (by omega) _ mem3
  have H3 := active h v b3 a3 (textOf h v out3)
  obtain ⟨u4,hs3,b4,a4⟩ := execute H3 pc3 (at6 l) (retire_e42e H3 (by rw [sp3];exact cellWin v 8 (by omega)) (by rw [sp3];exact cellAligned v 8 (by omega) (by decide)))
  obtain ⟨s4,eq3⟩ : ∃ x, x = cpuStep s3 (i6 l) := ⟨_,rfl⟩
  rw [← eq3] at a4
  have event3 : mkEvent s3 (i6 l) = ⟨e.base + addr (off6 l),frame e a,[⟨true,cell e a 8,8⟩],none⟩ := by
    change Event.mk s3.pc (s3.reg 2#5) [⟨true,s3.reg 2#5 + addr 8,8⟩] none = _
    rw [pc3,sp3]
  have p3 := Segment.one (e := e) (i := (i6 l)) (s := s3) rfl rfl hs3 eq3 a4
  rw [event3] at p3
  have reg4 : ∀ x, s4.reg x = s3.reg x := by intro x;rw [eq3];rfl
  have save4 : Saved e s4 := by intro x hx nx;rw [reg4];exact save3 x hx nx
  have sp4 : s4.reg 2#5 = frame e a := by rw [reg4,sp3]
  have mem4 : s4.mem = store64Mem s3.mem (cell e a 8) (addr a.index) := by
    rw [eq3]
    change store64Mem s3.mem (s3.reg 2#5 + addr 8) (s3.reg 11#5) = _
    rw [sp3,reg3,reg2,reg1 _ (by decide) (by decide),ix] <;> rfl
  have pc4 : s4.pc = e.base + addr (off8 l) := by
    rw [eq3]
    change s3.pc + BitVec.ofNat 64 2 = _
    rw [pc3,BitVec.add_assoc] <;> rfl
  have out4 := frameWrite (t := s4) v out3 8 (by omega) _ mem4
  have H4 := active h v b4 a4 (textOf h v out4)
  obtain ⟨u5,hs4,b5,a5⟩ := execute H4 pc4 (at8 l) (retire_e836 H4 (by rw [sp4];exact cellWin v 16 (by omega)) (by rw [sp4];exact cellAligned v 16 (by omega) (by decide)))
  obtain ⟨s5,eq4⟩ : ∃ x, x = cpuStep s4 (i8 l) := ⟨_,rfl⟩
  rw [← eq4] at a5
  have event4 : mkEvent s4 (i8 l) = ⟨e.base + addr (off8 l),frame e a,[⟨true,cell e a 16,8⟩],none⟩ := by
    change Event.mk s4.pc (s4.reg 2#5) [⟨true,s4.reg 2#5 + addr 16,8⟩] none = _
    rw [pc4,sp4]
  have p4 := Segment.one (e := e) (i := (i8 l)) (s := s4) rfl rfl hs4 eq4 a5
  rw [event4] at p4
  have reg5 : ∀ x, s5.reg x = s4.reg x := by intro x;rw [eq4];rfl
  have save5 : Saved e s5 := by intro x hx nx;rw [reg5];exact save4 x hx nx
  have sp5 : s5.reg 2#5 = frame e a := by rw [reg5,sp4]
  have mem5 : s5.mem = store64Mem s4.mem (cell e a 16) (addr a.out) := by
    rw [eq4]
    change store64Mem s4.mem (s4.reg 2#5 + addr 16) (s4.reg 13#5) = _
    rw [sp4,reg4,reg3,reg2,reg1 _ (by decide) (by decide),dst] <;> rfl
  have pc5 : s5.pc = e.base + addr (off10 l) := by
    rw [eq4]
    change s4.pc + BitVec.ofNat 64 2 = _
    rw [pc4,BitVec.add_assoc] <;> rfl
  have out5 := frameWrite (t := s5) v out4 16 (by omega) _ mem5
  have H5 := active h v b5 a5 (textOf h v out5)
  obtain ⟨u6,hs5,b6,a6⟩ := execute H5 pc5 (at10 l) (retire_85b2 H5)
  obtain ⟨s6,eq5⟩ : ∃ x, x = cpuStep s5 (i10 l) := ⟨_,rfl⟩
  rw [← eq5] at a6
  have event5 : mkEvent s5 (i10 l) = ⟨e.base + addr (off10 l),frame e a,[],none⟩ := by
    change Event.mk s5.pc (s5.reg 2#5) [] none = _
    rw [pc5,sp5]
  have p5 := Segment.one (e := e) (i := (i10 l)) (s := s5) rfl rfl hs5 eq5 a6
  rw [event5] at p5
  have reg6 : ∀ x, x ≠ 0#5 → x ≠ 11#5 → s6.reg x = s5.reg x := by
    intro x nz ne
    rw [eq5]
    exact cpuPut_reg_ne (cpuAdvance s5 2) nz ne (s5.reg 12#5)
  have save6 := regKept (r := 11#5) (by decide) save5 reg6
  have val6 : s6.reg 11#5 = s5.reg 12#5 := by
    rw [eq5]
    exact cpuPut_reg_eq (cpuAdvance s5 2) (r := 11#5) (by decide) (s5.reg 12#5)
  have sp6 : s6.reg 2#5 = frame e a := by rw [reg6 _ (by decide) (by decide),sp5]
  have mem6 : s6.mem = s5.mem := by rw [eq5];rfl
  have pc6 : s6.pc = e.base + addr (off12 l) := by
    rw [eq5]
    change s5.pc + BitVec.ofNat 64 2 = _
    rw [pc5,BitVec.add_assoc] <;> rfl
  have out6 : Outside e s6 := by intro p np;rw [mem6];exact out5 p np
  have H6 := active h v b6 a6 (textOf h v out6)
  obtain ⟨u7,hs6,b7,a7⟩ := execute H6 pc6 (at12 l) (retire_0830 H6)
  obtain ⟨s7,eq6⟩ : ∃ x, x = cpuStep s6 (i12 l) := ⟨_,rfl⟩
  rw [← eq6] at a7
  have event6 : mkEvent s6 (i12 l) = ⟨e.base + addr (off12 l),frame e a,[],none⟩ := by
    change Event.mk s6.pc (s6.reg 2#5) [] none = _
    rw [pc6,sp6]
  have p6 := Segment.one (e := e) (i := (i12 l)) (s := s6) rfl rfl hs6 eq6 a7
  rw [event6] at p6
  have reg7 : ∀ x, x ≠ 0#5 → x ≠ 12#5 → s7.reg x = s6.reg x := by
    intro x nz ne
    rw [eq6]
    exact cpuPut_reg_ne (cpuAdvance s6 2) nz ne (s6.reg 2#5 + 24#64)
  have save7 := regKept (r := 12#5) (by decide) save6 reg7
  have val7 : s7.reg 12#5 = s6.reg 2#5 + 24#64 := by
    rw [eq6]
    exact cpuPut_reg_eq (cpuAdvance s6 2) (r := 12#5) (by decide) (s6.reg 2#5 + 24#64)
  have sp7 : s7.reg 2#5 = frame e a := by rw [reg7 _ (by decide) (by decide),sp6]
  have mem7 : s7.mem = s6.mem := by rw [eq6];rfl
  have pc7 : s7.pc = e.base + 14#64 := by
    rw [eq6]
    change s6.pc + BitVec.ofNat 64 2 = _
    rw [pc6,BitVec.add_assoc] <;> rfl
  have out7 : Outside e s7 := by intro p np;rw [mem7];exact out6 p np
  have H7 := active h v b7 a7 (textOf h v out7)
  obtain ⟨u8,hs7,b8,a8⟩ := execute H7 pc7 (at14 l) (retireUpper H7 l.ph)
  obtain ⟨s8,eq7⟩ : ∃ x, x = cpuStep s7 (iAuipc l.ph) := ⟨_,rfl⟩
  rw [← eq7] at a8
  have event7 : mkEvent s7 (iAuipc l.ph) = ⟨e.base + 14#64,frame e a,[],none⟩ := by
    change Event.mk s7.pc (s7.reg 2#5) [] none = _
    rw [pc7,sp7]
  have p7 := Segment.one (e := e) (i := (iAuipc l.ph)) (s := s7) rfl rfl hs7 eq7 a8
  rw [event7] at p7
  have reg8 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s8.reg x = s7.reg x := by
    intro x nz ne
    rw [eq7]
    exact cpuPut_reg_ne (cpuAdvance s7 4) nz ne (s7.pc + (l.ph +++ 0#12).signExtend 64)
  have save8 := regKept (r := 1#5) (by decide) save7 reg8
  have val8 : s8.reg 1#5 = s7.pc + (l.ph +++ 0#12).signExtend 64 := by
    rw [eq7]
    exact cpuPut_reg_eq (cpuAdvance s7 4) (r := 1#5) (by decide) (s7.pc + (l.ph +++ 0#12).signExtend 64)
  have sp8 : s8.reg 2#5 = frame e a := by rw [reg8 _ (by decide) (by decide),sp7]
  have mem8 : s8.mem = s7.mem := by rw [eq7];rfl
  have pc8 : s8.pc = e.base + 18#64 := by
    rw [eq7]
    change s7.pc + BitVec.ofNat 64 4 = _
    rw [pc7,BitVec.add_assoc] <;> rfl
  have out8 : Outside e s8 := by intro p np;rw [mem8];exact out7 p np
  have H8 := active h v b8 a8 (textOf h v out8)
  have land : s8.reg 1#5 + l.pl.signExtend 64 = target l := by
    rw [val8,pc7,signExtend_auipc_shift];exact h.reachable
  have even : (s8.reg 1#5 + l.pl.signExtend 64).toNat % 2 = 0 := by
    rw [land];unfold target;split
    · have := h.aligned;omega
    next late => have := h.incAlign (by simpa using late);omega
  obtain ⟨u9,hs8,b9,a9⟩ := execute H8 pc8 (at18 l) (retireLower H8 l.pl even)
  obtain ⟨s9,eq8⟩ : ∃ x, x = cpuStep s8 (iJalr l.pl) := ⟨_,rfl⟩
  rw [← eq8] at a9
  have event8 : mkEvent s8 (iJalr l.pl) = ⟨e.base + 18#64,frame e a,[],some (target l)⟩ := by
    change Event.mk s8.pc (s8.reg 2#5) [] (some (Sail.BitVec.update (s8.reg 1#5 + l.pl.signExtend 64) 0 0#1)) = _
    rw [pc8,sp8,sail_update_even _ even,land]
  have reg9 : ∀ x, x ≠ 0#5 → x ≠ 1#5 → s9.reg x = s8.reg x := by
    intro x nz ne
    rw [eq8]
    exact cpuPut_reg_ne s8 nz ne ((cpuAdvance s8 4).pc)
  have save9 := regKept (r := 1#5) (by decide) save8 reg9
  have val9 : s9.reg 1#5 = (cpuAdvance s8 4).pc := by
    rw [eq8]
    exact cpuPut_reg_eq s8 (r := 1#5) (by decide) ((cpuAdvance s8 4).pc)
  have sp9 : s9.reg 2#5 = frame e a := by rw [reg9 _ (by decide) (by decide),sp8]
  have mem9 : s9.mem = s8.mem := by rw [eq8];rfl
  refine ⟨u9,s9,b9,a9,?_,sp9,save9,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [eq8];change Sail.BitVec.update (s8.reg 1#5 + l.pl.signExtend 64) 0 0#1 = _
    rw [sail_update_even _ even,land]
  · rw [val9];change s8.pc + 4#64 = _;rw [pc8,BitVec.add_assoc];rfl
  · rw [reg9 _ (by decide) (by decide),reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg5,reg4,reg3,reg2,reg1 _ (by decide) (by decide),state]
  · rw [reg9 _ (by decide) (by decide),reg8 _ (by decide) (by decide),reg7 _ (by decide) (by decide),val6,reg5,reg4,reg3,reg2,reg1 _ (by decide) (by decide),scr]
  · rw [reg9 _ (by decide) (by decide),reg8 _ (by decide) (by decide),val7,sp6,addrNat]
  · intro p np;rw [mem9];exact out8 p np
  · rw [mem9,
      mem8,
      mem7,
      mem6,
      mem5,
      selfRead v _ 16 (by omega)]
  · rw [mem9,
      mem8,
      mem7,
      mem6,
      mem5,
      otherRead v _ 16 0 (by omega) (by omega) (by omega),
      mem4,
      otherRead v _ 8 0 (by omega) (by omega) (by omega),
      mem3,
      selfRead v _ 0 (by omega)]
  · rw [mem9,
      mem8,
      mem7,
      mem6,
      mem5,
      otherRead v _ 16 8 (by omega) (by omega) (by omega),
      mem4,
      selfRead v _ 8 (by omega)]
  · rw [mem9,
      mem8,
      mem7,
      mem6,
      mem5,
      otherRead v _ 16 (save a) (by omega) (by omega) (by omega),
      mem4,
      otherRead v _ 8 (save a) (by omega) (by omega) (by omega),
      mem3,
      otherRead v _ 0 (save a) (by omega) (by omega) (by omega),
      mem2,
      selfRead v _ (save a) (by omega)]
  · intro w t xs z f ys call tail
    have go : Walk e.canRead u8 s8 z f (mkEvent s8 (iJalr l.pl) :: xs ++ ys) :=
      .call rfl hs8 eq8 a9 call tail
    rw [event8] at go
    exact (((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7) go

end Lantern.Proofs.RISCV64.ValidatorReward
