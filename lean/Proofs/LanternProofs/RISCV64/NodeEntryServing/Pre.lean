import LanternProofs.RISCV64.NodeEntryServing.Execute

noncomputable section
namespace Lantern.Proofs.RISCV64.NodeEntryServing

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

open Lantern.Reference.NodeEntryServing

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)

variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

open Lantern.Reference (Memory)
def firstTrace (e : Env) (a : Args) (l : Site) : List Event :=
  [⟨e.base + 0#64,sp e,[],none⟩,
    ⟨e.base + 2#64,frame e a,[⟨true,cell e a 32,8⟩],none⟩,
    ⟨e.base + 4#64,frame e a,[⟨true,cell e a 0,8⟩],none⟩,
    ⟨e.base + 6#64,frame e a,[⟨true,cell e a 8,8⟩],none⟩,
    ⟨e.base + 8#64,frame e a,[⟨true,cell e a 16,8⟩],none⟩,
    ⟨e.base + 10#64,frame e a,[⟨true,cell e a 24,8⟩],none⟩,
    ⟨e.base + 12#64,frame e a,[],none⟩,
    ⟨e.base + 16#64,frame e a,[],none⟩,
    ⟨e.base + 20#64,frame e a,[],some l.target⟩]


structure Pre (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e a l 72 u s
  saved : Saved e s
  ra : s.reg 1 = e.base + addr 24
  slots : Slots e a s
  lift : ∀ {w t xs z f ys}, NodeServing.SailWalk e.canRead u s w t xs → Walk e.canRead w t z f ys →
    Walk e.canRead e.sail e.cpu z f (firstTrace e a l ++ (xs ++ ys))

theorem beginCall (h : Layout e a l) (v : Valid e m a) (_ent : Entry m a) : ∃ u s, Pre e m a l u s := by
  let s0 := e.cpu
  let u0 := e.sail
  have b0 : ScalarBoard u0 := h.board ▸ v.board
  have a0 : StateAgrees e.canRead u0 s0 := h.view ▸ v.view
  have ld0 : Loaded e l s0 := (placed h v).2.2
  have pc0 : s0.pc = e.base + 0#64 := by have q := v.pc; rw [h.entry] at q; exact q
  have sp0 : s0.reg 2#5 = sp e := rfl
  have save0 : Saved e s0 := fun _ _ _ => rfl
  have arg0 : s0.reg 10#5 = addr a.table := v.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11#5 = addr a.layout := v.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12#5 = addr a.block := v.argRegs 2 (by simp [argsList])
  have arg3 : s0.reg 13#5 = addr a.out := v.argRegs 3 (by simp [argsList])
  have argRA : s0.reg 1#5 = e.cpu.reg 1#5 := rfl
  have out0 : Outside e s0 := fun _ _ => rfl
  have dim := dims a
  have H0 := active h v b0 a0 (textOf h v out0)
  obtain ⟨u2,hs0,b2,a2⟩ := execute H0 pc0 (at0 l) (retire_7179 H0)
  obtain ⟨s2,eq0⟩ : ∃ y, y = cpuStep s0 op7179 := ⟨_,rfl⟩
  rw [← eq0] at a2
  have event0 : mkEvent s0 op7179 = ⟨e.base + 0#64,sp e,[],none⟩ := by
    change Event.mk s0.pc (s0.reg 2#5) [] none = _
    rw [pc0,sp0]
  have p0 := Segment.one (e:=e) (i:=op7179) (s:=s0) rfl rfl hs0 eq0 a2
  rw [event0] at p0
  have pc2 : s2.pc = e.base + 2#64 := by
    rw [eq0]
    change s0.pc + BitVec.ofNat 64 2 = _
    rw [pc0,BitVec.add_assoc] <;> rfl
  have reg2 : ∀ g, g ≠ 0#5 → g ≠ 2#5 → s2.reg g = s0.reg g := by
    intro g nz ne;rw [eq0]
    exact cpuPut_reg_ne (cpuAdvance s0 2) nz ne (s0.reg 2#5 + (-addr (own a)))
  have save2 := regKept (r:=2#5) (by decide) save0 reg2
  have val2 : s2.reg 2#5 = s0.reg 2#5 + (-addr (own a)) := by
    rw [eq0]
    exact cpuPut_reg_eq (cpuAdvance s0 2) (r:=2#5) (by decide) (s0.reg 2#5 + (-addr (own a)))
  have set2 : s2.reg 2#5 = frame e a := by rw [val2,sp0];unfold frame;exact (BitVec.sub_eq_add_neg ..).symm
  have mem2 : s2.mem = s0.mem := by rw [eq0] <;> rfl
  have out2 : Outside e s2 := by intro p np;rw [mem2]
  have sp2 := set2

  have H2 := active h v b2 a2 (textOf h v out2)
  have ad2 : s2.reg 2#5 + 32#64 = cell e a 32 := by
    rw [sp2] <;> rfl
  obtain ⟨u4,hs2,b4,a4⟩ := execute H2 pc2 (at2 l) (retire_f006 H2 (by rw [ad2];exact cellWin v 32 (by omega)) (by rw [ad2];exact cellAligned v 32 (by omega) (by decide)))
  obtain ⟨s4,eq2⟩ : ∃ y, y = cpuStep s2 opf006 := ⟨_,rfl⟩
  rw [← eq2] at a4
  have event2 : mkEvent s2 opf006 = ⟨e.base + 2#64,frame e a,[⟨true,cell e a 32,8⟩],none⟩ := by
    change Event.mk s2.pc (s2.reg 2#5) [⟨true,s2.reg 2#5 + 32#64,8⟩] none = _
    rw [ad2,pc2,sp2]
  have p2 := Segment.one (e:=e) (i:=opf006) (s:=s2) rfl rfl hs2 eq2 a4
  rw [event2] at p2
  have pc4 : s4.pc = e.base + 4#64 := by
    rw [eq2]
    change s2.pc + BitVec.ofNat 64 2 = _
    rw [pc2,BitVec.add_assoc] <;> rfl
  have reg4 : ∀ g, s4.reg g = s2.reg g := by intro g;rw [eq2] <;> rfl
  have save4 : Saved e s4 := by intro g hg nz;rw [reg4];exact save2 g hg nz
  have mem4 : s4.mem = store64Mem s2.mem (cell e a 32) (e.cpu.reg 1#5) := by
    rw [eq2]
    change store64Mem s2.mem (s2.reg 2#5 + 32#64) (s2.reg 1#5) = _
    rw [ad2,reg2 _ (by decide) (by decide),argRA] <;> rfl
  have out4 := frameWrite (t:=s4) v out2 32 (by omega) _ mem4
  have sp4 : s4.reg 2#5 = frame e a := by rw [reg4,sp2]

  have H4 := active h v b4 a4 (textOf h v out4)
  have ad4 : s4.reg 2#5 + 0#64 = cell e a 0 := by
    rw [sp4] <;> rfl
  obtain ⟨u6,hs4,b6,a6⟩ := execute H4 pc4 (at4 l) (retire_e02a H4 (by rw [ad4];exact cellWin v 0 (by omega)) (by rw [ad4];exact cellAligned v 0 (by omega) (by decide)))
  obtain ⟨s6,eq4⟩ : ∃ y, y = cpuStep s4 ope02a := ⟨_,rfl⟩
  rw [← eq4] at a6
  have event4 : mkEvent s4 ope02a = ⟨e.base + 4#64,frame e a,[⟨true,cell e a 0,8⟩],none⟩ := by
    change Event.mk s4.pc (s4.reg 2#5) [⟨true,s4.reg 2#5 + 0#64,8⟩] none = _
    rw [ad4,pc4,sp4]
  have p4 := Segment.one (e:=e) (i:=ope02a) (s:=s4) rfl rfl hs4 eq4 a6
  rw [event4] at p4
  have pc6 : s6.pc = e.base + 6#64 := by
    rw [eq4]
    change s4.pc + BitVec.ofNat 64 2 = _
    rw [pc4,BitVec.add_assoc] <;> rfl
  have reg6 : ∀ g, s6.reg g = s4.reg g := by intro g;rw [eq4] <;> rfl
  have save6 : Saved e s6 := by intro g hg nz;rw [reg6];exact save4 g hg nz
  have mem6 : s6.mem = store64Mem s4.mem (cell e a 0) (addr a.table) := by
    rw [eq4]
    change store64Mem s4.mem (s4.reg 2#5 + 0#64) (s4.reg 10#5) = _
    rw [ad4,reg4,reg2 _ (by decide) (by decide),arg0] <;> rfl
  have out6 := frameWrite (t:=s6) v out4 0 (by omega) _ mem6
  have sp6 : s6.reg 2#5 = frame e a := by rw [reg6,sp4]

  have H6 := active h v b6 a6 (textOf h v out6)
  have ad6 : s6.reg 2#5 + 8#64 = cell e a 8 := by
    rw [sp6] <;> rfl
  obtain ⟨u8,hs6,b8,a8⟩ := execute H6 pc6 (at6 l) (retire_e42e H6 (by rw [ad6];exact cellWin v 8 (by omega)) (by rw [ad6];exact cellAligned v 8 (by omega) (by decide)))
  obtain ⟨s8,eq6⟩ : ∃ y, y = cpuStep s6 ope42e := ⟨_,rfl⟩
  rw [← eq6] at a8
  have event6 : mkEvent s6 ope42e = ⟨e.base + 6#64,frame e a,[⟨true,cell e a 8,8⟩],none⟩ := by
    change Event.mk s6.pc (s6.reg 2#5) [⟨true,s6.reg 2#5 + 8#64,8⟩] none = _
    rw [ad6,pc6,sp6]
  have p6 := Segment.one (e:=e) (i:=ope42e) (s:=s6) rfl rfl hs6 eq6 a8
  rw [event6] at p6
  have pc8 : s8.pc = e.base + 8#64 := by
    rw [eq6]
    change s6.pc + BitVec.ofNat 64 2 = _
    rw [pc6,BitVec.add_assoc] <;> rfl
  have reg8 : ∀ g, s8.reg g = s6.reg g := by intro g;rw [eq6] <;> rfl
  have save8 : Saved e s8 := by intro g hg nz;rw [reg8];exact save6 g hg nz
  have mem8 : s8.mem = store64Mem s6.mem (cell e a 8) (addr a.layout) := by
    rw [eq6]
    change store64Mem s6.mem (s6.reg 2#5 + 8#64) (s6.reg 11#5) = _
    rw [ad6,reg6,reg4,reg2 _ (by decide) (by decide),arg1] <;> rfl
  have out8 := frameWrite (t:=s8) v out6 8 (by omega) _ mem8
  have sp8 : s8.reg 2#5 = frame e a := by rw [reg8,sp6]

  have H8 := active h v b8 a8 (textOf h v out8)
  have ad8 : s8.reg 2#5 + 16#64 = cell e a 16 := by
    rw [sp8] <;> rfl
  obtain ⟨u10,hs8,b10,a10⟩ := execute H8 pc8 (at8 l) (retire_e832 H8 (by rw [ad8];exact cellWin v 16 (by omega)) (by rw [ad8];exact cellAligned v 16 (by omega) (by decide)))
  obtain ⟨s10,eq8⟩ : ∃ y, y = cpuStep s8 ope832 := ⟨_,rfl⟩
  rw [← eq8] at a10
  have event8 : mkEvent s8 ope832 = ⟨e.base + 8#64,frame e a,[⟨true,cell e a 16,8⟩],none⟩ := by
    change Event.mk s8.pc (s8.reg 2#5) [⟨true,s8.reg 2#5 + 16#64,8⟩] none = _
    rw [ad8,pc8,sp8]
  have p8 := Segment.one (e:=e) (i:=ope832) (s:=s8) rfl rfl hs8 eq8 a10
  rw [event8] at p8
  have pc10 : s10.pc = e.base + 10#64 := by
    rw [eq8]
    change s8.pc + BitVec.ofNat 64 2 = _
    rw [pc8,BitVec.add_assoc] <;> rfl
  have reg10 : ∀ g, s10.reg g = s8.reg g := by intro g;rw [eq8] <;> rfl
  have save10 : Saved e s10 := by intro g hg nz;rw [reg10];exact save8 g hg nz
  have mem10 : s10.mem = store64Mem s8.mem (cell e a 16) (addr a.block) := by
    rw [eq8]
    change store64Mem s8.mem (s8.reg 2#5 + 16#64) (s8.reg 12#5) = _
    rw [ad8,reg8,reg6,reg4,reg2 _ (by decide) (by decide),arg2] <;> rfl
  have out10 := frameWrite (t:=s10) v out8 16 (by omega) _ mem10
  have sp10 : s10.reg 2#5 = frame e a := by rw [reg10,sp8]

  have H10 := active h v b10 a10 (textOf h v out10)
  have ad10 : s10.reg 2#5 + 24#64 = cell e a 24 := by
    rw [sp10] <;> rfl
  obtain ⟨u12,hs10,b12,a12⟩ := execute H10 pc10 (at10 l) (retire_ec36 H10 (by rw [ad10];exact cellWin v 24 (by omega)) (by rw [ad10];exact cellAligned v 24 (by omega) (by decide)))
  obtain ⟨s12,eq10⟩ : ∃ y, y = cpuStep s10 opec36 := ⟨_,rfl⟩
  rw [← eq10] at a12
  have event10 : mkEvent s10 opec36 = ⟨e.base + 10#64,frame e a,[⟨true,cell e a 24,8⟩],none⟩ := by
    change Event.mk s10.pc (s10.reg 2#5) [⟨true,s10.reg 2#5 + 24#64,8⟩] none = _
    rw [ad10,pc10,sp10]
  have p10 := Segment.one (e:=e) (i:=opec36) (s:=s10) rfl rfl hs10 eq10 a12
  rw [event10] at p10
  have pc12 : s12.pc = e.base + 12#64 := by
    rw [eq10]
    change s10.pc + BitVec.ofNat 64 2 = _
    rw [pc10,BitVec.add_assoc] <;> rfl
  have reg12 : ∀ g, s12.reg g = s10.reg g := by intro g;rw [eq10] <;> rfl
  have save12 : Saved e s12 := by intro g hg nz;rw [reg12];exact save10 g hg nz
  have mem12 : s12.mem = store64Mem s10.mem (cell e a 24) (addr a.out) := by
    rw [eq10]
    change store64Mem s10.mem (s10.reg 2#5 + 24#64) (s10.reg 13#5) = _
    rw [ad10,reg10,reg8,reg6,reg4,reg2 _ (by decide) (by decide),arg3] <;> rfl
  have out12 := frameWrite (t:=s12) v out10 24 (by omega) _ mem12
  have sp12 : s12.reg 2#5 = frame e a := by rw [reg12,sp10]

  have H12 := active h v b12 a12 (textOf h v out12)
  obtain ⟨u16,hs12,b16,a16⟩ := execute H12 pc12 (at12 l) (retire_04860613 H12)
  obtain ⟨s16,eq12⟩ : ∃ y, y = cpuStep s12 op04860613 := ⟨_,rfl⟩
  rw [← eq12] at a16
  have event12 : mkEvent s12 op04860613 = ⟨e.base + 12#64,frame e a,[],none⟩ := by
    change Event.mk s12.pc (s12.reg 2#5) [] none = _
    rw [pc12,sp12]
  have p12 := Segment.one (e:=e) (i:=op04860613) (s:=s12) rfl rfl hs12 eq12 a16
  rw [event12] at p12
  have pc16 : s16.pc = e.base + 16#64 := by
    rw [eq12]
    change s12.pc + BitVec.ofNat 64 4 = _
    rw [pc12,BitVec.add_assoc] <;> rfl
  have reg16 : ∀ g, g ≠ 0#5 → g ≠ 12#5 → s16.reg g = s12.reg g := by
    intro g nz ne;rw [eq12]
    exact cpuPut_reg_ne (cpuAdvance s12 4) nz ne (s12.reg 12#5 + 72#64)
  have save16 := regKept (r:=12#5) (by decide) save12 reg16
  have val16 : s16.reg 12#5 = s12.reg 12#5 + 72#64 := by
    rw [eq12]
    exact cpuPut_reg_eq (cpuAdvance s12 4) (r:=12#5) (by decide) (s12.reg 12#5 + 72#64)
  have set16 : s16.reg 12#5 = addr (a.block+72) := by rw [val16,reg12,reg10,reg8,reg6,reg4,reg2 _ (by decide) (by decide),arg2];exact (BitVec.ofNat_add ..).symm
  have mem16 : s16.mem = s12.mem := by rw [eq12] <;> rfl
  have out16 : Outside e s16 := by intro p np;rw [mem16];exact out12 p np
  have sp16 : s16.reg 2#5 = frame e a := by rw [reg16 _ (by decide) (by decide),sp12]

  have H16 := active h v b16 a16 (textOf h v out16)
  obtain ⟨u20,hs16,b20,a20⟩ := execute H16 pc16 (at16 l) (retireUpper H16 l.high)
  obtain ⟨s20,eq16⟩ : ∃ y, y = cpuStep s16 (iAuipc l.high) := ⟨_,rfl⟩
  rw [← eq16] at a20
  have event16 : mkEvent s16 (iAuipc l.high) = ⟨e.base + 16#64,frame e a,[],none⟩ := by
    change Event.mk s16.pc (s16.reg 2#5) [] none = _
    rw [pc16,sp16]
  have p16 := Segment.one (e:=e) (i:=(iAuipc l.high)) (s:=s16) rfl rfl hs16 eq16 a20
  rw [event16] at p16
  have pc20 : s20.pc = e.base + 20#64 := by
    rw [eq16]
    change s16.pc + BitVec.ofNat 64 4 = _
    rw [pc16,BitVec.add_assoc] <;> rfl
  have reg20 : ∀ g, g ≠ 0#5 → g ≠ 1#5 → s20.reg g = s16.reg g := by
    intro g nz ne;rw [eq16]
    exact cpuPut_reg_ne (cpuAdvance s16 4) nz ne (s16.pc + (l.high +++ 0#12).signExtend 64)
  have save20 := regKept (r:=1#5) (by decide) save16 reg20
  have val20 : s20.reg 1#5 = s16.pc + (l.high +++ 0#12).signExtend 64 := by
    rw [eq16]
    exact cpuPut_reg_eq (cpuAdvance s16 4) (r:=1#5) (by decide) (s16.pc + (l.high +++ 0#12).signExtend 64)
  have set20 : s20.reg 1#5 = e.base + 16#64 + (l.high.signExtend 64 <<< 12) := by rw [val20,pc16,signExtend_auipc_shift]
  have mem20 : s20.mem = s16.mem := by rw [eq16] <;> rfl
  have out20 : Outside e s20 := by intro p np;rw [mem20];exact out16 p np
  have sp20 : s20.reg 2#5 = frame e a := by rw [reg20 _ (by decide) (by decide),sp16]

  have H20 := active h v b20 a20 (textOf h v out20)
  have land : s20.reg 1#5 + l.low.signExtend 64 = l.target := by rw [set20];exact h.reachable
  have even : (s20.reg 1#5 + l.low.signExtend 64).toNat % 2 = 0 := by rw [land];have := h.aligned;omega
  obtain ⟨u24,hs20,b24,a24⟩ := execute H20 pc20 (at20 l) (retireLower H20 l.low even)
  obtain ⟨s24,eq20⟩ : ∃ y, y = cpuStep s20 (iJalr l.low) := ⟨_,rfl⟩
  rw [← eq20] at a24
  have event20 : mkEvent s20 (iJalr l.low) = ⟨e.base + 20#64,frame e a,[],some l.target⟩ := by
    change Event.mk s20.pc (s20.reg 2#5) [] (some (Sail.BitVec.update (s20.reg 1#5 + l.low.signExtend 64) 0 0#1)) = _
    rw [pc20,sp20,sail_update_even _ even,land]
  have reg24 : ∀ g, g ≠ 0#5 → g ≠ 1#5 → s24.reg g = s20.reg g := by
    intro g nz ne;rw [eq20]
    exact cpuPut_reg_ne s20 nz ne ((cpuAdvance s20 4).pc)
  have save24 := regKept (r:=1#5) (by decide) save20 reg24
  have val24 : s24.reg 1#5 = (cpuAdvance s20 4).pc := by
    rw [eq20]
    exact cpuPut_reg_eq s20 (r:=1#5) (by decide) ((cpuAdvance s20 4).pc)
  have set24 : s24.reg 1#5 = e.base + 24#64 := by rw [val24];change s20.pc + 4#64 = _;rw [pc20,BitVec.add_assoc] <;> rfl
  have mem24 : s24.mem = s20.mem := by rw [eq20] <;> rfl
  have out24 : Outside e s24 := by intro p np;rw [mem24];exact out20 p np
  have sp24 : s24.reg 2#5 = frame e a := by rw [reg24 _ (by decide) (by decide),sp20]

  refine ⟨u24,s24,⟨b24,a24,?_,sp24,?_,?_,?_,?_,?_,fun q st _ => out24 q st⟩,save24,set24,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [eq20];change Sail.BitVec.update (s20.reg 1#5 + l.low.signExtend 64) 0 0#1 = _;rw [sail_update_even _ even,land]
  · rw [set24];have := (placed h v).2.1;bv_omega
  · rw [reg24 _ (by decide) (by decide),reg20 _ (by decide) (by decide),reg16 _ (by decide) (by decide),reg12,reg10,reg8,reg6,reg4,reg2 _ (by decide) (by decide),arg0]
  · rw [reg24 _ (by decide) (by decide),reg20 _ (by decide) (by decide),reg16 _ (by decide) (by decide),reg12,reg10,reg8,reg6,reg4,reg2 _ (by decide) (by decide),arg1]
  · rw [reg24 _ (by decide) (by decide),reg20 _ (by decide) (by decide),set16]
  · rw [reg24 _ (by decide) (by decide),reg20 _ (by decide) (by decide),reg16 _ (by decide) (by decide),reg12,reg10,reg8,reg6,reg4,reg2 _ (by decide) (by decide),arg3]
  · rw [mem24,
        mem20,
        mem16,
        mem12,
        otherRead v _ 24 0 (by change 24+8 ≤ 48;decide) (by change 0+8 ≤ 48;decide) (by decide),
        mem10,
        otherRead v _ 16 0 (by change 16+8 ≤ 48;decide) (by change 0+8 ≤ 48;decide) (by decide),
        mem8,
        otherRead v _ 8 0 (by change 8+8 ≤ 48;decide) (by change 0+8 ≤ 48;decide) (by decide),
        mem6,
        selfRead v _ 0 (by change 0+8 ≤ 48;decide)] <;> rfl
  · rw [mem24,
        mem20,
        mem16,
        mem12,
        otherRead v _ 24 8 (by change 24+8 ≤ 48;decide) (by change 8+8 ≤ 48;decide) (by decide),
        mem10,
        otherRead v _ 16 8 (by change 16+8 ≤ 48;decide) (by change 8+8 ≤ 48;decide) (by decide),
        mem8,
        selfRead v _ 8 (by change 8+8 ≤ 48;decide)] <;> rfl
  · rw [mem24,
        mem20,
        mem16,
        mem12,
        otherRead v _ 24 16 (by change 24+8 ≤ 48;decide) (by change 16+8 ≤ 48;decide) (by decide),
        mem10,
        selfRead v _ 16 (by change 16+8 ≤ 48;decide)] <;> rfl
  · rw [mem24,
        mem20,
        mem16,
        mem12,
        selfRead v _ 24 (by change 24+8 ≤ 48;decide)] <;> rfl
  · rw [mem24,
        mem20,
        mem16,
        mem12,
        otherRead v _ 24 32 (by change 24+8 ≤ 48;decide) (by change 32+8 ≤ 48;decide) (by decide),
        mem10,
        otherRead v _ 16 32 (by change 16+8 ≤ 48;decide) (by change 32+8 ≤ 48;decide) (by decide),
        mem8,
        otherRead v _ 8 32 (by change 8+8 ≤ 48;decide) (by change 32+8 ≤ 48;decide) (by decide),
        mem6,
        otherRead v _ 0 32 (by change 0+8 ≤ 48;decide) (by change 32+8 ≤ 48;decide) (by decide),
        mem4,
        selfRead v _ 32 (by change 32+8 ≤ 48;decide)] <;> rfl

  · intro w t xs z f ys call tail
    have go : Walk e.canRead u20 s20 z f (mkEvent s20 (iJalr l.low) :: xs ++ ys) :=
      .call rfl hs20 eq20 a24 call tail
    rw [event20] at go
    exact (p0.join (p2.join (p4.join (p6.join (p8.join (p10.join (p12.join (p16)))))))) go

end Lantern.Proofs.RISCV64.NodeEntryServing
