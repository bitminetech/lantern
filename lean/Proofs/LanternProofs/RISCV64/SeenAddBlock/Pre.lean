import LanternProofs.RISCV64.SeenAddBlock.Packed

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBlock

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

open Lantern.Reference.SeenAddBlock

set_option maxRecDepth 16000
set_option maxHeartbeats 4200000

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
    ⟨e.base + 2#64,frame e a,[⟨true,cell e a 96,8⟩],none⟩,
    ⟨e.base + 4#64,frame e a,[⟨false,addr a.payload,8⟩],none⟩,
    ⟨e.base + 6#64,frame e a,[⟨false,addr a.slot,8⟩],none⟩,
    ⟨e.base + 8#64,frame e a,[⟨true,cell e a 0,8⟩],none⟩,
    ⟨e.base + 10#64,frame e a,[⟨true,cell e a 8,8⟩],none⟩,
    ⟨e.base + 12#64,frame e a,[⟨true,cell e a 16,8⟩],none⟩,
    ⟨e.base + 14#64,frame e a,[⟨true,cell e a 24,8⟩],none⟩,
    ⟨e.base + 16#64,frame e a,[⟨false,addr (a.seen+40),8⟩],none⟩,
    ⟨e.base + 20#64,frame e a,[⟨false,addr (a.seen+48),8⟩],none⟩,
    ⟨e.base + 24#64,frame e a,[],none⟩,
    ⟨e.base + 26#64,frame e a,[],none⟩,
    ⟨e.base + 30#64,frame e a,[],none⟩,
    ⟨e.base + 32#64,frame e a,[⟨true,cell e a 64,8⟩],none⟩,
    ⟨e.base + 36#64,frame e a,[⟨true,cell e a 72,8⟩],none⟩,
    ⟨e.base + 40#64,frame e a,[⟨true,cell e a 88,8⟩],none⟩,
    ⟨e.base + 42#64,frame e a,[⟨false,addr (a.root+0),8⟩],none⟩,
    ⟨e.base + 46#64,frame e a,[⟨false,addr (a.root+8),8⟩],none⟩,
    ⟨e.base + 50#64,frame e a,[⟨true,cell e a 32,8⟩],none⟩,
    ⟨e.base + 54#64,frame e a,[⟨true,cell e a 40,8⟩],none⟩,
    ⟨e.base + 58#64,frame e a,[⟨false,addr (a.root+16),8⟩],none⟩,
    ⟨e.base + 62#64,frame e a,[⟨false,addr (a.root+24),8⟩],none⟩,
    ⟨e.base + 66#64,frame e a,[⟨true,cell e a 48,8⟩],none⟩,
    ⟨e.base + 70#64,frame e a,[⟨true,cell e a 56,8⟩],none⟩,
    ⟨e.base + 74#64,frame e a,[],none⟩,
    ⟨e.base + 76#64,frame e a,[],none⟩,
    ⟨e.base + 80#64,frame e a,[],none⟩,
    ⟨e.base + 84#64,frame e a,[],some l.target⟩]


structure Pre (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (u : SailMachine) (s : CPU) : Prop where
  ready : Ready e m a l u s
  saved : Saved e s
  packed : Packed e m a s
  caller : read64Mem s.mem (cell e a 96) = e.cpu.reg 1#5
  lift : ∀ {w t xs z f ys}, RootLookup.SailWalk e.canRead u s w t xs → Walk e.canRead w t z f ys →
    Walk e.canRead e.sail e.cpu z f (firstTrace e a l ++ (xs ++ ys))

theorem beginCall (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) : ∃ u s, Pre e m a l u s := by
  let s0 := e.cpu
  let u0 := e.sail
  have b0 : ScalarBoard u0 := h.board ▸ v.board
  have a0 : StateAgrees e.canRead u0 s0 := h.view ▸ v.view
  have ld0 : Loaded e l s0 := (placed h v).2.2
  have pc0 : s0.pc = e.base + 0#64 := by have q := v.pc; rw [h.entry] at q; exact q
  have sp0 : s0.reg 2#5 = sp e := rfl
  have save0 : Saved e s0 := fun _ _ _ => rfl
  have arg0 : s0.reg 10#5 = addr a.seen := v.argRegs 0 (by simp [argsList])
  have arg1 : s0.reg 11#5 = addr a.root := v.argRegs 1 (by simp [argsList])
  have arg2 : s0.reg 12#5 = addr a.payload := v.argRegs 2 (by simp [argsList])
  have arg3 : s0.reg 13#5 = addr a.slot := v.argRegs 3 (by simp [argsList])
  have argRA : s0.reg 1#5 = e.cpu.reg 1#5 := rfl
  have out0 : Outside e s0 := fun _ _ => rfl
  have dim := dims a
  have H0 := active h v b0 a0 (textOf h v out0)
  obtain ⟨u2,hs0,b2,a2⟩ := execute H0 pc0 (at0 l) (retire_7159 H0)
  obtain ⟨s2,eq0⟩ : ∃ y, y = cpuStep s0 op7159 := ⟨_,rfl⟩
  rw [← eq0] at a2
  have event0 : mkEvent s0 op7159 = ⟨e.base + 0#64,sp e,[],none⟩ := by
    change Event.mk s0.pc (s0.reg 2#5) [] none = _
    rw [pc0,sp0]
  have p0 := Segment.one (e:=e) (i:=op7159) (s:=s0) rfl rfl hs0 eq0 a2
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
  have ad2 : s2.reg 2#5 + 96#64 = cell e a 96 := by
    rw [sp2] <;> rfl
  obtain ⟨u4,hs2,b4,a4⟩ := execute H2 pc2 (at2 l) (retire_f086 H2 (by rw [ad2];exact cellWin v 96 (by omega)) (by rw [ad2];exact cellAligned v 96 (by omega) (by decide)))
  obtain ⟨s4,eq2⟩ : ∃ y, y = cpuStep s2 opf086 := ⟨_,rfl⟩
  rw [← eq2] at a4
  have event2 : mkEvent s2 opf086 = ⟨e.base + 2#64,frame e a,[⟨true,cell e a 96,8⟩],none⟩ := by
    change Event.mk s2.pc (s2.reg 2#5) [⟨true,s2.reg 2#5 + 96#64,8⟩] none = _
    rw [ad2,pc2,sp2]
  have p2 := Segment.one (e:=e) (i:=opf086) (s:=s2) rfl rfl hs2 eq2 a4
  rw [event2] at p2
  have pc4 : s4.pc = e.base + 4#64 := by
    rw [eq2]
    change s2.pc + BitVec.ofNat 64 2 = _
    rw [pc2,BitVec.add_assoc] <;> rfl
  have reg4 : ∀ g, s4.reg g = s2.reg g := by intro g;rw [eq2] <;> rfl
  have save4 : Saved e s4 := by intro g hg nz;rw [reg4];exact save2 g hg nz
  have mem4 : s4.mem = store64Mem s2.mem (cell e a 96) (e.cpu.reg 1#5) := by
    rw [eq2]
    change store64Mem s2.mem (s2.reg 2#5 + 96#64) (s2.reg 1#5) = _
    rw [ad2,reg2 _ (by decide) (by decide),argRA] <;> rfl
  have out4 := frameWrite (t:=s4) v out2 96 (by omega) _ mem4
  have sp4 : s4.reg 2#5 = frame e a := by rw [reg4,sp2]

  have H4 := active h v b4 a4 (textOf h v out4)
  have ad4 : s4.reg 12#5 + 0#64 = addr a.payload := by
    rw [reg4,reg2 _ (by decide) (by decide),arg2];rw [BitVec.add_zero]
  obtain ⟨win4,al4,rd4,ld4⟩ := readOriginal h v out4 a.payload ent.pay
  obtain ⟨u6,hs4,b6,a6⟩ := execute H4 pc4 (at4 l) (retire_6210 H4 (by rw [ad4];exact win4) (by rw [ad4];exact al4) (by rw [ad4];exact rd4))
  obtain ⟨s6,eq4⟩ : ∃ y, y = cpuStep s4 op6210 := ⟨_,rfl⟩
  rw [← eq4] at a6
  have event4 : mkEvent s4 op6210 = ⟨e.base + 4#64,frame e a,[⟨false,addr a.payload,8⟩],none⟩ := by
    change Event.mk s4.pc (s4.reg 2#5) [⟨false,s4.reg 12#5 + 0#64,8⟩] none = _
    rw [ad4,pc4,sp4]
  have p4 := Segment.one (e:=e) (i:=op6210) (s:=s4) rfl rfl hs4 eq4 a6
  rw [event4] at p4
  have pc6 : s6.pc = e.base + 6#64 := by
    rw [eq4]
    change s4.pc + BitVec.ofNat 64 2 = _
    rw [pc4,BitVec.add_assoc] <;> rfl
  have reg6 : ∀ g, g ≠ 0#5 → g ≠ 12#5 → s6.reg g = s4.reg g := by
    intro g nz ne;rw [eq4]
    exact cpuPut_reg_ne (cpuAdvance s4 2) nz ne (read64Mem s4.mem (s4.reg 12#5 + 0#64))
  have save6 := regKept (r:=12#5) (by decide) save4 reg6
  have val6 : s6.reg 12#5 = read64Mem s4.mem (s4.reg 12#5 + 0#64) := by
    rw [eq4]
    exact cpuPut_reg_eq (cpuAdvance s4 2) (r:=12#5) (by decide) (read64Mem s4.mem (s4.reg 12#5 + 0#64))
  have set6 : s6.reg 12#5 = addr (u64At m a.payload) := by rw [val6,ad4,ld4]
  have mem6 : s6.mem = s4.mem := by rw [eq4] <;> rfl
  have out6 : Outside e s6 := by intro p np;rw [mem6];exact out4 p np
  have sp6 : s6.reg 2#5 = frame e a := by rw [reg6 _ (by decide) (by decide),sp4]

  have H6 := active h v b6 a6 (textOf h v out6)
  have ad6 : s6.reg 13#5 + 0#64 = addr a.slot := by
    rw [reg6 _ (by decide) (by decide),reg4,reg2 _ (by decide) (by decide),arg3];rw [BitVec.add_zero]
  obtain ⟨win6,al6,rd6,ld6⟩ := readOriginal h v out6 a.slot ent.time
  obtain ⟨u8,hs6,b8,a8⟩ := execute H6 pc6 (at6 l) (retire_6294 H6 (by rw [ad6];exact win6) (by rw [ad6];exact al6) (by rw [ad6];exact rd6))
  obtain ⟨s8,eq6⟩ : ∃ y, y = cpuStep s6 op6294 := ⟨_,rfl⟩
  rw [← eq6] at a8
  have event6 : mkEvent s6 op6294 = ⟨e.base + 6#64,frame e a,[⟨false,addr a.slot,8⟩],none⟩ := by
    change Event.mk s6.pc (s6.reg 2#5) [⟨false,s6.reg 13#5 + 0#64,8⟩] none = _
    rw [ad6,pc6,sp6]
  have p6 := Segment.one (e:=e) (i:=op6294) (s:=s6) rfl rfl hs6 eq6 a8
  rw [event6] at p6
  have pc8 : s8.pc = e.base + 8#64 := by
    rw [eq6]
    change s6.pc + BitVec.ofNat 64 2 = _
    rw [pc6,BitVec.add_assoc] <;> rfl
  have reg8 : ∀ g, g ≠ 0#5 → g ≠ 13#5 → s8.reg g = s6.reg g := by
    intro g nz ne;rw [eq6]
    exact cpuPut_reg_ne (cpuAdvance s6 2) nz ne (read64Mem s6.mem (s6.reg 13#5 + 0#64))
  have save8 := regKept (r:=13#5) (by decide) save6 reg8
  have val8 : s8.reg 13#5 = read64Mem s6.mem (s6.reg 13#5 + 0#64) := by
    rw [eq6]
    exact cpuPut_reg_eq (cpuAdvance s6 2) (r:=13#5) (by decide) (read64Mem s6.mem (s6.reg 13#5 + 0#64))
  have set8 : s8.reg 13#5 = addr (u64At m a.slot) := by rw [val8,ad6,ld6]
  have mem8 : s8.mem = s6.mem := by rw [eq6] <;> rfl
  have out8 : Outside e s8 := by intro p np;rw [mem8];exact out6 p np
  have sp8 : s8.reg 2#5 = frame e a := by rw [reg8 _ (by decide) (by decide),sp6]

  have H8 := active h v b8 a8 (textOf h v out8)
  have ad8 : s8.reg 2#5 + 0#64 = cell e a 0 := by
    rw [sp8] <;> rfl
  obtain ⟨u10,hs8,b10,a10⟩ := execute H8 pc8 (at8 l) (retire_e02a H8 (by rw [ad8];exact cellWin v 0 (by omega)) (by rw [ad8];exact cellAligned v 0 (by omega) (by decide)))
  obtain ⟨s10,eq8⟩ : ∃ y, y = cpuStep s8 ope02a := ⟨_,rfl⟩
  rw [← eq8] at a10
  have event8 : mkEvent s8 ope02a = ⟨e.base + 8#64,frame e a,[⟨true,cell e a 0,8⟩],none⟩ := by
    change Event.mk s8.pc (s8.reg 2#5) [⟨true,s8.reg 2#5 + 0#64,8⟩] none = _
    rw [ad8,pc8,sp8]
  have p8 := Segment.one (e:=e) (i:=ope02a) (s:=s8) rfl rfl hs8 eq8 a10
  rw [event8] at p8
  have pc10 : s10.pc = e.base + 10#64 := by
    rw [eq8]
    change s8.pc + BitVec.ofNat 64 2 = _
    rw [pc8,BitVec.add_assoc] <;> rfl
  have reg10 : ∀ g, s10.reg g = s8.reg g := by intro g;rw [eq8] <;> rfl
  have save10 : Saved e s10 := by intro g hg nz;rw [reg10];exact save8 g hg nz
  have mem10 : s10.mem = store64Mem s8.mem (cell e a 0) (addr a.seen) := by
    rw [eq8]
    change store64Mem s8.mem (s8.reg 2#5 + 0#64) (s8.reg 10#5) = _
    rw [ad8,reg8 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg4,reg2 _ (by decide) (by decide),arg0] <;> rfl
  have out10 := frameWrite (t:=s10) v out8 0 (by omega) _ mem10
  have sp10 : s10.reg 2#5 = frame e a := by rw [reg10,sp8]

  have H10 := active h v b10 a10 (textOf h v out10)
  have ad10 : s10.reg 2#5 + 8#64 = cell e a 8 := by
    rw [sp10] <;> rfl
  obtain ⟨u12,hs10,b12,a12⟩ := execute H10 pc10 (at10 l) (retire_e42e H10 (by rw [ad10];exact cellWin v 8 (by omega)) (by rw [ad10];exact cellAligned v 8 (by omega) (by decide)))
  obtain ⟨s12,eq10⟩ : ∃ y, y = cpuStep s10 ope42e := ⟨_,rfl⟩
  rw [← eq10] at a12
  have event10 : mkEvent s10 ope42e = ⟨e.base + 10#64,frame e a,[⟨true,cell e a 8,8⟩],none⟩ := by
    change Event.mk s10.pc (s10.reg 2#5) [⟨true,s10.reg 2#5 + 8#64,8⟩] none = _
    rw [ad10,pc10,sp10]
  have p10 := Segment.one (e:=e) (i:=ope42e) (s:=s10) rfl rfl hs10 eq10 a12
  rw [event10] at p10
  have pc12 : s12.pc = e.base + 12#64 := by
    rw [eq10]
    change s10.pc + BitVec.ofNat 64 2 = _
    rw [pc10,BitVec.add_assoc] <;> rfl
  have reg12 : ∀ g, s12.reg g = s10.reg g := by intro g;rw [eq10] <;> rfl
  have save12 : Saved e s12 := by intro g hg nz;rw [reg12];exact save10 g hg nz
  have mem12 : s12.mem = store64Mem s10.mem (cell e a 8) (addr a.root) := by
    rw [eq10]
    change store64Mem s10.mem (s10.reg 2#5 + 8#64) (s10.reg 11#5) = _
    rw [ad10,reg10,reg8 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg4,reg2 _ (by decide) (by decide),arg1] <;> rfl
  have out12 := frameWrite (t:=s12) v out10 8 (by omega) _ mem12
  have sp12 : s12.reg 2#5 = frame e a := by rw [reg12,sp10]

  have H12 := active h v b12 a12 (textOf h v out12)
  have ad12 : s12.reg 2#5 + 16#64 = cell e a 16 := by
    rw [sp12] <;> rfl
  obtain ⟨u14,hs12,b14,a14⟩ := execute H12 pc12 (at12 l) (retire_e832 H12 (by rw [ad12];exact cellWin v 16 (by omega)) (by rw [ad12];exact cellAligned v 16 (by omega) (by decide)))
  obtain ⟨s14,eq12⟩ : ∃ y, y = cpuStep s12 ope832 := ⟨_,rfl⟩
  rw [← eq12] at a14
  have event12 : mkEvent s12 ope832 = ⟨e.base + 12#64,frame e a,[⟨true,cell e a 16,8⟩],none⟩ := by
    change Event.mk s12.pc (s12.reg 2#5) [⟨true,s12.reg 2#5 + 16#64,8⟩] none = _
    rw [ad12,pc12,sp12]
  have p12 := Segment.one (e:=e) (i:=ope832) (s:=s12) rfl rfl hs12 eq12 a14
  rw [event12] at p12
  have pc14 : s14.pc = e.base + 14#64 := by
    rw [eq12]
    change s12.pc + BitVec.ofNat 64 2 = _
    rw [pc12,BitVec.add_assoc] <;> rfl
  have reg14 : ∀ g, s14.reg g = s12.reg g := by intro g;rw [eq12] <;> rfl
  have save14 : Saved e s14 := by intro g hg nz;rw [reg14];exact save12 g hg nz
  have mem14 : s14.mem = store64Mem s12.mem (cell e a 16) (addr (u64At m a.payload)) := by
    rw [eq12]
    change store64Mem s12.mem (s12.reg 2#5 + 16#64) (s12.reg 12#5) = _
    rw [ad12,reg12,reg10,reg8 _ (by decide) (by decide),set6] <;> rfl
  have out14 := frameWrite (t:=s14) v out12 16 (by omega) _ mem14
  have sp14 : s14.reg 2#5 = frame e a := by rw [reg14,sp12]

  have H14 := active h v b14 a14 (textOf h v out14)
  have ad14 : s14.reg 2#5 + 24#64 = cell e a 24 := by
    rw [sp14] <;> rfl
  obtain ⟨u16,hs14,b16,a16⟩ := execute H14 pc14 (at14 l) (retire_ec36 H14 (by rw [ad14];exact cellWin v 24 (by omega)) (by rw [ad14];exact cellAligned v 24 (by omega) (by decide)))
  obtain ⟨s16,eq14⟩ : ∃ y, y = cpuStep s14 opec36 := ⟨_,rfl⟩
  rw [← eq14] at a16
  have event14 : mkEvent s14 opec36 = ⟨e.base + 14#64,frame e a,[⟨true,cell e a 24,8⟩],none⟩ := by
    change Event.mk s14.pc (s14.reg 2#5) [⟨true,s14.reg 2#5 + 24#64,8⟩] none = _
    rw [ad14,pc14,sp14]
  have p14 := Segment.one (e:=e) (i:=opec36) (s:=s14) rfl rfl hs14 eq14 a16
  rw [event14] at p14
  have pc16 : s16.pc = e.base + 16#64 := by
    rw [eq14]
    change s14.pc + BitVec.ofNat 64 2 = _
    rw [pc14,BitVec.add_assoc] <;> rfl
  have reg16 : ∀ g, s16.reg g = s14.reg g := by intro g;rw [eq14] <;> rfl
  have save16 : Saved e s16 := by intro g hg nz;rw [reg16];exact save14 g hg nz
  have mem16 : s16.mem = store64Mem s14.mem (cell e a 24) (addr (u64At m a.slot)) := by
    rw [eq14]
    change store64Mem s14.mem (s14.reg 2#5 + 24#64) (s14.reg 13#5) = _
    rw [ad14,reg14,reg12,reg10,set8] <;> rfl
  have out16 := frameWrite (t:=s16) v out14 24 (by omega) _ mem16
  have sp16 : s16.reg 2#5 = frame e a := by rw [reg16,sp14]

  have H16 := active h v b16 a16 (textOf h v out16)
  have ad16 : s16.reg 10#5 + 40#64 = addr (a.seen+40) := by
    rw [reg16,reg14,reg12,reg10,reg8 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg4,reg2 _ (by decide) (by decide),arg0];exact (BitVec.ofNat_add ..).symm
  obtain ⟨win16,al16,rd16,ld16⟩ := readOriginal h v out16 (a.seen+40) (ent.header 40 (by decide) (by decide))
  obtain ⟨u20,hs16,b20,a20⟩ := execute H16 pc16 (at16 l) (retire_02853283 H16 (by rw [ad16];exact win16) (by rw [ad16];exact al16) (by rw [ad16];exact rd16))
  obtain ⟨s20,eq16⟩ : ∃ y, y = cpuStep s16 op02853283 := ⟨_,rfl⟩
  rw [← eq16] at a20
  have event16 : mkEvent s16 op02853283 = ⟨e.base + 16#64,frame e a,[⟨false,addr (a.seen+40),8⟩],none⟩ := by
    change Event.mk s16.pc (s16.reg 2#5) [⟨false,s16.reg 10#5 + 40#64,8⟩] none = _
    rw [ad16,pc16,sp16]
  have p16 := Segment.one (e:=e) (i:=op02853283) (s:=s16) rfl rfl hs16 eq16 a20
  rw [event16] at p16
  have pc20 : s20.pc = e.base + 20#64 := by
    rw [eq16]
    change s16.pc + BitVec.ofNat 64 4 = _
    rw [pc16,BitVec.add_assoc] <;> rfl
  have reg20 : ∀ g, g ≠ 0#5 → g ≠ 5#5 → s20.reg g = s16.reg g := by
    intro g nz ne;rw [eq16]
    exact cpuPut_reg_ne (cpuAdvance s16 4) nz ne (read64Mem s16.mem (s16.reg 10#5 + 40#64))
  have save20 := regKept (r:=5#5) (by decide) save16 reg20
  have val20 : s20.reg 5#5 = read64Mem s16.mem (s16.reg 10#5 + 40#64) := by
    rw [eq16]
    exact cpuPut_reg_eq (cpuAdvance s16 4) (r:=5#5) (by decide) (read64Mem s16.mem (s16.reg 10#5 + 40#64))
  have set20 : s20.reg 5#5 = addr a.blocks := by rw [val20,ad16,ld16];rw [ent.blocksEq]
  have mem20 : s20.mem = s16.mem := by rw [eq16] <;> rfl
  have out20 : Outside e s20 := by intro p np;rw [mem20];exact out16 p np
  have sp20 : s20.reg 2#5 = frame e a := by rw [reg20 _ (by decide) (by decide),sp16]

  have H20 := active h v b20 a20 (textOf h v out20)
  have ad20 : s20.reg 10#5 + 48#64 = addr (a.seen+48) := by
    rw [reg20 _ (by decide) (by decide),reg16,reg14,reg12,reg10,reg8 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg4,reg2 _ (by decide) (by decide),arg0];exact (BitVec.ofNat_add ..).symm
  obtain ⟨win20,al20,rd20,ld20⟩ := readOriginal h v out20 (a.seen+48) (ent.header 48 (by decide) (by decide))
  obtain ⟨u24,hs20,b24,a24⟩ := execute H20 pc20 (at20 l) (retire_03053303 H20 (by rw [ad20];exact win20) (by rw [ad20];exact al20) (by rw [ad20];exact rd20))
  obtain ⟨s24,eq20⟩ : ∃ y, y = cpuStep s20 op03053303 := ⟨_,rfl⟩
  rw [← eq20] at a24
  have event20 : mkEvent s20 op03053303 = ⟨e.base + 20#64,frame e a,[⟨false,addr (a.seen+48),8⟩],none⟩ := by
    change Event.mk s20.pc (s20.reg 2#5) [⟨false,s20.reg 10#5 + 48#64,8⟩] none = _
    rw [ad20,pc20,sp20]
  have p20 := Segment.one (e:=e) (i:=op03053303) (s:=s20) rfl rfl hs20 eq20 a24
  rw [event20] at p20
  have pc24 : s24.pc = e.base + 24#64 := by
    rw [eq20]
    change s20.pc + BitVec.ofNat 64 4 = _
    rw [pc20,BitVec.add_assoc] <;> rfl
  have reg24 : ∀ g, g ≠ 0#5 → g ≠ 6#5 → s24.reg g = s20.reg g := by
    intro g nz ne;rw [eq20]
    exact cpuPut_reg_ne (cpuAdvance s20 4) nz ne (read64Mem s20.mem (s20.reg 10#5 + 48#64))
  have save24 := regKept (r:=6#5) (by decide) save20 reg24
  have val24 : s24.reg 6#5 = read64Mem s20.mem (s20.reg 10#5 + 48#64) := by
    rw [eq20]
    exact cpuPut_reg_eq (cpuAdvance s20 4) (r:=6#5) (by decide) (read64Mem s20.mem (s20.reg 10#5 + 48#64))
  have set24 : s24.reg 6#5 = addr a.count := by rw [val24,ad20,ld20];exact congrArg addr ent.countEq
  have mem24 : s24.mem = s20.mem := by rw [eq20] <;> rfl
  have out24 : Outside e s24 := by intro p np;rw [mem24];exact out20 p np
  have sp24 : s24.reg 2#5 = frame e a := by rw [reg24 _ (by decide) (by decide),sp20]

  have H24 := active h v b24 a24 (textOf h v out24)
  obtain ⟨u26,hs24,b26,a26⟩ := execute H24 pc24 (at24 l) (retire_9516 H24)
  obtain ⟨s26,eq24⟩ : ∃ y, y = cpuStep s24 op9516 := ⟨_,rfl⟩
  rw [← eq24] at a26
  have event24 : mkEvent s24 op9516 = ⟨e.base + 24#64,frame e a,[],none⟩ := by
    change Event.mk s24.pc (s24.reg 2#5) [] none = _
    rw [pc24,sp24]
  have p24 := Segment.one (e:=e) (i:=op9516) (s:=s24) rfl rfl hs24 eq24 a26
  rw [event24] at p24
  have pc26 : s26.pc = e.base + 26#64 := by
    rw [eq24]
    change s24.pc + BitVec.ofNat 64 2 = _
    rw [pc24,BitVec.add_assoc] <;> rfl
  have reg26 : ∀ g, g ≠ 0#5 → g ≠ 10#5 → s26.reg g = s24.reg g := by
    intro g nz ne;rw [eq24]
    exact cpuPut_reg_ne (cpuAdvance s24 2) nz ne (s24.reg 10#5 + s24.reg 5#5)
  have save26 := regKept (r:=10#5) (by decide) save24 reg26
  have val26 : s26.reg 10#5 = s24.reg 10#5 + s24.reg 5#5 := by
    rw [eq24]
    exact cpuPut_reg_eq (cpuAdvance s24 2) (r:=10#5) (by decide) (s24.reg 10#5 + s24.reg 5#5)
  have set26 : s26.reg 10#5 = addr (table a) := by rw [val26,reg24 _ (by decide) (by decide),reg20 _ (by decide) (by decide),reg16,reg14,reg12,reg10,reg8 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg4,reg2 _ (by decide) (by decide),arg0,reg24 _ (by decide) (by decide),set20];exact (BitVec.ofNat_add ..).symm
  have mem26 : s26.mem = s24.mem := by rw [eq24] <;> rfl
  have out26 : Outside e s26 := by intro p np;rw [mem26];exact out24 p np
  have sp26 : s26.reg 2#5 = frame e a := by rw [reg26 _ (by decide) (by decide),sp24]

  have H26 := active h v b26 a26 (textOf h v out26)
  obtain ⟨u30,hs26,b30,a30⟩ := execute H26 pc26 (at26 l) (retire_03000393 H26)
  obtain ⟨s30,eq26⟩ : ∃ y, y = cpuStep s26 op03000393 := ⟨_,rfl⟩
  rw [← eq26] at a30
  have event26 : mkEvent s26 op03000393 = ⟨e.base + 26#64,frame e a,[],none⟩ := by
    change Event.mk s26.pc (s26.reg 2#5) [] none = _
    rw [pc26,sp26]
  have p26 := Segment.one (e:=e) (i:=op03000393) (s:=s26) rfl rfl hs26 eq26 a30
  rw [event26] at p26
  have pc30 : s30.pc = e.base + 30#64 := by
    rw [eq26]
    change s26.pc + BitVec.ofNat 64 4 = _
    rw [pc26,BitVec.add_assoc] <;> rfl
  have reg30 : ∀ g, g ≠ 0#5 → g ≠ 7#5 → s30.reg g = s26.reg g := by
    intro g nz ne;rw [eq26]
    exact cpuPut_reg_ne (cpuAdvance s26 4) nz ne (s26.reg 0#5 + 48#64)
  have save30 := regKept (r:=7#5) (by decide) save26 reg30
  have val30 : s30.reg 7#5 = s26.reg 0#5 + 48#64 := by
    rw [eq26]
    exact cpuPut_reg_eq (cpuAdvance s26 4) (r:=7#5) (by decide) (s26.reg 0#5 + 48#64)
  have set30 : s30.reg 7#5 = 48#64 := by rw [val30] <;> rfl
  have mem30 : s30.mem = s26.mem := by rw [eq26] <;> rfl
  have out30 : Outside e s30 := by intro p np;rw [mem30];exact out26 p np
  have sp30 : s30.reg 2#5 = frame e a := by rw [reg30 _ (by decide) (by decide),sp26]

  have H30 := active h v b30 a30 (textOf h v out30)
  obtain ⟨u32,hs30,b32,a32⟩ := execute H30 pc30 (at30 l) (retire_1010 H30)
  obtain ⟨s32,eq30⟩ : ∃ y, y = cpuStep s30 op1010 := ⟨_,rfl⟩
  rw [← eq30] at a32
  have event30 : mkEvent s30 op1010 = ⟨e.base + 30#64,frame e a,[],none⟩ := by
    change Event.mk s30.pc (s30.reg 2#5) [] none = _
    rw [pc30,sp30]
  have p30 := Segment.one (e:=e) (i:=op1010) (s:=s30) rfl rfl hs30 eq30 a32
  rw [event30] at p30
  have pc32 : s32.pc = e.base + 32#64 := by
    rw [eq30]
    change s30.pc + BitVec.ofNat 64 2 = _
    rw [pc30,BitVec.add_assoc] <;> rfl
  have reg32 : ∀ g, g ≠ 0#5 → g ≠ 12#5 → s32.reg g = s30.reg g := by
    intro g nz ne;rw [eq30]
    exact cpuPut_reg_ne (cpuAdvance s30 2) nz ne (s30.reg 2#5 + 32#64)
  have save32 := regKept (r:=12#5) (by decide) save30 reg32
  have val32 : s32.reg 12#5 = s30.reg 2#5 + 32#64 := by
    rw [eq30]
    exact cpuPut_reg_eq (cpuAdvance s30 2) (r:=12#5) (by decide) (s30.reg 2#5 + 32#64)
  have set32 : s32.reg 12#5 = cell e a 32 := by rw [val32,sp30] <;> rfl
  have mem32 : s32.mem = s30.mem := by rw [eq30] <;> rfl
  have out32 : Outside e s32 := by intro p np;rw [mem32];exact out30 p np
  have sp32 : s32.reg 2#5 = frame e a := by rw [reg32 _ (by decide) (by decide),sp30]

  have H32 := active h v b32 a32 (textOf h v out32)
  have ad32 : s32.reg 12#5 + 32#64 = cell e a 64 := by
    rw [set32];unfold cell;rw [BitVec.add_assoc] <;> rfl
  obtain ⟨u36,hs32,b36,a36⟩ := execute H32 pc32 (at32 l) (retire_02663023 H32 (by rw [ad32];exact cellWin v 64 (by omega)) (by rw [ad32];exact cellAligned v 64 (by omega) (by decide)))
  obtain ⟨s36,eq32⟩ : ∃ y, y = cpuStep s32 op02663023 := ⟨_,rfl⟩
  rw [← eq32] at a36
  have event32 : mkEvent s32 op02663023 = ⟨e.base + 32#64,frame e a,[⟨true,cell e a 64,8⟩],none⟩ := by
    change Event.mk s32.pc (s32.reg 2#5) [⟨true,s32.reg 12#5 + 32#64,8⟩] none = _
    rw [ad32,pc32,sp32]
  have p32 := Segment.one (e:=e) (i:=op02663023) (s:=s32) rfl rfl hs32 eq32 a36
  rw [event32] at p32
  have pc36 : s36.pc = e.base + 36#64 := by
    rw [eq32]
    change s32.pc + BitVec.ofNat 64 4 = _
    rw [pc32,BitVec.add_assoc] <;> rfl
  have reg36 : ∀ g, s36.reg g = s32.reg g := by intro g;rw [eq32] <;> rfl
  have save36 : Saved e s36 := by intro g hg nz;rw [reg36];exact save32 g hg nz
  have mem36 : s36.mem = store64Mem s32.mem (cell e a 64) (addr a.count) := by
    rw [eq32]
    change store64Mem s32.mem (s32.reg 12#5 + 32#64) (s32.reg 6#5) = _
    rw [ad32,reg32 _ (by decide) (by decide),reg30 _ (by decide) (by decide),reg26 _ (by decide) (by decide),set24] <;> rfl
  have out36 := frameWrite (t:=s36) v out32 64 (by omega) _ mem36
  have sp36 : s36.reg 2#5 = frame e a := by rw [reg36,sp32]

  have H36 := active h v b36 a36 (textOf h v out36)
  have ad36 : s36.reg 12#5 + 40#64 = cell e a 72 := by
    rw [reg36,set32];unfold cell;rw [BitVec.add_assoc] <;> rfl
  obtain ⟨u40,hs36,b40,a40⟩ := execute H36 pc36 (at36 l) (retire_02763423 H36 (by rw [ad36];exact cellWin v 72 (by omega)) (by rw [ad36];exact cellAligned v 72 (by omega) (by decide)))
  obtain ⟨s40,eq36⟩ : ∃ y, y = cpuStep s36 op02763423 := ⟨_,rfl⟩
  rw [← eq36] at a40
  have event36 : mkEvent s36 op02763423 = ⟨e.base + 36#64,frame e a,[⟨true,cell e a 72,8⟩],none⟩ := by
    change Event.mk s36.pc (s36.reg 2#5) [⟨true,s36.reg 12#5 + 40#64,8⟩] none = _
    rw [ad36,pc36,sp36]
  have p36 := Segment.one (e:=e) (i:=op02763423) (s:=s36) rfl rfl hs36 eq36 a40
  rw [event36] at p36
  have pc40 : s40.pc = e.base + 40#64 := by
    rw [eq36]
    change s36.pc + BitVec.ofNat 64 4 = _
    rw [pc36,BitVec.add_assoc] <;> rfl
  have reg40 : ∀ g, s40.reg g = s36.reg g := by intro g;rw [eq36] <;> rfl
  have save40 : Saved e s40 := by intro g hg nz;rw [reg40];exact save36 g hg nz
  have mem40 : s40.mem = store64Mem s36.mem (cell e a 72) (48#64) := by
    rw [eq36]
    change store64Mem s36.mem (s36.reg 12#5 + 40#64) (s36.reg 7#5) = _
    rw [ad36,reg36,reg32 _ (by decide) (by decide),set30] <;> rfl
  have out40 := frameWrite (t:=s40) v out36 72 (by omega) _ mem40
  have sp40 : s40.reg 2#5 = frame e a := by rw [reg40,sp36]

  have H40 := active h v b40 a40 (textOf h v out40)
  have ad40 : s40.reg 12#5 + 56#64 = cell e a 88 := by
    rw [reg40,reg36,set32];unfold cell;rw [BitVec.add_assoc] <;> rfl
  obtain ⟨u42,hs40,b42,a42⟩ := execute H40 pc40 (at40 l) (retire_fe08 H40 (by rw [ad40];exact cellWin v 88 (by omega)) (by rw [ad40];exact cellAligned v 88 (by omega) (by decide)))
  obtain ⟨s42,eq40⟩ : ∃ y, y = cpuStep s40 opfe08 := ⟨_,rfl⟩
  rw [← eq40] at a42
  have event40 : mkEvent s40 opfe08 = ⟨e.base + 40#64,frame e a,[⟨true,cell e a 88,8⟩],none⟩ := by
    change Event.mk s40.pc (s40.reg 2#5) [⟨true,s40.reg 12#5 + 56#64,8⟩] none = _
    rw [ad40,pc40,sp40]
  have p40 := Segment.one (e:=e) (i:=opfe08) (s:=s40) rfl rfl hs40 eq40 a42
  rw [event40] at p40
  have pc42 : s42.pc = e.base + 42#64 := by
    rw [eq40]
    change s40.pc + BitVec.ofNat 64 2 = _
    rw [pc40,BitVec.add_assoc] <;> rfl
  have reg42 : ∀ g, s42.reg g = s40.reg g := by intro g;rw [eq40] <;> rfl
  have save42 : Saved e s42 := by intro g hg nz;rw [reg42];exact save40 g hg nz
  have mem42 : s42.mem = store64Mem s40.mem (cell e a 88) (addr (table a)) := by
    rw [eq40]
    change store64Mem s40.mem (s40.reg 12#5 + 56#64) (s40.reg 10#5) = _
    rw [ad40,reg40,reg36,reg32 _ (by decide) (by decide),reg30 _ (by decide) (by decide),set26] <;> rfl
  have out42 := frameWrite (t:=s42) v out40 88 (by omega) _ mem42
  have sp42 : s42.reg 2#5 = frame e a := by rw [reg42,sp40]

  have H42 := active h v b42 a42 (textOf h v out42)
  have ad42 : s42.reg 11#5 + 0#64 = addr (a.root+0) := by
    rw [reg42,reg40,reg36,reg32 _ (by decide) (by decide),reg30 _ (by decide) (by decide),reg26 _ (by decide) (by decide),reg24 _ (by decide) (by decide),reg20 _ (by decide) (by decide),reg16,reg14,reg12,reg10,reg8 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg4,reg2 _ (by decide) (by decide),arg1];exact (BitVec.ofNat_add ..).symm
  obtain ⟨win42,al42,rd42,ld42⟩ := readOriginal h v out42 (a.root+0) (ent.key 0 (by decide) (by decide))
  obtain ⟨u46,hs42,b46,a46⟩ := execute H42 pc42 (at42 l) (retire_0005b283 H42 (by rw [ad42];exact win42) (by rw [ad42];exact al42) (by rw [ad42];exact rd42))
  obtain ⟨s46,eq42⟩ : ∃ y, y = cpuStep s42 op0005b283 := ⟨_,rfl⟩
  rw [← eq42] at a46
  have event42 : mkEvent s42 op0005b283 = ⟨e.base + 42#64,frame e a,[⟨false,addr (a.root+0),8⟩],none⟩ := by
    change Event.mk s42.pc (s42.reg 2#5) [⟨false,s42.reg 11#5 + 0#64,8⟩] none = _
    rw [ad42,pc42,sp42]
  have p42 := Segment.one (e:=e) (i:=op0005b283) (s:=s42) rfl rfl hs42 eq42 a46
  rw [event42] at p42
  have pc46 : s46.pc = e.base + 46#64 := by
    rw [eq42]
    change s42.pc + BitVec.ofNat 64 4 = _
    rw [pc42,BitVec.add_assoc] <;> rfl
  have reg46 : ∀ g, g ≠ 0#5 → g ≠ 5#5 → s46.reg g = s42.reg g := by
    intro g nz ne;rw [eq42]
    exact cpuPut_reg_ne (cpuAdvance s42 4) nz ne (read64Mem s42.mem (s42.reg 11#5 + 0#64))
  have save46 := regKept (r:=5#5) (by decide) save42 reg46
  have val46 : s46.reg 5#5 = read64Mem s42.mem (s42.reg 11#5 + 0#64) := by
    rw [eq42]
    exact cpuPut_reg_eq (cpuAdvance s42 4) (r:=5#5) (by decide) (read64Mem s42.mem (s42.reg 11#5 + 0#64))
  have set46 : s46.reg 5#5 = addr (u64At m (a.root+0)) := by rw [val46,ad42,ld42]
  have mem46 : s46.mem = s42.mem := by rw [eq42] <;> rfl
  have out46 : Outside e s46 := by intro p np;rw [mem46];exact out42 p np
  have sp46 : s46.reg 2#5 = frame e a := by rw [reg46 _ (by decide) (by decide),sp42]

  have H46 := active h v b46 a46 (textOf h v out46)
  have ad46 : s46.reg 11#5 + 8#64 = addr (a.root+8) := by
    rw [reg46 _ (by decide) (by decide),reg42,reg40,reg36,reg32 _ (by decide) (by decide),reg30 _ (by decide) (by decide),reg26 _ (by decide) (by decide),reg24 _ (by decide) (by decide),reg20 _ (by decide) (by decide),reg16,reg14,reg12,reg10,reg8 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg4,reg2 _ (by decide) (by decide),arg1];exact (BitVec.ofNat_add ..).symm
  obtain ⟨win46,al46,rd46,ld46⟩ := readOriginal h v out46 (a.root+8) (ent.key 8 (by decide) (by decide))
  obtain ⟨u50,hs46,b50,a50⟩ := execute H46 pc46 (at46 l) (retire_0085b303 H46 (by rw [ad46];exact win46) (by rw [ad46];exact al46) (by rw [ad46];exact rd46))
  obtain ⟨s50,eq46⟩ : ∃ y, y = cpuStep s46 op0085b303 := ⟨_,rfl⟩
  rw [← eq46] at a50
  have event46 : mkEvent s46 op0085b303 = ⟨e.base + 46#64,frame e a,[⟨false,addr (a.root+8),8⟩],none⟩ := by
    change Event.mk s46.pc (s46.reg 2#5) [⟨false,s46.reg 11#5 + 8#64,8⟩] none = _
    rw [ad46,pc46,sp46]
  have p46 := Segment.one (e:=e) (i:=op0085b303) (s:=s46) rfl rfl hs46 eq46 a50
  rw [event46] at p46
  have pc50 : s50.pc = e.base + 50#64 := by
    rw [eq46]
    change s46.pc + BitVec.ofNat 64 4 = _
    rw [pc46,BitVec.add_assoc] <;> rfl
  have reg50 : ∀ g, g ≠ 0#5 → g ≠ 6#5 → s50.reg g = s46.reg g := by
    intro g nz ne;rw [eq46]
    exact cpuPut_reg_ne (cpuAdvance s46 4) nz ne (read64Mem s46.mem (s46.reg 11#5 + 8#64))
  have save50 := regKept (r:=6#5) (by decide) save46 reg50
  have val50 : s50.reg 6#5 = read64Mem s46.mem (s46.reg 11#5 + 8#64) := by
    rw [eq46]
    exact cpuPut_reg_eq (cpuAdvance s46 4) (r:=6#5) (by decide) (read64Mem s46.mem (s46.reg 11#5 + 8#64))
  have set50 : s50.reg 6#5 = addr (u64At m (a.root+8)) := by rw [val50,ad46,ld46]
  have mem50 : s50.mem = s46.mem := by rw [eq46] <;> rfl
  have out50 : Outside e s50 := by intro p np;rw [mem50];exact out46 p np
  have sp50 : s50.reg 2#5 = frame e a := by rw [reg50 _ (by decide) (by decide),sp46]

  have H50 := active h v b50 a50 (textOf h v out50)
  have ad50 : s50.reg 12#5 + 0#64 = cell e a 32 := by
    rw [reg50 _ (by decide) (by decide),reg46 _ (by decide) (by decide),reg42,reg40,reg36,set32];unfold cell;rw [BitVec.add_assoc] <;> rfl
  obtain ⟨u54,hs50,b54,a54⟩ := execute H50 pc50 (at50 l) (retire_00563023 H50 (by rw [ad50];exact cellWin v 32 (by omega)) (by rw [ad50];exact cellAligned v 32 (by omega) (by decide)))
  obtain ⟨s54,eq50⟩ : ∃ y, y = cpuStep s50 op00563023 := ⟨_,rfl⟩
  rw [← eq50] at a54
  have event50 : mkEvent s50 op00563023 = ⟨e.base + 50#64,frame e a,[⟨true,cell e a 32,8⟩],none⟩ := by
    change Event.mk s50.pc (s50.reg 2#5) [⟨true,s50.reg 12#5 + 0#64,8⟩] none = _
    rw [ad50,pc50,sp50]
  have p50 := Segment.one (e:=e) (i:=op00563023) (s:=s50) rfl rfl hs50 eq50 a54
  rw [event50] at p50
  have pc54 : s54.pc = e.base + 54#64 := by
    rw [eq50]
    change s50.pc + BitVec.ofNat 64 4 = _
    rw [pc50,BitVec.add_assoc] <;> rfl
  have reg54 : ∀ g, s54.reg g = s50.reg g := by intro g;rw [eq50] <;> rfl
  have save54 : Saved e s54 := by intro g hg nz;rw [reg54];exact save50 g hg nz
  have mem54 : s54.mem = store64Mem s50.mem (cell e a 32) (addr (u64At m (a.root+0))) := by
    rw [eq50]
    change store64Mem s50.mem (s50.reg 12#5 + 0#64) (s50.reg 5#5) = _
    rw [ad50,reg50 _ (by decide) (by decide),set46] <;> rfl
  have out54 := frameWrite (t:=s54) v out50 32 (by omega) _ mem54
  have sp54 : s54.reg 2#5 = frame e a := by rw [reg54,sp50]

  have H54 := active h v b54 a54 (textOf h v out54)
  have ad54 : s54.reg 12#5 + 8#64 = cell e a 40 := by
    rw [reg54,reg50 _ (by decide) (by decide),reg46 _ (by decide) (by decide),reg42,reg40,reg36,set32];unfold cell;rw [BitVec.add_assoc] <;> rfl
  obtain ⟨u58,hs54,b58,a58⟩ := execute H54 pc54 (at54 l) (retire_00663423 H54 (by rw [ad54];exact cellWin v 40 (by omega)) (by rw [ad54];exact cellAligned v 40 (by omega) (by decide)))
  obtain ⟨s58,eq54⟩ : ∃ y, y = cpuStep s54 op00663423 := ⟨_,rfl⟩
  rw [← eq54] at a58
  have event54 : mkEvent s54 op00663423 = ⟨e.base + 54#64,frame e a,[⟨true,cell e a 40,8⟩],none⟩ := by
    change Event.mk s54.pc (s54.reg 2#5) [⟨true,s54.reg 12#5 + 8#64,8⟩] none = _
    rw [ad54,pc54,sp54]
  have p54 := Segment.one (e:=e) (i:=op00663423) (s:=s54) rfl rfl hs54 eq54 a58
  rw [event54] at p54
  have pc58 : s58.pc = e.base + 58#64 := by
    rw [eq54]
    change s54.pc + BitVec.ofNat 64 4 = _
    rw [pc54,BitVec.add_assoc] <;> rfl
  have reg58 : ∀ g, s58.reg g = s54.reg g := by intro g;rw [eq54] <;> rfl
  have save58 : Saved e s58 := by intro g hg nz;rw [reg58];exact save54 g hg nz
  have mem58 : s58.mem = store64Mem s54.mem (cell e a 40) (addr (u64At m (a.root+8))) := by
    rw [eq54]
    change store64Mem s54.mem (s54.reg 12#5 + 8#64) (s54.reg 6#5) = _
    rw [ad54,reg54,set50] <;> rfl
  have out58 := frameWrite (t:=s58) v out54 40 (by omega) _ mem58
  have sp58 : s58.reg 2#5 = frame e a := by rw [reg58,sp54]

  have H58 := active h v b58 a58 (textOf h v out58)
  have ad58 : s58.reg 11#5 + 16#64 = addr (a.root+16) := by
    rw [reg58,reg54,reg50 _ (by decide) (by decide),reg46 _ (by decide) (by decide),reg42,reg40,reg36,reg32 _ (by decide) (by decide),reg30 _ (by decide) (by decide),reg26 _ (by decide) (by decide),reg24 _ (by decide) (by decide),reg20 _ (by decide) (by decide),reg16,reg14,reg12,reg10,reg8 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg4,reg2 _ (by decide) (by decide),arg1];exact (BitVec.ofNat_add ..).symm
  obtain ⟨win58,al58,rd58,ld58⟩ := readOriginal h v out58 (a.root+16) (ent.key 16 (by decide) (by decide))
  obtain ⟨u62,hs58,b62,a62⟩ := execute H58 pc58 (at58 l) (retire_0105b283 H58 (by rw [ad58];exact win58) (by rw [ad58];exact al58) (by rw [ad58];exact rd58))
  obtain ⟨s62,eq58⟩ : ∃ y, y = cpuStep s58 op0105b283 := ⟨_,rfl⟩
  rw [← eq58] at a62
  have event58 : mkEvent s58 op0105b283 = ⟨e.base + 58#64,frame e a,[⟨false,addr (a.root+16),8⟩],none⟩ := by
    change Event.mk s58.pc (s58.reg 2#5) [⟨false,s58.reg 11#5 + 16#64,8⟩] none = _
    rw [ad58,pc58,sp58]
  have p58 := Segment.one (e:=e) (i:=op0105b283) (s:=s58) rfl rfl hs58 eq58 a62
  rw [event58] at p58
  have pc62 : s62.pc = e.base + 62#64 := by
    rw [eq58]
    change s58.pc + BitVec.ofNat 64 4 = _
    rw [pc58,BitVec.add_assoc] <;> rfl
  have reg62 : ∀ g, g ≠ 0#5 → g ≠ 5#5 → s62.reg g = s58.reg g := by
    intro g nz ne;rw [eq58]
    exact cpuPut_reg_ne (cpuAdvance s58 4) nz ne (read64Mem s58.mem (s58.reg 11#5 + 16#64))
  have save62 := regKept (r:=5#5) (by decide) save58 reg62
  have val62 : s62.reg 5#5 = read64Mem s58.mem (s58.reg 11#5 + 16#64) := by
    rw [eq58]
    exact cpuPut_reg_eq (cpuAdvance s58 4) (r:=5#5) (by decide) (read64Mem s58.mem (s58.reg 11#5 + 16#64))
  have set62 : s62.reg 5#5 = addr (u64At m (a.root+16)) := by rw [val62,ad58,ld58]
  have mem62 : s62.mem = s58.mem := by rw [eq58] <;> rfl
  have out62 : Outside e s62 := by intro p np;rw [mem62];exact out58 p np
  have sp62 : s62.reg 2#5 = frame e a := by rw [reg62 _ (by decide) (by decide),sp58]

  have H62 := active h v b62 a62 (textOf h v out62)
  have ad62 : s62.reg 11#5 + 24#64 = addr (a.root+24) := by
    rw [reg62 _ (by decide) (by decide),reg58,reg54,reg50 _ (by decide) (by decide),reg46 _ (by decide) (by decide),reg42,reg40,reg36,reg32 _ (by decide) (by decide),reg30 _ (by decide) (by decide),reg26 _ (by decide) (by decide),reg24 _ (by decide) (by decide),reg20 _ (by decide) (by decide),reg16,reg14,reg12,reg10,reg8 _ (by decide) (by decide),reg6 _ (by decide) (by decide),reg4,reg2 _ (by decide) (by decide),arg1];exact (BitVec.ofNat_add ..).symm
  obtain ⟨win62,al62,rd62,ld62⟩ := readOriginal h v out62 (a.root+24) (ent.key 24 (by decide) (by decide))
  obtain ⟨u66,hs62,b66,a66⟩ := execute H62 pc62 (at62 l) (retire_0185b303 H62 (by rw [ad62];exact win62) (by rw [ad62];exact al62) (by rw [ad62];exact rd62))
  obtain ⟨s66,eq62⟩ : ∃ y, y = cpuStep s62 op0185b303 := ⟨_,rfl⟩
  rw [← eq62] at a66
  have event62 : mkEvent s62 op0185b303 = ⟨e.base + 62#64,frame e a,[⟨false,addr (a.root+24),8⟩],none⟩ := by
    change Event.mk s62.pc (s62.reg 2#5) [⟨false,s62.reg 11#5 + 24#64,8⟩] none = _
    rw [ad62,pc62,sp62]
  have p62 := Segment.one (e:=e) (i:=op0185b303) (s:=s62) rfl rfl hs62 eq62 a66
  rw [event62] at p62
  have pc66 : s66.pc = e.base + 66#64 := by
    rw [eq62]
    change s62.pc + BitVec.ofNat 64 4 = _
    rw [pc62,BitVec.add_assoc] <;> rfl
  have reg66 : ∀ g, g ≠ 0#5 → g ≠ 6#5 → s66.reg g = s62.reg g := by
    intro g nz ne;rw [eq62]
    exact cpuPut_reg_ne (cpuAdvance s62 4) nz ne (read64Mem s62.mem (s62.reg 11#5 + 24#64))
  have save66 := regKept (r:=6#5) (by decide) save62 reg66
  have val66 : s66.reg 6#5 = read64Mem s62.mem (s62.reg 11#5 + 24#64) := by
    rw [eq62]
    exact cpuPut_reg_eq (cpuAdvance s62 4) (r:=6#5) (by decide) (read64Mem s62.mem (s62.reg 11#5 + 24#64))
  have set66 : s66.reg 6#5 = addr (u64At m (a.root+24)) := by rw [val66,ad62,ld62]
  have mem66 : s66.mem = s62.mem := by rw [eq62] <;> rfl
  have out66 : Outside e s66 := by intro p np;rw [mem66];exact out62 p np
  have sp66 : s66.reg 2#5 = frame e a := by rw [reg66 _ (by decide) (by decide),sp62]

  have H66 := active h v b66 a66 (textOf h v out66)
  have ad66 : s66.reg 12#5 + 16#64 = cell e a 48 := by
    rw [reg66 _ (by decide) (by decide),reg62 _ (by decide) (by decide),reg58,reg54,reg50 _ (by decide) (by decide),reg46 _ (by decide) (by decide),reg42,reg40,reg36,set32];unfold cell;rw [BitVec.add_assoc] <;> rfl
  obtain ⟨u70,hs66,b70,a70⟩ := execute H66 pc66 (at66 l) (retire_00563823 H66 (by rw [ad66];exact cellWin v 48 (by omega)) (by rw [ad66];exact cellAligned v 48 (by omega) (by decide)))
  obtain ⟨s70,eq66⟩ : ∃ y, y = cpuStep s66 op00563823 := ⟨_,rfl⟩
  rw [← eq66] at a70
  have event66 : mkEvent s66 op00563823 = ⟨e.base + 66#64,frame e a,[⟨true,cell e a 48,8⟩],none⟩ := by
    change Event.mk s66.pc (s66.reg 2#5) [⟨true,s66.reg 12#5 + 16#64,8⟩] none = _
    rw [ad66,pc66,sp66]
  have p66 := Segment.one (e:=e) (i:=op00563823) (s:=s66) rfl rfl hs66 eq66 a70
  rw [event66] at p66
  have pc70 : s70.pc = e.base + 70#64 := by
    rw [eq66]
    change s66.pc + BitVec.ofNat 64 4 = _
    rw [pc66,BitVec.add_assoc] <;> rfl
  have reg70 : ∀ g, s70.reg g = s66.reg g := by intro g;rw [eq66] <;> rfl
  have save70 : Saved e s70 := by intro g hg nz;rw [reg70];exact save66 g hg nz
  have mem70 : s70.mem = store64Mem s66.mem (cell e a 48) (addr (u64At m (a.root+16))) := by
    rw [eq66]
    change store64Mem s66.mem (s66.reg 12#5 + 16#64) (s66.reg 5#5) = _
    rw [ad66,reg66 _ (by decide) (by decide),set62] <;> rfl
  have out70 := frameWrite (t:=s70) v out66 48 (by omega) _ mem70
  have sp70 : s70.reg 2#5 = frame e a := by rw [reg70,sp66]

  have H70 := active h v b70 a70 (textOf h v out70)
  have ad70 : s70.reg 12#5 + 24#64 = cell e a 56 := by
    rw [reg70,reg66 _ (by decide) (by decide),reg62 _ (by decide) (by decide),reg58,reg54,reg50 _ (by decide) (by decide),reg46 _ (by decide) (by decide),reg42,reg40,reg36,set32];unfold cell;rw [BitVec.add_assoc] <;> rfl
  obtain ⟨u74,hs70,b74,a74⟩ := execute H70 pc70 (at70 l) (retire_00663c23 H70 (by rw [ad70];exact cellWin v 56 (by omega)) (by rw [ad70];exact cellAligned v 56 (by omega) (by decide)))
  obtain ⟨s74,eq70⟩ : ∃ y, y = cpuStep s70 op00663c23 := ⟨_,rfl⟩
  rw [← eq70] at a74
  have event70 : mkEvent s70 op00663c23 = ⟨e.base + 70#64,frame e a,[⟨true,cell e a 56,8⟩],none⟩ := by
    change Event.mk s70.pc (s70.reg 2#5) [⟨true,s70.reg 12#5 + 24#64,8⟩] none = _
    rw [ad70,pc70,sp70]
  have p70 := Segment.one (e:=e) (i:=op00663c23) (s:=s70) rfl rfl hs70 eq70 a74
  rw [event70] at p70
  have pc74 : s74.pc = e.base + 74#64 := by
    rw [eq70]
    change s70.pc + BitVec.ofNat 64 4 = _
    rw [pc70,BitVec.add_assoc] <;> rfl
  have reg74 : ∀ g, s74.reg g = s70.reg g := by intro g;rw [eq70] <;> rfl
  have save74 : Saved e s74 := by intro g hg nz;rw [reg74];exact save70 g hg nz
  have mem74 : s74.mem = store64Mem s70.mem (cell e a 56) (addr (u64At m (a.root+24))) := by
    rw [eq70]
    change store64Mem s70.mem (s70.reg 12#5 + 24#64) (s70.reg 6#5) = _
    rw [ad70,reg70,set66] <;> rfl
  have out74 := frameWrite (t:=s74) v out70 56 (by omega) _ mem74
  have sp74 : s74.reg 2#5 = frame e a := by rw [reg74,sp70]

  have H74 := active h v b74 a74 (textOf h v out74)
  obtain ⟨u76,hs74,b76,a76⟩ := execute H74 pc74 (at74 l) (retire_85b2 H74)
  obtain ⟨s76,eq74⟩ : ∃ y, y = cpuStep s74 op85b2 := ⟨_,rfl⟩
  rw [← eq74] at a76
  have event74 : mkEvent s74 op85b2 = ⟨e.base + 74#64,frame e a,[],none⟩ := by
    change Event.mk s74.pc (s74.reg 2#5) [] none = _
    rw [pc74,sp74]
  have p74 := Segment.one (e:=e) (i:=op85b2) (s:=s74) rfl rfl hs74 eq74 a76
  rw [event74] at p74
  have pc76 : s76.pc = e.base + 76#64 := by
    rw [eq74]
    change s74.pc + BitVec.ofNat 64 2 = _
    rw [pc74,BitVec.add_assoc] <;> rfl
  have reg76 : ∀ g, g ≠ 0#5 → g ≠ 11#5 → s76.reg g = s74.reg g := by
    intro g nz ne;rw [eq74]
    exact cpuPut_reg_ne (cpuAdvance s74 2) nz ne (s74.reg 12#5)
  have save76 := regKept (r:=11#5) (by decide) save74 reg76
  have val76 : s76.reg 11#5 = s74.reg 12#5 := by
    rw [eq74]
    exact cpuPut_reg_eq (cpuAdvance s74 2) (r:=11#5) (by decide) (s74.reg 12#5)
  have set76 : s76.reg 11#5 = cell e a 32 := by rw [val76,reg74,reg70,reg66 _ (by decide) (by decide),reg62 _ (by decide) (by decide),reg58,reg54,reg50 _ (by decide) (by decide),reg46 _ (by decide) (by decide),reg42,reg40,reg36,set32]
  have mem76 : s76.mem = s74.mem := by rw [eq74] <;> rfl
  have out76 : Outside e s76 := by intro p np;rw [mem76];exact out74 p np
  have sp76 : s76.reg 2#5 = frame e a := by rw [reg76 _ (by decide) (by decide),sp74]

  have H76 := active h v b76 a76 (textOf h v out76)
  obtain ⟨u80,hs76,b80,a80⟩ := execute H76 pc76 (at76 l) (retire_03060613 H76)
  obtain ⟨s80,eq76⟩ : ∃ y, y = cpuStep s76 op03060613 := ⟨_,rfl⟩
  rw [← eq76] at a80
  have event76 : mkEvent s76 op03060613 = ⟨e.base + 76#64,frame e a,[],none⟩ := by
    change Event.mk s76.pc (s76.reg 2#5) [] none = _
    rw [pc76,sp76]
  have p76 := Segment.one (e:=e) (i:=op03060613) (s:=s76) rfl rfl hs76 eq76 a80
  rw [event76] at p76
  have pc80 : s80.pc = e.base + 80#64 := by
    rw [eq76]
    change s76.pc + BitVec.ofNat 64 4 = _
    rw [pc76,BitVec.add_assoc] <;> rfl
  have reg80 : ∀ g, g ≠ 0#5 → g ≠ 12#5 → s80.reg g = s76.reg g := by
    intro g nz ne;rw [eq76]
    exact cpuPut_reg_ne (cpuAdvance s76 4) nz ne (s76.reg 12#5 + 48#64)
  have save80 := regKept (r:=12#5) (by decide) save76 reg80
  have val80 : s80.reg 12#5 = s76.reg 12#5 + 48#64 := by
    rw [eq76]
    exact cpuPut_reg_eq (cpuAdvance s76 4) (r:=12#5) (by decide) (s76.reg 12#5 + 48#64)
  have set80 : s80.reg 12#5 = cell e a 80 := by rw [val80,reg76 _ (by decide) (by decide),reg74,reg70,reg66 _ (by decide) (by decide),reg62 _ (by decide) (by decide),reg58,reg54,reg50 _ (by decide) (by decide),reg46 _ (by decide) (by decide),reg42,reg40,reg36,set32];unfold cell;rw [BitVec.add_assoc] <;> rfl
  have mem80 : s80.mem = s76.mem := by rw [eq76] <;> rfl
  have out80 : Outside e s80 := by intro p np;rw [mem80];exact out76 p np
  have sp80 : s80.reg 2#5 = frame e a := by rw [reg80 _ (by decide) (by decide),sp76]

  have H80 := active h v b80 a80 (textOf h v out80)
  obtain ⟨u84,hs80,b84,a84⟩ := execute H80 pc80 (at80 l) (retireUpper H80 l.high)
  obtain ⟨s84,eq80⟩ : ∃ y, y = cpuStep s80 (iAuipc l.high) := ⟨_,rfl⟩
  rw [← eq80] at a84
  have event80 : mkEvent s80 (iAuipc l.high) = ⟨e.base + 80#64,frame e a,[],none⟩ := by
    change Event.mk s80.pc (s80.reg 2#5) [] none = _
    rw [pc80,sp80]
  have p80 := Segment.one (e:=e) (i:=(iAuipc l.high)) (s:=s80) rfl rfl hs80 eq80 a84
  rw [event80] at p80
  have pc84 : s84.pc = e.base + 84#64 := by
    rw [eq80]
    change s80.pc + BitVec.ofNat 64 4 = _
    rw [pc80,BitVec.add_assoc] <;> rfl
  have reg84 : ∀ g, g ≠ 0#5 → g ≠ 1#5 → s84.reg g = s80.reg g := by
    intro g nz ne;rw [eq80]
    exact cpuPut_reg_ne (cpuAdvance s80 4) nz ne (s80.pc + (l.high +++ 0#12).signExtend 64)
  have save84 := regKept (r:=1#5) (by decide) save80 reg84
  have val84 : s84.reg 1#5 = s80.pc + (l.high +++ 0#12).signExtend 64 := by
    rw [eq80]
    exact cpuPut_reg_eq (cpuAdvance s80 4) (r:=1#5) (by decide) (s80.pc + (l.high +++ 0#12).signExtend 64)
  have set84 : s84.reg 1#5 = e.base + 80#64 + (l.high.signExtend 64 <<< 12) := by rw [val84,pc80,signExtend_auipc_shift]
  have mem84 : s84.mem = s80.mem := by rw [eq80] <;> rfl
  have out84 : Outside e s84 := by intro p np;rw [mem84];exact out80 p np
  have sp84 : s84.reg 2#5 = frame e a := by rw [reg84 _ (by decide) (by decide),sp80]

  have H84 := active h v b84 a84 (textOf h v out84)
  have land : s84.reg 1#5 + l.low.signExtend 64 = l.target := by rw [set84];exact h.reachable
  have even : (s84.reg 1#5 + l.low.signExtend 64).toNat % 2 = 0 := by rw [land];have := h.aligned;omega
  obtain ⟨u88,hs84,b88,a88⟩ := execute H84 pc84 (at84 l) (retireLower H84 l.low even)
  obtain ⟨s88,eq84⟩ : ∃ y, y = cpuStep s84 (iJalr l.low) := ⟨_,rfl⟩
  rw [← eq84] at a88
  have event84 : mkEvent s84 (iJalr l.low) = ⟨e.base + 84#64,frame e a,[],some l.target⟩ := by
    change Event.mk s84.pc (s84.reg 2#5) [] (some (Sail.BitVec.update (s84.reg 1#5 + l.low.signExtend 64) 0 0#1)) = _
    rw [pc84,sp84,sail_update_even _ even,land]
  have reg88 : ∀ g, g ≠ 0#5 → g ≠ 1#5 → s88.reg g = s84.reg g := by
    intro g nz ne;rw [eq84]
    exact cpuPut_reg_ne s84 nz ne ((cpuAdvance s84 4).pc)
  have save88 := regKept (r:=1#5) (by decide) save84 reg88
  have val88 : s88.reg 1#5 = (cpuAdvance s84 4).pc := by
    rw [eq84]
    exact cpuPut_reg_eq s84 (r:=1#5) (by decide) ((cpuAdvance s84 4).pc)
  have set88 : s88.reg 1#5 = e.base + 88#64 := by rw [val88];change s84.pc + 4#64 = _;rw [pc84,BitVec.add_assoc] <;> rfl
  have mem88 : s88.mem = s84.mem := by rw [eq84] <;> rfl
  have out88 : Outside e s88 := by intro p np;rw [mem88];exact out84 p np
  have sp88 : s88.reg 2#5 = frame e a := by rw [reg88 _ (by decide) (by decide),sp84]

  have packed : Packed e m a s88 := by
    constructor
    · rw [mem88,
        mem84,
        mem80,
        mem76,
        mem74,
        otherRead v _ 56 0 (by change 56+8 ≤ 112;decide) (by change 0+8 ≤ 112;decide) (by decide),
        mem70,
        otherRead v _ 48 0 (by change 48+8 ≤ 112;decide) (by change 0+8 ≤ 112;decide) (by decide),
        mem66,
        mem62,
        mem58,
        otherRead v _ 40 0 (by change 40+8 ≤ 112;decide) (by change 0+8 ≤ 112;decide) (by decide),
        mem54,
        otherRead v _ 32 0 (by change 32+8 ≤ 112;decide) (by change 0+8 ≤ 112;decide) (by decide),
        mem50,
        mem46,
        mem42,
        otherRead v _ 88 0 (by change 88+8 ≤ 112;decide) (by change 0+8 ≤ 112;decide) (by decide),
        mem40,
        otherRead v _ 72 0 (by change 72+8 ≤ 112;decide) (by change 0+8 ≤ 112;decide) (by decide),
        mem36,
        otherRead v _ 64 0 (by change 64+8 ≤ 112;decide) (by change 0+8 ≤ 112;decide) (by decide),
        mem32,
        mem30,
        mem26,
        mem24,
        mem20,
        mem16,
        otherRead v _ 24 0 (by change 24+8 ≤ 112;decide) (by change 0+8 ≤ 112;decide) (by decide),
        mem14,
        otherRead v _ 16 0 (by change 16+8 ≤ 112;decide) (by change 0+8 ≤ 112;decide) (by decide),
        mem12,
        otherRead v _ 8 0 (by change 8+8 ≤ 112;decide) (by change 0+8 ≤ 112;decide) (by decide),
        mem10,
        selfRead v _ 0 (by change 0+8 ≤ 112;decide)] <;> rfl
    · rw [mem88,
        mem84,
        mem80,
        mem76,
        mem74,
        otherRead v _ 56 8 (by change 56+8 ≤ 112;decide) (by change 8+8 ≤ 112;decide) (by decide),
        mem70,
        otherRead v _ 48 8 (by change 48+8 ≤ 112;decide) (by change 8+8 ≤ 112;decide) (by decide),
        mem66,
        mem62,
        mem58,
        otherRead v _ 40 8 (by change 40+8 ≤ 112;decide) (by change 8+8 ≤ 112;decide) (by decide),
        mem54,
        otherRead v _ 32 8 (by change 32+8 ≤ 112;decide) (by change 8+8 ≤ 112;decide) (by decide),
        mem50,
        mem46,
        mem42,
        otherRead v _ 88 8 (by change 88+8 ≤ 112;decide) (by change 8+8 ≤ 112;decide) (by decide),
        mem40,
        otherRead v _ 72 8 (by change 72+8 ≤ 112;decide) (by change 8+8 ≤ 112;decide) (by decide),
        mem36,
        otherRead v _ 64 8 (by change 64+8 ≤ 112;decide) (by change 8+8 ≤ 112;decide) (by decide),
        mem32,
        mem30,
        mem26,
        mem24,
        mem20,
        mem16,
        otherRead v _ 24 8 (by change 24+8 ≤ 112;decide) (by change 8+8 ≤ 112;decide) (by decide),
        mem14,
        otherRead v _ 16 8 (by change 16+8 ≤ 112;decide) (by change 8+8 ≤ 112;decide) (by decide),
        mem12,
        selfRead v _ 8 (by change 8+8 ≤ 112;decide)] <;> rfl
    · rw [mem88,
        mem84,
        mem80,
        mem76,
        mem74,
        otherRead v _ 56 16 (by change 56+8 ≤ 112;decide) (by change 16+8 ≤ 112;decide) (by decide),
        mem70,
        otherRead v _ 48 16 (by change 48+8 ≤ 112;decide) (by change 16+8 ≤ 112;decide) (by decide),
        mem66,
        mem62,
        mem58,
        otherRead v _ 40 16 (by change 40+8 ≤ 112;decide) (by change 16+8 ≤ 112;decide) (by decide),
        mem54,
        otherRead v _ 32 16 (by change 32+8 ≤ 112;decide) (by change 16+8 ≤ 112;decide) (by decide),
        mem50,
        mem46,
        mem42,
        otherRead v _ 88 16 (by change 88+8 ≤ 112;decide) (by change 16+8 ≤ 112;decide) (by decide),
        mem40,
        otherRead v _ 72 16 (by change 72+8 ≤ 112;decide) (by change 16+8 ≤ 112;decide) (by decide),
        mem36,
        otherRead v _ 64 16 (by change 64+8 ≤ 112;decide) (by change 16+8 ≤ 112;decide) (by decide),
        mem32,
        mem30,
        mem26,
        mem24,
        mem20,
        mem16,
        otherRead v _ 24 16 (by change 24+8 ≤ 112;decide) (by change 16+8 ≤ 112;decide) (by decide),
        mem14,
        selfRead v _ 16 (by change 16+8 ≤ 112;decide)] <;> rfl
    · rw [mem88,
        mem84,
        mem80,
        mem76,
        mem74,
        otherRead v _ 56 24 (by change 56+8 ≤ 112;decide) (by change 24+8 ≤ 112;decide) (by decide),
        mem70,
        otherRead v _ 48 24 (by change 48+8 ≤ 112;decide) (by change 24+8 ≤ 112;decide) (by decide),
        mem66,
        mem62,
        mem58,
        otherRead v _ 40 24 (by change 40+8 ≤ 112;decide) (by change 24+8 ≤ 112;decide) (by decide),
        mem54,
        otherRead v _ 32 24 (by change 32+8 ≤ 112;decide) (by change 24+8 ≤ 112;decide) (by decide),
        mem50,
        mem46,
        mem42,
        otherRead v _ 88 24 (by change 88+8 ≤ 112;decide) (by change 24+8 ≤ 112;decide) (by decide),
        mem40,
        otherRead v _ 72 24 (by change 72+8 ≤ 112;decide) (by change 24+8 ≤ 112;decide) (by decide),
        mem36,
        otherRead v _ 64 24 (by change 64+8 ≤ 112;decide) (by change 24+8 ≤ 112;decide) (by decide),
        mem32,
        mem30,
        mem26,
        mem24,
        mem20,
        mem16,
        selfRead v _ 24 (by change 24+8 ≤ 112;decide)] <;> rfl
    · rw [mem88,
        mem84,
        mem80,
        mem76,
        mem74,
        otherRead v _ 56 32 (by change 56+8 ≤ 112;decide) (by change 32+8 ≤ 112;decide) (by decide),
        mem70,
        otherRead v _ 48 32 (by change 48+8 ≤ 112;decide) (by change 32+8 ≤ 112;decide) (by decide),
        mem66,
        mem62,
        mem58,
        otherRead v _ 40 32 (by change 40+8 ≤ 112;decide) (by change 32+8 ≤ 112;decide) (by decide),
        mem54,
        selfRead v _ 32 (by change 32+8 ≤ 112;decide)] <;> rfl
    · rw [mem88,
        mem84,
        mem80,
        mem76,
        mem74,
        otherRead v _ 56 40 (by change 56+8 ≤ 112;decide) (by change 40+8 ≤ 112;decide) (by decide),
        mem70,
        otherRead v _ 48 40 (by change 48+8 ≤ 112;decide) (by change 40+8 ≤ 112;decide) (by decide),
        mem66,
        mem62,
        mem58,
        selfRead v _ 40 (by change 40+8 ≤ 112;decide)] <;> rfl
    · rw [mem88,
        mem84,
        mem80,
        mem76,
        mem74,
        otherRead v _ 56 48 (by change 56+8 ≤ 112;decide) (by change 48+8 ≤ 112;decide) (by decide),
        mem70,
        selfRead v _ 48 (by change 48+8 ≤ 112;decide)] <;> rfl
    · rw [mem88,
        mem84,
        mem80,
        mem76,
        mem74,
        selfRead v _ 56 (by change 56+8 ≤ 112;decide)] <;> rfl
    · rw [mem88,
        mem84,
        mem80,
        mem76,
        mem74,
        otherRead v _ 56 64 (by change 56+8 ≤ 112;decide) (by change 64+8 ≤ 112;decide) (by decide),
        mem70,
        otherRead v _ 48 64 (by change 48+8 ≤ 112;decide) (by change 64+8 ≤ 112;decide) (by decide),
        mem66,
        mem62,
        mem58,
        otherRead v _ 40 64 (by change 40+8 ≤ 112;decide) (by change 64+8 ≤ 112;decide) (by decide),
        mem54,
        otherRead v _ 32 64 (by change 32+8 ≤ 112;decide) (by change 64+8 ≤ 112;decide) (by decide),
        mem50,
        mem46,
        mem42,
        otherRead v _ 88 64 (by change 88+8 ≤ 112;decide) (by change 64+8 ≤ 112;decide) (by decide),
        mem40,
        otherRead v _ 72 64 (by change 72+8 ≤ 112;decide) (by change 64+8 ≤ 112;decide) (by decide),
        mem36,
        selfRead v _ 64 (by change 64+8 ≤ 112;decide)] <;> rfl
    · rw [mem88,
        mem84,
        mem80,
        mem76,
        mem74,
        otherRead v _ 56 72 (by change 56+8 ≤ 112;decide) (by change 72+8 ≤ 112;decide) (by decide),
        mem70,
        otherRead v _ 48 72 (by change 48+8 ≤ 112;decide) (by change 72+8 ≤ 112;decide) (by decide),
        mem66,
        mem62,
        mem58,
        otherRead v _ 40 72 (by change 40+8 ≤ 112;decide) (by change 72+8 ≤ 112;decide) (by decide),
        mem54,
        otherRead v _ 32 72 (by change 32+8 ≤ 112;decide) (by change 72+8 ≤ 112;decide) (by decide),
        mem50,
        mem46,
        mem42,
        otherRead v _ 88 72 (by change 88+8 ≤ 112;decide) (by change 72+8 ≤ 112;decide) (by decide),
        mem40,
        selfRead v _ 72 (by change 72+8 ≤ 112;decide)] <;> rfl
    · rw [mem88,
        mem84,
        mem80,
        mem76,
        mem74,
        otherRead v _ 56 88 (by change 56+8 ≤ 112;decide) (by change 88+8 ≤ 112;decide) (by decide),
        mem70,
        otherRead v _ 48 88 (by change 48+8 ≤ 112;decide) (by change 88+8 ≤ 112;decide) (by decide),
        mem66,
        mem62,
        mem58,
        otherRead v _ 40 88 (by change 40+8 ≤ 112;decide) (by change 88+8 ≤ 112;decide) (by decide),
        mem54,
        otherRead v _ 32 88 (by change 32+8 ≤ 112;decide) (by change 88+8 ≤ 112;decide) (by decide),
        mem50,
        mem46,
        mem42,
        selfRead v _ 88 (by change 88+8 ≤ 112;decide)] <;> rfl
  refine ⟨u88,s88,⟨b88,a88,?_,sp88,set88,?_,?_,?_,out88,packed.prepare v ent out88⟩,save88,packed,?_,?_⟩
  · rw [eq84];change Sail.BitVec.update (s84.reg 1#5 + l.low.signExtend 64) 0 0#1 = _;rw [sail_update_even _ even,land]
  · rw [reg88 _ (by decide) (by decide),reg84 _ (by decide) (by decide),reg80 _ (by decide) (by decide),reg76 _ (by decide) (by decide),reg74,reg70,reg66 _ (by decide) (by decide),reg62 _ (by decide) (by decide),reg58,reg54,reg50 _ (by decide) (by decide),reg46 _ (by decide) (by decide),reg42,reg40,reg36,reg32 _ (by decide) (by decide),reg30 _ (by decide) (by decide),set26]
  · rw [reg88 _ (by decide) (by decide),reg84 _ (by decide) (by decide),reg80 _ (by decide) (by decide),set76]
  · rw [reg88 _ (by decide) (by decide),reg84 _ (by decide) (by decide),set80]
  · rw [mem88,
        mem84,
        mem80,
        mem76,
        mem74,
        otherRead v _ 56 96 (by change 56+8 ≤ 112;decide) (by change 96+8 ≤ 112;decide) (by decide),
        mem70,
        otherRead v _ 48 96 (by change 48+8 ≤ 112;decide) (by change 96+8 ≤ 112;decide) (by decide),
        mem66,
        mem62,
        mem58,
        otherRead v _ 40 96 (by change 40+8 ≤ 112;decide) (by change 96+8 ≤ 112;decide) (by decide),
        mem54,
        otherRead v _ 32 96 (by change 32+8 ≤ 112;decide) (by change 96+8 ≤ 112;decide) (by decide),
        mem50,
        mem46,
        mem42,
        otherRead v _ 88 96 (by change 88+8 ≤ 112;decide) (by change 96+8 ≤ 112;decide) (by decide),
        mem40,
        otherRead v _ 72 96 (by change 72+8 ≤ 112;decide) (by change 96+8 ≤ 112;decide) (by decide),
        mem36,
        otherRead v _ 64 96 (by change 64+8 ≤ 112;decide) (by change 96+8 ≤ 112;decide) (by decide),
        mem32,
        mem30,
        mem26,
        mem24,
        mem20,
        mem16,
        otherRead v _ 24 96 (by change 24+8 ≤ 112;decide) (by change 96+8 ≤ 112;decide) (by decide),
        mem14,
        otherRead v _ 16 96 (by change 16+8 ≤ 112;decide) (by change 96+8 ≤ 112;decide) (by decide),
        mem12,
        otherRead v _ 8 96 (by change 8+8 ≤ 112;decide) (by change 96+8 ≤ 112;decide) (by decide),
        mem10,
        otherRead v _ 0 96 (by change 0+8 ≤ 112;decide) (by change 96+8 ≤ 112;decide) (by decide),
        mem8,
        mem6,
        mem4,
        selfRead v _ 96 (by change 96+8 ≤ 112;decide)] <;> rfl

  · intro w t xs z f ys call tail
    have go : Walk e.canRead u84 s84 z f (mkEvent s84 (iJalr l.low) :: xs ++ ys) :=
      .call rfl hs84 eq84 a88 call tail
    rw [event84] at go
    exact (p0.join (p2.join (p4.join (p6.join (p8.join (p10.join (p12.join (p14.join (p16.join (p20.join (p24.join (p26.join (p30.join (p32.join (p36.join (p40.join (p42.join (p46.join (p50.join (p54.join (p58.join (p62.join (p66.join (p70.join (p74.join (p76.join (p80))))))))))))))))))))))))))) go

end Lantern.Proofs.RISCV64.SeenAddBlock
