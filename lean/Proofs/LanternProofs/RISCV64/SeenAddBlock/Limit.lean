import LanternProofs.RISCV64.SeenAddBlock.Dispatch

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



def limitTrace (e : Env) (a : Args) : List Event := [
    ⟨e.base+114#64,frame e a,[⟨false,cell e a 0,8⟩],none⟩,
    ⟨e.base+116#64,frame e a,[⟨false,cell e a 8,8⟩],none⟩,
    ⟨e.base+118#64,frame e a,[⟨false,addr (a.seen+48),8⟩],none⟩,
    ⟨e.base+122#64,frame e a,[⟨false,addr (a.seen+40),8⟩],none⟩,
    ⟨e.base+126#64,frame e a,[],none⟩,
    ⟨e.base+128#64,frame e a,[⟨false,addr (a.seen+96),8⟩],none⟩,
    ⟨e.base+132#64,frame e a,[⟨false,addr (a.seen+40),8⟩],none⟩,
    ⟨e.base+136#64,frame e a,[],none⟩,
    ⟨e.base+140#64,frame e a,[],none⟩,
    ⟨e.base+144#64,frame e a,[],none⟩]

theorem limit (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (c : Cursor e a l u s 114) (out : Outside e s)
    (seen : read64Mem s.mem (cell e a 0) = addr a.seen)
    (root : read64Mem s.mem (cell e a 8) = addr a.root) :
    ∃ w t, Cursor e a l w t 148 ∧ Segment e u s w t (limitTrace e a) ∧
      t.mem = s.mem ∧ t.reg 5#5 = addr (table a) ∧ t.reg 6#5 = addr a.count ∧
      t.reg 7#5 = addr (capacity a) ∧ t.reg 10#5 = addr a.seen ∧ t.reg 11#5 = addr a.root ∧
      t.reg 28#5 = 48#64 := by
  let s114 := s
  let u114 := u
  have c114 : Cursor e a l u114 s114 114 := c
  have H114 := c114.act h v
  have ad114 : s114.reg 2#5 + 0#64 = cell e a 0 := by rw [c114.stack] <;> rfl
  obtain ⟨u116,s116,c116,p114,mem116,val116,reg116⟩ := putStep (pc:=116) h v c114 (at114 l)
    (retire_6502 H114 (by rw [ad114];exact cellWin v 0 (by unfold own;decide)) (by rw [ad114];exact cellAligned v 0 (by unfold own;decide) (by decide)) (by rw [ad114];exact cellSpan v 0 (by unfold own;decide)))
    10#5 (read64Mem s114.mem (s114.reg 2#5 + 0#64)) [⟨false,cell e a 0,8⟩] (by decide) (by decide) (by decide) rfl rfl rfl (by change Event.mk s114.pc (s114.reg 2#5) [⟨false,s114.reg 2#5 + 0#64,8⟩] none = _;rw [ad114]) rfl
  have set116 : s116.reg 10#5 = addr a.seen := by
    rw [val116];rw [ad114, seen]
  have H116 := c116.act h v
  have ad116 : s116.reg 2#5 + 8#64 = cell e a 8 := by rw [c116.stack] <;> rfl
  obtain ⟨u118,s118,c118,p116,mem118,val118,reg118⟩ := putStep (pc:=118) h v c116 (at116 l)
    (retire_65a2 H116 (by rw [ad116];exact cellWin v 8 (by unfold own;decide)) (by rw [ad116];exact cellAligned v 8 (by unfold own;decide) (by decide)) (by rw [ad116];exact cellSpan v 8 (by unfold own;decide)))
    11#5 (read64Mem s116.mem (s116.reg 2#5 + 8#64)) [⟨false,cell e a 8,8⟩] (by decide) (by decide) (by decide) rfl rfl rfl (by change Event.mk s116.pc (s116.reg 2#5) [⟨false,s116.reg 2#5 + 8#64,8⟩] none = _;rw [ad116]) rfl
  have set118 : s118.reg 11#5 = addr a.root := by
    rw [val118];rw [ad116, mem116, root]
  have H118 := c118.act h v
  have ad118 : s118.reg 10#5 + 48#64 = addr (a.seen+48) := by rw [reg118 _ (by decide) (by decide),set116];exact (BitVec.ofNat_add ..).symm
  have out118 : Outside e s118 := by intro z nz;rw [mem118,mem116];exact out z nz
  obtain ⟨win118,al118,rd118,ld118⟩ := readOriginal h v out118 (a.seen+48) (ent.header 48 (by decide) (by decide))
  obtain ⟨u122,s122,c122,p118,mem122,val122,reg122⟩ := putStep (pc:=122) h v c118 (at118 l)
    (retire_03053303 H118 (by rw [ad118];exact win118) (by rw [ad118];exact al118) (by rw [ad118];exact rd118))
    6#5 (read64Mem s118.mem (s118.reg 10#5 + 48#64)) [⟨false,addr (a.seen+48),8⟩] (by decide) (by decide) (by decide) rfl rfl rfl (by change Event.mk s118.pc (s118.reg 2#5) [⟨false,s118.reg 10#5 + 48#64,8⟩] none = _;rw [ad118]) rfl
  have set122 : s122.reg 6#5 = addr a.count := by
    rw [val122];rw [ad118,ld118];exact congrArg addr ent.countEq
  have H122 := c122.act h v
  have ad122 : s122.reg 10#5 + 40#64 = addr (a.seen+40) := by rw [reg122 _ (by decide) (by decide),reg118 _ (by decide) (by decide),set116];exact (BitVec.ofNat_add ..).symm
  have out122 : Outside e s122 := by intro z nz;rw [mem122,mem118,mem116];exact out z nz
  obtain ⟨win122,al122,rd122,ld122⟩ := readOriginal h v out122 (a.seen+40) (ent.header 40 (by decide) (by decide))
  obtain ⟨u126,s126,c126,p122,mem126,val126,reg126⟩ := putStep (pc:=126) h v c122 (at122 l)
    (retire_02853283 H122 (by rw [ad122];exact win122) (by rw [ad122];exact al122) (by rw [ad122];exact rd122))
    5#5 (read64Mem s122.mem (s122.reg 10#5 + 40#64)) [⟨false,addr (a.seen+40),8⟩] (by decide) (by decide) (by decide) rfl rfl rfl (by change Event.mk s122.pc (s122.reg 2#5) [⟨false,s122.reg 10#5 + 40#64,8⟩] none = _;rw [ad122]) rfl
  have set126 : s126.reg 5#5 = addr a.blocks := by
    rw [val126];rw [ad122,ld122];exact congrArg addr ent.blocksEq
  have H126 := c126.act h v
  obtain ⟨u128,s128,c128,p126,mem128,val128,reg128⟩ := putStep (pc:=128) h v c126 (at126 l)
    (retire_92aa H126)
    5#5 (s126.reg 5#5 + s126.reg 10#5) [] (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
  have set128 : s128.reg 5#5 = addr (table a) := by
    rw [val128];rw [set126,reg126 _ (by decide) (by decide),reg122 _ (by decide) (by decide),reg118 _ (by decide) (by decide),set116,BitVec.add_comm];exact (BitVec.ofNat_add ..).symm
  have H128 := c128.act h v
  have ad128 : s128.reg 10#5 + 96#64 = addr (a.seen+96) := by rw [reg128 _ (by decide) (by decide),reg126 _ (by decide) (by decide),reg122 _ (by decide) (by decide),reg118 _ (by decide) (by decide),set116];exact (BitVec.ofNat_add ..).symm
  have out128 : Outside e s128 := by intro z nz;rw [mem128,mem126,mem122,mem118,mem116];exact out z nz
  obtain ⟨win128,al128,rd128,ld128⟩ := readOriginal h v out128 (a.seen+96) (ent.header 96 (by decide) (by decide))
  obtain ⟨u132,s132,c132,p128,mem132,val132,reg132⟩ := putStep (pc:=132) h v c128 (at128 l)
    (retire_06053383 H128 (by rw [ad128];exact win128) (by rw [ad128];exact al128) (by rw [ad128];exact rd128))
    7#5 (read64Mem s128.mem (s128.reg 10#5 + 96#64)) [⟨false,addr (a.seen+96),8⟩] (by decide) (by decide) (by decide) rfl rfl rfl (by change Event.mk s128.pc (s128.reg 2#5) [⟨false,s128.reg 10#5 + 96#64,8⟩] none = _;rw [ad128]) rfl
  have set132 : s132.reg 7#5 = addr a.roots := by
    rw [val132];rw [ad128,ld128];exact congrArg addr ent.rootsEq
  have H132 := c132.act h v
  have ad132 : s132.reg 10#5 + 40#64 = addr (a.seen+40) := by rw [reg132 _ (by decide) (by decide),reg128 _ (by decide) (by decide),reg126 _ (by decide) (by decide),reg122 _ (by decide) (by decide),reg118 _ (by decide) (by decide),set116];exact (BitVec.ofNat_add ..).symm
  have out132 : Outside e s132 := by intro z nz;rw [mem132,mem128,mem126,mem122,mem118,mem116];exact out z nz
  obtain ⟨win132,al132,rd132,ld132⟩ := readOriginal h v out132 (a.seen+40) (ent.header 40 (by decide) (by decide))
  obtain ⟨u136,s136,c136,p132,mem136,val136,reg136⟩ := putStep (pc:=136) h v c132 (at132 l)
    (retire_02853e03 H132 (by rw [ad132];exact win132) (by rw [ad132];exact al132) (by rw [ad132];exact rd132))
    28#5 (read64Mem s132.mem (s132.reg 10#5 + 40#64)) [⟨false,addr (a.seen+40),8⟩] (by decide) (by decide) (by decide) rfl rfl rfl (by change Event.mk s132.pc (s132.reg 2#5) [⟨false,s132.reg 10#5 + 40#64,8⟩] none = _;rw [ad132]) rfl
  have set136 : s136.reg 28#5 = addr a.blocks := by
    rw [val136];rw [ad132,ld132];exact congrArg addr ent.blocksEq
  have H136 := c136.act h v
  obtain ⟨u140,s140,c140,p136,mem140,val140,reg140⟩ := putStep (pc:=140) h v c136 (at136 l)
    (retire_41c383b3 H136)
    7#5 (s136.reg 7#5 - s136.reg 28#5) [] (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
  have set140 : s140.reg 7#5 = addr a.roots - addr a.blocks := by
    rw [val140];rw [reg136 _ (by decide) (by decide),set132,set136]
  have H140 := c140.act h v
  obtain ⟨u144,s144,c144,p140,mem144,val144,reg144⟩ := putStep (pc:=144) h v c140 (at140 l)
    (retire_03000e13 H140)
    28#5 (s140.reg 0#5 + 48#64) [] (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
  have set144 : s144.reg 28#5 = 48#64 := by
    rw [val144] <;> rfl
  have H144 := c144.act h v
  obtain ⟨u148,s148,c148,p144,mem148,val148,reg148⟩ := putStep (pc:=148) h v c144 (at144 l)
    (retire_03c3d3b3 H144 (by rw [set144];decide))
    7#5 (s144.reg 7#5 / s144.reg 28#5) [] (by decide) (by decide) (by decide) rfl rfl (by change cpuPut _ _ (if s144.reg 28#5 = 0 then -1 else s144.reg 7#5 / s144.reg 28#5) = _;rw [ite_eq_right (show s144.reg 28#5 ≠ 0 by rw [set144];decide)] <;> rfl) rfl rfl
  have set148 : s148.reg 7#5 = addr (capacity a) := by
    rw [val148];rw [reg144 _ (by decide) (by decide),set140,set144,ent.space]
  exact ⟨u148,s148,c148,p114.join (p116.join (p118.join (p122.join (p126.join (p128.join (p132.join (p136.join (p140.join (p144))))))))),by rw [mem148,mem144,mem140,mem136,mem132,mem128,mem126,mem122,mem118,mem116] <;> rfl,
    by rw [reg148 _ (by decide) (by decide),reg144 _ (by decide) (by decide),reg140 _ (by decide) (by decide),reg136 _ (by decide) (by decide),reg132 _ (by decide) (by decide),set128],
    by rw [reg148 _ (by decide) (by decide),reg144 _ (by decide) (by decide),reg140 _ (by decide) (by decide),reg136 _ (by decide) (by decide),reg132 _ (by decide) (by decide),reg128 _ (by decide) (by decide),reg126 _ (by decide) (by decide),set122],
    by rw [set148],
    by rw [reg148 _ (by decide) (by decide),reg144 _ (by decide) (by decide),reg140 _ (by decide) (by decide),reg136 _ (by decide) (by decide),reg132 _ (by decide) (by decide),reg128 _ (by decide) (by decide),reg126 _ (by decide) (by decide),reg122 _ (by decide) (by decide),reg118 _ (by decide) (by decide),set116],
    by rw [reg148 _ (by decide) (by decide),reg144 _ (by decide) (by decide),reg140 _ (by decide) (by decide),reg136 _ (by decide) (by decide),reg132 _ (by decide) (by decide),reg128 _ (by decide) (by decide),reg126 _ (by decide) (by decide),reg122 _ (by decide) (by decide),set118],
    by rw [reg148 _ (by decide) (by decide),set144]⟩

def capPC (a : Args) := if a.count < capacity a then 152 else 214

theorem checkSpace (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (c : Cursor e a l u s 148) (cnt : s.reg 6#5 = addr a.count) (cap : s.reg 7#5 = addr (capacity a)) :
    ∃ w t, Cursor e a l w t (capPC a) ∧ Segment e u s w t [⟨e.base + addr 148,frame e a,[],none⟩] ∧
      t.mem = s.mem ∧ ∀ j, t.reg j = s.reg j := by
  have H := c.act h v
  have even : s.pc.toNat % 2 = 0 := by rw [c.pc]; have := H.aligned;bv_omega
  refine jump h v c (at148 l) (retire_04737163 H even) rfl rfl ?_ rfl
  change (if s.reg 7#5 ≤ s.reg 6#5 then {s with pc:=s.pc+66#64} else cpuAdvance s 4) = _
  simp only [cap,cnt,ent.noSpace,cpuAdvance,c.pc,capPC,BitVec.add_assoc]
  by_cases lt : a.count < capacity a <;> simp [lt] <;> rfl

end Lantern.Proofs.RISCV64.SeenAddBlock
