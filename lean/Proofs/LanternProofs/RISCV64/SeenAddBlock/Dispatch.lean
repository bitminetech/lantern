import LanternProofs.RISCV64.SeenAddBlock.Test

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



theorem eqMissing (ent : Entry m a) : addr (found m a) = addr missing ↔ found m a = missing := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ent.foundLt] at hn
  exact hn

def missTrace (e : Env) (a : Args) : List Event := [
    ⟨e.base+88#64,frame e a,[⟨false,cell e a 80,8⟩],none⟩,
    ⟨e.base+90#64,frame e a,[⟨false,cell e a 88,8⟩],none⟩,
    ⟨e.base+92#64,frame e a,[],none⟩,
    ⟨e.base+94#64,frame e a,[],none⟩,
    ⟨e.base+96#64,frame e a,[],none⟩,
    ⟨e.base+112#64,frame e a,[],none⟩]

theorem missPath (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) (r : Resume e m a l u s)
    (cond : found m a = missing) :
    ∃ w t, Cursor e a l w t 114 ∧ Segment e u s w t (missTrace e a) ∧
      t.mem = s.mem ∧ t.reg 10#5 = 0#64 := by
  let s88 := s
  let u88 := u
  have c88 : Cursor e a l u88 s88 88 := r.cursor
  have H88 := c88.act h v
  have ad88 : s88.reg 2#5 + 80#64 = cell e a 80 := by rw [c88.stack] <;> rfl
  obtain ⟨u90,s90,c90,p88,mem90,val90,reg90⟩ := putStep (pc:=90) h v c88 (at88 l)
    (retire_62c6 H88 (by rw [ad88];exact cellWin v 80 (by unfold own;decide)) (by rw [ad88];exact cellAligned v 80 (by unfold own;decide) (by decide)) (by rw [ad88];exact cellSpan v 80 (by unfold own;decide)))
    5#5 (read64Mem s88.mem (s88.reg 2#5 + 80#64)) [⟨false,cell e a 80,8⟩] (by decide) (by decide) (by decide) rfl rfl rfl (by change Event.mk s88.pc (s88.reg 2#5) [⟨false,s88.reg 2#5 + 80#64,8⟩] none = _;rw [ad88]) rfl
  have set90 : s90.reg 5#5 = addr (found m a) := by
    rw [val90];rw [ad88, r.result]
  have H90 := c90.act h v
  have ad90 : s90.reg 2#5 + 88#64 = cell e a 88 := by rw [c90.stack] <;> rfl
  obtain ⟨u92,s92,c92,p90,mem92,val92,reg92⟩ := putStep (pc:=92) h v c90 (at90 l)
    (retire_6366 H90 (by rw [ad90];exact cellWin v 88 (by unfold own;decide)) (by rw [ad90];exact cellAligned v 88 (by unfold own;decide) (by decide)) (by rw [ad90];exact cellSpan v 88 (by unfold own;decide)))
    6#5 (read64Mem s90.mem (s90.reg 2#5 + 88#64)) [⟨false,cell e a 88,8⟩] (by decide) (by decide) (by decide) rfl rfl rfl (by change Event.mk s90.pc (s90.reg 2#5) [⟨false,s90.reg 2#5 + 88#64,8⟩] none = _;rw [ad90]) rfl
  have set92 : s92.reg 6#5 = addr (table a) := by
    rw [val92];rw [ad90, mem90, r.tablePtr]
  have H92 := c92.act h v
  obtain ⟨u94,s94,c94,p92,mem94,val94,reg94⟩ := putStep (pc:=94) h v c92 (at92 l)
    (retire_53fd H92)
    7#5 ((-1#64)) [] (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
  have set94 : s94.reg 7#5 = addr missing := by
    rw [val94] <;> rfl
  have H94 := c94.act h v
  obtain ⟨u96,s96,c96,p94,mem96,val96,reg96⟩ := putStep (pc:=96) h v c94 (at94 l)
    (retire_4501 H94)
    10#5 (0#64) [] (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
  have set96 : s96.reg 10#5 = 0#64 := by
    rw [val96] <;> rfl
  have H96 := c96.act h v
  have even96 : s96.pc.toNat % 2 = 0 := by rw [c96.pc]; have := H96.aligned; bv_omega
  have step96 : cpuStep s96 op00728863 = {s96 with pc:=e.base+addr 112} := by
    change (if s96.reg 5#5 = s96.reg 7#5 then {s96 with pc:=s96.pc + 16#64} else cpuAdvance s96 4) = _
    rw [reg96 _ (by decide) (by decide),reg94 _ (by decide) (by decide),reg92 _ (by decide) (by decide),set90,reg96 _ (by decide) (by decide),set94,ite_eq_left ((eqMissing ent).mpr cond)]
    simp only [cpuAdvance,c96.pc,BitVec.add_assoc] <;> rfl
  obtain ⟨u112,s112,c112,p96,mem112,reg112⟩ := jump h v c96 (at96 l)
    (retire_00728863 H96 even96) rfl rfl step96 rfl
  have H112 := c112.act h v
  have even112 : s112.pc.toNat % 2 = 0 := by rw [c112.pc]; have := H112.aligned; bv_omega
  have step112 : cpuStep s112 ope939 = {s112 with pc:=e.base+addr 114} := by
    change (if s112.reg 10#5 ≠ 0#64 then {s112 with pc:=s112.pc + 86#64} else cpuAdvance s112 2) = _
    rw [reg112 _,set96]
    rw [ite_eq_right (by decide : ¬(0#64 ≠ 0#64))]
    simp only [cpuAdvance,c112.pc,BitVec.add_assoc] <;> rfl
  obtain ⟨u114,s114,c114,p112,mem114,reg114⟩ := jump h v c112 (at112 l)
    (retire_e939 H112 even112) rfl rfl step112 rfl
  exact ⟨u114,s114,c114,p88.join (p90.join (p92.join (p94.join (p96.join (p112))))),by rw [mem114,mem112,mem96,mem94,mem92,mem90] <;> rfl,by rw [reg114 _,reg112 _,set96]⟩

def hitTrace (e : Env) (a : Args) : List Event := [
    ⟨e.base+88#64,frame e a,[⟨false,cell e a 80,8⟩],none⟩,
    ⟨e.base+90#64,frame e a,[⟨false,cell e a 88,8⟩],none⟩,
    ⟨e.base+92#64,frame e a,[],none⟩,
    ⟨e.base+94#64,frame e a,[],none⟩,
    ⟨e.base+96#64,frame e a,[],none⟩,
    ⟨e.base+100#64,frame e a,[],none⟩,
    ⟨e.base+104#64,frame e a,[],none⟩,
    ⟨e.base+108#64,frame e a,[],none⟩,
    ⟨e.base+112#64,frame e a,[],none⟩]

theorem hitPath (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) (r : Resume e m a l u s)
    (cond : found m a ≠ missing) :
    ∃ w t, Cursor e a l w t 198 ∧ Segment e u s w t (hitTrace e a) ∧
      t.mem = s.mem ∧ t.reg 10#5 = addr (dest m a) := by
  let s88 := s
  let u88 := u
  have c88 : Cursor e a l u88 s88 88 := r.cursor
  have H88 := c88.act h v
  have ad88 : s88.reg 2#5 + 80#64 = cell e a 80 := by rw [c88.stack] <;> rfl
  obtain ⟨u90,s90,c90,p88,mem90,val90,reg90⟩ := putStep (pc:=90) h v c88 (at88 l)
    (retire_62c6 H88 (by rw [ad88];exact cellWin v 80 (by unfold own;decide)) (by rw [ad88];exact cellAligned v 80 (by unfold own;decide) (by decide)) (by rw [ad88];exact cellSpan v 80 (by unfold own;decide)))
    5#5 (read64Mem s88.mem (s88.reg 2#5 + 80#64)) [⟨false,cell e a 80,8⟩] (by decide) (by decide) (by decide) rfl rfl rfl (by change Event.mk s88.pc (s88.reg 2#5) [⟨false,s88.reg 2#5 + 80#64,8⟩] none = _;rw [ad88]) rfl
  have set90 : s90.reg 5#5 = addr (found m a) := by
    rw [val90];rw [ad88, r.result]
  have H90 := c90.act h v
  have ad90 : s90.reg 2#5 + 88#64 = cell e a 88 := by rw [c90.stack] <;> rfl
  obtain ⟨u92,s92,c92,p90,mem92,val92,reg92⟩ := putStep (pc:=92) h v c90 (at90 l)
    (retire_6366 H90 (by rw [ad90];exact cellWin v 88 (by unfold own;decide)) (by rw [ad90];exact cellAligned v 88 (by unfold own;decide) (by decide)) (by rw [ad90];exact cellSpan v 88 (by unfold own;decide)))
    6#5 (read64Mem s90.mem (s90.reg 2#5 + 88#64)) [⟨false,cell e a 88,8⟩] (by decide) (by decide) (by decide) rfl rfl rfl (by change Event.mk s90.pc (s90.reg 2#5) [⟨false,s90.reg 2#5 + 88#64,8⟩] none = _;rw [ad90]) rfl
  have set92 : s92.reg 6#5 = addr (table a) := by
    rw [val92];rw [ad90, mem90, r.tablePtr]
  have H92 := c92.act h v
  obtain ⟨u94,s94,c94,p92,mem94,val94,reg94⟩ := putStep (pc:=94) h v c92 (at92 l)
    (retire_53fd H92)
    7#5 ((-1#64)) [] (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
  have set94 : s94.reg 7#5 = addr missing := by
    rw [val94] <;> rfl
  have H94 := c94.act h v
  obtain ⟨u96,s96,c96,p94,mem96,val96,reg96⟩ := putStep (pc:=96) h v c94 (at94 l)
    (retire_4501 H94)
    10#5 (0#64) [] (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
  have set96 : s96.reg 10#5 = 0#64 := by
    rw [val96] <;> rfl
  have H96 := c96.act h v
  have even96 : s96.pc.toNat % 2 = 0 := by rw [c96.pc]; have := H96.aligned; bv_omega
  have step96 : cpuStep s96 op00728863 = {s96 with pc:=e.base+addr 100} := by
    change (if s96.reg 5#5 = s96.reg 7#5 then {s96 with pc:=s96.pc + 16#64} else cpuAdvance s96 4) = _
    rw [reg96 _ (by decide) (by decide),reg94 _ (by decide) (by decide),reg92 _ (by decide) (by decide),set90,reg96 _ (by decide) (by decide),set94,ite_eq_right (mt (eqMissing ent).mp cond)]
    simp only [cpuAdvance,c96.pc,BitVec.add_assoc] <;> rfl
  obtain ⟨u100,s100,c100,p96,mem100,reg100⟩ := jump h v c96 (at96 l)
    (retire_00728863 H96 even96) rfl rfl step96 rfl
  have H100 := c100.act h v
  obtain ⟨u104,s104,c104,p100,mem104,val104,reg104⟩ := putStep (pc:=104) h v c100 (at100 l)
    (retire_03000393 H100)
    7#5 (s100.reg 0#5 + 48#64) [] (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
  have set104 : s104.reg 7#5 = 48#64 := by
    rw [val104] <;> rfl
  have H104 := c104.act h v
  obtain ⟨u108,s108,c108,p104,mem108,val108,reg108⟩ := putStep (pc:=108) h v c104 (at104 l)
    (retire_027282b3 H104)
    5#5 (s104.reg 5#5 * s104.reg 7#5) [] (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
  have set108 : s108.reg 5#5 = addr (found m a) * 48#64 := by
    rw [val108];rw [reg104 _ (by decide) (by decide),reg100 _,reg96 _ (by decide) (by decide),reg94 _ (by decide) (by decide),reg92 _ (by decide) (by decide),set90,set104]
  have H108 := c108.act h v
  obtain ⟨u112,s112,c112,p108,mem112,val112,reg112⟩ := putStep (pc:=112) h v c108 (at108 l)
    (retire_00530533 H108)
    10#5 (s108.reg 6#5 + s108.reg 5#5) [] (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
  have set112 : s112.reg 10#5 = addr (dest m a) := by
    rw [val112];rw [reg108 _ (by decide) (by decide),reg104 _ (by decide) (by decide),reg100 _,reg96 _ (by decide) (by decide),reg94 _ (by decide) (by decide),set92,set108,destHit cond]
  have H112 := c112.act h v
  have even112 : s112.pc.toNat % 2 = 0 := by rw [c112.pc]; have := H112.aligned; bv_omega
  have step112 : cpuStep s112 ope939 = {s112 with pc:=e.base+addr 198} := by
    change (if s112.reg 10#5 ≠ 0#64 then {s112 with pc:=s112.pc + 86#64} else cpuAdvance s112 2) = _
    rw [set112]
    rw [ite_eq_left (show addr (dest m a) ≠ 0#64 from ent.addrNe (.inl cond))]
    simp only [cpuAdvance,c112.pc,BitVec.add_assoc] <;> rfl
  obtain ⟨u198,s198,c198,p112,mem198,reg198⟩ := jump h v c112 (at112 l)
    (retire_e939 H112 even112) rfl rfl step112 rfl
  exact ⟨u198,s198,c198,p88.join (p90.join (p92.join (p94.join (p96.join (p100.join (p104.join (p108.join (p112)))))))),by rw [mem198,mem112,mem108,mem104,mem100,mem96,mem94,mem92,mem90] <;> rfl,by rw [reg198 _,set112]⟩

end Lantern.Proofs.RISCV64.SeenAddBlock
