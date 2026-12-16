import LanternProofs.RISCV64.SeenAddBlock.Store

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



structure Locals (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : CPU) : Prop where
  caller : read64Mem s.mem (cell e a 96) = e.cpu.reg 1#5
  payload : read64Mem s.mem (cell e a 16) = addr (u64At m a.payload)
  slot : read64Mem s.mem (cell e a 24) = addr (u64At m a.slot)

theorem Locals.same (k : Locals e m a s) (eq : t.mem = s.mem) : Locals e m a t :=
  ⟨by rw [eq,k.caller],by rw [eq,k.payload],by rw [eq,k.slot]⟩

theorem Locals.keep (k : Locals e m a s)
    (eq : ∀ j, j+8 ≤ own a → read64Mem t.mem (cell e a j) = read64Mem s.mem (cell e a j)) :
    Locals e m a t :=
  ⟨(eq 96 (by unfold own;decide)).trans k.caller,(eq 16 (by unfold own;decide)).trans k.payload,
    (eq 24 (by unfold own;decide)).trans k.slot⟩


def countTrace (e : Env) (a : Args) : List Event := [
    ⟨e.base+152#64,frame e a,[],none⟩,
    ⟨e.base+156#64,frame e a,[],none⟩,
    ⟨e.base+158#64,frame e a,[],none⟩,
    ⟨e.base+160#64,frame e a,[⟨true,addr (countPtr a),8⟩],none⟩]

theorem increment (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (c : Cursor e a l u s 152) (loc : Locals e m a s) (same : Unchanged (stack e) m a s.mem)
    (miss : found m a = missing) (ok : sufficient m a)
    (cnt : s.reg 6#5 = addr a.count) (step48 : s.reg 28#5 = 48#64)
    (tableP : s.reg 5#5 = addr (table a)) (seen : s.reg 10#5 = addr a.seen) (root : s.reg 11#5 = addr a.root) :
    ∃ w t, Cursor e a l w t 164 ∧ Segment e u s w t (countTrace e a) ∧
      Locals e m a t ∧ Progress (stack e) m a 0 t.mem ∧
      t.reg 5#5 = addr (dest m a) ∧ t.reg 11#5 = addr a.root := by
  let s152 := s
  let u152 := u
  have c152 : Cursor e a l u152 s152 152 := c
  have H152 := c152.act h v
  obtain ⟨u156,s156,c156,p152,mem156,val156,reg156⟩ := putStep (pc:=156) h v c152 (at152 l)
    (retire_03c303b3 H152)
    7#5 (s152.reg 6#5 * s152.reg 28#5) [] (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
  have set156 : s156.reg 7#5 = addr a.count * 48#64 := by
    rw [val156];rw [cnt,step48]
  have H156 := c156.act h v
  obtain ⟨u158,s158,c158,p156,mem158,val158,reg158⟩ := putStep (pc:=158) h v c156 (at156 l)
    (retire_929e H156)
    5#5 (s156.reg 5#5 + s156.reg 7#5) [] (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
  have set158 : s158.reg 5#5 = addr (dest m a) := by
    rw [val158];rw [reg156 _ (by decide) (by decide),tableP,set156,destMiss miss]
  have H158 := c158.act h v
  obtain ⟨u160,s160,c160,p158,mem160,val160,reg160⟩ := putStep (pc:=160) h v c158 (at158 l)
    (retire_0305 H158)
    6#5 (s158.reg 6#5 + 1#64) [] (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
  have set160 : s160.reg 6#5 = addr (a.count+1) := by
    rw [val160];rw [reg158 _ (by decide) (by decide),reg156 _ (by decide) (by decide),cnt];exact (BitVec.ofNat_add ..).symm
  have loc160 := Locals.same (t:=s160) loc (by rw [mem160,mem158,mem156] <;> rfl)
  have ad160 : s160.reg 10#5 + 48#64 = addr (countPtr a) := by
    rw [reg160 _ (by decide) (by decide),reg158 _ (by decide) (by decide),reg156 _ (by decide) (by decide),seen];exact (BitVec.ofNat_add ..).symm
  have dst160 : OutputWord m a (countPtr a) := ent.counter miss ok
  have ⟨win160,al160⟩ := outputReady h v dst160
  obtain ⟨u164,s164,c164,p160,write164,reg164,keep164⟩ := writeStep (pc:=164) (val:=a.count+1)
    h v c160 (at160 l)
    (retire_02653823 (c160.act h v) (by rw [ad160];exact win160) (by rw [ad160];exact al160))
    dst160 (ent.nextLt) rfl rfl
    (by change {cpuAdvance s160 4 with mem:=store64Mem s160.mem (s160.reg 10#5 + 48#64) (s160.reg 6#5)} = _
        rw [ad160,set160])
    (by change Event.mk s160.pc (s160.reg 2#5) [⟨true,s160.reg 10#5 + 48#64,8⟩] none = _;rw [ad160]) rfl
  have loc164 := Locals.keep (t:=s164) loc160 keep164
  have pre : Unchanged (stack e) m a s160.mem := by rw [mem160,mem158,mem156];exact same
  exact ⟨u164,s164,c164,p152.join (p156.join (p158.join p160)),loc164,
    startMiss miss ok pre write164,by rw [reg164,reg160 _ (by decide) (by decide),set158],by rw [reg164,reg160 _ (by decide) (by decide),reg158 _ (by decide) (by decide),reg156 _ (by decide) (by decide),root]⟩

def copy0Trace (e : Env) (a : Args) (m : Lantern.Reference.Memory) : List Event :=
  [⟨e.base+164#64,frame e a,[⟨false,addr (a.root+0),8⟩],none⟩,
   ⟨e.base+168#64,frame e a,[⟨false,addr (a.root+8),8⟩],none⟩,
   ⟨e.base+172#64,frame e a,[⟨true,addr (dest m a+0),8⟩],none⟩,
   ⟨e.base+176#64,frame e a,[⟨true,addr (dest m a+8),8⟩],none⟩]

theorem copy0 (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (c : Cursor e a l u s 164) (loc : Locals e m a s) (pr : Progress (stack e) m a 0 s.mem)
    (dst : s.reg 5#5 = addr (dest m a)) (root : s.reg 11#5 = addr a.root) (miss : found m a = missing) :
    ∃ w t, Cursor e a l w t 180 ∧ Segment e u s w t (copy0Trace e a m) ∧
      Locals e m a t ∧ Progress (stack e) m a 2 t.mem ∧ t.reg 5#5 = addr (dest m a) ∧ t.reg 11#5 = addr a.root := by
  let s164 := s
  have c164 := c
  have loc164 := loc
  have pr164 := pr
  have ad164 : s164.reg 11#5 + 0#64 = addr (a.root+0) := by rw [root];exact (BitVec.ofNat_add ..).symm
  obtain ⟨win164,al164,can164,ld164⟩ := readKey (s:=s164) h v ent pr164.stable 0 (by decide) (by decide)
  obtain ⟨u168,s168,c168,p164,mem168,val168,reg168⟩ := loadStep (pc:=168) h v c164 (at164 l)
    (retire_0005b803 (c164.act h v) (by rw [ad164];exact win164) (by rw [ad164];exact al164) (by rw [ad164];exact can164))
    16#5 (read64Mem s164.mem (s164.reg 11#5 + 0#64)) [⟨false,addr (a.root+0),8⟩] (by decide) (by decide) (by decide) rfl rfl rfl
    (by change Event.mk s164.pc (s164.reg 2#5) [⟨false,s164.reg 11#5 + 0#64,8⟩] none = _;rw [ad164]) rfl
  have set168 : s168.reg 16#5 = addr (u64At m (a.root+0)) := by rw [val168,ad164,ld164]
  have pr168 : Progress (stack e) m a 0 s168.mem := by rw [mem168];exact pr164
  have loc168 := Locals.same (t:=s168) loc164 mem168
  have ad168 : s168.reg 11#5 + 8#64 = addr (a.root+8) := by rw [reg168 _ (by decide) (by decide),root];exact (BitVec.ofNat_add ..).symm
  obtain ⟨win168,al168,can168,ld168⟩ := readKey (s:=s168) h v ent pr168.stable 8 (by decide) (by decide)
  obtain ⟨u172,s172,c172,p168,mem172,val172,reg172⟩ := loadStep (pc:=172) h v c168 (at168 l)
    (retire_0085b883 (c168.act h v) (by rw [ad168];exact win168) (by rw [ad168];exact al168) (by rw [ad168];exact can168))
    17#5 (read64Mem s168.mem (s168.reg 11#5 + 8#64)) [⟨false,addr (a.root+8),8⟩] (by decide) (by decide) (by decide) rfl rfl rfl
    (by change Event.mk s168.pc (s168.reg 2#5) [⟨false,s168.reg 11#5 + 8#64,8⟩] none = _;rw [ad168]) rfl
  have set172 : s172.reg 17#5 = addr (u64At m (a.root+8)) := by rw [val172,ad168,ld168]
  have pr172 : Progress (stack e) m a 0 s172.mem := by rw [mem172];exact pr168
  have loc172 := Locals.same (t:=s172) loc168 mem172
  have ad172 : s172.reg 5#5 + 0#64 = addr (dest m a+0) := by
    rw [reg172 _ (by decide) (by decide),reg168 _ (by decide) (by decide),dst];exact (BitVec.ofNat_add ..).symm
  have dst172 : OutputWord m a (dest m a+0) := ent.target pr172.ok (by decide) (by decide) (.inl miss)
  have ⟨win172,al172⟩ := outputReady h v dst172
  obtain ⟨u176,s176,c176,p172,write176,reg176,keep176⟩ := writeStep (pc:=176) (val:=u64At m (a.root+0))
    h v c172 (at172 l)
    (retire_0102b023 (c172.act h v) (by rw [ad172];exact win172) (by rw [ad172];exact al172))
    dst172 (SeenSize.u64At_lt m (a.root+0)) rfl rfl
    (by change {cpuAdvance s172 4 with mem:=store64Mem s172.mem (s172.reg 5#5 + 0#64) (s172.reg 16#5)} = _
        rw [ad172,reg172 _ (by decide) (by decide),set168])
    (by change Event.mk s172.pc (s172.reg 2#5) [⟨true,s172.reg 5#5 + 0#64,8⟩] none = _;rw [ad172]) rfl
  have loc176 := Locals.keep (t:=s176) loc172 keep176
  have pr176 := pr172.next ent (by decide) (.inl miss) write176
  have ad176 : s176.reg 5#5 + 8#64 = addr (dest m a+8) := by
    rw [reg176 _,reg172 _ (by decide) (by decide),reg168 _ (by decide) (by decide),dst];exact (BitVec.ofNat_add ..).symm
  have dst176 : OutputWord m a (dest m a+8) := ent.target pr176.ok (by decide) (by decide) (.inl miss)
  have ⟨win176,al176⟩ := outputReady h v dst176
  obtain ⟨u180,s180,c180,p176,write180,reg180,keep180⟩ := writeStep (pc:=180) (val:=u64At m (a.root+8))
    h v c176 (at176 l)
    (retire_0112b423 (c176.act h v) (by rw [ad176];exact win176) (by rw [ad176];exact al176))
    dst176 (SeenSize.u64At_lt m (a.root+8)) rfl rfl
    (by change {cpuAdvance s176 4 with mem:=store64Mem s176.mem (s176.reg 5#5 + 8#64) (s176.reg 17#5)} = _
        rw [ad176,reg176 _,set172])
    (by change Event.mk s176.pc (s176.reg 2#5) [⟨true,s176.reg 5#5 + 8#64,8⟩] none = _;rw [ad176]) rfl
  have loc180 := Locals.keep (t:=s180) loc176 keep180
  have pr180 := pr176.next ent (by decide) (.inl miss) write180
  exact ⟨u180,s180,c180,p164.join (p168.join (p172.join (p176))),loc180,pr180,by rw [reg180 _,reg176 _,reg172 _ (by decide) (by decide),reg168 _ (by decide) (by decide),dst],by rw [reg180 _,reg176 _,reg172 _ (by decide) (by decide),reg168 _ (by decide) (by decide),root]⟩

def copy2Trace (e : Env) (a : Args) (m : Lantern.Reference.Memory) : List Event :=
  [⟨e.base+180#64,frame e a,[⟨false,addr (a.root+16),8⟩],none⟩,
   ⟨e.base+184#64,frame e a,[⟨false,addr (a.root+24),8⟩],none⟩,
   ⟨e.base+188#64,frame e a,[⟨true,addr (dest m a+16),8⟩],none⟩,
   ⟨e.base+192#64,frame e a,[⟨true,addr (dest m a+24),8⟩],none⟩]

theorem copy2 (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (c : Cursor e a l u s 180) (loc : Locals e m a s) (pr : Progress (stack e) m a 2 s.mem)
    (dst : s.reg 5#5 = addr (dest m a)) (root : s.reg 11#5 = addr a.root) (miss : found m a = missing) :
    ∃ w t, Cursor e a l w t 196 ∧ Segment e u s w t (copy2Trace e a m) ∧
      Locals e m a t ∧ Progress (stack e) m a 4 t.mem ∧ t.reg 5#5 = addr (dest m a) ∧ t.reg 11#5 = addr a.root := by
  let s180 := s
  have c180 := c
  have loc180 := loc
  have pr180 := pr
  have ad180 : s180.reg 11#5 + 16#64 = addr (a.root+16) := by rw [root];exact (BitVec.ofNat_add ..).symm
  obtain ⟨win180,al180,can180,ld180⟩ := readKey (s:=s180) h v ent pr180.stable 16 (by decide) (by decide)
  obtain ⟨u184,s184,c184,p180,mem184,val184,reg184⟩ := loadStep (pc:=184) h v c180 (at180 l)
    (retire_0105b803 (c180.act h v) (by rw [ad180];exact win180) (by rw [ad180];exact al180) (by rw [ad180];exact can180))
    16#5 (read64Mem s180.mem (s180.reg 11#5 + 16#64)) [⟨false,addr (a.root+16),8⟩] (by decide) (by decide) (by decide) rfl rfl rfl
    (by change Event.mk s180.pc (s180.reg 2#5) [⟨false,s180.reg 11#5 + 16#64,8⟩] none = _;rw [ad180]) rfl
  have set184 : s184.reg 16#5 = addr (u64At m (a.root+16)) := by rw [val184,ad180,ld180]
  have pr184 : Progress (stack e) m a 2 s184.mem := by rw [mem184];exact pr180
  have loc184 := Locals.same (t:=s184) loc180 mem184
  have ad184 : s184.reg 11#5 + 24#64 = addr (a.root+24) := by rw [reg184 _ (by decide) (by decide),root];exact (BitVec.ofNat_add ..).symm
  obtain ⟨win184,al184,can184,ld184⟩ := readKey (s:=s184) h v ent pr184.stable 24 (by decide) (by decide)
  obtain ⟨u188,s188,c188,p184,mem188,val188,reg188⟩ := loadStep (pc:=188) h v c184 (at184 l)
    (retire_0185b883 (c184.act h v) (by rw [ad184];exact win184) (by rw [ad184];exact al184) (by rw [ad184];exact can184))
    17#5 (read64Mem s184.mem (s184.reg 11#5 + 24#64)) [⟨false,addr (a.root+24),8⟩] (by decide) (by decide) (by decide) rfl rfl rfl
    (by change Event.mk s184.pc (s184.reg 2#5) [⟨false,s184.reg 11#5 + 24#64,8⟩] none = _;rw [ad184]) rfl
  have set188 : s188.reg 17#5 = addr (u64At m (a.root+24)) := by rw [val188,ad184,ld184]
  have pr188 : Progress (stack e) m a 2 s188.mem := by rw [mem188];exact pr184
  have loc188 := Locals.same (t:=s188) loc184 mem188
  have ad188 : s188.reg 5#5 + 16#64 = addr (dest m a+16) := by
    rw [reg188 _ (by decide) (by decide),reg184 _ (by decide) (by decide),dst];exact (BitVec.ofNat_add ..).symm
  have dst188 : OutputWord m a (dest m a+16) := ent.target pr188.ok (by decide) (by decide) (.inl miss)
  have ⟨win188,al188⟩ := outputReady h v dst188
  obtain ⟨u192,s192,c192,p188,write192,reg192,keep192⟩ := writeStep (pc:=192) (val:=u64At m (a.root+16))
    h v c188 (at188 l)
    (retire_0102b823 (c188.act h v) (by rw [ad188];exact win188) (by rw [ad188];exact al188))
    dst188 (SeenSize.u64At_lt m (a.root+16)) rfl rfl
    (by change {cpuAdvance s188 4 with mem:=store64Mem s188.mem (s188.reg 5#5 + 16#64) (s188.reg 16#5)} = _
        rw [ad188,reg188 _ (by decide) (by decide),set184])
    (by change Event.mk s188.pc (s188.reg 2#5) [⟨true,s188.reg 5#5 + 16#64,8⟩] none = _;rw [ad188]) rfl
  have loc192 := Locals.keep (t:=s192) loc188 keep192
  have pr192 := pr188.next ent (by decide) (.inl miss) write192
  have ad192 : s192.reg 5#5 + 24#64 = addr (dest m a+24) := by
    rw [reg192 _,reg188 _ (by decide) (by decide),reg184 _ (by decide) (by decide),dst];exact (BitVec.ofNat_add ..).symm
  have dst192 : OutputWord m a (dest m a+24) := ent.target pr192.ok (by decide) (by decide) (.inl miss)
  have ⟨win192,al192⟩ := outputReady h v dst192
  obtain ⟨u196,s196,c196,p192,write196,reg196,keep196⟩ := writeStep (pc:=196) (val:=u64At m (a.root+24))
    h v c192 (at192 l)
    (retire_0112bc23 (c192.act h v) (by rw [ad192];exact win192) (by rw [ad192];exact al192))
    dst192 (SeenSize.u64At_lt m (a.root+24)) rfl rfl
    (by change {cpuAdvance s192 4 with mem:=store64Mem s192.mem (s192.reg 5#5 + 24#64) (s192.reg 17#5)} = _
        rw [ad192,reg192 _,set188])
    (by change Event.mk s192.pc (s192.reg 2#5) [⟨true,s192.reg 5#5 + 24#64,8⟩] none = _;rw [ad192]) rfl
  have loc196 := Locals.keep (t:=s196) loc192 keep196
  have pr196 := pr192.next ent (by decide) (.inl miss) write196
  exact ⟨u196,s196,c196,p180.join (p184.join (p188.join (p192))),loc196,pr196,by rw [reg196 _,reg192 _,reg188 _ (by decide) (by decide),reg184 _ (by decide) (by decide),dst],by rw [reg196 _,reg192 _,reg188 _ (by decide) (by decide),reg184 _ (by decide) (by decide),root]⟩

def copy4Trace (e : Env) (a : Args) (m : Lantern.Reference.Memory) : List Event :=
  [⟨e.base+198#64,frame e a,[⟨false,cell e a 16,8⟩],none⟩,
   ⟨e.base+200#64,frame e a,[⟨true,addr (dest m a+32),8⟩],none⟩,
   ⟨e.base+202#64,frame e a,[⟨false,cell e a 24,8⟩],none⟩,
   ⟨e.base+204#64,frame e a,[⟨true,addr (dest m a+40),8⟩],none⟩]

theorem copy4 (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (c : Cursor e a l u s 198) (loc : Locals e m a s) (pr : Progress (stack e) m a 4 s.mem)
    (dst : s.reg 10#5 = addr (dest m a)) :
    ∃ w t, Cursor e a l w t 206 ∧ Segment e u s w t (copy4Trace e a m) ∧
      Locals e m a t ∧ Progress (stack e) m a 6 t.mem := by
  let s198 := s
  have c198 := c
  have loc198 := loc
  have pr198 := pr
  have ad198 : s198.reg 2#5 + 16#64 = cell e a 16 := by rw [c198.stack] <;> rfl
  have win198 := cellWin v 16 (by unfold own;decide)
  have al198 := cellAligned v 16 (by unfold own;decide) (by decide)
  have can198 := cellSpan v 16 (by unfold own;decide)
  obtain ⟨u200,s200,c200,p198,mem200,val200,reg200⟩ := loadStep (pc:=200) h v c198 (at198 l)
    (retire_6642 (c198.act h v) (by rw [ad198];exact win198) (by rw [ad198];exact al198) (by rw [ad198];exact can198))
    12#5 (read64Mem s198.mem (s198.reg 2#5 + 16#64)) [⟨false,cell e a 16,8⟩] (by decide) (by decide) (by decide) rfl rfl rfl
    (by change Event.mk s198.pc (s198.reg 2#5) [⟨false,s198.reg 2#5 + 16#64,8⟩] none = _;rw [ad198]) rfl
  have set200 : s200.reg 12#5 = addr (u64At m a.payload) := by rw [val200,ad198,loc198.payload]
  have pr200 : Progress (stack e) m a 4 s200.mem := by rw [mem200];exact pr198
  have loc200 := Locals.same (t:=s200) loc198 mem200
  have ad200 : s200.reg 10#5 + 32#64 = addr (dest m a+32) := by
    rw [reg200 _ (by decide) (by decide),dst];exact (BitVec.ofNat_add ..).symm
  have dst200 : OutputWord m a (dest m a+32) := ent.target pr200.ok (by decide) (by decide) (.inr (by decide))
  have ⟨win200,al200⟩ := outputReady h v dst200
  obtain ⟨u202,s202,c202,p200,write202,reg202,keep202⟩ := writeStep (pc:=202) (val:=u64At m (a.payload))
    h v c200 (at200 l)
    (retire_f110 (c200.act h v) (by rw [ad200];exact win200) (by rw [ad200];exact al200))
    dst200 (SeenSize.u64At_lt m (a.payload)) rfl rfl
    (by change {cpuAdvance s200 2 with mem:=store64Mem s200.mem (s200.reg 10#5 + 32#64) (s200.reg 12#5)} = _
        rw [ad200,set200])
    (by change Event.mk s200.pc (s200.reg 2#5) [⟨true,s200.reg 10#5 + 32#64,8⟩] none = _;rw [ad200]) rfl
  have loc202 := Locals.keep (t:=s202) loc200 keep202
  have pr202 := pr200.next ent (by decide) (.inr (by decide)) write202
  have ad202 : s202.reg 2#5 + 24#64 = cell e a 24 := by rw [c202.stack] <;> rfl
  have win202 := cellWin v 24 (by unfold own;decide)
  have al202 := cellAligned v 24 (by unfold own;decide) (by decide)
  have can202 := cellSpan v 24 (by unfold own;decide)
  obtain ⟨u204,s204,c204,p202,mem204,val204,reg204⟩ := loadStep (pc:=204) h v c202 (at202 l)
    (retire_6662 (c202.act h v) (by rw [ad202];exact win202) (by rw [ad202];exact al202) (by rw [ad202];exact can202))
    12#5 (read64Mem s202.mem (s202.reg 2#5 + 24#64)) [⟨false,cell e a 24,8⟩] (by decide) (by decide) (by decide) rfl rfl rfl
    (by change Event.mk s202.pc (s202.reg 2#5) [⟨false,s202.reg 2#5 + 24#64,8⟩] none = _;rw [ad202]) rfl
  have set204 : s204.reg 12#5 = addr (u64At m a.slot) := by rw [val204,ad202,loc202.slot]
  have pr204 : Progress (stack e) m a 5 s204.mem := by rw [mem204];exact pr202
  have loc204 := Locals.same (t:=s204) loc202 mem204
  have ad204 : s204.reg 10#5 + 40#64 = addr (dest m a+40) := by
    rw [reg204 _ (by decide) (by decide),reg202 _,reg200 _ (by decide) (by decide),dst];exact (BitVec.ofNat_add ..).symm
  have dst204 : OutputWord m a (dest m a+40) := ent.target pr204.ok (by decide) (by decide) (.inr (by decide))
  have ⟨win204,al204⟩ := outputReady h v dst204
  obtain ⟨u206,s206,c206,p204,write206,reg206,keep206⟩ := writeStep (pc:=206) (val:=u64At m (a.slot))
    h v c204 (at204 l)
    (retire_f510 (c204.act h v) (by rw [ad204];exact win204) (by rw [ad204];exact al204))
    dst204 (SeenSize.u64At_lt m (a.slot)) rfl rfl
    (by change {cpuAdvance s204 2 with mem:=store64Mem s204.mem (s204.reg 10#5 + 40#64) (s204.reg 12#5)} = _
        rw [ad204,set204])
    (by change Event.mk s204.pc (s204.reg 2#5) [⟨true,s204.reg 10#5 + 40#64,8⟩] none = _;rw [ad204]) rfl
  have loc206 := Locals.keep (t:=s206) loc204 keep206
  have pr206 := pr204.next ent (by decide) (.inr (by decide)) write206
  exact ⟨u206,s206,c206,p198.join (p200.join (p202.join (p204))),loc206,pr206⟩

end Lantern.Proofs.RISCV64.SeenAddBlock
