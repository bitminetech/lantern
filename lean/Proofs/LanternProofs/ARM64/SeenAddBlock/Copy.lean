import LanternProofs.ARM64.SeenAddBlock.Store

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}




structure Locals (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) : Prop where
  payload : s.mem.read64 (cell e a 32) = addr (u64At m a.payload)
  slot : s.mem.read64 (cell e a 40) = addr (u64At m a.slot)

theorem Locals.same (k : Locals e m a s) (eq : t.mem = s.mem) : Locals e m a t :=
  ⟨by rw [eq,k.payload],by rw [eq,k.slot]⟩

theorem post {p val i : Nat} (v : Admit e m a) (c : Cursor e m a s i)
    (loc : Locals e m a s) (out : OutputWord m a p) (lt : val < 2^64) :
    let t := s.setMem (s.mem.write64 (addr p) (addr val))
    Cursor e m a t i ∧ Locals e m a t ∧ SetWord s.mem.read8 p val t.mem.read8 := by
  let t := s.setMem (s.mem.write64 (addr p) (addr val))
  have wr := stored s.mem out lt
  have ⟨fm,sv⟩ := updated (s:=s) (t:=t) v out c.frame c.kept (addr val) rfl
  have keep (j : Nat) (hj : j+8 ≤ 112) : t.mem.read64 (cell e a j) = s.mem.read64 (cell e a j) := by
    apply readWordAgree
    intro k hk
    exact wr.frame _ (fun hw => (v.entry.stackApart _
      (slotInside v hj _ (within_addr (slotFits v hj) hk))).2.2 (out.wr _ hw))
  exact ⟨⟨c.run,c.pc,c.sp,fun j lo hi => c.preserved j lo hi,sv,fm,fun q ns nw =>
    (wr.frame q (fun hw => nw (out.wr q hw))).trans (c.outside q ns nw)⟩,
    ⟨(keep 32 (by decide)).trans loc.payload,(keep 40 (by decide)).trans loc.slot⟩,wr⟩

theorem bump {i : Nat} (c : Cursor e m a s i) : Cursor e m a s.advancePC (i+1) :=
  tick (d:=0#5) c (by decide) rfl rfl rfl rfl (fun _ _ => rfl)

def countTrace (e : Env) (a : Args) :=
  [atStep e a 36,atStep e a 37,atStep e a 38 [⟨true,addr (countPtr a),8⟩]]

theorem increment (v : Admit e m a) (ent : Entry m a) (c : Cursor e m a s 36)
    (loc : Locals e m a s) (miss : found m a = missing) (ok : sufficient m a)
    (seen : s.readReg64 (.gpr 0#5) = addr a.seen) (root : s.readReg64 (.gpr 1#5) = addr a.root)
    (tableP : s.readReg64 (.gpr 9#5) = addr (table a)) (cnt : s.readReg64 (.gpr 10#5) = addr a.count)
    (step48 : s.readReg64 (.gpr 12#5) = 48#64) :
    ∃ t, Cursor e m a t 39 ∧ Prefix e s t (countTrace e a) ∧
      Locals e m a t ∧ Progress (stack e) m a 0 t.mem.read8 ∧
      t.readReg64 (.gpr 9#5) = addr (dest m a) ∧ t.readReg64 (.gpr 1#5) = addr a.root := by
  have madd : e.prog.evalInst i36 s = (s.writeReg64 (.gpr 9#5) (addr (dest m a))).advancePC := by
    change (s.writeReg64 (.gpr 9#5) (s.readReg64 (.gpr 9#5) +
      s.readReg64 (.gpr 10#5) * s.readReg64 (.gpr 12#5))).advancePC = _
    rw [tableP,cnt,step48,destMiss miss]
  obtain ⟨s37,c37,p36,m37,_,val37,reg37⟩ := assign (x:=i36) (d:=9#5) (ac:=[]) v c
    ⟨by decide,dec36⟩ rfl rfl rfl (by decide) madd
  have add := evalAdd e.prog s37 (.gpr 10#5) (.gpr 10#5) 1#12
  rw [reg37 _ (by decide),cnt] at add
  obtain ⟨s38,c38,p37,m38,_,val38,reg38⟩ := assign (x:=i37) (d:=10#5) (ac:=[]) v c37
    ⟨by decide,dec37⟩ rfl rfl rfl (by decide) add
  have ad : s38.readReg64 (.gpr 0#5)+48#64 = addr (countPtr a) := by
    rw [reg38 _ (by decide),reg37 _ (by decide),seen];exact (BitVec.ofNat_add ..).symm
  have out := ent.counter miss ok
  have st := strQ e.prog s38 10#5 0#5 48#64 (by rw [ad];exact canStore (s:=s38) v out c38.frame)
  have val : s38.readReg64 (.gpr 10#5) = addr (a.count+1) := by rw [val38];change addr a.count + addr 1 = _;exact (BitVec.ofNat_add ..).symm
  rw [ad,val] at st
  have p38 := one (x:=i38) (ac:=[⟨true,addr (countPtr a),8⟩]) v c38 ⟨by decide,dec38⟩ rfl rfl
    (by change Event.mk s38.pc s38.sp [⟨true,s38.readReg64 (.gpr 0#5)+48#64,8⟩] none = _;rw [ad])
  erw [st] at p38
  obtain ⟨cp,kp,wp⟩ := post v c38 (loc.same (t:=s38) (m38.trans m37)) out ent.nextLt
  refine ⟨_,bump cp,p36.append (p37.append p38),⟨kp.payload,kp.slot⟩,startMiss miss ok c38.outside wp,?_,?_⟩
  · exact (reg38 _ (by decide)).trans val37
  · exact (reg38 _ (by decide)).trans ((reg37 _ (by decide)).trans root)

def copy0Trace (e : Env) (a : Args) (m : Lantern.Reference.Memory) :=
  [atStep e a 39 [⟨false,addr (a.root+0),8⟩,⟨false,addr (a.root+8),8⟩],
   atStep e a 40 [⟨true,addr (dest m a+0),8⟩,⟨true,addr (dest m a+8),8⟩]]

theorem copy0 (v : Admit e m a) (ent : Entry m a) (c : Cursor e m a s 39)
    (loc : Locals e m a s) (pr : Progress (stack e) m a 0 s.mem.read8)
    (dst : s.readReg64 (.gpr 9#5) = addr (dest m a)) (root : s.readReg64 (.gpr 1#5) = addr a.root)
    (miss : found m a = missing) :
    ∃ t, Cursor e m a t 41 ∧ Prefix e s t (copy0Trace e a m) ∧
      Locals e m a t ∧ Progress (stack e) m a 2 t.mem.read8 ∧
      t.readReg64 (.gpr 9#5) = addr (dest m a) ∧ t.readReg64 (.gpr 1#5) = addr a.root := by
  let s39 := s
  have c39 := c
  have ad : s.readReg64 (.gpr 1#5) + 0#64 = addr (a.root+0) := by rw [root];exact (BitVec.ofNat_add ..).symm
  have hi : addr (a.root+0) + 8#64 = addr (a.root+8) := by rw [← BitVec.ofNat_add _ 8,Nat.add_assoc]
  obtain ⟨can0,rd0⟩ := readKey v ent c 0 (by decide) (by decide)
  obtain ⟨can1,rd1⟩ := readKey v ent c 8 (by decide) (by decide)
  have ld := ldpQ e.prog s 16#5 17#5 (.gpr 1#5) 0#64 _ rfl ad can0 (by rw [hi];exact can1)
  rw [hi,rd0,rd1] at ld
  obtain ⟨s40,c40,p39,m40,x16,x17,reg40⟩ := pair (x:=i39) (r:=16#5) (k:=17#5)
    (ac:=[⟨false,addr (a.root+0),8⟩,⟨false,addr (a.root+8),8⟩]) v c ⟨by decide,dec39⟩ rfl rfl
    (by change Event.mk s.pc s.sp [⟨false,s.readReg64 (.gpr 1#5)+0#64,8⟩,⟨false,s.readReg64 (.gpr 1#5)+0#64+8#64,8⟩] none = _
        rw [ad,hi]) (by decide) (by decide) (by decide) ld
  have addrD : s40.readReg64 (.gpr 9#5) + 0#64 = addr (dest m a+0) := by
    rw [reg40 _ (by decide) (by decide),dst];exact (BitVec.ofNat_add ..).symm
  have high : addr (dest m a+0)+8#64 = addr (dest m a+8) := by rw [← BitVec.ofNat_add _ 8,Nat.add_assoc]
  have out0 := ent.target (d:=0) pr.ok (by decide) (by decide) (.inl miss)
  have out1 := ent.target (d:=8) pr.ok (by decide) (by decide) (.inl miss)
  have st := stpQ e.prog s40 16#5 17#5 (.gpr 9#5) 0#64 _ rfl addrD
    (canStore (s:=s40) v out0 c40.frame) (by rw [high];exact canStore (s:=s40) v out1 c40.frame)
  rw [high,x16,x17] at st
  have p40 := one (x:=i40) (ac:=[⟨true,addr (dest m a+0),8⟩,⟨true,addr (dest m a+8),8⟩]) v c40 ⟨by decide,dec40⟩ rfl rfl
    (by change Event.mk s40.pc s40.sp [⟨true,s40.readReg64 (.gpr 9#5)+0#64,8⟩,
          ⟨true,s40.readReg64 (.gpr 9#5)+0#64+8#64,8⟩] none = _;rw [addrD,high])
  erw [st] at p40
  have pr' : Progress (stack e) m a 0 s40.mem.read8 := by rw [m40];exact pr
  obtain ⟨ca,la,wa⟩ := post v c40 (loc.same (t:=s40) m40) out0 (SeenSize.u64At_lt m (a.root+0))
  obtain ⟨cb,lb,wb⟩ := post v ca la out1 (SeenSize.u64At_lt m (a.root+8))
  have pa := pr'.next ent (by decide) (.inl miss) wa
  exact ⟨_,bump cb,p39.append p40,⟨lb.payload,lb.slot⟩,pa.next ent (by decide) (.inl miss) wb,
    (reg40 _ (by decide) (by decide)).trans dst,(reg40 _ (by decide) (by decide)).trans root⟩

def copy2Trace (e : Env) (a : Args) (m : Lantern.Reference.Memory) :=
  [atStep e a 41 [⟨false,addr (a.root+16),8⟩,⟨false,addr (a.root+24),8⟩],
   atStep e a 42 [⟨true,addr (dest m a+16),8⟩,⟨true,addr (dest m a+24),8⟩]]

theorem copy2 (v : Admit e m a) (ent : Entry m a) (c : Cursor e m a s 41)
    (loc : Locals e m a s) (pr : Progress (stack e) m a 2 s.mem.read8)
    (dst : s.readReg64 (.gpr 9#5) = addr (dest m a)) (root : s.readReg64 (.gpr 1#5) = addr a.root)
    (miss : found m a = missing) :
    ∃ t, Cursor e m a t 43 ∧ Prefix e s t (copy2Trace e a m) ∧
      Locals e m a t ∧ Progress (stack e) m a 4 t.mem.read8 ∧
      t.readReg64 (.gpr 9#5) = addr (dest m a) ∧ t.readReg64 (.gpr 1#5) = addr a.root := by
  let s41 := s
  have c41 := c
  have ad : s.readReg64 (.gpr 1#5) + 16#64 = addr (a.root+16) := by rw [root];exact (BitVec.ofNat_add ..).symm
  have hi : addr (a.root+16) + 8#64 = addr (a.root+24) := by rw [← BitVec.ofNat_add _ 8,Nat.add_assoc]
  obtain ⟨can0,rd0⟩ := readKey v ent c 16 (by decide) (by decide)
  obtain ⟨can1,rd1⟩ := readKey v ent c 24 (by decide) (by decide)
  have ld := ldpQ e.prog s 16#5 17#5 (.gpr 1#5) 16#64 _ rfl ad can0 (by rw [hi];exact can1)
  rw [hi,rd0,rd1] at ld
  obtain ⟨s42,c42,p41,m42,x16,x17,reg42⟩ := pair (x:=i41) (r:=16#5) (k:=17#5)
    (ac:=[⟨false,addr (a.root+16),8⟩,⟨false,addr (a.root+24),8⟩]) v c ⟨by decide,dec41⟩ rfl rfl
    (by change Event.mk s.pc s.sp [⟨false,s.readReg64 (.gpr 1#5)+16#64,8⟩,⟨false,s.readReg64 (.gpr 1#5)+16#64+8#64,8⟩] none = _
        rw [ad,hi]) (by decide) (by decide) (by decide) ld
  have addrD : s42.readReg64 (.gpr 9#5) + 16#64 = addr (dest m a+16) := by
    rw [reg42 _ (by decide) (by decide),dst];exact (BitVec.ofNat_add ..).symm
  have high : addr (dest m a+16)+8#64 = addr (dest m a+24) := by rw [← BitVec.ofNat_add _ 8,Nat.add_assoc]
  have out0 := ent.target (d:=16) pr.ok (by decide) (by decide) (.inl miss)
  have out1 := ent.target (d:=24) pr.ok (by decide) (by decide) (.inl miss)
  have st := stpQ e.prog s42 16#5 17#5 (.gpr 9#5) 16#64 _ rfl addrD
    (canStore (s:=s42) v out0 c42.frame) (by rw [high];exact canStore (s:=s42) v out1 c42.frame)
  rw [high,x16,x17] at st
  have p42 := one (x:=i42) (ac:=[⟨true,addr (dest m a+16),8⟩,⟨true,addr (dest m a+24),8⟩]) v c42 ⟨by decide,dec42⟩ rfl rfl
    (by change Event.mk s42.pc s42.sp [⟨true,s42.readReg64 (.gpr 9#5)+16#64,8⟩,
          ⟨true,s42.readReg64 (.gpr 9#5)+16#64+8#64,8⟩] none = _;rw [addrD,high])
  erw [st] at p42
  have pr' : Progress (stack e) m a 2 s42.mem.read8 := by rw [m42];exact pr
  obtain ⟨ca,la,wa⟩ := post v c42 (loc.same (t:=s42) m42) out0 (SeenSize.u64At_lt m (a.root+16))
  obtain ⟨cb,lb,wb⟩ := post v ca la out1 (SeenSize.u64At_lt m (a.root+24))
  have pa := pr'.next ent (by decide) (.inl miss) wa
  exact ⟨_,bump cb,p41.append p42,⟨lb.payload,lb.slot⟩,pa.next ent (by decide) (.inl miss) wb,
    (reg42 _ (by decide) (by decide)).trans dst,(reg42 _ (by decide) (by decide)).trans root⟩

def copy4Trace (e : Env) (a : Args) (m : Lantern.Reference.Memory) :=
  [atStep e a 44 [⟨false,cell e a 32,8⟩,⟨false,cell e a 40,8⟩],
   atStep e a 45 [⟨true,addr (dest m a+32),8⟩,⟨true,addr (dest m a+40),8⟩]]

theorem copy4 (v : Admit e m a) (ent : Entry m a) (c : Cursor e m a s 44)
    (loc : Locals e m a s) (pr : Progress (stack e) m a 4 s.mem.read8)
    (dst : s.readReg64 (.gpr 0#5) = addr (dest m a)) :
    ∃ t, Cursor e m a t 46 ∧ Prefix e s t (copy4Trace e a m) ∧
      Locals e m a t ∧ Progress (stack e) m a 6 t.mem.read8 := by
  let s44 := s
  have c44 := c
  have lo := loc.payload
  have hi := loc.slot
  have ad44 : s44.readReg64 .sp + 32#64 = cell e a 32 := by
    change s44.sp + 32#64 = _;rw [c44.sp];exact (BitVec.ofNat_add ..).symm
  have hi44 : cell e a 32 + 8#64 = cell e a 40 := by unfold cell;rw [← BitVec.ofNat_add _ 8,Nat.add_assoc]
  have ld44 := ldpQ e.prog s44 2#5 3#5 .sp 32#64 _ (c44.al v) ad44
    (slotCanRead (k:=32) v c44.frame (by decide)) (by rw [hi44];exact slotCanRead (k:=40) v c44.frame (by decide))
  rw [hi44,lo,hi] at ld44
  obtain ⟨s45,c45,p44,m45,x2,x3,reg45⟩ := pair (x:=i44) (r:=2#5) (k:=3#5)
    (ac:=[⟨false,cell e a 32,8⟩,⟨false,cell e a 40,8⟩]) v c44 ⟨by decide,dec44⟩ rfl rfl
    (by change Event.mk s44.pc s44.sp [⟨false,s44.readReg64 .sp + 32#64,8⟩,⟨false,s44.readReg64 .sp + 32#64 + 8#64,8⟩] none = _
        rw [ad44,hi44]) (by decide) (by decide) (by decide) ld44
  have addrD : s45.readReg64 (.gpr 0#5) + 32#64 = addr (dest m a+32) := by
    rw [reg45 _ (by decide) (by decide),dst];exact (BitVec.ofNat_add ..).symm
  have high : addr (dest m a+32)+8#64 = addr (dest m a+40) := by rw [← BitVec.ofNat_add _ 8,Nat.add_assoc]
  have out0 := ent.target (d:=32) pr.ok (by decide) (by decide) (.inr (by decide))
  have out1 := ent.target (d:=40) pr.ok (by decide) (by decide) (.inr (by decide))
  have st := stpQ e.prog s45 2#5 3#5 (.gpr 0#5) 32#64 _ rfl addrD
    (canStore (s:=s45) v out0 c45.frame) (by rw [high];exact canStore (s:=s45) v out1 c45.frame)
  rw [high,x2,x3] at st
  have p45 := one (x:=i45) (ac:=[⟨true,addr (dest m a+32),8⟩,⟨true,addr (dest m a+40),8⟩]) v c45 ⟨by decide,dec45⟩ rfl rfl
    (by change Event.mk s45.pc s45.sp [⟨true,s45.readReg64 (.gpr 0#5)+32#64,8⟩,
          ⟨true,s45.readReg64 (.gpr 0#5)+32#64+8#64,8⟩] none = _;rw [addrD,high])
  erw [st] at p45
  have pr' : Progress (stack e) m a 4 s45.mem.read8 := by rw [m45];exact pr
  obtain ⟨ca,la,wa⟩ := post v c45 (loc.same (t:=s45) m45) out0 (SeenSize.u64At_lt m a.payload)
  obtain ⟨cb,lb,wb⟩ := post v ca la out1 (SeenSize.u64At_lt m a.slot)
  have pa := pr'.next ent (by decide) (.inr (by decide)) wa
  exact ⟨_,bump cb,p44.append p45,⟨lb.payload,lb.slot⟩,pa.next ent (by decide) (.inr (by decide)) wb⟩

end Lantern.Proofs.ARM64.SeenAddBlock
