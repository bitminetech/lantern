import LanternProofs.ARM64.lantern_node_aggregate.Loop

namespace Lantern.Proofs.ARM64.lantern_node_aggregate

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeAggregate Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

private theorem canRead4_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 4, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 4 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 4 fun j hj => ?_, allNoLazyFree_of_canRead1 4 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

private theorem read32_toNat_eq_u32At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    (mem.read32 (addr a)).toNat = u32At m a := by
  have hAddr : ∀ j : Nat, addr a + BitVec.ofNat 64 j = addr (a + j) := fun j => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have hb : ∀ j : Nat, (mem.read8 (addr a + BitVec.ofNat 64 j)).toNat = (byteAt m (a + j)).toNat :=
    fun j => by rw [hAddr j, hm, byteAt, UInt8.toNat_toBitVec]
  simp only [Arm64.Memory.read32, u32At, readLE]
  rw [bv8_append_toNat,bv8_append_toNat,bv8_append_toNat]
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  simp only [Nat.add_zero] at b0
  simp only [Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3]
  omega

def read4 (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, e.state.sp,[⟨false,addr p,4⟩],none⟩

theorem eval32 (p : Program) (s : State) (d : Word)
    (ok : s.mem.canRead (get s 12 + d) 4 = true) :
    p.evalInst (load32 d) s = (put s 11 ((s.mem.read32 (get s 12 + d)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 12#5) + d) 4 = true at ok
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,ok,State.writeReg]
  <;> rfl

theorem read32Step (ha : admitted e m a) {i : Fin 24} (pos : At e s i.val)
    (d : Word) (p : Nat) (loc : get s 12 + d = addr p)
    (code : (instrs a.preset)[i.val]! = load32 d)
    (perm : ∀ j, j < 4 → readable m a (addr p + addr j)) :
    Fragment e s ((put s 11 (addr (offset m p))).advancePC) [read4 e i.val p] := by
  have hc : s.mem.canRead (get s 12 + d) 4 = true := by
    rw [pos.frame.memory,loc]
    exact canRead4_of_canRead1 _ _ (fun j h => ha.2.readPerm _ (perm j h))
  apply fragmentStep (i := i) ha.1 (by rw [pos.frame.memory];exact ha.2.loaded)
    (pos.frame.running.trans ha.2.running) pos.pc (by rw [code];rfl) (by rw [code];rfl)
  · have value : (e.state.mem.read32 (addr p)).zeroExtend 64 = addr (offset m p) := by
      rw [offset_eq,← read32_toNat_eq_u32At _ _ ha.2.memory]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    unfold eval
    rw [code,eval32 _ _ _ hc,loc,pos.frame.memory,value]
  · rw [code]
    have obs : (event (load32 d) s).accesses = [⟨false,get s 12+d,4⟩] := by
      simp [event,dataAccesses,evalAddrMode,argReg,MemWidth.bytes]
      rfl
    exact Event.mk.injEq .. |>.mpr ⟨pos.pc,pos.frame.stack,obs.trans (by rw [loc]),rfl⟩

theorem plusStep (p : Program) (s : State) (d a b : Nat) :
    p.evalInst (regOp .ADD (r d) (r a) (r b)) s =
      (put s d (get s a + get s b)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,addWithCarry64_false_res]

theorem minusStep (p : Program) (s : State) :
    p.evalInst (regOp .SUB (r 9) (r 9) (r 11)) s =
      (put s 9 (get s 9 - get s 11)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,subResult]

theorem checkStep (p : Program) (s : State) (k : BitVec 12) :
    p.evalInst (checkLen k) s =
      (s.setPState (AddWithCarry64 (get s 9) (~~~(k.zeroExtend 64)) true).2).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64]
  <;> rfl

theorem badStep (p : Program) (s : State) :
    p.evalInst bad s = (put s 0 (addr failure)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.writeReg]
  <;> rfl

private theorem wordDiff (x y : Word) : x-y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· + y) h
    rw [BitVec.sub_add_cancel] at this
    exact this.trans (BitVec.zero_add y)
  · intro h
    rw [h,BitVec.sub_self];rfl


theorem branchSmall (p : Program) (s : State) (d : Word) {x y : Nat}
    (hx : x < 2^64) (hy : y < 2^64)
    (f : s.pstate = (AddWithCarry64 (addr x) (~~~addr y) true).2) :
    p.evalInst (.bCond .CC d) s = if y ≤ x then s.advancePC else s.setPC (s.pc+d) := by
  simp [Program.evalInst,execInstWithSvc,ConditionHolds,f,subC,
    show (addr x).toNat = x from Nat.mod_eq_of_lt hx,show (addr y).toNat = y from Nat.mod_eq_of_lt hy]
  split <;> split <;> first | rfl | omega

theorem branchLarge (p : Program) (s : State) (d : Word) {x y : Nat}
    (hx : x < 2^64) (hy : y < 2^64)
    (f : s.pstate = (AddWithCarry64 (addr x) (~~~addr y) true).2) :
    p.evalInst (.bCond .HI d) s = if x ≤ y then s.advancePC else s.setPC (s.pc+d) := by
  have a : (addr x).toNat = x := Nat.mod_eq_of_lt hx
  have b : (addr y).toNat = y := Nat.mod_eq_of_lt hy
  have z : (addr x - addr y == 0) = decide (x=y) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,wordDiff,← BitVec.toNat_inj,a,b]
  simp only [Program.evalInst,execInstWithSvc,ConditionHolds,f,subC,subZ,a,b,z,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  <;> split <;> split <;> first | rfl | omega

def prefixTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [readEvent e 0 (a.view+16),readEvent e 1 (a.view+8),quietEvent e 2,quietEvent e 3] ++
  if 4 ≤ count m a then
    [quietEvent e 4,read4 e 5 (payload m a),quietEvent e 6,quietEvent e 7] ++
    if message m a ≤ count m a then
      [quietEvent e 8,quietEvent e 9,quietEvent e 10] ++
      if 12 ≤ rest m a then
        [quietEvent e 11,quietEvent e 12,read4 e 13 (a.view+msgPos m a+8),quietEvent e 14,quietEvent e 15] ++
        if inner m a ≤ rest m a then [quietEvent e 16,quietEvent e 17] else []
      else []
    else []
  else []

theorem diff {x y : Nat} (hx : x < 2^64) (le : y ≤ x) :
    addr x - addr y = addr (x-y) := by
  have a : (addr x).toNat = x := Nat.mod_eq_of_lt hx
  have b : (addr y).toNat = y := Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by change (addr y).toNat ≤ (addr x).toNat;omega),a,b,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, Fragment e e.state t (prefixTrace e m a) ∧
      ((Valid m a ∧ At e t 18 ∧ get t 10 = addr (position m a) ∧ get t 9 = addr (length m a)) ∨
       (¬ Valid m a ∧ At e t 22)) := by
  let s0 := e.state
  have p0 : At e s0 0 := ⟨CoreFrame.refl _, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  have base : get s0 0 = addr a.view := ha.2.argRegs 0 (by simp [argsList])
  let s1 := (put s0 9 (addr (count m a))).advancePC
  have p1 : At e s1 1 := (p0.write (d := 9) (by decide) _).next
  have w0 : Fragment e s0 s1 [readEvent e 0 (a.view+16)] :=
    readWordStep (i := ⟨0,by decide⟩) ha p0 (base) rfl
      (canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (readHeader he (d := 16) (by decide) hj)))
  let s2 := (put s1 10 (addr (start m a))).advancePC
  have p2 : At e s2 2 := (p1.write (d := 10) (by decide) _).next
  have w1 : Fragment e s1 s2 [readEvent e 1 (a.view+8)] :=
    readWordStep (i := ⟨1,by decide⟩) ha p1 (by simp (config := {decide := true}) only [s1,getNext,getFlags,getPutSame,getPutOther,base]) rfl
      (canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (readHeader he (d := 8) (by decide) hj)))
  let s3 := (s2.setPState ((AddWithCarry64 (get s2 9) (~~~4) true).2)).advancePC
  have p3 : At e s3 3 := (p2.flags _).next
  have w2 := quietStep (i := ⟨2,by decide⟩) ha p2.frame p2.pc rfl rfl
    (show eval a.preset e.prog 2 s2 = s3 from checkStep _ _ 4) ⟨rfl,rfl⟩
  have sem3 : eval a.preset e.prog 3 s3 =
      if 4 ≤ count m a then s3.advancePC else s3.setPC (s3.pc+76) := by
    change e.prog.evalInst (.bCond .CC 76) s3 = _
    apply branchSmall (x := count m a) (y := 4) _ _ _ (countLt m a) (by decide)
    change (AddWithCarry64 (get s2 9) (~~~(4 : Word)) true).2 = _
    rw [show get s2 9 = addr (count m a) by simp (config := {decide := true}) only [s2,s1,getNext,getFlags,getPutSame,getPutOther]] <;> rfl
  by_cases h0 : 4 ≤ count m a
  case neg =>
    rw [ite_eq_right h0] at sem3
    have w3 := quietStep (i := ⟨3,by decide⟩) ha p3.frame p3.pc rfl rfl sem3 ⟨rfl,rfl⟩
    refine ⟨_,?_,Or.inr ⟨fun h => h0 h.1,p3.forward 76 rfl⟩⟩
    simp only [prefixTrace,ite_eq_right h0]
    have path := fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 (w3)))
    exact path
  rw [ite_eq_left h0] at sem3
  let s4 := s3.advancePC
  have p4 : At e s4 4 := p3.next
  have w3 := quietStep (i := ⟨3,by decide⟩) ha p3.frame p3.pc rfl rfl sem3 ⟨rfl,rfl⟩
  let s5 := (put s4 12 (get s4 0 + get s4 10)).advancePC
  have p5 : At e s5 5 := (p4.write (d := 12) (by decide) _).next
  have w4 := quietStep (i := ⟨4,by decide⟩) ha p4.frame p4.pc rfl rfl
    (show eval a.preset e.prog 4 s4 = s5 from plusStep _ _ 12 0 10) ⟨rfl,rfl⟩
  let s6 := (put s5 11 (addr (message m a))).advancePC
  have p6 : At e s6 6 := (p5.write (d := 11) (by decide) _).next
  have w5 := read32Step (i := ⟨5,by decide⟩) ha p5 0 (payload m a)
    (by simp (config := {decide := true}) only [s5,s4,s3,s2,s1,getNext,getFlags,getPutSame,getPutOther,base,BitVec.add_zero];simp only [payload,addr,BitVec.ofNat_add];exact BitVec.add_zero _) rfl (fun j hj => readMessage he h0 hj)
  let s7 := (s6.setPState ((AddWithCarry64 (get s6 11) (~~~get s6 9) true).2)).advancePC
  have p7 : At e s7 7 := (p6.flags _).next
  have w6 := quietStep (i := ⟨6,by decide⟩) ha p6.frame p6.pc rfl rfl
    (show eval a.preset e.prog 6 s6 = s7 from cmpStep _ _ 11 9) ⟨rfl,rfl⟩
  have sem7 : eval a.preset e.prog 7 s7 =
      if message m a ≤ count m a then s7.advancePC else s7.setPC (s7.pc+60) := by
    change e.prog.evalInst (.bCond .HI 60) s7 = _
    apply branchLarge (x := message m a) (y := count m a) _ _ _ (by have h := offsetLt m (payload m a);exact Nat.lt_trans h (by decide)) (countLt m a)
    change (AddWithCarry64 (get s6 11) (~~~(get s6 9 : Word)) true).2 = _
    rw [show get s6 9 = addr (count m a) by simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getNext,getFlags,getPutSame,getPutOther],show get s6 11 = addr (message m a) by simp (config := {decide := true}) only [s6,getNext,getFlags,getPutSame,getPutOther]] <;> rfl
  by_cases h1 : message m a ≤ count m a
  case neg =>
    rw [ite_eq_right h1] at sem7
    have w7 := quietStep (i := ⟨7,by decide⟩) ha p7.frame p7.pc rfl rfl sem7 ⟨rfl,rfl⟩
    refine ⟨_,?_,Or.inr ⟨fun h => h1 h.2.1,p7.forward 60 rfl⟩⟩
    simp only [prefixTrace,ite_eq_left h0,ite_eq_right h1]
    have path := fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 (fragmentAppend w3 (fragmentAppend w4 (fragmentAppend w5 (fragmentAppend w6 (w7)))))))
    exact path
  rw [ite_eq_left h1] at sem7
  let s8 := s7.advancePC
  have p8 : At e s8 8 := p7.next
  have w7 := quietStep (i := ⟨7,by decide⟩) ha p7.frame p7.pc rfl rfl sem7 ⟨rfl,rfl⟩
  let s9 := (put s8 9 (get s8 9 - get s8 11)).advancePC
  have p9 : At e s9 9 := (p8.write (d := 9) (by decide) _).next
  have w8 := quietStep (i := ⟨8,by decide⟩) ha p8.frame p8.pc rfl rfl
    (show eval a.preset e.prog 8 s8 = s9 from minusStep ..) ⟨rfl,rfl⟩
  have rest9 : get s9 9 = addr (rest m a) := by
    simp (config := {decide := true}) only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getNext,getFlags,getPutSame,getPutOther]
    exact diff (countLt ..) h1
  let s10 := (s9.setPState ((AddWithCarry64 (get s9 9) (~~~12) true).2)).advancePC
  have p10 : At e s10 10 := (p9.flags _).next
  have w9 := quietStep (i := ⟨9,by decide⟩) ha p9.frame p9.pc rfl rfl
    (show eval a.preset e.prog 9 s9 = s10 from checkStep _ _ 12) ⟨rfl,rfl⟩
  have sem10 : eval a.preset e.prog 10 s10 =
      if 12 ≤ rest m a then s10.advancePC else s10.setPC (s10.pc+48) := by
    change e.prog.evalInst (.bCond .CC 48) s10 = _
    apply branchSmall (x := rest m a) (y := 12) _ _ _ (restLt m a) (by decide)
    change (AddWithCarry64 (get s9 9) (~~~(12 : Word)) true).2 = _
    rw [show get s9 9 = addr (rest m a) by exact rest9] <;> rfl
  by_cases h2 : 12 ≤ rest m a
  case neg =>
    rw [ite_eq_right h2] at sem10
    have w10 := quietStep (i := ⟨10,by decide⟩) ha p10.frame p10.pc rfl rfl sem10 ⟨rfl,rfl⟩
    refine ⟨_,?_,Or.inr ⟨fun h => h2 h.2.2.1,p10.forward 48 rfl⟩⟩
    simp only [prefixTrace,ite_eq_left h0,ite_eq_left h1,ite_eq_right h2]
    have path := fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 (fragmentAppend w3 (fragmentAppend w4 (fragmentAppend w5 (fragmentAppend w6 (fragmentAppend w7 (fragmentAppend w8 (fragmentAppend w9 (w10))))))))))
    exact path
  rw [ite_eq_left h2] at sem10
  let s11 := s10.advancePC
  have p11 : At e s11 11 := p10.next
  have w10 := quietStep (i := ⟨10,by decide⟩) ha p10.frame p10.pc rfl rfl sem10 ⟨rfl,rfl⟩
  let s12 := (put s11 10 (get s11 10 + get s11 11)).advancePC
  have p12 : At e s12 12 := (p11.write (d := 10) (by decide) _).next
  have w11 := quietStep (i := ⟨11,by decide⟩) ha p11.frame p11.pc rfl rfl
    (show eval a.preset e.prog 11 s11 = s12 from plusStep _ _ 10 10 11) ⟨rfl,rfl⟩
  have msg12 : get s12 10 = addr (msgPos m a) := by
    simp (config := {decide := true}) only [s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,getNext,getFlags,getPutSame,getPutOther]
    simp only [addr,msgPos,BitVec.ofNat_add]
  let s13 := (put s12 12 (get s12 0 + get s12 10)).advancePC
  have p13 : At e s13 13 := (p12.write (d := 12) (by decide) _).next
  have w12 := quietStep (i := ⟨12,by decide⟩) ha p12.frame p12.pc rfl rfl
    (show eval a.preset e.prog 12 s12 = s13 from plusStep _ _ 12 0 10) ⟨rfl,rfl⟩
  let s14 := (put s13 11 (addr (inner m a))).advancePC
  have p14 : At e s14 14 := (p13.write (d := 11) (by decide) _).next
  have w13 := read32Step (i := ⟨13,by decide⟩) ha p13 8 (a.view+msgPos m a+8)
    (by simp (config := {decide := true}) only [s13,getNext,getFlags,getPutSame,getPutOther,msg12];rw [show get s12 0 = addr a.view by simp (config := {decide := true}) only [s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getNext,getFlags,getPutSame,getPutOther,base]];simp only [addr,BitVec.ofNat_add] <;> rfl) rfl (fun j hj => readInner he h2 hj)
  let s15 := (s14.setPState ((AddWithCarry64 (get s14 11) (~~~get s14 9) true).2)).advancePC
  have p15 : At e s15 15 := (p14.flags _).next
  have w14 := quietStep (i := ⟨14,by decide⟩) ha p14.frame p14.pc rfl rfl
    (show eval a.preset e.prog 14 s14 = s15 from cmpStep _ _ 11 9) ⟨rfl,rfl⟩
  have sem15 : eval a.preset e.prog 15 s15 =
      if inner m a ≤ rest m a then s15.advancePC else s15.setPC (s15.pc+28) := by
    change e.prog.evalInst (.bCond .HI 28) s15 = _
    apply branchLarge (x := inner m a) (y := rest m a) _ _ _ (by have h := offsetLt m (a.view + msgPos m a + 8);exact Nat.lt_trans h (by decide)) (restLt m a)
    change (AddWithCarry64 (get s14 11) (~~~(get s14 9 : Word)) true).2 = _
    rw [show get s14 9 = addr (rest m a) by simp (config := {decide := true}) only [s14,s13,s12,s11,s10,getNext,getFlags,getPutSame,getPutOther,rest9],show get s14 11 = addr (inner m a) by simp (config := {decide := true}) only [s14,getNext,getFlags,getPutSame,getPutOther]] <;> rfl
  by_cases h3 : inner m a ≤ rest m a
  case neg =>
    rw [ite_eq_right h3] at sem15
    have w15 := quietStep (i := ⟨15,by decide⟩) ha p15.frame p15.pc rfl rfl sem15 ⟨rfl,rfl⟩
    refine ⟨_,?_,Or.inr ⟨fun h => h3 h.2.2.2,p15.forward 28 rfl⟩⟩
    simp only [prefixTrace,ite_eq_left h0,ite_eq_left h1,ite_eq_left h2,ite_eq_right h3]
    have path := fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 (fragmentAppend w3 (fragmentAppend w4 (fragmentAppend w5 (fragmentAppend w6 (fragmentAppend w7 (fragmentAppend w8 (fragmentAppend w9 (fragmentAppend w10 (fragmentAppend w11 (fragmentAppend w12 (fragmentAppend w13 (fragmentAppend w14 (w15)))))))))))))))
    exact path
  rw [ite_eq_left h3] at sem15
  let s16 := s15.advancePC
  have p16 : At e s16 16 := p15.next
  have w15 := quietStep (i := ⟨15,by decide⟩) ha p15.frame p15.pc rfl rfl sem15 ⟨rfl,rfl⟩
  let s17 := (put s16 10 (get s16 10 + get s16 11)).advancePC
  have p17 : At e s17 17 := (p16.write (d := 10) (by decide) _).next
  have w16 := quietStep (i := ⟨16,by decide⟩) ha p16.frame p16.pc rfl rfl
    (show eval a.preset e.prog 16 s16 = s17 from plusStep _ _ 10 10 11) ⟨rfl,rfl⟩
  let s18 := (put s17 9 (get s17 9 - get s17 11)).advancePC
  have p18 : At e s18 18 := (p17.write (d := 9) (by decide) _).next
  have w17 := quietStep (i := ⟨17,by decide⟩) ha p17.frame p17.pc rfl rfl
    (show eval a.preset e.prog 17 s17 = s18 from minusStep ..) ⟨rfl,rfl⟩
  refine ⟨s18,?_,Or.inl ⟨⟨h0,h1,h2,h3⟩,p18,?_,?_⟩⟩
  · simp only [prefixTrace,ite_eq_left h0,ite_eq_left h1,ite_eq_left h2,ite_eq_left h3]
    have path := fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 (fragmentAppend w3 (fragmentAppend w4 (fragmentAppend w5 (fragmentAppend w6 (fragmentAppend w7 (fragmentAppend w8 (fragmentAppend w9 (fragmentAppend w10 (fragmentAppend w11 (fragmentAppend w12 (fragmentAppend w13 (fragmentAppend w14 (fragmentAppend w15 (fragmentAppend w16 (w17)))))))))))))))))
    exact path
  · simp (config := {decide := true}) only [s18,s17,s16,s15,s14,s13,getNext,getFlags,getPutSame,getPutOther,msg12]
    simp only [addr,position,BitVec.ofNat_add]
  · simp (config := {decide := true}) only [s18,s17,s16,s15,s14,s13,s12,s11,s10,getNext,getFlags,getPutSame,getPutOther,rest9]
    exact diff (restLt ..) h3

end Lantern.Proofs.ARM64.lantern_node_aggregate
