import LanternProofs.NodeEth1SnapshotSizeStores
import LanternProofs.X86_64.lantern_node_eth1_snapshot_size.Loop

namespace Lantern.Proofs.X86_64.lantern_node_eth1_snapshot_size

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeEth1SnapshotSize Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false


open Lantern.Proofs.NodeEth1SnapshotSize
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

theorem movStep (s : Cpu) (d r : GPR) (h : Live s) :
    step (copyReg d r) s = next (put s d (get s r)) 3 := by
  rw [step_mov_reg_reg _ _ _ h, getReg_q, show Value.writeView .q (get s d) (get s r) = get s r from rfl]

private theorem viewWord {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s : Cpu} (fr : Frame e.cpu s) (view : get s .rdi = addr a.view) (off : Nat)
    (fit : Fits (a.view + off) 8) :
    s.mem.readSize .q (get s .rdi + addr off) = addr (u64At m (a.view+off)) := by
  rw [view, ← show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add .., fr.memory]
  exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit

private theorem viewRead (s : Cpu) (r : GPR) (off bytes : Nat) :
    accessOf (load r (addr off) bytes) s = [⟨false, get s .rdi + addr off, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, fromView, Size.bytes, get]


private theorem mulExact (x y : Val) : (Value.imulPair .q x y).1 = x*y := by
  let z := Value.sval .q x * Value.sval .q y
  change BitVec.ofNat 64 ((z % (2^128 : Int)).toNat % 2^64) = _
  have mod64 (x : Val) : Value.sval .q x % 2^64 = (x.toNat : Int) := by
    have h := x.isLt
    simp only [Value.sval,uval_q,Size.bits]
    split <;> omega
  have h : (z % (2^128 : Int)).toNat % 2^64 = (x.toNat * y.toNat) % 2^64 := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),Int.natCast_emod,
      Int.natCast_mul,Int.natCast_pow,show ((2 : Nat) : Int) = 2 from rfl,Int.emod_emod_of_dvd _ (by decide : (2:Int)^64 ∣ 2^128)]
    unfold z
    rw [Int.mul_emod (Value.sval .q x),mod64,mod64]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat,BitVec.toNat_mul,Nat.mod_mod]

def multiplied (s : Cpu) (d r : GPR) (v : Val) (k : Nat) : Cpu :=
  next {put s d (get s r * v) with
    flags := Flags.mulFlags (Value.imulOverflow .q (get s r) v)
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor+1))
      (s.oracle.bits (s.oracle.cursor+2)) (s.oracle.bits (s.oracle.cursor+3)) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+4}} k

theorem productStep (s : Cpu) (d r : GPR) (v : Val) (k : Nat) (h : Live s) :
    step (product d r v k) s = multiplied s d r v k := by
  rw [step_imulr .q d (.reg r) (some v) h (by decide) rfl]
  simp [multiplied,Cpu.readOperand,getReg_q,trunc_q,Value.writeView,mulExact,get]

theorem At.mul {i : Nat} (p : At e s i) {d : GPR} (hd : ¬kept d) (r : GPR) (v : Val) (k : Nat) :
    At e (multiplied s d r v k) (i+k) :=
  (((p.write hd (get s r * v)).flags (f := Flags.mulFlags (Value.imulOverflow .q (get s r) v)
    (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor+1))
    (s.oracle.bits (s.oracle.cursor+2)) (s.oracle.bits (s.oracle.cursor+3)) s.flags) rfl).oracle
      {s.oracle with cursor := s.oracle.cursor+4}).next k

theorem getMul (s : Cpu) (d r : GPR) (v : Val) (k : Nat) (g : GPR) :
    get (multiplied s d r v k) g = get (put s d (get s r * v)) g := rfl

theorem fixedStep (s : Cpu) (h : Live s) :
    step (binImm .add .rax 24) s = addResult s .rax 24 4 := by
  simp [step,Cpu.stopped,h,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,
    Cpu.setReg,Cpu.setFlags,Cpu.setRip,getReg_q,Value.writeView,Flags.addResult,addResult,get]

theorem compareCap (s : Cpu) (h : Live s) :
    step (binImm .cmp .rdx 16) s = next {s with flags := Flags.sub .q (get s .rdx) 16 s.flags} 4 := by
  rw [step_cmp_reg_imm _ _ _ h,getReg_q];rfl

theorem compareFlag (s : Cpu) (h : Live s) :
    step checkState s =
      next {s with flags := Flags.sub .q (s.mem.readSize .q (get s .rdi + addr 0)) 1 s.flags} 4 := by
  rw [step_cmp_mem_imm .q _ 1 h rfl]
  simp [Ea.addr,Ea.offset,fromView,get,trunc_q]

theorem moveCap (s : Cpu) (h : Live s) :
    step setCap s = next (put s .rdx 16) 5 := by rw [step_mov_reg_imm .d .rdx _ h];rfl

def shifted (s : Cpu) : Cpu :=
  let v := get s .r9 <<< (5 : Nat)
  next {put s .r9 v with
    flags := Flags.shiftFlags .shl .q (get s .r9) v 5
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor+1))
      (s.oracle.bits (s.oracle.cursor+2)) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+3}} 4

theorem scaleStep (s : Cpu) (h : Live s) : step scale s = shifted s := by
  rw [step_shift_reg_nonzero _ _ _ _ h (by decide)]
  simp [shifted,get,getReg_q,Value.writeView,trunc_q,show Flags.shiftCount .q 5#8 = 5 by decide]

theorem At.scale {i : Nat} (p : At e s i) : At e (shifted s) (i+4) :=
  (((p.write (d := .r9) (by simp [kept,sysvCalleeSaved]) (get s .r9 <<< (5:Nat))).flags
    (f := Flags.shiftFlags .shl .q (get s .r9) (get s .r9 <<< (5:Nat)) 5
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor+1))
      (s.oracle.bits (s.oracle.cursor+2)) s.flags) rfl).oracle
        {s.oracle with cursor := s.oracle.cursor+3}).next 4

theorem getShift (s : Cpu) (g : GPR) :
    get (shifted s) g = get (put s .r9 (get s .r9 <<< (5:Nat))) g := rfl

private theorem wordDiff (x y : Word) : x-y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· + y) h
    rw [BitVec.sub_add_cancel] at this
    exact this.trans (BitVec.zero_add y)
  · intro h
    rw [h,BitVec.sub_self];rfl


theorem compareLE (v : Word) (f : Flags) :
    Cc.be.eval (Flags.sub .q v 16 f) = decide (v.toNat ≤ 16) := by
  change (Cc.b.eval (Flags.sub .q v 16 f) || (Flags.sub .q v 16 f).zf) = _
  have z : (Flags.sub .q v 16 f).zf = decide (v.toNat = 16) := by
    have zv : (Flags.sub .q v 16 f).zf = (v - 16 == 0) := by
      simp [Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q]
    rw [zv]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,wordDiff,← BitVec.toNat_inj,decide_eq_true_eq];rfl
  rw [z,carryFlag,show (16:Word).toNat = 16 from rfl]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem viewPointer (ha : admitted e m a) {i : Nat} (p : At e s i) : get s .rdi = addr a.view :=
  (p.frame.regs _ (Or.inr (Or.inr (Or.inl rfl)))).trans (ha.2.argValues 0 (by simp [argsList]))

def readAt (a : Args) (d : Nat) : DataAccess := ⟨false,addr (a.view+d),8⟩

theorem loadField (he : Entry m a) (ha : admitted e m a) {i : Nat} (p : At e s i)
    (d : Nat) (r : GPR) (k : Nat) (code : instrAt a.preset i = some (load r (addr d) k))
    (fits : i+k ≤ 109) (hw : word d) (dead : ¬kept r) :
    At e (next (put s r (addr (field m a d))) k) (i+k) ∧
    Fragment a.preset e s (next (put s r (addr (field m a d))) k) [i] [readAt a d] := by
  have ptr := viewPointer ha p
  refine ⟨(p.write dead _).next _,single ha p code fits ?_ ?_ ⟨rfl,rfl⟩⟩
  · rw [loadStep _ _ _ _ p.frame.live,viewWord ha p.frame ptr d (fieldFit he hw)];rfl
  · rw [viewRead,ptr,← show addr (a.view+d) = addr a.view + addr d from BitVec.ofNat_add ..];rfl

def subRows (m : Memory) (a : Args) :=
  [16,23,27,34,37] ++ if field m a 40 ≤ field m a 1104 then [] else [39]

def subReads (a : Args) := [readAt a 1088,readAt a 40,readAt a 1104]

theorem subtractCount (he : Entry m a) (ha : admitted e m a) (p16 : At e s 16) :
    ∃ t, At e t 41 ∧ get t .r10 = addr (field m a 1088) ∧ get t .r8 = addr (field m a 40) ∧
      get t .rdx = addr (pending m a) ∧ Fragment a.preset e s t (subRows m a) (subReads a) := by
  let s16 := s
  let s23 := next (put s16 .r10 (addr (field m a 1088))) 7
  obtain ⟨p23,w16⟩ := loadField he ha p16 1088 .r10 7 rfl (by decide)
    (by unfold word;decide) (by simp [kept,sysvCalleeSaved])
  have p23 : At e s23 23 := p23
  let s27 := next (put s23 .r8 (addr (field m a 40))) 4
  obtain ⟨p27,w23⟩ := loadField he ha p23 40 .r8 4 rfl (by decide)
    (by unfold word;decide) (by simp [kept,sysvCalleeSaved])
  have p27 : At e s27 27 := p27
  let s34 := next (put s27 .rdx (addr (field m a 1104))) 7
  obtain ⟨p34,w27⟩ := loadField he ha p27 1104 .rdx 7 rfl (by decide)
    (by unfold word;decide) (by simp [kept,sysvCalleeSaved])
  have p34 : At e s34 34 := p34
  let s37 := subResult s34 .rdx (get s34 .r8) 3
  have p37 : At e s37 37 := p34.sub (by simp [kept,sysvCalleeSaved]) _ _
  have w34 := single (acs := []) (i := binReg .sub .rdx .r8) ha p34 rfl (by decide)
    (show step (binReg .sub .rdx .r8) s34 = s37 from subStep _ _ _ p34.frame.live) rfl ⟨rfl,rfl⟩
  have x : get s34 .rdx = addr (field m a 1104) := by simp (config := {decide := true}) only [s34,readAdd,readSub,getMul,getShift,readNext,readFlags,readPutOther,readPutSame]
  have y : get s34 .r8 = addr (field m a 40) := by simp (config := {decide := true}) only [s34,s27,readAdd,readSub,getMul,getShift,readNext,readFlags,readPutOther,readPutSame]
  have xv : (get s34 .rdx).toNat = field m a 1104 := by rw [x];exact Nat.mod_eq_of_lt (fieldLt ..)
  have yv : (get s34 .r8).toNat = field m a 40 := by rw [y];exact Nat.mod_eq_of_lt (fieldLt ..)
  have flag : Cc.ae.eval s37.flags = decide (field m a 40 ≤ field m a 1104) := by
    change (!Cc.b.eval (Flags.sub .q (get s34 .rdx) (get s34 .r8) s34.flags)) = _
    rw [carryFlag,xv,yv]
    by_cases h : field m a 40 ≤ field m a 1104
    · rw [decide_eq_false (Nat.not_lt.mpr h),decide_eq_true h];rfl
    · rw [decide_eq_true (Nat.lt_of_not_ge h),decide_eq_false h];rfl
  have jump := branchTo (c := .ae) (target := 41) ha p37 2 (by decide) (by decide)
  have pre := ((w16.append w23).append w27).append w34
  have b : get s37 .r10 = addr (field m a 1088) := by simp (config := {decide := true}) only [s23,s27,s34,s37,readAdd,readSub,getMul,getShift,readNext,readFlags,readPutOther,readPutSame]
  have f : get s37 .r8 = addr (field m a 40) := by simp (config := {decide := true}) only [s27,s34,s37,readAdd,readSub,getMul,getShift,readNext,readFlags,readPutOther,readPutSame]
  unfold subRows pending
  by_cases cond : field m a 40 ≤ field m a 1104
  · rw [ite_eq_left cond]
    let s41 := {s37 with rip := e.base + addr 41}
    have p41 : At e s41 41 := p37.jump 41
    have w37 := single (acs := []) (i := branch .ae 2) ha p37 rfl (by decide)
      (show step (branch .ae 2) s37 = s41 from by rw [jump,flag,decide_eq_true cond];rfl) rfl ⟨rfl,rfl⟩
    refine ⟨_,p41,b,f,?_,pre.append w37⟩
    change get (subResult s34 .rdx (get s34 .r8) 3) .rdx = _
    rw [readSub,readPutSame]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by change (get s34 .r8).toNat ≤ (get s34 .rdx).toNat;omega),
      xv,yv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := fieldLt m a 1104;omega)]
  · rw [ite_eq_right cond,show field m a 1104 - field m a 40 = 0 by omega]
    let s39 := next s37 2
    have p39 : At e s39 39 := p37.next 2
    have w37 := single (acs := []) (i := branch .ae 2) ha p37 rfl (by decide)
      (show step (branch .ae 2) s37 = s39 from by rw [jump,flag,decide_eq_false cond];rfl) rfl ⟨rfl,rfl⟩
    have p41 : At e (xorZero s39 .rdx) 41 := p39.zero (by simp [kept,sysvCalleeSaved])
    have w39 := single (acs := []) (i := zero .rdx) ha p39 rfl (by decide)
      (zeroStep _ _ p39.frame.live) rfl ⟨rfl,rfl⟩
    refine ⟨_,p41,?_,?_,readPutSame s39 .rdx 0,(pre.append w37).append w39⟩
    · exact (readPutOther s39 .r10 .rdx 0 (by decide)).trans b
    · exact (readPutOther s39 .r8 .rdx 0 (by decide)).trans f

def capRows (m : Memory) (a : Args) :=
  [41,45] ++ if pending m a ≤ 16 then [] else [47]

theorem capCount (ha : admitted e m a) (p41 : At e s 41) (v : get s .rdx = addr (pending m a)) :
    ∃ t, At e t 52 ∧ get t .r10 = get s .r10 ∧ get t .r8 = get s .r8 ∧
      get t .rdx = addr (min (pending m a) (cap a.preset)) ∧
      Fragment a.preset e s t (capRows m a) [] := by
  let s41 := s
  let f := Flags.sub .q (get s .rdx) 16 s.flags
  let s45 := next {s with flags := f} 4
  have p45 : At e s45 45 := (p41.flags (f := f) rfl).next 4
  have w41 := single (acs := []) (i := binImm .cmp .rdx 16) ha p41 rfl (by decide)
    (show step (binImm .cmp .rdx 16) s41 = s45 from compareCap _ p41.frame.live) rfl ⟨rfl,rfl⟩
  have flag : Cc.be.eval s45.flags = decide (pending m a ≤ 16) := by
    have lt : pending m a < 2^64 := Nat.lt_of_le_of_lt (Nat.sub_le ..) (fieldLt ..)
    change Cc.be.eval (Flags.sub .q (get s .rdx) 16 s.flags) = _
    rw [compareLE,v,show (addr (pending m a)).toNat = pending m a from Nat.mod_eq_of_lt lt]
  have jump := branchTo (c := .be) (target := 52) ha p45 5 (by decide) (by decide)
  unfold capRows
  rw [cap_eq]
  by_cases cond : pending m a ≤ 16
  · rw [ite_eq_left cond,Nat.min_eq_left cond]
    let s52 := {s45 with rip := e.base + addr 52}
    have p52 : At e s52 52 := p45.jump 52
    have w45 := single (acs := []) (i := branch .be 5) ha p45 rfl (by decide)
      (show step (branch .be 5) s45 = s52 from by rw [jump,flag,decide_eq_true cond];rfl) rfl ⟨rfl,rfl⟩
    exact ⟨_,p52,rfl,rfl,v,w41.append w45⟩
  · rw [ite_eq_right cond,Nat.min_eq_right (by omega)]
    let s47 := next s45 2
    have p47 : At e s47 47 := p45.next 2
    have w45 := single (acs := []) (i := branch .be 5) ha p45 rfl (by decide)
      (show step (branch .be 5) s45 = s47 from by rw [jump,flag,decide_eq_false cond];rfl) rfl ⟨rfl,rfl⟩
    have p52 := (p47.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) 16).next 5
    have w47 := single (acs := []) (i := setCap) ha p47 rfl (by decide) (moveCap _ p47.frame.live) rfl ⟨rfl,rfl⟩
    exact ⟨_,p52,readPutOther s47 .r10 .rdx 16 (by decide),readPutOther s47 .r8 .rdx 16 (by decide),
      readPutSame s47 .rdx 16,(w41.append w45).append w47⟩

def bodyRows (m : Memory) (a : Args) := [0,3,5,7,10,14] ++
  if active m a then subRows m a ++ capRows m a ++ [52] else []
def stemAccess (m : Memory) (a : Args) := [readAt a 0] ++
  if active m a then subReads a ++ [readAt a 1120] else []

theorem counts (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 59 ∧ get t .r10 = addr (blocks m a) ∧ get t .rdx = addr (deposits m a) ∧
      get t .rcx = addr (leaves m a) ∧ get t .r8 = addr (first m a) ∧
      Fragment a.preset e e.cpu t (bodyRows m a) (stemAccess m a) := by
  have p0 : At e e.cpu 0 := ⟨Frame.initial e.cpu ha.2.live, by simpa only [ha.1.offset] using ha.2.pc⟩
  let s0 := e.cpu
  let s3 := xorClear s0 .r10
  have p3 : At e s3 3 := p0.clear (by simp [kept,sysvCalleeSaved])
  have w0 := single (acs := []) (i := clear .r10) ha p0 rfl (by decide)
    (show step (clear .r10) s0 = s3 from clearStep _ _ p0.frame.live) rfl ⟨rfl,rfl⟩
  let s5 := xorZero s3 .rdx
  have p5 : At e s5 5 := p3.zero (by simp [kept,sysvCalleeSaved])
  have w3 := single (acs := []) (i := zero .rdx) ha p3 rfl (by decide)
    (show step (zero .rdx) s3 = s5 from zeroStep _ _ p3.frame.live) rfl ⟨rfl,rfl⟩
  let s7 := xorZero s5 .rcx
  have p7 : At e s7 7 := p5.zero (by simp [kept,sysvCalleeSaved])
  have w5 := single (acs := []) (i := zero .rcx) ha p5 rfl (by decide)
    (show step (zero .rcx) s5 = s7 from zeroStep _ _ p5.frame.live) rfl ⟨rfl,rfl⟩
  let s10 := xorClear s7 .r8
  have p10 : At e s10 10 := p7.clear (by simp [kept,sysvCalleeSaved])
  have w7 := single (acs := []) (i := clear .r8) ha p7 rfl (by decide)
    (show step (clear .r8) s7 = s10 from clearStep _ _ p7.frame.live) rfl ⟨rfl,rfl⟩

  have ptr := viewPointer ha p10
  have state := viewWord ha p10.frame ptr 0 (fieldFit he (d := 0) (by unfold word;decide))
  let f := Flags.sub .q (addr (field m a 0)) 1 s10.flags
  let s14 := next {s10 with flags := f} 4
  have p14 : At e s14 14 := (p10.flags (f := f) rfl).next 4
  have sem : step checkState s10 = s14 := by rw [compareFlag _ p10.frame.live,state];rfl
  have obs : accessOf checkState s10 = [readAt a 0] := by
    simp [accessOf,dataAccesses,checkState,operandAccess,Ea.addr,Ea.offset,fromView,Size.bytes,readAt,
      show s10.regs.get .rdi = addr a.view from ptr]
  have w10 := single (i := checkState) ha p10 rfl (by decide) sem obs ⟨rfl,rfl⟩
  have flag : Cc.ne.eval s14.flags = decide (¬ active m a) := by
    change Cc.ne.eval (Flags.sub .q (addr (field m a 0)) 1 s10.flags) = _
    rw [notZeroFlag]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true',decide_eq_true_eq,← Bool.not_eq_true,beq_iff_eq,wordDiff,← BitVec.toNat_inj,
      show (addr (field m a 0)).toNat = field m a 0 from Nat.mod_eq_of_lt (fieldLt ..)]
    rfl
  have jump := branchTo (c := .ne) (target := 59) ha p14 43 (by decide) (by decide)
  have pre := (((w0.append w3).append w5).append w7).append w10
  unfold bodyRows stemAccess blocks deposits leaves first
  by_cases cond : ¬active m a
  · simp only [ite_eq_right cond,List.append_nil]
    let s59 := {s14 with rip := e.base + addr 59}
    have p59 : At e s59 59 := p14.jump 59
    have w14 := single (acs := []) (i := branch .ne 43) ha p14 rfl (by decide)
      (show step (branch .ne 43) s14 = s59 from by rw [jump,flag,decide_eq_true cond];rfl) rfl ⟨rfl,rfl⟩
    refine ⟨_,p59,?_,?_,?_,?_,pre.append w14⟩
    · exact (readPutOther s7 .r10 .r8 0 (by decide)).trans <|
        (readPutOther s5 .r10 .rcx 0 (by decide)).trans <|
        (readPutOther s3 .r10 .rdx 0 (by decide)).trans (readPutSame e.cpu .r10 0)
    · exact (readPutOther s7 .rdx .r8 0 (by decide)).trans <|
        (readPutOther s5 .rdx .rcx 0 (by decide)).trans (readPutSame s3 .rdx 0)
    · exact (readPutOther s7 .rcx .r8 0 (by decide)).trans (readPutSame s5 .rcx 0)
    · exact readPutSame s7 .r8 0
  · have live := Classical.byContradiction cond
    simp only [ite_eq_left live]
    let s16 := next s14 2
    have p16 : At e s16 16 := p14.next 2
    have w14 := single (acs := []) (i := branch .ne 43) ha p14 rfl (by decide)
      (show step (branch .ne 43) s14 = s16 from by rw [jump,flag,decide_eq_false cond];rfl) rfl ⟨rfl,rfl⟩
    obtain ⟨s41,p41,b,i,d,w⟩ := subtractCount he ha p16
    obtain ⟨s52,p52,b',i',k,u⟩ := capCount ha p41 d
    let s59 := next (put s52 .rcx (addr (field m a 1120))) 7
    obtain ⟨p59,w52⟩ := loadField he ha p52 1120 .rcx 7 rfl (by decide)
      (by unfold word;decide) (by simp [kept,sysvCalleeSaved])
    have p59 : At e s59 59 := p59
    refine ⟨_,p59,?_,?_,?_,?_,?_⟩
    · exact (readPutOther s52 .r10 .rcx _ (by decide)).trans (b'.trans b)
    · exact (readPutOther s52 .rdx .rcx _ (by decide)).trans k
    · exact readPutSame s52 .rcx _
    · exact (readPutOther s52 .r8 .rcx _ (by decide)).trans (i'.trans i)
    · simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        (pre.append w14).append ((w.append u).append w52)

def stemRows (m : Memory) (a : Args) := bodyRows m a ++ [59,63,67,74,77,80,84]

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 87 ∧ get t .rax = addr (length m a) ∧ get t .r10 = addr (blocks m a) ∧
      get t .rdx = addr (deposits m a) ∧ get t .rcx = addr (leaves m a) ∧ get t .r8 = addr (first m a) ∧
      Fragment a.preset e e.cpu t (stemRows m a) (stemAccess m a) := by
  obtain ⟨s59,p59,b,d,l,i,pre⟩ := counts he ha
  let s63 := multiplied s59 .rax .r10 88 4
  have p63 : At e s63 63 := p59.mul (by simp [kept,sysvCalleeSaved]) _ _ _
  have w59 := single (acs := []) (i := product .rax .r10 88 4) ha p59 rfl (by decide)
    (show step (product .rax .r10 88 4) s59 = s63 from productStep _ _ _ _ _ p59.frame.live) rfl ⟨rfl,rfl⟩
  let s67 := addResult s63 .rax 24 4
  have p67 : At e s67 67 := p63.add (by simp [kept,sysvCalleeSaved]) _ _
  have w63 := single (acs := []) (i := binImm .add .rax 24) ha p63 rfl (by decide)
    (show step (binImm .add .rax 24) s63 = s67 from fixedStep _ p63.frame.live) rfl ⟨rfl,rfl⟩
  let s74 := multiplied s67 .r9 .rdx 200 7
  have p74 : At e s74 74 := p67.mul (by simp [kept,sysvCalleeSaved]) _ _ _
  have w67 := single (acs := []) (i := product .r9 .rdx 200 7) ha p67 rfl (by decide)
    (show step (product .r9 .rdx 200 7) s67 = s74 from productStep _ _ _ _ _ p67.frame.live) rfl ⟨rfl,rfl⟩
  let s77 := addResult s74 .rax (get s74 .r9) 3
  have p77 : At e s77 77 := p74.add (by simp [kept,sysvCalleeSaved]) _ _
  have w74 := single (acs := []) (i := binReg .add .rax .r9) ha p74 rfl (by decide)
    (show step (binReg .add .rax .r9) s74 = s77 from addStep _ _ _ p74.frame.live) rfl ⟨rfl,rfl⟩
  let s80 := next (put s77 .r9 (get s77 .rcx)) 3
  have p80 : At e s80 80 := (p77.write (d := .r9) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w77 := single (acs := []) (i := copyReg .r9 .rcx) ha p77 rfl (by decide)
    (show step (copyReg .r9 .rcx) s77 = s80 from movStep _ _ _ p77.frame.live) rfl ⟨rfl,rfl⟩
  let s84 := shifted s80
  have p84 : At e s84 84 := p80.scale
  have w80 := single (acs := []) (i := scale) ha p80 rfl (by decide)
    (show step (scale) s80 = s84 from scaleStep _ p80.frame.live) rfl ⟨rfl,rfl⟩
  let s87 := addResult s84 .rax (get s84 .r9) 3
  have p87 : At e s87 87 := p84.add (by simp [kept,sysvCalleeSaved]) _ _
  have w84 := single (acs := []) (i := binReg .add .rax .r9) ha p84 rfl (by decide)
    (show step (binReg .add .rax .r9) s84 = s87 from addStep _ _ _ p84.frame.live) rfl ⟨rfl,rfl⟩
  refine ⟨s87,p87,?_,?_,?_,?_,?_,?_⟩
  · rw [← lengthWord]
    simp (config := {decide := true}) only [s87,s84,s80,s77,s74,s67,s63,readAdd,readSub,getMul,getShift,readNext,readFlags,readPutOther,readPutSame,b,d,l]
  · simp (config := {decide := true}) only [s87,s84,s80,s77,s74,s67,s63,readAdd,readSub,getMul,getShift,readNext,readFlags,readPutOther,readPutSame,b]
  · simp (config := {decide := true}) only [s87,s84,s80,s77,s74,s67,s63,readAdd,readSub,getMul,getShift,readNext,readFlags,readPutOther,readPutSame,d]
  · simp (config := {decide := true}) only [s87,s84,s80,s77,s74,s67,s63,readAdd,readSub,getMul,getShift,readNext,readFlags,readPutOther,readPutSame,l]
  · simp (config := {decide := true}) only [s87,s84,s80,s77,s74,s67,s63,readAdd,readSub,getMul,getShift,readNext,readFlags,readPutOther,readPutSame,i]
  · simpa only [stemRows,List.append_nil,List.cons_append,List.nil_append] using
      pre.append (w59.append (w63.append (w67.append (w74.append (w77.append (w80.append w84))))))

end Lantern.Proofs.X86_64.lantern_node_eth1_snapshot_size
