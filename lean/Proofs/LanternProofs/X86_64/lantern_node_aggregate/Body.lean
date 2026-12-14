import LanternProofs.NodeAggregateStores
import LanternProofs.X86_64.lantern_node_aggregate.Loop

namespace Lantern.Proofs.X86_64.lantern_node_aggregate

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeAggregate Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false


open Lantern.Proofs.NodeAggregate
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


private theorem wordDiff (x y : Word) : x-y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· + y) h
    rw [BitVec.sub_add_cancel] at this
    exact this.trans (BitVec.zero_add y)
  · intro h
    rw [h,BitVec.sub_self];rfl


theorem compareLE (v w : Word) (f : Flags) :
    Cc.be.eval (Flags.sub .q v w f) = decide (v.toNat ≤ w.toNat) := by
  change (Cc.b.eval (Flags.sub .q v w f) || (Flags.sub .q v w f).zf) = _
  have z : (Flags.sub .q v w f).zf = decide (v.toNat = w.toNat) := by
    have zv : (Flags.sub .q v w f).zf = (v - w == 0) := by
      simp [Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q]
    rw [zv]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,wordDiff,← BitVec.toNat_inj,decide_eq_true_eq]
  rw [z,carryFlag]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem viewPointer (ha : admitted e m a) {i : Nat} (p : At e s i) : get s .rdi = addr a.view :=
  (p.frame.regs _ (Or.inr (Or.inr (Or.inl rfl)))).trans (ha.2.argValues 0 (by simp [argsList]))

def readAt (a : Args) (d : Nat) : DataAccess := ⟨false,addr (a.view+d),8⟩

theorem loadField (he : Entry m a) (ha : admitted e m a) {i : Nat} (p : At e s i)
    (d : Nat) (r : GPR) (k : Nat) (code : instrAt a.preset i = some (load r (addr d) k))
    (fits : i+k ≤ 76) (hw : d+8 ≤ 24) (dead : ¬kept r) :
    At e (next (put s r (addr (u64At m (a.view+d)))) k) (i+k) ∧
    Fragment a.preset e s (next (put s r (addr (u64At m (a.view+d)))) k) [i] [readAt a d] := by
  have ptr := viewPointer ha p
  refine ⟨(p.write dead _).next _,single ha p code fits ?_ ?_ ⟨rfl,rfl⟩⟩
  · rw [loadStep _ _ _ _ p.frame.live,viewWord ha p.frame ptr d (headerFit he hw)]
  · rw [viewRead,ptr,← show addr (a.view+d) = addr a.view + addr d from BitVec.ofNat_add ..];rfl

private theorem readSize_d_lt (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : Fits a 4) :
    (mem.readSize .d (addr a)).toNat < 2 ^ 32 := by
  have h1 := readN_toNat_eq_readLE mem m a 4 hm hfit (by decide)
  have h2 := Helpers.Mem.readLE_lt m a 4
  have hpow : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  change (mem.readN (addr a) 4).toNat = readLE m a 4 at h1
  change (mem.readN (addr a) 4).toNat < 2 ^ 32
  omega

private theorem trunc_d_of_lt (v : Val) (hlt : v.toNat < 2 ^ 32) : Value.trunc .d v = v := by
  apply BitVec.eq_of_toNat_eq
  unfold Value.trunc Size.mask
  rw [BitVec.toNat_and]
  change v.toNat &&& (2 ^ 32 - 1) = v.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

theorem moveBad (s : Cpu) (h : Live s) :
    step bad s = next (put s .rax (addr failure)) 7 := by
  rw [step_mov_reg_imm .q .rax _ h];rfl

theorem cmpImm (s : Cpu) (n : Word) (h : Live s) :
    step (binImm .cmp .r8 n) s = next {s with flags := Flags.sub .q (get s .r8) n s.flags} 4 := by
  rw [step_cmp_reg_imm _ _ _ h,getReg_q,trunc_q]

theorem cmpReg (s : Cpu) (h : Live s) :
    step (binReg .cmp .r10 .r8) s =
      next {s with flags := Flags.sub .q (get s .r10) (get s .r8) s.flags} 3 := by
  rw [step_cmp_reg_reg _ _ _ h,getReg_q,getReg_q]

def read4 (p : Nat) : DataAccess := ⟨false,addr p,4⟩

theorem loadOffset (ha : admitted e m a) {i : Nat} (p : At e s i)
    (d base k : Nat) (code : instrAt a.preset i = some (load32 (addr d) k))
    (fits : i+k ≤ 76) (loc : get s .rcx + addr d = addr base) (hf : Fits base 4) :
    At e (next (put s .r10 (addr (offset m base))) k) (i+k) ∧
    Fragment a.preset e s (next (put s .r10 (addr (offset m base))) k) [i] [read4 base] := by
  refine ⟨(p.write (d := .r10) (by simp [kept,sysvCalleeSaved]) _).next _,single ha p code fits ?_ ?_ ⟨rfl,rfl⟩⟩
  · have value : s.mem.readSize .d (addr base) = addr (offset m base) := by
      rw [p.frame.memory]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans (offsetLt ..) (by decide)),offset_eq]
      exact readN_toNat_eq_readLE _ _ _ 4 ha.2.memory hf (by decide)
    rw [load32,step_mov_reg_mem .d .r10 _ p.frame.live rfl]
    have lt := readSize_d_lt s.mem m base (by rw [p.frame.memory];exact ha.2.memory) hf
    simp only [Ea.addr,Ea.offset,Option.getD_some,Value.writeView,← show get s .rcx = s.regs.get .rcx from rfl,
      Bool.false_eq_true,ite_false,show (0 : Word) = 0#64 from rfl,BitVec.add_zero,loc,trunc_d_of_lt _ lt]
    rw [value]
    <;> rfl
  · simp [accessOf,dataAccesses,operandAccess,load32,Ea.addr,Ea.offset,get,Size.bytes,read4]
    exact loc
theorem diff {x y : Nat} (hx : x < 2^64) (le : y ≤ x) :
    addr x - addr y = addr (x-y) := by
  have a : (addr x).toNat = x := Nat.mod_eq_of_lt hx
  have b : (addr y).toNat = y := Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by change (addr y).toNat ≤ (addr x).toNat;omega),a,b,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]


def compared (s : Cpu) (f : Flags) (k : Nat) := next {s with flags := f} k
theorem readCompared (s : Cpu) (f : Flags) (k : Nat) (r : GPR) :
    get (compared s f k) r = get s r := rfl

def stemRows (m : Memory) (a : Args) : List Nat :=
  [0,4,8,12] ++ if 4 ≤ count m a then
  [14,17,20,23,26] ++ if message m a ≤ count m a then
  [28,31,35] ++ if 12 ≤ rest m a then
  [37,40,43,47,50] ++ if inner m a ≤ rest m a then [52,55] else []
  else [] else [] else []

def stemAccess (m : Memory) (a : Args) : List DataAccess :=
  [readAt a 16,readAt a 8] ++ if 4 ≤ count m a then
  [read4 (payload m a)] ++ if message m a ≤ count m a then
  (if 12 ≤ rest m a then [read4 (a.view+msgPos m a+8)] else []) else [] else []

private theorem completeTail (he : Entry m a) (ha : admitted e m a)
    {s37 : Cpu} (p37 : At e s37 37) (h0 : 4 ≤ count m a) (h1 : message m a ≤ count m a)
    (h2 : 12 ≤ rest m a) (left : get s37 .r9 = addr (start m a))
    (mid : get s37 .r10 = addr (message m a)) (loc20 : get s37 .rcx = addr (payload m a))
    (rem31 : get s37 .r8 = addr (rest m a))
    (past : Fragment a.preset e e.cpu s37 [0,4,8,12,14,17,20,23,26,28,31,35]
      [readAt a 16,readAt a 8,read4 (payload m a)]) :
    ∃ t, Fragment a.preset e e.cpu t (stemRows m a) (stemAccess m a) ∧
      ((Valid m a ∧ At e t 58 ∧ get t .r9 = addr (position m a) ∧ get t .r8 = addr (length m a)) ∨
       (¬ Valid m a ∧ At e t 68)) := by
  let s40 := addResult s37 .r9 (get s37 .r10) 3
  have p40 : At e s40 40 := p37.add (by simp [kept,sysvCalleeSaved]) _ _
  have w37 := single (acs := []) (i := binReg .add .r9 .r10) ha p37 rfl (by decide)
    (show step (binReg .add .r9 .r10) s37 = s40 from addStep _ _ _ p37.frame.live) rfl ⟨rfl,rfl⟩
  let s43 := addResult s40 .rcx (get s40 .r10) 3
  have p43 : At e s43 43 := p40.add (by simp [kept,sysvCalleeSaved]) _ _
  have w40 := single (acs := []) (i := binReg .add .rcx .r10) ha p40 rfl (by decide)
    (show step (binReg .add .rcx .r10) s40 = s43 from addStep _ _ _ p40.frame.live) rfl ⟨rfl,rfl⟩
  have msg40 : get s40 .r9 = addr (msgPos m a) := by
    simp (config := {decide := true}) only [s40,left,mid,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame]
    simp only [msgPos,addr,BitVec.ofNat_add]
  have loc43 : get s43 .rcx + addr 8 = addr (a.view+msgPos m a+8) := by
    simp (config := {decide := true}) only [s43,s40,mid,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame,loc20]
    simp only [payload,msgPos,addr,BitVec.ofNat_add,BitVec.add_assoc]
  let s47 := next (put s43 .r10 (addr (inner m a))) 4
  obtain ⟨p47,w43⟩ := loadOffset ha p43 8 (a.view+msgPos m a+8) 4 rfl (by decide)
    loc43 (innerFit he h2)
  have p47 : At e s47 47 := p47
  let s50 := compared s47 (Flags.sub .q (get s47 .r10) (get s47 .r8) s47.flags) 3
  have p50 : At e s50 50 := (p47.flags (f := Flags.sub .q (get s47 .r10) (get s47 .r8) s47.flags) rfl).next 3
  have w47 := single (acs := []) (i := binReg .cmp .r10 .r8) ha p47 rfl (by decide)
    (show step (binReg .cmp .r10 .r8) s47 = s50 from cmpReg _ p47.frame.live) rfl ⟨rfl,rfl⟩
  have n50 : (get s47 .r8).toNat = rest m a := by
    rw [show get s47 .r8 = addr (rest m a) by simp (config := {decide := true}) only [s47,s43,s40,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame,rem31]]
    exact Nat.mod_eq_of_lt (restLt ..)
  have f50 : Cc.a.eval s50.flags = !decide (inner m a ≤ rest m a) := by
    have neg (f : Flags) : Cc.a.eval f = !Cc.be.eval f := by
      change (!f.cf && !f.zf) = !(f.cf || f.zf)
      cases f.cf <;> cases f.zf <;> rfl
    rw [neg]
    change (!Cc.be.eval (Flags.sub .q (get s47 .r10) (get s47 .r8) s47.flags)) = _
    have val : (get s47 .r10).toNat = inner m a := by
      rw [show get s47 .r10 = addr (inner m a) by simp (config := {decide := true}) only [s47,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame]]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (offsetLt m (a.view+msgPos m a+8)) (by decide))
    rw [compareLE,n50,val]
  have jump50 := branchTo (c := .a) (target := 68) ha p50 16 (by decide) (by decide)
  by_cases h3 : inner m a ≤ rest m a
  case neg =>
    let s68 := {s50 with rip := e.base + addr 68}
    have p68 : At e s68 68 := p50.jump 68
    have w50 := single (acs := []) (i := branch .a 16) ha p50 rfl (by decide)
      (show step (branch .a 16) s50 = s68 from by rw [jump50,f50,decide_eq_false h3];rfl) rfl ⟨rfl,rfl⟩
    refine ⟨_,?_,Or.inr ⟨fun h => h3 h.2.2.2,p68⟩⟩
    have total := past.append (w37.append (w40.append (w43.append (w47.append (w50)))))
    simp only [stemRows,stemAccess,ite_eq_left h0,ite_eq_left h1,ite_eq_left h2,ite_eq_right h3,List.nil_append,List.cons_append,List.append_nil] at total ⊢
    exact total
  let s52 := next s50 2
  have p52 : At e s52 52 := p50.next 2
  have w50 := single (acs := []) (i := branch .a 16) ha p50 rfl (by decide)
    (show step (branch .a 16) s50 = s52 from by rw [jump50,f50,decide_eq_true h3];rfl) rfl ⟨rfl,rfl⟩
  let s55 := addResult s52 .r9 (get s52 .r10) 3
  have p55 : At e s55 55 := p52.add (by simp [kept,sysvCalleeSaved]) _ _
  have w52 := single (acs := []) (i := binReg .add .r9 .r10) ha p52 rfl (by decide)
    (show step (binReg .add .r9 .r10) s52 = s55 from addStep _ _ _ p52.frame.live) rfl ⟨rfl,rfl⟩
  let s58 := subResult s55 .r8 (get s55 .r10) 3
  have p58 : At e s58 58 := p55.sub (by simp [kept,sysvCalleeSaved]) _ _
  have w55 := single (acs := []) (i := binReg .sub .r8 .r10) ha p55 rfl (by decide)
    (show step (binReg .sub .r8 .r10) s55 = s58 from subStep _ _ _ p55.frame.live) rfl ⟨rfl,rfl⟩
  refine ⟨s58,?_,Or.inl ⟨⟨h0,h1,h2,h3⟩,p58,?_,?_⟩⟩
  · have total := past.append (w37.append (w40.append (w43.append (w47.append (w50.append (w52.append (w55)))))))
    simp only [stemRows,stemAccess,ite_eq_left h0,ite_eq_left h1,ite_eq_left h2,ite_eq_left h3,
      List.nil_append,List.cons_append,List.append_nil] at total ⊢
    exact total
  · simp (config := {decide := true}) only [s58,s55,s52,s50,s47,s43,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame,msg40]
    simp only [position,addr,BitVec.ofNat_add]
  · simp (config := {decide := true}) only [s58,s55,s52,s50,s47,s43,s40,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame,rem31]
    exact diff (restLt ..) h3

private theorem completeMessage (he : Entry m a) (ha : admitted e m a)
    {s23 : Cpu} (p23 : At e s23 23) (h0 : 4 ≤ count m a)
    (vCount : get s23 .r8 = addr (count m a))
    (vStart : get s23 .r9 = addr (start m a))
    (vMsg : get s23 .r10 = addr (message m a)) (loc20 : get s23 .rcx = addr (payload m a))
    (path0 : Fragment a.preset e e.cpu s23 [0,4,8,12,14,17,20]
      [readAt a 16,readAt a 8,read4 (payload m a)]) :
    ∃ t, Fragment a.preset e e.cpu t (stemRows m a) (stemAccess m a) ∧
      ((Valid m a ∧ At e t 58 ∧ get t .r9 = addr (position m a) ∧ get t .r8 = addr (length m a)) ∨
       (¬ Valid m a ∧ At e t 68)) := by
  let s26 := compared s23 (Flags.sub .q (get s23 .r10) (get s23 .r8) s23.flags) 3
  have p26 : At e s26 26 := (p23.flags (f := Flags.sub .q (get s23 .r10) (get s23 .r8) s23.flags) rfl).next 3
  have w23 := single (acs := []) (i := binReg .cmp .r10 .r8) ha p23 rfl (by decide)
    (show step (binReg .cmp .r10 .r8) s23 = s26 from cmpReg _ p23.frame.live) rfl ⟨rfl,rfl⟩
  have n26 : (get s23 .r8).toNat = count m a := by
    rw [show get s23 .r8 = addr (count m a) by simp (config := {decide := true}) only [vCount,vMsg,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame]]
    exact Nat.mod_eq_of_lt (countLt ..)
  have f26 : Cc.a.eval s26.flags = !decide (message m a ≤ count m a) := by
    have neg (f : Flags) : Cc.a.eval f = !Cc.be.eval f := by
      change (!f.cf && !f.zf) = !(f.cf || f.zf)
      cases f.cf <;> cases f.zf <;> rfl
    rw [neg]
    change (!Cc.be.eval (Flags.sub .q (get s23 .r10) (get s23 .r8) s23.flags)) = _
    have val : (get s23 .r10).toNat = message m a := by
      rw [show get s23 .r10 = addr (message m a) by simp (config := {decide := true}) only [vMsg,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame]]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (offsetLt m (payload m a)) (by decide))
    rw [compareLE,n26,val]
  have jump26 := branchTo (c := .a) (target := 68) ha p26 40 (by decide) (by decide)
  by_cases h1 : message m a ≤ count m a
  case neg =>
    let s68 := {s26 with rip := e.base + addr 68}
    have p68 : At e s68 68 := p26.jump 68
    have w26 := single (acs := []) (i := branch .a 40) ha p26 rfl (by decide)
      (show step (branch .a 40) s26 = s68 from by rw [jump26,f26,decide_eq_false h1];rfl) rfl ⟨rfl,rfl⟩
    refine ⟨_,?_,Or.inr ⟨fun h => h1 h.2.1,p68⟩⟩
    have total := path0.append (w23.append (w26))
    simp only [stemRows,stemAccess,ite_eq_left h0,ite_eq_right h1,List.nil_append,List.cons_append,List.append_nil] at total ⊢
    exact total
  let s28 := next s26 2
  have p28 : At e s28 28 := p26.next 2
  have w26 := single (acs := []) (i := branch .a 40) ha p26 rfl (by decide)
    (show step (branch .a 40) s26 = s28 from by rw [jump26,f26,decide_eq_true h1];rfl) rfl ⟨rfl,rfl⟩
  let s31 := subResult s28 .r8 (get s28 .r10) 3
  have p31 : At e s31 31 := p28.sub (by simp [kept,sysvCalleeSaved]) _ _
  have w28 := single (acs := []) (i := binReg .sub .r8 .r10) ha p28 rfl (by decide)
    (show step (binReg .sub .r8 .r10) s28 = s31 from subStep _ _ _ p28.frame.live) rfl ⟨rfl,rfl⟩
  have rem31 : get s31 .r8 = addr (rest m a) := by
    simp (config := {decide := true}) only [s31,s28,s26,vCount,vMsg,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame]
    exact diff (countLt ..) h1
  let s35 := compared s31 (Flags.sub .q (get s31 .r8) 12 s31.flags) 4
  have p35 : At e s35 35 := (p31.flags (f := Flags.sub .q (get s31 .r8) 12 s31.flags) rfl).next 4
  have w31 := single (acs := []) (i := binImm .cmp .r8 12) ha p31 rfl (by decide)
    (show step (binImm .cmp .r8 12) s31 = s35 from cmpImm _ 12 p31.frame.live) rfl ⟨rfl,rfl⟩
  have n35 : (get s31 .r8).toNat = rest m a := by
    rw [show get s31 .r8 = addr (rest m a) by exact rem31]
    exact Nat.mod_eq_of_lt (restLt ..)
  have f35 : Cc.b.eval s35.flags = !decide (12 ≤ rest m a) := by
    change Cc.b.eval (Flags.sub .q (get s31 .r8) 12 s31.flags) = _
    rw [carryFlag,n35,show (12:Word).toNat = 12 from rfl]
    apply Bool.eq_iff_iff.mpr
    simp
  have jump35 := branchTo (c := .b) (target := 68) ha p35 31 (by decide) (by decide)
  by_cases h2 : 12 ≤ rest m a
  case neg =>
    let s68 := {s35 with rip := e.base + addr 68}
    have p68 : At e s68 68 := p35.jump 68
    have w35 := single (acs := []) (i := branch .b 31) ha p35 rfl (by decide)
      (show step (branch .b 31) s35 = s68 from by rw [jump35,f35,decide_eq_false h2];rfl) rfl ⟨rfl,rfl⟩
    refine ⟨_,?_,Or.inr ⟨fun h => h2 h.2.2.1,p68⟩⟩
    have total := path0.append (w23.append (w26.append (w28.append (w31.append (w35)))))
    simp only [stemRows,stemAccess,ite_eq_left h0,ite_eq_left h1,ite_eq_right h2,List.nil_append,List.cons_append,List.append_nil] at total ⊢
    exact total
  let s37 := next s35 2
  have p37 : At e s37 37 := p35.next 2
  have w35 := single (acs := []) (i := branch .b 31) ha p35 rfl (by decide)
    (show step (branch .b 31) s35 = s37 from by rw [jump35,f35,decide_eq_true h2];rfl) rfl ⟨rfl,rfl⟩
  have past := path0.append (w23.append (w26.append (w28.append (w31.append (w35)))))
  refine completeTail he ha p37 h0 h1 h2 ?_ ?_ ?_ ?_ past
  · simp (config := {decide := true}) only [s37,s35,s31,s28,s26,vStart,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame]
  · simp (config := {decide := true}) only [s37,s35,s31,s28,s26,vMsg,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame]
  · simp (config := {decide := true}) only [s37,s35,s31,s28,s26,vMsg,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame,loc20]
  · simp (config := {decide := true}) only [s37,s35,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame,rem31]

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, Fragment a.preset e e.cpu t (stemRows m a) (stemAccess m a) ∧
      ((Valid m a ∧ At e t 58 ∧ get t .r9 = addr (position m a) ∧ get t .r8 = addr (length m a)) ∨
       (¬ Valid m a ∧ At e t 68)) := by
  have p0 : At e e.cpu 0 := ⟨Frame.initial e.cpu ha.2.live, by simpa only [ha.1.offset] using ha.2.pc⟩
  let s0 := e.cpu
  let s4 := next (put s0 .r8 (addr (count m a))) 4
  obtain ⟨p4,w0⟩ := loadField he ha p0 16 .r8 4 rfl (by decide)
    (by decide) (by simp [kept,sysvCalleeSaved])
  have p4 : At e s4 4 := p4
  let s8 := next (put s4 .r9 (addr (start m a))) 4
  obtain ⟨p8,w4⟩ := loadField he ha p4 8 .r9 4 rfl (by decide)
    (by decide) (by simp [kept,sysvCalleeSaved])
  have p8 : At e s8 8 := p8
  let s12 := compared s8 (Flags.sub .q (get s8 .r8) 4 s8.flags) 4
  have p12 : At e s12 12 := (p8.flags (f := Flags.sub .q (get s8 .r8) 4 s8.flags) rfl).next 4
  have w8 := single (acs := []) (i := binImm .cmp .r8 4) ha p8 rfl (by decide)
    (show step (binImm .cmp .r8 4) s8 = s12 from cmpImm _ 4 p8.frame.live) rfl ⟨rfl,rfl⟩
  have n12 : (get s8 .r8).toNat = count m a := by
    rw [show get s8 .r8 = addr (count m a) by simp (config := {decide := true}) only [s8,s4,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame]]
    exact Nat.mod_eq_of_lt (countLt ..)
  have f12 : Cc.b.eval s12.flags = !decide (4 ≤ count m a) := by
    change Cc.b.eval (Flags.sub .q (get s8 .r8) 4 s8.flags) = _
    rw [carryFlag,n12,show (4:Word).toNat = 4 from rfl]
    apply Bool.eq_iff_iff.mpr
    simp
  have jump12 := branchTo (c := .b) (target := 68) ha p12 54 (by decide) (by decide)
  by_cases h0 : 4 ≤ count m a
  case neg =>
    let s68 := {s12 with rip := e.base + addr 68}
    have p68 : At e s68 68 := p12.jump 68
    have w12 := single (acs := []) (i := branch .b 54) ha p12 rfl (by decide)
      (show step (branch .b 54) s12 = s68 from by rw [jump12,f12,decide_eq_false h0];rfl) rfl ⟨rfl,rfl⟩
    refine ⟨_,?_,Or.inr ⟨fun h => h0 h.1,p68⟩⟩
    have total := w0.append (w4.append (w8.append (w12)))
    simp only [stemRows,stemAccess,ite_eq_right h0,List.nil_append,List.cons_append,List.append_nil] at total ⊢
    exact total
  let s14 := next s12 2
  have p14 : At e s14 14 := p12.next 2
  have w12 := single (acs := []) (i := branch .b 54) ha p12 rfl (by decide)
    (show step (branch .b 54) s12 = s14 from by rw [jump12,f12,decide_eq_true h0];rfl) rfl ⟨rfl,rfl⟩
  let s17 := next (put s14 .rcx (get s14 .rdi)) 3
  have p17 : At e s17 17 := (p14.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w14 := single (acs := []) (i := copyReg .rcx .rdi) ha p14 rfl (by decide)
    (show step (copyReg .rcx .rdi) s14 = s17 from movStep _ _ _ p14.frame.live) rfl ⟨rfl,rfl⟩
  let s20 := addResult s17 .rcx (get s17 .r9) 3
  have p20 : At e s20 20 := p17.add (by simp [kept,sysvCalleeSaved]) _ _
  have w17 := single (acs := []) (i := binReg .add .rcx .r9) ha p17 rfl (by decide)
    (show step (binReg .add .rcx .r9) s17 = s20 from addStep _ _ _ p17.frame.live) rfl ⟨rfl,rfl⟩
  have loc20 : get s20 .rcx = addr (payload m a) := by
    simp (config := {decide := true}) only [s20,s17,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame,viewPointer ha p14]
    rw [show get s14 .r9 = addr (start m a) by simp (config := {decide := true}) only [s14,s12,s8,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame]]
    simp only [payload,addr,BitVec.ofNat_add]
  let s23 := next (put s20 .r10 (addr (message m a))) 3
  obtain ⟨p23,w20⟩ := loadOffset ha p20 0 (payload m a) 3 rfl (by decide)
    (by rw [loc20];exact BitVec.add_zero _) (payloadFit he h0)
  have p23 : At e s23 23 := p23
  have prior := w0.append (w4.append (w8.append (w12.append (w14.append (w17.append (w20))))))
  refine completeMessage he ha p23 h0 ?_ ?_ ?_ ?_ prior
  · simp (config := {decide := true}) only [s23,s20,s17,s14,s12,s8,s4,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame]
  · simp (config := {decide := true}) only [s23,s20,s17,s14,s12,s8,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame]
  · simp (config := {decide := true}) only [s23,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame]
  · simp (config := {decide := true}) only [s23,readCompared,readAdd,readSub,readNext,readFlags,readPutOther,readPutSame,loc20]

end Lantern.Proofs.X86_64.lantern_node_aggregate
