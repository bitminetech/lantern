import LanternProofs.X86_64.WithdrawalQueue.Program
namespace Lantern.X86_64.WithdrawalQueue

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.WithdrawalQueue Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000





def rowPath (e : Env) (a : Args) (l : Log) : Log :=
    (e.base+addr 47,readAt .rax .rsi 0 3) :: (e.base+addr 50,storeAt .r8 0 (.reg .rax) 3) ::
    (e.base+addr 53,readAt .rax .rsi 8 4) :: (e.base+addr 57,storeAt .r8 8 (.reg .rax) 4) ::
    (e.base+addr 61,readAt .rax .rsi 16 4) :: (e.base+addr 65,storeAt .r8 16 (.reg .rax) 4) ::
  (if builder a.version then
    (e.base+addr 69,readAt .rax .rsi 24 4) :: (e.base+addr 73,storeAt .r8 24 (.reg .rax) 4) ::
    (e.base+addr 77,readAt .rax .rsi 32 4) :: (e.base+addr 81,storeAt .r8 32 (.reg .rax) 4) ::
    l else l)

def rowData (a : Args) (z : Nat) (xs : List DataAccess) : List DataAccess :=
    ⟨false,addr (src a+(z+0)),8⟩ :: ⟨true,addr (dst a+(z+0)),8⟩ ::
    ⟨false,addr (src a+(z+8)),8⟩ :: ⟨true,addr (dst a+(z+8)),8⟩ ::
    ⟨false,addr (src a+(z+16)),8⟩ :: ⟨true,addr (dst a+(z+16)),8⟩ ::
  (if builder a.version then
    ⟨false,addr (src a+(z+24)),8⟩ :: ⟨true,addr (dst a+(z+24)),8⟩ ::
    ⟨false,addr (src a+(z+32)),8⟩ :: ⟨true,addr (dst a+(z+32)),8⟩ ::

    xs else xs)

def exitPath (e : Env) (k : Nat) : Log :=
  [(e.base+addr k,zeroStatus),(e.base+addr (k+2),returnInstr)]

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]

def loopPath (e : Env) (a : Args) : Nat → Log
  | 0 => exitPath e (bodyEnd a.version+14)
  | left+1 => rowPath e a ((e.base+addr (bodyEnd a.version),increment .rsi a.version) ::
      (e.base+addr (bodyEnd a.version+4),increment .r8 a.version) ::
      (e.base+addr (bodyEnd a.version+8),decrement) ::
      (e.base+addr (bodyEnd a.version+12),back a.version) :: loopPath e a left)

def loopData (e : Env) (a : Args) : Nat → Nat → List DataAccess
  | _,0 => returnData e
  | z,left+1 => rowData a z (loopData e a (z+width a) left)

private theorem row {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ok : a.processed < a.count) (ha : admitted e m a) {s0 : Cpu} {z left : Nat}
    (h0 : Ready e m a z 0 47 left s0) (le : z+width a ≤ span a) :
    ∃ b, Ready e m a z (width a) (bodyEnd a.version) left b ∧ ∀ l acc, Runs e m a b l acc →
      Runs e m a s0 (rowPath e a l) (rowData a z acc) := by
  have lo : 24 ≤ width a := by unfold width stride;split <;> decide
  obtain ⟨r0,w0,le0⟩ := pair0 a.version
  obtain ⟨s1,h1,t0⟩ := pair he ok ha h0 3 (by omega) le0 r0 w0
  obtain ⟨r1,w1,le1⟩ := pair1 a.version
  obtain ⟨s2,h2,t1⟩ := pair he ok ha h1 4 (by omega) le1 r1 w1
  obtain ⟨r2,w2,le2⟩ := pair2 a.version
  obtain ⟨s3,h3,t2⟩ := pair he ok ha h2 4 (by omega) le2 r2 w2

  by_cases hb : builder a.version = true
  · have hw : width a = 40 := by simp [width,stride,hb]
    obtain ⟨r3,w3,le3⟩ := pair3 a.version hb
    obtain ⟨s4,h4,t3⟩ := pair he ok ha h3 4 (by omega) le3 r3 w3
    obtain ⟨r4,w4,le4⟩ := pair4 a.version hb
    obtain ⟨s5,h5,t4⟩ := pair he ok ha h4 4 (by omega) le4 r4 w4

    simp only [hw,bodyEnd,hb,ite_true,rowPath,rowData]
    exact ⟨s5,h5,fun _ _ run => t0 _ _ (t1 _ _ (t2 _ _ (t3 _ _ (t4 _ _ run))))⟩
  · simp only [width,stride,bodyEnd,hb,ite_false,rowPath,rowData]
    exact ⟨s3,h3,fun _ _ run => t0 _ _ (t1 _ _ (t2 _ _ run))⟩

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} {k : Nat} (h : At e s k s.mem) (code : bytesLoaded (imageBytes a.version) e.base s.mem)
    (op : Enc a.version k zeroStatus) (ret : Enc a.version (k+2) returnInstr)
    (ok : Post m a 0 s.mem.read) : Runs e m a s (exitPath e k) (returnData e) := by
  obtain ⟨t,ht⟩ : ∃ t, t = step zeroStatus s := ⟨_,rfl⟩
  obtain ⟨H,v,_⟩ := i66Write h ht
  have tail := done he ha _ ret.1 ret.2 t H code (by rw [v];exact ok)
  exact prepend ha h code op.1 op.2 ht rfl rfl rfl (items := []) rfl tail

private theorem jump {e : Env} {s t : Cpu} {i j : Nat} {p : Variant}
    (h : At e s i s.mem) (code : bytesLoaded (imageBytes p) e.base s.mem)
    (cc : Cc) (off : Val) (ht : t = step ⟨.jcc cc off,2⟩ s)
    (P : Prop) [Decidable P] (flag : Cc.eval cc s.flags = decide P)
    (dist : addr (i+2) + off = addr j) (bound : j < length p) :
    At e t (if P then j else i+2) s.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr (i+2) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have dest : s.rip + addr 2 + off = e.base + addr j := by rw [fall,BitVec.add_assoc,dist]
  have canon : canonical (s.rip + addr 2 + off) = true := by
    rw [dest]
    exact (code.2 ⟨j,by rw [bodySize];exact bound⟩).1
  have eq : t = {s with rip := if P then e.base+addr j else e.base+addr (i+2)} := by
    rw [ht,step_jcc cc _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [dest,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


private theorem upSrcStep (p : Variant) {s : Cpu} (h : s.ms = none) :
    X86.step (increment .rsi p) s =
      ((s.setFlags (Flags.add .q (s.regs.get .rsi) (addr (stride p)) s.flags)).setReg .q .rsi
        (s.regs.get .rsi + (addr (stride p)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,increment,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl

private theorem upSrcWrite (p : Variant) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (increment .rsi p) s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = s.regs.get .rsi + (addr (stride p)) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,upSrcStep p h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem upDstStep (p : Variant) {s : Cpu} (h : s.ms = none) :
    X86.step (increment .r8 p) s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) (addr (stride p)) s.flags)).setReg .q .r8
        (s.regs.get .r8 + (addr (stride p)))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,increment,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl

private theorem upDstWrite (p : Variant) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (increment .r8 p) s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = s.regs.get .r8 + (addr (stride p)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,upDstStep p h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem decCountStep {s : Cpu} (h : s.ms = none) :
    X86.step (decrement) s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (1) s.flags)).setReg .q .rcx
        (s.regs.get .rcx - (1))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,decrement,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.subResult] <;> rfl

private theorem decCountWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (decrement) s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = s.regs.get .rcx - (1) ∧ Cc.eval .ne b.flags = decide (s.regs.get .rcx ≠ 1) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,decCountStep h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim

  · simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
      Flags.subResult,trunc_q,Cpu.setReg]
    apply Bool.eq_iff_iff.mpr
    simp
    bv_omega

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem popStep {s : Cpu} (h : s.ms = none) :
    X86.step (op20) s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (s.regs.get .rax) s.flags)).setReg .q .rcx
        (s.regs.get .rcx - (s.regs.get .rax))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.subResult] <;> rfl

private theorem popWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op20) s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = s.regs.get .rcx - (s.regs.get .rax) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,popStep h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem baseStep {s : Cpu} (h : s.ms = none) :
    X86.step (op37) s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) (s.regs.get .rdi) s.flags)).setReg .q .r8
        (s.regs.get .r8 + (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op37,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl

private theorem baseWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op37) s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = s.regs.get .r8 + (s.regs.get .rdi) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,baseStep h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem sourceStep {s : Cpu} (h : s.ms = none) :
    X86.step (op44) s =
      ((s.setFlags (Flags.add .q (s.regs.get .rsi) (s.regs.get .r8) s.flags)).setReg .q .rsi
        (s.regs.get .rsi + (s.regs.get .r8))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op44,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl

private theorem sourceWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op44) s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = s.regs.get .rsi + (s.regs.get .r8) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,sourceStep h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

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
private theorem op40Write (p : Variant) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op40 p) s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = s.regs.get .rax * addr (stride p) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,op40,step_imulr .q .rsi _ (some (addr (stride p))) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ok : a.processed < a.count) (ha : admitted e m a) {s : Cpu} {z left : Nat}
    (h : Ready e m a z 0 47 (left+1) s) (le : z+width a*(left+1) = span a)
    (fit : left+1 ≤ remaining a) :
    Runs e m a s (loopPath e a (left+1)) (loopData e a z (left+1)) := by
  suffices stepCase : ∀ (i n : Nat) (u : Cpu), Ready e m a n 0 47 (i+1) u →
      n+width a*(i+1) = span a → i+1 ≤ remaining a →
      (∀ j, i = j+1 → ∀ {v : Cpu}, Ready e m a (n+width a) 0 47 (j+1) v →
        Runs e m a v (loopPath e a (j+1)) (loopData e a (n+width a) (j+1))) →
      Runs e m a u (loopPath e a (i+1)) (loopData e a n (i+1)) by
    induction left generalizing s z with
    | zero => exact stepCase _ _ s h le fit (by intros;omega)
    | succ j ih =>
      apply stepCase _ _ s h le fit
      intro i eq b hb
      cases eq
      rw [Nat.mul_succ] at le
      exact ih hb (by omega) (by omega)
  clear h le fit s z left
  intro left z s h le fit ih
  rw [Nat.mul_succ] at le
  obtain ⟨b,hb,t⟩ := row he ok ha h (by omega)
  rw [loopPath,loopData]
  apply t
  let p := a.version
  let k := bodyEnd p
  obtain ⟨c,ec⟩ : ∃ c, c = step (increment .rsi p) b := ⟨_,rfl⟩
  obtain ⟨hc,vc,sc⟩ := upSrcWrite p hb.atPC ec
  obtain ⟨d,ed⟩ : ∃ d, d = step (increment .r8 p) c := ⟨_,rfl⟩
  obtain ⟨hd,vd,sd⟩ := upDstWrite p hc ed
  obtain ⟨f,ef⟩ : ∃ f, f = step decrement d := ⟨_,rfl⟩
  obtain ⟨hf,vf,flags,sf⟩ := decCountWrite hd ef
  have count : d.regs.get .rcx = addr (left+1) := by
    rw [sd _ (by decide),sc _ (by decide),hb.counter]
  have neq : Cc.eval .ne f.flags = decide (left ≠ 0) := by
    rw [flags,count]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have := countFit he
    unfold remaining at fit
    constructor
    · intro h hz;apply h;rw [hz];rfl
    · intro h eq
      have hc := congrArg BitVec.toNat eq
      change (left+1) % 2^64 = 1 at hc
      omega
  obtain ⟨g,eg⟩ : ∃ g, g = step (back p) f := ⟨_,rfl⟩
  have code (v : Cpu) (eq : v.mem = b.mem) : bytesLoaded (imageBytes p) e.base v.mem := eq.symm ▸ hb.bytes
  have H : At e f (k+12) f.mem := by rw [hf.memory];exact hf
  obtain ⟨hg,sg⟩ := jump (j := 47) H (code f hf.memory) .ne (-(addr (k-33))) eg _ neq
    (by unfold k;generalize p = v;cases v <;> decide)
    (by generalize p = v;cases v <;> decide)
  have mem : g.mem = b.mem := hg.memory.trans hf.memory
  suffices run : Runs e m a g (loopPath e a left) (loopData e a (z+width a) left) by
    have a3 := prepend ha hf (code f hf.memory) (tail12 p).1 (tail12 p).2 eg rfl rfl rfl (items := []) rfl run
    have a2 := prepend ha hd (code d hd.memory) (tail8 p).1 (tail8 p).2 ef rfl rfl rfl (items := []) rfl a3
    have a1 := prepend ha hc (code c hc.memory) (tail4 p).1 (tail4 p).2 ed rfl rfl rfl (items := []) rfl a2
    exact prepend ha hb.atPC hb.bytes (tail0 p).1 (tail0 p).2 ec rfl rfl rfl (items := []) rfl a1
  cases left with
  | zero =>
    simp only [ne_eq,not_true_eq_false,ite_false] at hg
    have atEnd : At e g (k+14) g.mem := by rw [hg.memory];exact hg
    apply finish he ha atEnd (code g mem) (tail14 p) (tail16 p)
    rw [mem]
    have cp := hb.copied
    rw [show z+width a = span a by simpa using le] at cp
    exact after he cp
  | succ j =>
    simp only [ne_eq,Nat.succ_ne_zero,not_false_eq_true,ite_true] at hg
    apply ih j rfl
    refine ⟨by rw [hg.memory];exact hg,code g mem,?_,?_,?_,by rw [mem];exact hb.copied⟩
    · rw [sg,sf _ (by decide),sd _ (by decide),vc,hb.base,← BitVec.ofNat_add,Nat.add_assoc];rfl
    · rw [sg,sf _ (by decide),vd,sc _ (by decide),hb.out,← BitVec.ofNat_add,Nat.add_assoc];rfl
    · rw [sg,vf,count]
      unfold addr
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ 1


private theorem read0 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 0 mem) (hb : b = step (op0) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (0) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 3 mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (op0) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rsi + addr (0)))).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op0,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read8 (p : Variant) {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 8 mem) (hb : b = step (op8 p) s)
    (loc v : Nat) (ptr : s.regs.get .rdi + addr (offset p+8) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 15 mem ∧ b.regs.get .rcx = addr v ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step (op8 p) s = (s.setReg .q .rcx (s.mem.readSize .q
      (s.regs.get .rdi + addr (offset p+8)))).setRip (s.rip+7) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op8,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read30 (p : Variant) {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 30 mem) (hb : b = step (op30 p) s)
    (loc v : Nat) (ptr : s.regs.get .rdi + addr (offset p) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 37 mem ∧ b.regs.get .r8 = addr v ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have hh : step (op30 p) s = (s.setReg .q .r8 (s.mem.readSize .q
      (s.regs.get .rdi + addr (offset p)))).setRip (s.rip+7) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op30,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem storeWrite (p : Variant) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op23 p) s) (loc : Nat)
    (ptr : s.regs.get .rdi + addr (offset p+8) = addr loc) :
    At e b (i+7) (mem.writeSize .q (addr loc) (s.regs.get .rcx)) ∧ b.regs = s.regs := by
  have hh : step (op23 p) s = (s.writeMem .q (s.regs.get .rdi + addr (offset p+8))
      (s.regs.get .rcx)).setRip (s.rip+7) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op23,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr]
  exact ⟨⟨h.live,by rw [Cpu.setRip_rip,h.pc,BitVec.add_assoc];exact congrArg _ (BitVec.ofNat_add ..).symm,
    congrArg (fun m : Mem => m.writeSize .q (addr loc) (s.regs.get .rcx)) h.memory,h.regs,h.direction,h.fp⟩,rfl⟩


private theorem clearWrite (p : Variant) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (clear p) s) (loc : Nat)
    (ptr : s.regs.get .rdi + addr (offset p+8) = addr loc) :
    At e b (i+11) (mem.writeSize .q (addr loc) (0)) ∧ b.regs = s.regs := by
  have hh : step (clear p) s = (s.writeMem .q (s.regs.get .rdi + addr (offset p+8))
      (0)).setRip (s.rip+11) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,clear,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr]
  exact ⟨⟨h.live,by rw [Cpu.setRip_rip,h.pc,BitVec.add_assoc];exact congrArg _ (BitVec.ofNat_add ..).symm,
    congrArg (fun m : Mem => m.writeSize .q (addr loc) (0)) h.memory,h.regs,h.direction,h.fp⟩,rfl⟩


private theorem testWrite {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 3 mem) (hb : b = step op3 s) (n : Nat) (bound : n < 2^64)
    (ix : s.regs.get .rax = addr n) :
    At e b 6 mem ∧ Cc.eval .e b.flags = decide (n = 0) ∧ b.regs = s.regs := by
  have step := step_test_reg_reg .q .rax .rax (s := s) (len := 3) (show Live s from h.live)
  rw [hb,op3,step]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,getReg_q,trunc_q,BitVec.and_self,ix]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  rfl

private theorem cmpWrite {e : Env} {s b : Cpu} {mem : Mem} {a : Args} {m : Memory}
    (he : Entry m a) (h : At e s 15 mem) (hb : b = step op15 s)
    (x : s.regs.get .rax = addr a.processed) (y : s.regs.get .rcx = addr a.count) :
    At e b 18 mem ∧ Cc.eval .ae b.flags = decide (a.count ≤ a.processed) ∧ b.regs = s.regs := by
  have hh : step op15 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op15,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,x,y,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (processedFit he),Nat.mod_eq_of_lt (countFit he)]
  apply Bool.eq_iff_iff.mpr
  simp

private theorem At.self {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    At e s i s.mem := by rw [h.memory];exact h

private theorem At.state {e : Env} {s : Cpu} {i : Nat} {mem : Mem} {m : Memory} {a : Args}
    (h : At e s i mem) (ha : admitted e m a) : s.regs.get .rdi = addr a.state :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (ha.2.argValues 0 (by simp [argsList]))

private theorem At.slot {e : Env} {s : Cpu} {i : Nat} {mem : Mem} {m : Memory} {a : Args}
    (h : At e s i mem) (ha : admitted e m a) : s.regs.get .rdi + addr (offset a.version+8) = addr (lengthAt a) := by
  rw [h.state ha,← BitVec.ofNat_add,← Nat.add_assoc];rfl


def movePath (e : Env) (a : Args) : Log :=
  (e.base+addr 20,op20) :: (e.base+addr 23,op23 a.version) ::
  (e.base+addr 30,op30 a.version) :: (e.base+addr 37,op37) ::
  (e.base+addr 40,op40 a.version) :: (e.base+addr 44,op44) :: loopPath e a (remaining a)

def moveData (e : Env) (a : Args) : List DataAccess :=
  ⟨true,addr (lengthAt a),8⟩ :: ⟨false,addr (header a),8⟩ :: loopData e a 0 (remaining a)

private theorem move {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (ok : a.processed < a.count) {s : Cpu} (h : At e s 20 e.cpu.mem)
    (cx : s.regs.get .rcx = addr a.count) (ax : s.regs.get .rax = addr a.processed) :
    Runs e m a s (movePath e a) (moveData e a) := by
  let p := a.version
  obtain ⟨b,eb⟩ : ∃ b, b = step op20 s := ⟨_,rfl⟩
  obtain ⟨hb,vb,sb⟩ := popWrite h eb
  rw [cx,ax,subValue ok] at vb
  obtain ⟨c,ec⟩ : ∃ c, c = step (op23 p) b := ⟨_,rfl⟩
  obtain ⟨hc,sc⟩ := storeWrite p hb ec _ (hb.slot ha)
  rw [vb] at hc
  let mem := e.cpu.mem.writeSize .q (addr (lengthAt a)) (addr (remaining a))
  have code0 : bytesLoaded (imageBytes p) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  obtain ⟨img,w⟩ := writeWord ha code0 (lengthAt a) (remaining a) (countRoom he)
    (by have := countFit he;unfold remaining;omega) countPermit
  rw [show e.cpu.mem.read = m from funext ha.2.memory] at w
  have code (v : Cpu) (eq : v.mem = mem) : bytesLoaded (imageBytes p) e.base v.mem := eq.symm ▸ img
  have loc : c.regs.get .rdi + addr (offset p) = addr (header a) := by
    rw [hc.state ha,← BitVec.ofNat_add];rfl
  obtain ⟨d,ed⟩ : ∃ d, d = step (op30 p) c := ⟨_,rfl⟩
  obtain ⟨hd,vd,sd⟩ := read30 p hc ed _ _ loc
    (by have := sizes he;unfold Fits;omega) (preservedHeader he w)
  obtain ⟨f,ef⟩ : ∃ f, f = step op37 d := ⟨_,rfl⟩
  obtain ⟨hf,vf,sf⟩ := baseWrite hd ef
  rw [vd,hd.state ha,BitVec.add_comm,← BitVec.ofNat_add] at vf
  obtain ⟨g,eg⟩ : ∃ g, g = step (op40 p) f := ⟨_,rfl⟩
  obtain ⟨hg,vg,sg⟩ := op40Write p hf eg
  rw [sf _ (by decide),sd _ (by decide),sc,sb _ (by decide),ax,BitVec.mul_comm,
    ← BitVec.ofNat_mul] at vg
  obtain ⟨u,eu⟩ : ∃ u, u = step op44 g := ⟨_,rfl⟩
  obtain ⟨hu,vu,su⟩ := sourceWrite hg eu
  rw [vg,sg _ (by decide),vf,BitVec.add_comm,← BitVec.ofNat_add] at vu
  have startCopy : Ready e m a 0 0 47 (remaining a) u := by
    refine ⟨hu.self,code u hu.memory,vu,?_,?_,?_⟩
    · rw [su _ (by decide),sg _ (by decide),vf];rfl
    · rw [su _ (by decide),sg _ (by decide),sf _ (by decide),sd _ (by decide),sc,vb]
    · rw [hu.memory];exact start he w
  have run : Runs e m a u (loopPath e a (remaining a)) (loopData e a 0 (remaining a)) := by
    cases hleft : remaining a with
    | zero => unfold remaining at hleft;omega
    | succ j =>
      rw [hleft] at startCopy
      exact loop he ok ha startCopy (by rw [Nat.zero_add,← hleft];rfl) (by omega)
  have a44 := prepend ha hg (code g hg.memory) (enc44 p).1 (enc44 p).2 eu rfl rfl rfl (items := []) rfl run
  have a40 := prepend ha hf (code f hf.memory) (enc40 p).1 (enc40 p).2 eg rfl rfl rfl (items := []) rfl a44
  have a37 := prepend ha hd (code d hd.memory) (enc37 p).1 (enc37 p).2 ef rfl rfl rfl (items := []) rfl a40
  have r : accessOf (op30 p) c = [⟨false,addr (header a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op30,readAt,Ea.addr,Ea.offset,loc]
  have a30 := prepend ha hc (code c hc.memory) (enc30 p).1 (enc30 p).2 ed rfl rfl rfl r a37
  have out : accessOf (op23 p) b = [⟨true,addr (lengthAt a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op23,storeAt,Ea.addr,Ea.offset,hb.slot ha,p]
  have a23 := prepend ha hb (loaded ha hb) (enc23 p).1 (enc23 p).2 ec rfl rfl rfl out a30
  exact prepend ha h (loaded ha h) (enc20 p).1 (enc20 p).2 eb rfl rfl rfl (items := []) rfl a23


def branchPath (e : Env) (a : Args) : Log :=
  if a.count ≤ a.processed then
    (e.base+addr (bodyEnd a.version+17),clear a.version) :: exitPath e (bodyEnd a.version+28)
  else movePath e a

def branchData (e : Env) (a : Args) : List DataAccess :=
  if a.count ≤ a.processed then ⟨true,addr (lengthAt a),8⟩ :: returnData e else moveData e a

private theorem branch {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} (h : At e s (if a.count ≤ a.processed then bodyEnd a.version+17 else 20) e.cpu.mem)
    (cx : s.regs.get .rcx = addr a.count) (ax : s.regs.get .rax = addr a.processed) :
    Runs e m a s (branchPath e a) (branchData e a) := by
  rw [branchPath,branchData]
  split
  next stop =>
    rw [ite_eq_left stop] at h
    let p := a.version
    obtain ⟨b,eb⟩ : ∃ b, b = step (clear p) s := ⟨_,rfl⟩
    obtain ⟨hb,_⟩ := clearWrite p h eb _ (h.slot ha)
    have code : bytesLoaded (imageBytes p) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
    obtain ⟨img,w⟩ := writeWord ha code (lengthAt a) 0 (countRoom he) (by decide) countPermit
    rw [show e.cpu.mem.read = m from funext ha.2.memory] at w
    have run := finish he ha hb.self (by rw [hb.memory];exact img) (tail28 p) (tail30 p)
      (by rw [hb.memory];exact clearAll he stop w)
    have out : accessOf (clear p) s = [⟨true,addr (lengthAt a),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,clear,storeAt,Ea.addr,Ea.offset,h.slot ha,p]
    exact prepend ha h (loaded ha h) (tail17 p).1 (tail17 p).2 eb rfl rfl rfl out run
  next more =>
    rw [ite_eq_right more] at h
    exact move he ha (by omega) h cx ax

def trace (e : Env) (_m : Memory) (a : Args) : Log :=
  (e.base+addr 0,op0) :: (e.base+addr 3,op3) :: (e.base+addr 6,op6 a.version) ::
  (if a.processed = 0 then exitPath e (bodyEnd a.version+28)
   else (e.base+addr 8,op8 a.version) :: (e.base+addr 15,op15) ::
     (e.base+addr 18,op18 a.version) :: branchPath e a)

def accesses (e : Env) (_m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr a.request,8⟩ ::
  (if a.processed = 0 then returnData e else ⟨false,addr (lengthAt a),8⟩ :: branchData e a)

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have code : bytesLoaded (imageBytes a.version) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory

  let p := a.version
  let k := bodyEnd p
  have arg : e.cpu.regs.get .rsi = addr a.request := ha.2.argValues 1 (by simp [argsList])
  obtain ⟨b,eb⟩ : ∃ b, b = step op0 e.cpu := ⟨_,rfl⟩
  obtain ⟨hb,vb,_⟩ := read0 H eb a.request a.processed (by rw [arg];exact BitVec.add_zero _)
    he.requestFit (by rw [mem,he.input])
  obtain ⟨c,ec⟩ : ∃ c, c = step op3 b := ⟨_,rfl⟩
  obtain ⟨hc,flag,sc⟩ := testWrite hb ec _ (processedFit he) vb
  obtain ⟨d,ed⟩ : ∃ d, d = step (op6 p) c := ⟨_,rfl⟩
  obtain ⟨hd,sd⟩ := jump (j := k+28) hc.self (loaded ha hc) .e (addr (k+20)) ed _ flag
    (by unfold k;generalize p = v;cases v <;> decide)
    (by unfold k p;generalize a.version = v;cases v <;> decide)
  rw [hc.memory] at hd
  have read : accessOf op0 e.cpu = [⟨false,addr a.request,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op0,readAt,Ea.addr,Ea.offset,arg]
  rw [trace,accesses]
  refine prepend (remaining := if a.processed = 0 then returnData e else ⟨false,addr (lengthAt a),8⟩ :: branchData e a) ha H code (enc0 p).1 (enc0 p).2 eb rfl rfl rfl read ?_
  refine prepend ha hb (loaded ha hb) (enc3 p).1 (enc3 p).2 ec rfl rfl rfl (items := []) rfl ?_
  refine prepend ha hc (loaded ha hc) (enc6 p).1 (enc6 p).2 ed rfl rfl rfl (items := []) rfl ?_
  change Runs e m a d (if a.processed = 0 then exitPath e (bodyEnd a.version+28) else (e.base+addr 8,op8 a.version) :: (e.base+addr 15,op15) :: (e.base+addr 18,op18 a.version) :: branchPath e a) (if a.processed = 0 then returnData e else ⟨false,addr (lengthAt a),8⟩ :: branchData e a)
  split
  next zero =>
    rw [ite_eq_left zero] at hd
    exact finish he ha hd.self (loaded ha hd) (tail28 p) (tail30 p)
      (by rw [hd.memory,mem];exact keepAll he zero)
  next nonzero =>
    rw [ite_eq_right nonzero] at hd
    obtain ⟨f,ef⟩ : ∃ f, f = step (op8 p) d := ⟨_,rfl⟩
    obtain ⟨hf,vf,sf⟩ := read8 p hd ef _ a.count (hd.slot ha) (countRoom he) (by rw [mem,he.length])
    have ax : f.regs.get .rax = addr a.processed := by rw [sf _ (by decide),sd,sc,vb]
    obtain ⟨g,eg⟩ : ∃ g, g = step op15 f := ⟨_,rfl⟩
    obtain ⟨hg,ge,sg⟩ := cmpWrite he hf eg ax vf
    obtain ⟨u,eu⟩ : ∃ u, u = step (op18 p) g := ⟨_,rfl⟩
    obtain ⟨hu,su⟩ := jump (j := k+17) hg.self (loaded ha hg) .ae (addr (k-3)) eu _ ge
      (by unfold k;generalize p = v;cases v <;> decide)
      (by unfold k p;generalize a.version = v;cases v <;> decide)
    rw [hg.memory] at hu
    have rest := branch he ha hu (by rw [su,sg,vf]) (by rw [su,sg,ax])
    have a18 := prepend ha hg (loaded ha hg) (enc18 p).1 (enc18 p).2 eu rfl rfl rfl (items := []) rfl rest
    have a15 := prepend ha hf (loaded ha hf) (enc15 p).1 (enc15 p).2 eg rfl rfl rfl (items := []) rfl a18
    have len : accessOf (op8 p) d = [⟨false,addr (lengthAt a),8⟩] := by
      simp [accessOf,dataAccesses,operandAccess,op8,readAt,Ea.addr,Ea.offset,hd.slot ha,p]
    exact prepend ha hd (loaded ha hd) (enc8 p).1 (enc8 p).2 ef rfl rfl rfl len a15


private abbrev contract := spec

private theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  have hin : off + i < n := by omega
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add hf hin


private def Allowed (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  x = ⟨false,addr a.request,8⟩ ∨ x = ⟨false,addr (header a),8⟩ ∨
  x = ⟨false,addr (lengthAt a),8⟩ ∨ x = ⟨true,addr (lengthAt a),8⟩ ∨
  (∃ d, d+8 ≤ span a ∧ x = ⟨true,addr (dst a+d),8⟩) ∨
  (∃ d, a.processed < a.count ∧ d+8 ≤ span a ∧ x = ⟨false,addr (src a+d),8⟩)

private theorem loopAllowed (e : Env) (a : Args) (ok : a.processed < a.count)
    (z left : Nat) (le : z+width a*left = span a) :
    ∀ x ∈ loopData e a z left, Allowed e a x := by
  induction left generalizing z with
  | zero =>
    intro x hx
    exact .inl (List.mem_singleton.mp hx)
  | succ j ih =>
    rw [Nat.mul_succ] at le
    have tail := ih (z+width a) (by omega)
    intro x hx
    rw [loopData,rowData] at hx
    split at hx
    next hb =>
      have size : width a = 40 := by simp [width,stride,hb]
      simp only [List.mem_cons] at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨z+0,ok,by omega,h⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨z+0,by omega,h⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨z+8,ok,by omega,h⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨z+8,by omega,h⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨z+16,ok,by omega,h⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨z+16,by omega,h⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨z+24,ok,by omega,h⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨z+24,by omega,h⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨z+32,ok,by omega,h⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨z+32,by omega,h⟩)))))
      · exact tail x h
    next hb =>
      have size : width a = 24 := by simp [width,stride,hb]
      simp only [List.mem_cons] at hx
      rcases hx with h|h|h|h|h|h|h
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨z+0,ok,by omega,h⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨z+0,by omega,h⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨z+8,ok,by omega,h⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨z+8,by omega,h⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨z+16,ok,by omega,h⟩)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨z+16,by omega,h⟩)))))
      · exact tail x h

private theorem allowed (e : Env) (m : Memory) (a : Args) (x : DataAccess)
    (hx : x ∈ accesses e m a) : Allowed e a x := by
  rw [accesses,List.mem_cons] at hx
  rcases hx with r|hx
  · exact .inr (.inl r)
  split at hx
  · exact .inl (List.mem_singleton.mp hx)
  rw [List.mem_cons] at hx
  rcases hx with r|hx
  · exact .inr (.inr (.inr (.inl r)))
  rw [branchData] at hx
  split at hx
  · rcases List.mem_cons.mp hx with r|h
    · exact .inr (.inr (.inr (.inr (.inl r))))
    · exact .inl (List.mem_singleton.mp h)
  · simp only [moveData,List.mem_cons] at hx
    rcases hx with r|r|h
    · exact .inr (.inr (.inr (.inr (.inl r))))
    · exact .inr (.inr (.inl r))
    · exact loopAllowed e a (by omega) 0 (remaining a) (by rw [Nat.zero_add];rfl) x h

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.version) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq

  have bounds := sizes he
  have room := headerWithin he
  rw [← hwrite]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have j8 := List.mem_range.mp hj
  rcases allowed e m a x hraw with rfl|rfl|rfl|rfl|rfl|⟨d,hd,rfl⟩|⟨d,ok,hd,rfl⟩
  · have hstack := codeRetAddr e him j j8
    simp [hstack] at outside
  · exact Or.inr (fieldWithin he.requestFit (by decide : 0+8 ≤ 8) j8)
  · exact Or.inl (fieldWithin he.stateFit (show offset a.version+8 ≤ a.stateBytes by omega) j8)
  · have hit := fieldWithin he.stateFit (show offset a.version+8+8 ≤ a.stateBytes by omega) j8
    rw [← Nat.add_assoc] at hit
    exact Or.inl hit
  · exact Or.inl (fieldWithin (countRoom he) (by decide : 0+8 ≤ 8) j8)
  · have hf : Fits (dst a) (span a) := by have := spanBound a;unfold Fits;omega
    exact Or.inr (fieldWithin hf hd j8)
  · obtain ⟨l,u,_⟩ := srcLayout he ok
    have h := fieldWithin (show Fits (src a) (span a) by unfold Fits;omega) hd j8
    apply Or.inl
    exact ⟨Nat.le_trans l h.1,Nat.lt_of_lt_of_le h.2 u⟩

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn


private theorem pathSize (e : Env) (a : Args) (n : Nat) :
    (loopPath e a n).length ≤ 2+14*n := by
  induction n with
  | zero => simp [loopPath,exitPath]
  | succ j ih =>
    rw [loopPath,rowPath]
    split <;> simp only [List.length_cons] <;> omega

private theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  constructor

  · have := pathSize e a (remaining a)
    unfold trace branchPath movePath stepBound
    split <;> (try split) <;> simp only [exitPath,List.length_nil,List.length_cons] <;> omega
  · simp [trace,observe]

private theorem contractAt (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a)
    (tr : Log) (hlen : tr.length ≤ stepBound m a) (hn : observe e.cpu (tr.map Prod.snd) ≠ [])
    (h : Runs e m a e.cpu tr (accesses e m a)) :
    (∃ f run, machine.exec e f run) ∧
    ∀ f run, machine.exec e f run → spec.Guarantees .x86_64 stepBound (machine.stack e) m a run ∧ machine.returned e f := by
  obtain ⟨f, hr, hcl, hs, habi, hacc, hc, hsp⟩ := h
  refine ⟨⟨f, project e f tr, ⟨tr, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  have w := dataAllowed ha.1 he hacc true
  have r := dataAllowed ha.1 he hacc false
  have hh := stackExact hsp hn
  refine ⟨⟨?_,fun q hq => Or.inl (w q hq),fun q hq => Or.inl (r q hq),
    fun q hq _ _ => hs.2 q hq, fun bad _ _ => (bad hs.1.1).elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi⟩
  · change result m a (f.regs.get .rax).toNat f.mem.read
    exact hs.1
  · intro c hmem
    change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hmem
    rw [hc] at hmem
    exact (List.not_mem_nil hmem).elim

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hlen,hn⟩ := short e m a
  exact contractAt e m a he ha _ hlen hn (execution e m a he ha)

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, Lantern.Proofs.X86_64.Contract.code, base, text, bound, sp]
  rfl
private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by

  have same (j : Nat) : loopPath e₁ a j = loopPath e₂ a j := by
    induction j with
    | zero => simp only [loopPath,exitPath,hp.1]
    | succ i ih => rw [loopPath,loopPath,ih];simp only [rowPath,hp.1]
  have data (z j : Nat) : loopData e₁ a z j = loopData e₂ a z j := by
    induction j generalizing z with
    | zero => simp only [loopData,returnData,hp.2.2.2.2.2.1]
    | succ i ih => rw [loopData,loopData,ih]
  simp only [trace,accesses,branchPath,branchData,movePath,moveData,exitPath,returnData,
    same,data,hp.1,hp.2.2.2.2.2.1,and_self]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,hacc₂,hc₂,_⟩ := v
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have heq := hacc₁.trans (hd.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl,
    congrArg List.length ht⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.WithdrawalQueue.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (samePath he₁ hpub hm).1

set_option maxHeartbeats 7000000 in
theorem nonVacuity0 : ∃ e m a, (specialize false).entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.smallPartial, 0x20038, 0x30000, 0x3000, 0x3000, 0, 0⟩
  let mem : Mem := { bytes := (0x22901,0x30) :: (mkCodeMem base (imageBytes .smallPartial)).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.state)).set .rsi (addr args.request)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .smallPartial).size, fetchAt (imageBytes .smallPartial) (instrAt .smallPartial) base, bytesLoaded (imageBytes .smallPartial) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals try intro _
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .smallPartial) base mem := by
    exact ⟨by decide, by decide⟩
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ⟨ent,rfl⟩, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := by simp [e, c]
             memory := fun _ => rfl
             argCount := by decide
             argFit := ?_
             argValues := ?_
             direction := rfl
             aligned := by decide
             stackFits := by decide
             returnCanonical := by decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial, trivial⟩
             stackPerm := fun _ _ => ⟨trivial, trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial, trivial⟩ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .smallPartial).size)
        rw [bodySize,show length .smallPartial = 100 from rfl]; bv_omega
      · change ¬(Within 0x20038 0x3000 p ∨ Within 0x30000 8 p)
        unfold Within
        omega
      · change ¬(Within 0x22908 8 p ∨ Within 0x23038 0 p); unfold Within; omega
    · intro p hp
      change Within 0x22908 8 p ∨ Within 0x23038 0 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .smallPartial).size)
      rw [bodySize,show length .smallPartial = 100 from rfl]; bv_omega


theorem nonVacuity1 : ∃ e m a, (specialize true).entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.smallBuilder, 0x20038, 0x30000, 0x3000, 0x3000, 0, 0⟩
  let mem : Mem := { bytes := (0x22d51,0x30) :: (mkCodeMem base (imageBytes .smallBuilder)).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.state)).set .rsi (addr args.request)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .smallBuilder).size, fetchAt (imageBytes .smallBuilder) (instrAt .smallBuilder) base, bytesLoaded (imageBytes .smallBuilder) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals try intro _
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .smallBuilder) base mem := by
    exact ⟨by decide, by decide⟩
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ⟨ent,rfl⟩, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  · refine { valid := trivial
             loaded := hload
             live := rfl
             pc := by simp [e, c]
             memory := fun _ => rfl
             argCount := by decide
             argFit := ?_
             argValues := ?_
             direction := rfl
             aligned := by decide
             stackFits := by decide
             returnCanonical := by decide
             stackApart := ?_
             dataApart := ?_
             codePerm := fun _ _ => ⟨trivial, trivial⟩
             stackPerm := fun _ _ => ⟨trivial, trivial⟩
             readPerm := fun _ _ => trivial
             writePerm := fun _ _ => ⟨trivial, trivial⟩ }
    · intro i hi; simp only [argsList, args, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .smallBuilder).size)
        rw [bodySize,show length .smallBuilder = 116 from rfl]; bv_omega
      · change ¬(Within 0x20038 0x3000 p ∨ Within 0x30000 8 p)
        unfold Within
        omega
      · change ¬(Within 0x22d58 8 p ∨ Within 0x23038 0 p); unfold Within; omega
    · intro p hp
      change Within 0x22d58 8 p ∨ Within 0x23038 0 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .smallBuilder).size)
      rw [bodySize,show length .smallBuilder = 116 from rfl]; bv_omega

end Lantern.X86_64.WithdrawalQueue
