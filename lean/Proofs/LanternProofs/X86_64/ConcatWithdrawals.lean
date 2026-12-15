import LanternProofs.X86_64.ConcatWithdrawals.Program
namespace Lantern.X86_64.ConcatWithdrawals

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ConcatWithdrawals Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000






def rowPath (e : Env) (side : Bool) (l : Log) : Log :=
  (e.base+addr (entryPC side+0),readAt .rax .rdi 0 3) ::
  (e.base+addr (entryPC side+3),storeAt .r8 0 (.reg .rax) 3) ::
  (e.base+addr (entryPC side+6),readAt .rax .rdi 8 4) ::
  (e.base+addr (entryPC side+10),storeAt .r8 8 (.reg .rax) 4) ::
  (e.base+addr (entryPC side+14),readAt .rax .rdi 16 4) ::
  (e.base+addr (entryPC side+18),storeAt .r8 16 (.reg .rax) 4) ::
  (e.base+addr (entryPC side+22),readAt .rax .rdi 24 4) ::
  (e.base+addr (entryPC side+26),storeAt .r8 24 (.reg .rax) 4) ::
  (e.base+addr (entryPC side+30),readAt .rax .rdi 32 4) ::
  (e.base+addr (entryPC side+34),storeAt .r8 32 (.reg .rax) 4) ::
  (e.base+addr (entryPC side+38),readAt .rax .rdi 40 4) ::
  (e.base+addr (entryPC side+42),storeAt .r8 40 (.reg .rax) 4) ::
  l

def rowData (a : Args) (side : Bool) (z : Nat) (l : List DataAccess) :=
  ⟨false,addr (src a side+(z+0)),8⟩ :: ⟨true,addr (dst a side+(z+0)),8⟩ ::
  ⟨false,addr (src a side+(z+8)),8⟩ :: ⟨true,addr (dst a side+(z+8)),8⟩ ::
  ⟨false,addr (src a side+(z+16)),8⟩ :: ⟨true,addr (dst a side+(z+16)),8⟩ ::
  ⟨false,addr (src a side+(z+24)),8⟩ :: ⟨true,addr (dst a side+(z+24)),8⟩ ::
  ⟨false,addr (src a side+(z+32)),8⟩ :: ⟨true,addr (dst a side+(z+32)),8⟩ ::
  ⟨false,addr (src a side+(z+40)),8⟩ :: ⟨true,addr (dst a side+(z+40)),8⟩ ::
  l

def exitPath (e : Env) (k : Nat) : Log :=
  [(e.base+addr k,zeroStatus),(e.base+addr (k+2),returnInstr)]

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]


def loopPath (e : Env) (side : Bool) (tail : Log) : Nat → Log
  | 0 => tail
  | left+1 => rowPath e side ((e.base+addr (bumpPC side),increment .rdi ) ::
      (e.base+addr (bumpPC side+4),increment .r8 ) ::
      (e.base+addr (bumpPC side+8),decrement) ::
      (e.base+addr (bumpPC side+12),back ) :: loopPath e side tail left)

def loopData (a : Args) (side : Bool) (acc : List DataAccess) : Nat → Nat → List DataAccess
  | _,0 => acc
  | z,left+1 => rowData a side z (loopData a side acc (z+48) left)

private theorem row {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    {side : Bool} (ha : admitted e m a) {s0 : Cpu} {z left : Nat}
    (h0 : Ready e m a side z 0 (entryPC side) left s0) (le : z+48 ≤ span a side) :
    ∃ b, Ready e m a side z (48) (bumpPC side) left b ∧ ∀ l acc, Runs e m a b l acc →
      Runs e m a s0 (rowPath e side l) (rowData a side z acc) := by
  cases side
  ·
    obtain ⟨s1,h1,t0⟩ := pair he ha h0 3 (by omega) (by unfold length;decide)
      (enc46 _).1 (enc49 _).1
    obtain ⟨s2,h2,t1⟩ := pair he ha h1 4 (by omega) (by unfold length;decide)
      (enc52 _).1 (enc56 _).1
    obtain ⟨s3,h3,t2⟩ := pair he ha h2 4 (by omega) (by unfold length;decide)
      (enc60 _).1 (enc64 _).1
    obtain ⟨s4,h4,t3⟩ := pair he ha h3 4 (by omega) (by unfold length;decide)
      (enc68 _).1 (enc72 _).1
    obtain ⟨s5,h5,t4⟩ := pair he ha h4 4 (by omega) (by unfold length;decide)
      (enc76 _).1 (enc80 _).1
    obtain ⟨s6,h6,t5⟩ := pair he ha h5 4 (by omega) (by unfold length;decide)
      (enc84 _).1 (enc88 _).1
    exact ⟨_,h6,fun _ _ run => t0 _ _ (t1 _ _ (t2 _ _ (t3 _ _ (t4 _ _ (t5 _ _ run)))))⟩
  ·
    obtain ⟨s1,h1,t0⟩ := pair he ha h0 3 (by omega) (by unfold length;decide)
      (enc122 _).1 (enc125 _).1
    obtain ⟨s2,h2,t1⟩ := pair he ha h1 4 (by omega) (by unfold length;decide)
      (enc128 _).1 (enc132 _).1
    obtain ⟨s3,h3,t2⟩ := pair he ha h2 4 (by omega) (by unfold length;decide)
      (enc136 _).1 (enc140 _).1
    obtain ⟨s4,h4,t3⟩ := pair he ha h3 4 (by omega) (by unfold length;decide)
      (enc144 _).1 (enc148 _).1
    obtain ⟨s5,h5,t4⟩ := pair he ha h4 4 (by omega) (by unfold length;decide)
      (enc152 _).1 (enc156 _).1
    obtain ⟨s6,h6,t5⟩ := pair he ha h5 4 (by omega) (by unfold length;decide)
      (enc160 _).1 (enc164 _).1
    exact ⟨_,h6,fun _ _ run => t0 _ _ (t1 _ _ (t2 _ _ (t3 _ _ (t4 _ _ (t5 _ _ run)))))⟩
private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} {k : Nat} (h : At e s k s.mem) (code : bytesLoaded (imageBytes a.preset) e.base s.mem)
    (op : Enc a.preset k zeroStatus) (ret : Enc a.preset (k+2) returnInstr)
    (ok : Post m a 0 s.mem.read) : Runs e m a s (exitPath e k) (returnData e) := by
  obtain ⟨t,ht⟩ : ∃ t, t = step zeroStatus s := ⟨_,rfl⟩
  obtain ⟨H,v,_⟩ := i66Write h ht
  have tail := done he ha _ ret.1 ret.2 t H code (by rw [v];exact ok)
  exact prepend ha h code op.1 op.2 ht rfl rfl rfl (items := []) rfl tail

private theorem jump {e : Env} {s t : Cpu} {i j : Nat} {p : Preset}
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


private theorem upSrcStep {s : Cpu} (h : s.ms = none) :
    X86.step (increment .rdi) s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) (addr 48) s.flags)).setReg .q .rdi
        (s.regs.get .rdi + (addr 48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,increment,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl

private theorem upSrcWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (increment .rdi) s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = s.regs.get .rdi + (addr 48) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,upSrcStep h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem upDstStep {s : Cpu} (h : s.ms = none) :
    X86.step (increment .r8) s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) (addr 48) s.flags)).setReg .q .r8
        (s.regs.get .r8 + (addr 48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,increment,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl

private theorem upDstWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (increment .r8) s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = s.regs.get .r8 + (addr 48) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,upDstStep h.live]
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


private theorem tail0 (p : Preset) (side : Bool) : Enc p (bumpPC side+0) (increment .rdi) := by
  cases side;exact enc92 p;exact enc168 p

private theorem tail4 (p : Preset) (side : Bool) : Enc p (bumpPC side+4) (increment .r8) := by
  cases side;exact enc96 p;exact enc172 p

private theorem tail8 (p : Preset) (side : Bool) : Enc p (bumpPC side+8) (decrement) := by
  cases side;exact enc100 p;exact enc176 p

private theorem tail12 (p : Preset) (side : Bool) : Enc p (bumpPC side+12) (back) := by
  cases side;exact enc104 p;exact enc180 p

private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    {side : Bool} (ha : admitted e m a) {s : Cpu} {z left : Nat}
    (h : Ready e m a side z 0 (entryPC side) (left+1) s) (le : z+48*(left+1) = span a side)
    (tail : Log) (acc : List DataAccess)
    (done : ∀ {b}, Ready e m a side (span a side) 0 (bumpPC side+14) 0 b → Runs e m a b tail acc) :
    Runs e m a s (loopPath e side tail (left+1)) (loopData a side acc z (left+1)) := by
  suffices stepCase : ∀ (i n : Nat) (u : Cpu), Ready e m a side n 0 (entryPC side) (i+1) u →
      n+48*(i+1) = span a side →
      (∀ j, i = j+1 → ∀ {v : Cpu}, Ready e m a side (n+48) 0 (entryPC side) (j+1) v →
        Runs e m a v (loopPath e side tail (j+1)) (loopData a side acc (n+48) (j+1))) →
      Runs e m a u (loopPath e side tail (i+1)) (loopData a side acc n (i+1)) by
    induction left generalizing s z with
    | zero => exact stepCase _ _ s h le (by intros;omega)
    | succ j ih =>
      apply stepCase _ _ s h le
      intro i eq b hb
      cases eq
      rw [Nat.mul_succ] at le
      exact ih hb (by omega)
  clear h le s z left
  intro left z s h le ih
  rw [Nat.mul_succ] at le
  obtain ⟨b,hb,t⟩ := row he ha h (by omega)
  rw [loopPath,loopData]
  apply t
  let p := a.preset
  let k := bumpPC side
  obtain ⟨c,ec⟩ : ∃ c, c = step (increment .rdi) b := ⟨_,rfl⟩
  obtain ⟨hc,vc,sc⟩ := upSrcWrite hb.atPC ec
  obtain ⟨d,ed⟩ : ∃ d, d = step (increment .r8) c := ⟨_,rfl⟩
  obtain ⟨hd,vd,sd⟩ := upDstWrite hc ed
  obtain ⟨f,ef⟩ : ∃ f, f = step decrement d := ⟨_,rfl⟩
  obtain ⟨hf,vf,flags,sf⟩ := decCountWrite hd ef
  have count : d.regs.get .rcx = addr (left+1) := by
    rw [sd _ (by decide),sc _ (by decide),hb.counter]
  have neq : Cc.eval .ne f.flags = decide (left ≠ 0) := by
    rw [flags,count]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have fit : left+1 ≤ 16 := by
      have := bounds he
      unfold total at *
      unfold span Lantern.Reference.ConcatWithdrawals.count at le
      split at le <;> omega
    constructor
    · intro h hz;apply h;rw [hz];rfl
    · intro h eq
      have hc := congrArg BitVec.toNat eq
      change (left+1) % 2^64 = 1 at hc
      omega
  obtain ⟨g,eg⟩ : ∃ g, g = step (back) f := ⟨_,rfl⟩
  have code (v : Cpu) (eq : v.mem = b.mem) : bytesLoaded (imageBytes p) e.base v.mem := eq.symm ▸ hb.bytes
  have H : At e f (k+12) f.mem := by rw [hf.memory];exact hf
  obtain ⟨hg,sg⟩ := jump (j := entryPC side) H (code f hf.memory) .ne (-60) eg _ neq
    (by unfold k;cases side <;> decide)
    (by unfold length;cases side <;> decide)
  have mem : g.mem = b.mem := hg.memory.trans hf.memory
  suffices run : Runs e m a g (loopPath e side tail left) (loopData a side acc (z+48) left) by
    have a3 := prepend ha hf (code f hf.memory) (tail12 p side).1 (tail12 p side).2 eg rfl rfl rfl (items := []) rfl run
    have a2 := prepend ha hd (code d hd.memory) (tail8 p side).1 (tail8 p side).2 ef rfl rfl rfl (items := []) rfl a3
    have a1 := prepend ha hc (code c hc.memory) (tail4 p side).1 (tail4 p side).2 ed rfl rfl rfl (items := []) rfl a2
    exact prepend ha hb.atPC hb.bytes (tail0 p side).1 (tail0 p side).2 ec rfl rfl rfl (items := []) rfl a1
  cases left with
  | zero =>
    simp only [ne_eq,not_true_eq_false,ite_false] at hg
    have atEnd : At e g (k+14) g.mem := by rw [hg.memory];exact hg
    apply done (b := g)
    rw [show span a side = z+48 by omega]
    refine ⟨atEnd,code g mem,?_,?_,?_,by rw [mem];exact hb.copied⟩
    · rw [sg,sf _ (by decide),sd _ (by decide),vc,hb.base,← BitVec.ofNat_add,Nat.add_assoc]
    · rw [sg,sf _ (by decide),vd,sc _ (by decide),hb.out,← BitVec.ofNat_add,Nat.add_assoc]
    · rw [sg,vf,count];rfl
  | succ j =>
    simp only [ne_eq,Nat.succ_ne_zero,not_false_eq_true,ite_true] at hg
    apply ih j rfl
    refine ⟨by rw [hg.memory];exact hg,code g mem,?_,?_,?_,by rw [mem];exact hb.copied⟩
    · rw [sg,sf _ (by decide),sd _ (by decide),vc,hb.base,← BitVec.ofNat_add,Nat.add_assoc]
    · rw [sg,sf _ (by decide),vd,sc _ (by decide),hb.out,← BitVec.ofNat_add,Nat.add_assoc]
    · rw [sg,vf,count]
      unfold addr
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ 1

private theorem testWrite {e : Env} {s b : Cpu} {mem : Mem} {k : Nat}
    (h : At e s k mem) (hb : b = step testCount s) (n : Nat) (bound : n < 2^64)
    (ix : s.regs.get .rcx = addr n) :
    At e b (k+3) mem ∧ Cc.eval .e b.flags = decide (n = 0) ∧ b.regs = s.regs := by
  have step := step_test_reg_reg .q .rcx .rcx (s := s) (len := 3) (show Live s from h.live)
  rw [hb,testCount,step]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,getReg_q,trunc_q,BitVec.and_self,ix]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  rfl

private theorem At.self {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    At e s i s.mem := by rw [h.memory];exact h


def guardPath (e : Env) (side : Bool) (tail : Log) (n : Nat) : Log :=
  (e.base+addr (entryPC side-5),testCount) :: (e.base+addr (entryPC side-2),skipLoop) ::
  loopPath e side tail n

private theorem guard {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (side : Bool) {s : Cpu}
    (h : Ready e m a side 0 0 (entryPC side-5) (count a side) s)
    (tail : Log) (acc : List DataAccess)
    (done : ∀ {b}, Ready e m a side (span a side) 0 (bumpPC side+14) 0 b → Runs e m a b tail acc) :
    Runs e m a s (guardPath e side tail (count a side)) (loopData a side acc 0 (count a side)) := by
  have lim : count a side < 2^64 := by
    have := bounds he
    unfold total at *
    unfold count;split <;> omega
  obtain ⟨b,eb⟩ : ∃ b, b = step testCount s := ⟨_,rfl⟩
  obtain ⟨hb,flag,sb⟩ := testWrite h.atPC eb _ lim h.counter
  rw [show entryPC side-5+3 = entryPC side-2 by cases side <;> decide] at hb
  have code : bytesLoaded (imageBytes a.preset) e.base b.mem := by rw [hb.memory];exact h.bytes
  obtain ⟨c,ec⟩ : ∃ c, c = step skipLoop b := ⟨_,rfl⟩
  obtain ⟨hc,sc⟩ := jump (j := bumpPC side+14) hb.self code .e 60 ec _ flag
    (by cases side <;> decide) (by unfold length;cases side <;> decide)
  rw [show entryPC side-2+2 = entryPC side by cases side <;> decide] at hc
  have mem := hc.memory.trans hb.memory
  have op : Enc a.preset (entryPC side-5) testCount := by cases side;exact enc41 _;exact enc117 _
  have op' : Enc a.preset (entryPC side-2) skipLoop := by cases side;exact enc44 _;exact enc120 _
  unfold guardPath
  refine prepend ha h.atPC h.bytes op.1 op.2 eb rfl rfl rfl (items := []) rfl ?_
  refine prepend ha hb code op'.1 op'.2 ec rfl rfl rfl (items := []) rfl ?_
  cases eq : count a side with
  | zero =>
    rw [ite_eq_left eq] at hc
    apply done (b := c)
    rw [show span a side = 0 by simp [span,eq]]
    exact ⟨hc.self,by rw [mem];exact h.bytes,by rw [sc,sb];exact h.base,
      by rw [sc,sb];exact h.out,by rw [sc,sb,h.counter,eq],by rw [mem];exact h.copied⟩
  | succ j =>
    rw [ite_eq_right (by omega : count a side ≠ 0)] at hc
    exact loop he ha (s := c) (side := side) (z := 0) (left := j)
      ⟨hc.self,by rw [mem];exact h.bytes,by rw [sc,sb];exact h.base,
        by rw [sc,sb];exact h.out,by rw [sc,sb,h.counter,eq],by rw [mem];exact h.copied⟩
      (by rw [Nat.zero_add,← eq];rfl) tail acc done

private theorem read15 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 15 mem) (hb : b = step (op15) s)
    (loc v : Nat) (ptr : s.regs.get .rdi + addr (16) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 19 mem ∧ b.regs.get .rcx = addr v ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step (op15) s = (s.setReg .q .rcx (s.mem.readSize .q
      (s.regs.get .rdi + addr (16)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op15,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read19 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 19 mem) (hb : b = step (op19) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (16) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 23 mem ∧ b.regs.get .rax = addr v ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (op19) s = (s.setReg .q .rax (s.mem.readSize .q
      (s.regs.get .rsi + addr (16)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op19,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem read106 {e : Env} {s b : Cpu} {mem : Mem}
    (h : At e s 106 mem) (hb : b = step (op106) s)
    (loc v : Nat) (ptr : s.regs.get .rsi + addr (16) = addr loc)
    (hf : Fits loc 8) (val : u64At mem.read loc = v) :
    At e b 110 mem ∧ b.regs.get .rcx = addr v ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  have hh : step (op106) s = (s.setReg .q .rcx (s.mem.readSize .q
      (s.regs.get .rsi + addr (16)))).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op106,readAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr,h.memory,readSize_q_eq_ofNat_u64At mem mem.read _ (fun _ => rfl) hf,val]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem store0 (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op0 p) s) (loc : Nat)
    (ptr : s.regs.get .rdx + addr (0) = addr loc) :
    At e b (i+7) (mem.writeSize .q (addr loc) (addr (room p))) ∧ b.regs = s.regs := by
  have hh : step (op0 p) s = (s.writeMem .q (s.regs.get .rdx + addr (0))
      (addr (room p))).setRip (s.rip+7) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op0,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr]
  exact ⟨⟨h.live,by rw [Cpu.setRip_rip,h.pc,BitVec.add_assoc];exact congrArg _ (BitVec.ofNat_add ..).symm,
    congrArg (fun m : Mem => m.writeSize .q (addr loc) (addr (room p))) h.memory,h.regs,h.direction,h.fp⟩,rfl⟩


private theorem store7 {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op7) s) (loc : Nat)
    (ptr : s.regs.get .rdx + addr (8) = addr loc) :
    At e b (i+8) (mem.writeSize .q (addr loc) (24)) ∧ b.regs = s.regs := by
  have hh : step (op7) s = (s.writeMem .q (s.regs.get .rdx + addr (8))
      (24)).setRip (s.rip+8) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op7,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr]
  exact ⟨⟨h.live,by rw [Cpu.setRip_rip,h.pc,BitVec.add_assoc];exact congrArg _ (BitVec.ofNat_add ..).symm,
    congrArg (fun m : Mem => m.writeSize .q (addr loc) (24)) h.memory,h.regs,h.direction,h.fp⟩,rfl⟩


private theorem store26 {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (op26) s) (loc : Nat)
    (ptr : s.regs.get .rdx + addr (16) = addr loc) :
    At e b (i+4) (mem.writeSize .q (addr loc) (s.regs.get .rax)) ∧ b.regs = s.regs := by
  have hh : step (op26) s = (s.writeMem .q (s.regs.get .rdx + addr (16))
      (s.regs.get .rax)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op26,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl
  rw [hb,hh,ptr]
  exact ⟨⟨h.live,by rw [Cpu.setRip_rip,h.pc,BitVec.add_assoc];exact congrArg _ (BitVec.ofNat_add ..).symm,
    congrArg (fun m : Mem => m.writeSize .q (addr loc) (s.regs.get .rax)) h.memory,h.regs,h.direction,h.fp⟩,rfl⟩


private theorem step30 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step (op30) s) :
    At e b (k+3) mem ∧ b.regs.get .r8 = s.regs.get .rdx ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have hh : step (op30) s = (s.setReg .q .r8 (s.regs.get .rdx)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step110 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step (op110) s) :
    At e b (k+3) mem ∧ b.regs.get .rdi = s.regs.get .rsi ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have hh : step (op110) s = (s.setReg .q .rdi (s.regs.get .rsi)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op110,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step33 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step (addHeader .r8) s) :
    At e b (k+4) mem ∧ b.regs.get .r8 = s.regs.get .r8 + 24 ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  have hh : step (addHeader .r8) s = ((s.setFlags (Flags.add .q (s.regs.get .r8) (24) s.flags)).setReg .q .r8 (s.regs.get .r8 + 24)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,addHeader,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ _ _ hg _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step37 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step (addHeader .rdi) s) :
    At e b (k+4) mem ∧ b.regs.get .rdi = s.regs.get .rdi + 24 ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  have hh : step (addHeader .rdi) s = ((s.setFlags (Flags.add .q (s.regs.get .rdi) (24) s.flags)).setReg .q .rdi (s.regs.get .rdi + 24)).setRip (s.rip+4) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,addHeader,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g _ hg _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem step23 {e : Env} {s b : Cpu} {k : Nat} {mem : Mem}
    (h : At e s k mem) (hb : b = step (op23) s) :
    At e b (k+3) mem ∧ b.regs.get .rax = s.regs.get .rax + s.regs.get .rcx ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have hh : step (op23) s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .rcx)).setRip (s.rip+3) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
      Cpu.readOperand,Cpu.writeOperand,trunc_q,Flags.addResult] <;> rfl
  rw [hb,hh]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hg _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


def secondPath (e : Env) (a : Args) : Log :=
  (e.base+addr 106,op106) :: (e.base+addr 110,op110) :: (e.base+addr 113,addHeader .rdi) ::
  guardPath e true (exitPath e 182) a.second

def secondData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (a.extra+16),8⟩ :: loopData a true (returnData e) 0 a.second

private theorem second {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {s : Cpu} (h : Ready e m a false (span a false) 0 106 0 s) :
    Runs e m a s (secondPath e a) (secondData e a) := by
  let p := a.preset
  have extra : s.regs.get .rsi = addr a.extra :=
    (h.atPC.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 1 (by simp [argsList]))
  have hf := he.extra.fits
  unfold Fits at hf
  have := he.extra.extent
  have ptr : s.regs.get .rsi + addr 16 = addr (a.extra+16) := by rw [extra,← BitVec.ofNat_add]
  obtain ⟨b,eb⟩ : ∃ b, b = step op106 s := ⟨_,rfl⟩
  obtain ⟨hb,vb,sb⟩ := read106 h.atPC eb _ _ ptr (by unfold Fits;omega) (countAgain he h.copied)
  obtain ⟨c,ec⟩ : ∃ c, c = step op110 b := ⟨_,rfl⟩
  obtain ⟨hc,vc,sc⟩ := step110 hb ec
  obtain ⟨d,ed⟩ : ∃ d, d = step (addHeader .rdi) c := ⟨_,rfl⟩
  obtain ⟨hd,vd,sd⟩ := step37 hc ed
  have ready : Ready e m a true 0 0 117 a.second d := by
    refine ⟨hd.self,by rw [hd.memory];exact h.bytes,?_,?_,?_,by rw [hd.memory];exact switch h.copied⟩
    · rw [vd,vc,sb _ (by decide),extra];unfold src input addr;rw [Nat.add_zero,BitVec.ofNat_add];rfl
    · rw [sd _ (by decide),sc _ (by decide),sb _ (by decide),h.out];rfl
    · rw [sd _ (by decide),sc _ (by decide),vb]
  have last := guard he ha true ready (exitPath e 182) (returnData e)
    (fun ht => finish he ha ht.atPC ht.bytes (enc182 p) (enc184 p) (after he ht.copied))
  have a2 := prepend ha hc (by rw [hc.memory];exact h.bytes) (enc113 p).1 (enc113 p).2 ed
    rfl rfl rfl (items := []) rfl last
  have a1 := prepend ha hb (by rw [hb.memory];exact h.bytes) (enc110 p).1 (enc110 p).2 ec
    rfl rfl rfl (items := []) rfl a2
  exact prepend ha h.atPC h.bytes (enc106 p).1 (enc106 p).2 eb rfl rfl rfl
    (items := [⟨false,addr (a.extra+16),8⟩])
    (by simp [accessOf,dataAccesses,operandAccess,op106,readAt,Ea.addr,Ea.offset,ptr]) a1

def trace (e : Env) (_m : Memory) (a : Args) : Log :=
  (e.base+addr 0,op0 a.preset) ::
  (e.base+addr 7,op7) ::
  (e.base+addr 15,op15) ::
  (e.base+addr 19,op19) ::
  (e.base+addr 23,op23) ::
  (e.base+addr 26,op26) ::
  (e.base+addr 30,op30) ::
  (e.base+addr 33,addHeader .r8) ::
  (e.base+addr 37,addHeader .rdi) ::
  guardPath e false (secondPath e a) a.first

def accesses (e : Env) (_m : Memory) (a : Args) : List DataAccess :=
  ⟨true,addr a.out,8⟩ :: ⟨true,addr (a.out+8),8⟩ ::
  ⟨false,addr (a.prior+16),8⟩ :: ⟨false,addr (a.extra+16),8⟩ ::
  ⟨true,addr (a.out+16),8⟩ :: loopData a false (secondData e a) 0 a.first

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have B0 : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have mem : e.cpu.mem.read = m := funext ha.2.memory

  let p := a.preset

  have prior : e.cpu.regs.get .rdi = addr a.prior := ha.2.argValues 0 (by simp [argsList])
  have extra : e.cpu.regs.get .rsi = addr a.extra := ha.2.argValues 1 (by simp [argsList])
  have out : e.cpu.regs.get .rdx = addr a.out := ha.2.argValues 2 (by simp [argsList])
  have b := bounds he
  have l : 24 ≤ used a := Nat.le_add_right ..
  have fp := he.prior.fits
  have fe := he.extra.fits
  unfold Fits at fp fe
  have := he.prior.extent
  have := he.extra.extent
  obtain ⟨s7,e0⟩ : ∃ s, s = step (op0 p) e.cpu := ⟨_,rfl⟩
  have ptr0 : e.cpu.regs.get .rdx + addr 0 = addr (a.out+0) := by
    rw [out,← BitVec.ofNat_add]
  have acc0 : accessOf (op0 p) e.cpu = [⟨true,addr (a.out+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op0,readAt,storeAt,Ea.addr,Ea.offset,ptr0]
  obtain ⟨H7,r7⟩ := store0 p H0.self e0 _ ptr0
  obtain ⟨code7,w7⟩ := writeWord ha B0 (a.out+0) (room a.preset)
    (by unfold Fits;omega) (by omega) (allowHeader a (by decide : 0+8 ≤ 24))

  rw [← H7.memory] at code7 w7
  have B7 := code7
  rw [mem] at w7
  obtain ⟨s15,e7⟩ : ∃ s, s = step (op7) s7 := ⟨_,rfl⟩
  have ptr7 : s7.regs.get .rdx + addr 8 = addr (a.out+8) := by
    rw [r7,out,← BitVec.ofNat_add]
  have acc7 : accessOf (op7) s7 = [⟨true,addr (a.out+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op7,readAt,storeAt,Ea.addr,Ea.offset,ptr7]
  obtain ⟨H15,r15⟩ := store7 H7.self e7 _ ptr7
  obtain ⟨code15,w15⟩ := writeWord ha B7 (a.out+8) 24
    (by unfold Fits;omega) (by omega) (allowHeader a (by decide : 8+8 ≤ 24))
  rw [show (24 : Val) = addr 24 from rfl] at H15
  rw [← H15.memory] at code15 w15
  have B15 := code15
  have H15 := H15.self
  obtain ⟨s19,e15⟩ : ∃ s, s = step (op15) s15 := ⟨_,rfl⟩
  have ptr15 : s15.regs.get .rdi + addr 16 = addr (a.prior+16) := by
    rw [r15,r7,prior,← BitVec.ofNat_add]
  have acc15 : accessOf (op15) s15 = [⟨false,addr (a.prior+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op15,readAt,storeAt,Ea.addr,Ea.offset,ptr15]
  obtain ⟨H19,v19,r19⟩ := read15 H15 e15 _ _ ptr15 (by unfold Fits;omega)
    (countAfter he w7 w15 false)
  have B19 : bytesLoaded (imageBytes a.preset) e.base s19.mem := by rw [H19.memory];exact B15
  obtain ⟨s23,e19⟩ : ∃ s, s = step (op19) s19 := ⟨_,rfl⟩
  have ptr19 : s19.regs.get .rsi + addr 16 = addr (a.extra+16) := by
    rw [r19 _ (by decide),r15,r7,extra,← BitVec.ofNat_add]
  have acc19 : accessOf (op19) s19 = [⟨false,addr (a.extra+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op19,readAt,storeAt,Ea.addr,Ea.offset,ptr19]
  obtain ⟨H23,v23,r23⟩ := read19 H19 e19 _ _ ptr19 (by unfold Fits;omega)
    (countAfter he w7 w15 true)
  have B23 : bytesLoaded (imageBytes a.preset) e.base s23.mem := by rw [H23.memory];exact B15
  obtain ⟨s26,e23⟩ : ∃ s, s = step (op23) s23 := ⟨_,rfl⟩
  obtain ⟨H26,v26,r26⟩ := step23 H23 e23
  have B26 : bytesLoaded (imageBytes a.preset) e.base s26.mem := by rw [H26.memory];exact B15
  obtain ⟨s30,e26⟩ : ∃ s, s = step (op26) s26 := ⟨_,rfl⟩
  have ptr26 : s26.regs.get .rdx + addr 16 = addr (a.out+16) := by
    rw [r26 _ (by decide),r23 _ (by decide),r19 _ (by decide),r15,r7,out,← BitVec.ofNat_add]
  have acc26 : accessOf (op26) s26 = [⟨true,addr (a.out+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op26,readAt,storeAt,Ea.addr,Ea.offset,ptr26]
  obtain ⟨H30,r30⟩ := store26 H26.self e26 _ ptr26
  obtain ⟨code30,w30⟩ := writeWord ha B26 (a.out+16) (total a)
    (by unfold Fits;omega) (by omega) (allowHeader a (by decide : 16+8 ≤ 24))
  have sum : s26.regs.get .rax = addr (total a) := by
    rw [v26,v23,r23 _ (by decide),v19,← BitVec.ofNat_add,Nat.add_comm];rfl
  rw [sum] at H30

  rw [← H30.memory] at code30 w30
  have B30 := code30
  have H30 := H30.self
  obtain ⟨s33,e30⟩ : ∃ s, s = step (op30) s30 := ⟨_,rfl⟩
  obtain ⟨H33,v33,r33⟩ := step30 H30 e30
  have B33 : bytesLoaded (imageBytes a.preset) e.base s33.mem := by rw [H33.memory];exact B30
  obtain ⟨s37,e33⟩ : ∃ s, s = step (addHeader .r8) s33 := ⟨_,rfl⟩
  obtain ⟨H37,v37,r37⟩ := step33 H33 e33
  have B37 : bytesLoaded (imageBytes a.preset) e.base s37.mem := by rw [H37.memory];exact B30
  obtain ⟨s41,e37⟩ : ∃ s, s = step (addHeader .rdi) s37 := ⟨_,rfl⟩
  obtain ⟨H41,v41,r41⟩ := step37 H37 e37
  have B41 : bytesLoaded (imageBytes a.preset) e.base s41.mem := by rw [H41.memory];exact B30

  have ready : Ready e m a false 0 0 41 a.first s41 := by
    refine ⟨H41.self,B41,?_,?_,?_,?_⟩
    · rw [v41,r37 _ (by decide),r33 _ (by decide),r30,r26 _ (by decide),r23 _ (by decide),r19 _ (by decide),r15,r7,prior];unfold src input addr;rw [Nat.add_zero,BitVec.ofNat_add];rfl
    · rw [r41 _ (by decide),v37,v33,r30,r26 _ (by decide),r23 _ (by decide),r19 _ (by decide),r15,r7,out]
      change addr a.out + 24 = addr (a.out+24);unfold addr;rw [BitVec.ofNat_add];rfl
    · rw [r41 _ (by decide),r37 _ (by decide),r33 _ (by decide),r30,r26 _ (by decide),r23 _ (by decide),v19];rfl
    · rw [H41.memory]
      apply start he w7 w15
      rw [H26.memory] at w30
      exact w30
  have a41 := guard he ha false ready (secondPath e a) (secondData e a) (fun ht => second he ha ht)
  have a37 := prepend ha H37 B37 (enc37 p).1 (enc37 p).2 e37 rfl rfl rfl (items := []) rfl a41
  have a33 := prepend ha H33 B33 (enc33 p).1 (enc33 p).2 e33 rfl rfl rfl (items := []) rfl a37
  have a30 := prepend ha H30 B30 (enc30 p).1 (enc30 p).2 e30 rfl rfl rfl (items := []) rfl a33
  have a26 := prepend ha H26 B26 (enc26 p).1 (enc26 p).2 e26 rfl rfl rfl acc26 a30
  have a23 := prepend ha H23 B23 (enc23 p).1 (enc23 p).2 e23 rfl rfl rfl (items := []) rfl a26
  have a19 := prepend ha H19 B19 (enc19 p).1 (enc19 p).2 e19 rfl rfl rfl acc19 a23
  have a15 := prepend ha H15 B15 (enc15 p).1 (enc15 p).2 e15 rfl rfl rfl acc15 a19
  have a7 := prepend ha H7 B7 (enc7 p).1 (enc7 p).2 e7 rfl rfl rfl acc7 a15
  have a0 := prepend ha H0 B0 (enc0 p).1 (enc0 p).2 e0 rfl rfl rfl acc0 a7
  exact a0
private abbrev contract := spec

private def Allowed (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (x.bytes = 8 ∧ Access a x.write x.address)

private theorem loopAllowed {e : Env} {m : Memory} {a : Args} (he : Entry m a) (side : Bool)
    {tail : List DataAccess} (ok : ∀ x ∈ tail, Allowed e a x) (z left : Nat)
    (le : z + 48*left = span a side) : ∀ x ∈ loopData a side tail z left, Allowed e a x := by
  induction left generalizing z with
  | zero => exact ok
  | succ j ih =>
    intro x hx
    simp only [loopData,rowData,List.mem_cons] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hx
    · exact .inr ⟨rfl,srcRead he side (z+0) (by omega)⟩
    · exact .inr ⟨rfl,dstWrite he side (z+0) (by omega)⟩
    · exact .inr ⟨rfl,srcRead he side (z+8) (by omega)⟩
    · exact .inr ⟨rfl,dstWrite he side (z+8) (by omega)⟩
    · exact .inr ⟨rfl,srcRead he side (z+16) (by omega)⟩
    · exact .inr ⟨rfl,dstWrite he side (z+16) (by omega)⟩
    · exact .inr ⟨rfl,srcRead he side (z+24) (by omega)⟩
    · exact .inr ⟨rfl,dstWrite he side (z+24) (by omega)⟩
    · exact .inr ⟨rfl,srcRead he side (z+32) (by omega)⟩
    · exact .inr ⟨rfl,dstWrite he side (z+32) (by omega)⟩
    · exact .inr ⟨rfl,srcRead he side (z+40) (by omega)⟩
    · exact .inr ⟨rfl,dstWrite he side (z+40) (by omega)⟩

    · exact ih (z+48) (by omega) x hx

private theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    ∀ x ∈ accesses e m a, Allowed e a x := by
  have t : ∀ x ∈ returnData e, Allowed e a x := fun _ hx => .inl (List.mem_singleton.mp hx)
  have h : ∀ x ∈ secondData e a, Allowed e a x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact .inr ⟨rfl,hdrRead he true⟩
    · exact loopAllowed he true t 0 a.second (by rw [Nat.zero_add];rfl) x hx
  intro x hx
  simp only [accesses,List.mem_cons] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|hx
  · exact .inr ⟨rfl,hdrWrite he 0 (by decide)⟩
  · exact .inr ⟨rfl,hdrWrite he 8 (by decide)⟩
  · exact .inr ⟨rfl,hdrRead he false⟩
  · exact .inr ⟨rfl,hdrRead he true⟩
  · exact .inr ⟨rfl,hdrWrite he 16 (by decide)⟩
  · exact loopAllowed he false h 0 a.first (by rw [Nat.zero_add];rfl) x hx

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e a.preset) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq

  rw [← hwrite]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have j8 := List.mem_range.mp hj
  rcases allowed e m a he x hraw with rfl|⟨bytes,ok⟩
  · have hstack := codeRetAddr e him j j8
    simp [hstack] at outside
  · exact ok j (by rw [← bytes];exact j8)

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn



private theorem pathSize (e : Env) (side : Bool) (tail : Log) (n : Nat) :
    (loopPath e side tail n).length = tail.length + 16*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loopPath]
    simp only [rowPath,List.length_cons,ih]
    omega

private theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  constructor
  · simp only [trace,guardPath,secondPath,pathSize,exitPath,List.length_nil,List.length_cons,stepBound,total]
    omega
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


  have same (side : Bool) (tail : Log) (j : Nat) :
      loopPath e₁ side tail j = loopPath e₂ side tail j := by
    induction j with
    | zero => rfl
    | succ i ih => rw [loopPath,loopPath,ih];simp only [rowPath,hp.1]
  simp only [trace,accesses,guardPath,secondPath,secondData,exitPath,returnData,
    same,hp.1,hp.2.2.2.2.2.1,and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.ConcatWithdrawals.ControlTrace machine controlExecution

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
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.minimal, 0x20038, 0x20038, 0x30000, 0, 0, 24, 24⟩
  let mem : Mem := { bytes := (0x20038,24) :: (0x20040,24) :: (mkCodeMem base (imageBytes .minimal)).bytes }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.prior)).set .rsi (addr args.extra)).set .rdx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals try apply ListEntry.mk
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes .minimal) base mem := by
    exact ⟨by decide, by decide⟩
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ent, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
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
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show length .minimal = 185 from rfl]; bv_omega
      · change ¬(Within 0x20038 24 p ∨ Within 0x20038 24 p)
        unfold Within
        omega
      · change ¬(Within 0x30000 24 p); unfold Within; omega
    · intro p hp
      change Within 0x30000 24 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show length .minimal = 185 from rfl]; bv_omega

end Lantern.X86_64.ConcatWithdrawals
