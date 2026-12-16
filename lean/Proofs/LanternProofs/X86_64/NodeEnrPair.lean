import LanternProofs.X86_64.lantern_base64url.Steps
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.NodeEnrPair
import LanternModels.X86_64.lantern_node_enr_pairImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeEnrPair

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeEnrPair Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_node_enr_pair.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 128*a.count+16



private def op0 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 128 }), 7⟩
private def op1 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 136), 7⟩
private def op2 : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some .rdx }), 3⟩
private def op3 : Instr := ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩
private def op4 : Instr := ⟨.jcc .e 65, 2⟩
private def op5 : Instr := ⟨.mov .d (.reg .rax) (.mem { base := some .rdi, disp := 4 }), 3⟩
private def op6 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r10), 3⟩
private def op7 : Instr := ⟨.jcc .ne 47, 2⟩
private def op8 : Instr := ⟨.mov .d (.reg .r9) (.mem { base := some .rdi }), 3⟩
private def op9 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rsi), 3⟩
private def op10 : Instr := ⟨.mov .q (.reg .r11) (.reg .r10), 3⟩
private def op11 : Instr := ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩
private def op12 : Instr := ⟨.jcc .e 18, 2⟩
private def op13 : Instr := ⟨.bin .sub .q (.reg .r11) (.imm 1), 4⟩
private def op14 : Instr := ⟨.movx .zero .d .b .rax (.mem { base := some .r9, index := some .r11 }), 5⟩
private def op15 : Instr := ⟨.bin .cmp .b (.mem { base := some .rdx, index := some .r11, disp := 8 }) (.reg .rax), 5⟩
private def op16 : Instr := ⟨.jcc .ne 17, 2⟩
private def op17 : Instr := ⟨.jmp (.rel (-23)), 2⟩
private def op18 : Instr := ⟨.mov .d (.reg .rax) (.mem { base := some .rdi, disp := 16 }), 3⟩
private def op19 : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩
private def op20 : Instr := ⟨.jcc .ne 16, 2⟩
private def op21 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 8 }), 4⟩
private def op22 : Instr := ⟨.jmp (.rel 12), 2⟩
private def op23 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 24), 4⟩
private def op24 : Instr := ⟨.bin .sub .q (.reg .r8) (.imm 1), 4⟩
private def op25 : Instr := ⟨.jmp (.rel (-70)), 2⟩
private def publish : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, op0, [0x4c, 0x8b, 0x87, 0x80, 0x00, 0x00, 0x00]),
   (7, op1, [0x48, 0x81, 0xc7, 0x88, 0x00, 0x00, 0x00]),
   (14, op2, [0x4c, 0x8b, 0x12]),
   (17, op3, [0x4d, 0x85, 0xc0]),
   (20, op4, [0x74, 0x41]),
   (22, op5, [0x8b, 0x47, 0x04]),
   (25, op6, [0x4c, 0x39, 0xd0]),
   (28, op7, [0x75, 0x2f]),
   (30, op8, [0x44, 0x8b, 0x0f]),
   (33, op9, [0x49, 0x01, 0xf1]),
   (36, op10, [0x4d, 0x89, 0xd3]),
   (39, op11, [0x4d, 0x85, 0xdb]),
   (42, op12, [0x74, 0x12]),
   (44, op13, [0x49, 0x83, 0xeb, 0x01]),
   (48, op14, [0x43, 0x0f, 0xb6, 0x04, 0x19]),
   (53, op15, [0x42, 0x38, 0x44, 0x1a, 0x08]),
   (58, op16, [0x75, 0x11]),
   (60, op17, [0xeb, 0xe9]),
   (62, op18, [0x8b, 0x47, 0x10]),
   (65, op19, [0x48, 0x83, 0xf8, 0x01]),
   (69, op20, [0x75, 0x10]),
   (71, op21, [0x48, 0x8b, 0x47, 0x08]),
   (75, op22, [0xeb, 0x0c]),
   (77, op23, [0x48, 0x83, 0xc7, 0x18]),
   (81, op24, [0x49, 0x83, 0xe8, 0x01]),
   (85, op25, [0xeb, 0xba]),
   (87, zeroStatus, [0x31, 0xc0]),
   (89, publish, [0x48, 0x89, 0x01]),
   (92, zeroStatus, [0x31, 0xc0]),
   (94, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 95 := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes) (instrAt) e.base
  loaded : e.loaded = bytesLoaded (imageBytes) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) (contract.readable m a) (contract.writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

structure At (e : Env) (s : Cpu) (off : Nat) (mem : Mem) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + addr off
  memory : s.mem = mem
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .r10 → g ≠ .rdi → g ≠ .r8 → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .r10 → g ≠ .rdi → g ≠ .r8 → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hx hd he8 hr11 => (regs g hg hc hx hd he8 hr11).trans (h.regs g hg hc hx hd he8 hr11),
    direction.trans h.direction, fp.trans h.fp⟩

private theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step zeroStatus s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, zeroStatus, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

private theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step returnInstr s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, returnInstr, Lantern.Proofs.X86_64.lantern_app_fork.i36,
    Op.lockIllegal, Cpu.readMem, hlive, hcan, floatingState]
  constructor <;> rfl

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e) (hl : bytesLoaded (imageBytes) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt) off = some i)
    (fits : off + i.len ≤ (imageBytes).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes) (instrAt) e.base s off i hl pc hi fits (by have := bodySize; omega)

private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step publish s =
      (s.writeMem .q (s.regs.get .rcx) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, publish, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one, getReg_q]

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)
private def output (e : Env) (a : Args) (v : Nat) :=
  e.cpu.mem.writeSize .q (addr a.out) (addr v)

private def Runs (e : Env) (a : Args) (s : Cpu) (v : Nat) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = Status.OK ∧
    machine.returned e f ∧ f.mem = output e a v ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded imageBytes e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem unchanged {e : Env} {a : Args} {m : Memory} (he : Entry m a) {v : Nat}
    (q : Val) (hq : ¬Within a.out 8 q) : (output e a v).read q = e.cpu.mem.read q :=
  writeSize_q_unchanged _ _ _ he.outFits q hq

private theorem afterStore {e : Env} {a : Args} {m : Memory} (he : Entry m a)
    (ha : admitted e m a) (v : Nat) : bytesLoaded imageBytes e.base (output e a v) := by
  have hcode : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < imageBytes.size := j.isLt; have := bodySize; omega)]
    exact j.isLt
  rw [unchanged he _ (fun hw => ha.2.dataApart _ hw inCode)]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded imageBytes e.base s.mem)
    {op : Instr} (found : instrAt i = some op)
    (fits : i + op.len ≤ 95) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Nat} {rest : Log} {remaining : List DataAccess}
    (tail : Runs e a t n rest remaining) :
    Runs e a s n ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,abi,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,abi,frame,?_,?_,?_⟩
  · rw [← h.pc]
    refine .step h.live (encodedFetch ha.1 bytes h.pc found (by rw [bodySize]; exact fits)) ?_
    rw [← ht]; exact walk
  · simp only [closes, nr,nc, Bool.false_eq_true,ite_false,closed]
  · rw [obs]
    change accessOf op s ++ accessList _ = _
    rw [acc,data]
  · rw [obs]
    simp only [calls,List.filterMap_cons,nm]
    exact callsTail
  · intro x hx; rw [obs,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact h.sp
    · exact sp _ hx


private theorem done {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (v i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 95)
    (s : Cpu) (p : At e s i (output e a v)) (zero : s.regs.get .rax = 0) :
    Runs e a s v [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    exact unchanged he _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw)
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r9 ∧ g ≠ .r10 ∧ g ≠ .rdi ∧ g ≠ .r8 ∧ g ≠ .r11 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2)
  have post : (f.regs.get .rax).toNat = Status.OK :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,post,⟨preserved,(returnFP p.live can).trans p.fp⟩,mf.trans p.memory,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ afterStore he ha v) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem setFlag {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    (i v : Nat) (s b : Cpu) (p : At e s i e.cpu.mem) (hb : b = step publish s)
    (val : s.regs.get .rax = addr v) :
    At e b (i+3) (output e a v) ∧ accessOf publish s = [⟨true,addr a.out,8⟩] := by
  have outArg : s.regs.get .rcx = addr a.out :=
    (p.regs .rcx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 3 (by simp [argsList]))
  rw [hb,storeStep p.live]
  refine ⟨⟨p.live,?_,?_,p.regs,p.direction,p.fp⟩,?_⟩
  · change s.rip + addr 3 = _
    rw [p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · change s.mem.writeSize .q _ _ = _
    rw [p.memory,outArg,val]; rfl
  · simp [accessOf,dataAccesses,operandAccess,publish,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,outArg]

private theorem zeroed {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = 0 := by
  obtain ⟨l,m,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  rw [hb]
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ _ _ => g x hx) df (zeroFP h.live),v⟩


private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]


private def endLog (e : Env) : Log :=
  [(e.base+89,publish),(e.base+92,zeroStatus),(e.base+94,returnInstr)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 89 e.cpu.mem)
    (v : Nat) (val : b.regs.get .rax = addr v) :
    Runs e a b v (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step publish b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 89 v b c B hc val
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha v 94 rfl (by decide) d D z
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear


private theorem shortRead {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s : Cpu} {i : Nat} (h : At e s i e.cpu.mem) (v : Val) (p : Nat) (fit : Fits p 4) :
    Value.writeView .d v (s.mem.readSize .d (addr p)) = addr (u32At m p) := by
  have ptr := readN_toNat_eq_readLE e.cpu.mem m p 4 ha.2.memory fit (by decide)
  have lt := Lantern.Proofs.X86_64.Helpers.Mem.readLE_lt m p 4
  rw [h.memory]
  apply BitVec.eq_of_toNat_eq
  simp only [Value.writeView,Value.trunc,BitVec.toNat_and]
  change (e.cpu.mem.readN (addr p) 4).toNat &&& (2^32-1) = (addr (readLE m p 4)).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod,ptr,BitVec.toNat_ofNat]
  omega


private theorem step0 {s : Cpu} (h : s.ms = none) :
    X86.step op0 s =
      (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + 128))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem step2 {s : Cpu} (h : s.ms = none) :
    X86.step op2 s =
      (s.setReg .q .r10 (s.mem.readSize .q (s.regs.get .rdx))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op2,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem step5 {s : Cpu} (h : s.ms = none) :
    X86.step op5 s =
      (s.setReg .d .rax (s.mem.readSize .d (s.regs.get .rdi + 4))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op5,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem step8 {s : Cpu} (h : s.ms = none) :
    X86.step op8 s =
      (s.setReg .d .r9 (s.mem.readSize .d (s.regs.get .rdi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem step18 {s : Cpu} (h : s.ms = none) :
    X86.step op18 s =
      (s.setReg .d .rax (s.mem.readSize .d (s.regs.get .rdi + 16))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op18,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem step21 {s : Cpu} (h : s.ms = none) :
    X86.step op21 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op21,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem step1 {s : Cpu} (h : s.ms = none) :
    X86.step op1 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) 136 s.flags)).setReg .q .rdi (s.regs.get .rdi + 136)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op1,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem step9 {s : Cpu} (h : s.ms = none) :
    X86.step op9 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rsi) s.flags)).setReg .q .r9 (s.regs.get .r9 + (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op9,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem step13 {s : Cpu} (h : s.ms = none) :
    X86.step op13 s =
      ((s.setFlags (Flags.sub .q (s.regs.get .r11) 1 s.flags)).setReg .q .r11 (s.regs.get .r11 - 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op13,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem step23 {s : Cpu} (h : s.ms = none) :
    X86.step op23 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) 24 s.flags)).setReg .q .rdi (s.regs.get .rdi + 24)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op23,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem step24 {s : Cpu} (h : s.ms = none) :
    X86.step op24 s =
      ((s.setFlags (Flags.sub .q (s.regs.get .r8) 1 s.flags)).setReg .q .r8 (s.regs.get .r8 - 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op24,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem step3 {s : Cpu} (h : s.ms = none) :
    X86.step op3 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r8) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem step11 {s : Cpu} (h : s.ms = none) :
    X86.step op11 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r11) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem step6 {s : Cpu} (h : s.ms = none) :
    X86.step op6 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r10) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op6,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem step19 {s : Cpu} (h : s.ms = none) :
    X86.step op19 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax) 1 s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op19,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem step10 {s : Cpu} (h : s.ms = none) :
    X86.step op10 s =
      (s.setReg .q .r11 (s.regs.get .r10)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op10,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]
private theorem step14 {s : Cpu} (h : s.ms = none) :
    X86.step op14 s =
      (s.setReg .q .rax ((s.mem.read (s.regs.get .r9 + s.regs.get .r11)).setWidth 64)).setRip (s.rip + 5) := by
  have h' := Lantern.Proofs.X86_64.lantern_base64url.step_movzx_d_b s h .rax { base := some .r9, index := some .r11 } 5 rfl
  rw [op14,h']
  simp [Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,Cpu.setReg,Cpu.setRip,Value.writeView_q]


private theorem step15 {s : Cpu} (h : s.ms = none) :
    X86.step op15 s =
      (s.setFlags (Flags.sub .b (s.mem.readSize .b (s.regs.get .rdx + s.regs.get .r11 + 8)) (s.getReg .b .rax) s.flags)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op15,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem byteEq (x y : BitVec 8) (f : Flags) :
    (Flags.sub .b (x.setWidth 64) (y.setWidth 64) f).zf = decide (x = y) := by
  unfold Flags.sub Flags.fromResult Flags.subResult Value.isZero Value.trunc Size.mask
  dsimp only
  by_cases h : x = y
  · subst x;simp
  · have ne : ((x.setWidth 64 - y.setWidth 64) &&& 255#64) &&& 255#64 ≠ 0#64 := by
      intro eq
      apply h
      apply BitVec.eq_of_toNat_eq
      have hx : x.toNat < 256 := x.isLt
      have hy : y.toNat < 256 := y.isLt
      have u := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_and,BitVec.toNat_sub,BitVec.toNat_setWidth,BitVec.toNat_ofNat] at u
      rw [show (255 % 2 ^ 64 : Nat) = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod] at u
      omega
    simp [ne,h]

private theorem lowByte (s : Cpu) (b : BitVec 8) (h : s.regs.get .rax = b.setWidth 64) :
    s.getReg .b .rax = b.setWidth 64 := by
  change Value.trunc .b (s.regs.get .rax) = _
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [Value.trunc,BitVec.toNat_and,BitVec.toNat_setWidth]
  rw [show Size.b.mask.toNat = 2^8 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  have : b.toNat < 256 := b.isLt
  omega

variable {e : Env} {a : Args} {m : Memory}

private theorem eqAddr (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

private theorem rowFit (he : Entry m a) {i : Nat} (hi : i < a.count)
    {p n : Nat} (_lo : row a i ≤ p) (endp : p+n ≤ row a i+24) : Fits p n := by
  have := he.pairBound
  have := he.enrFit
  unfold Fits at *
  unfold row at *
  omega

private def failLog (e : Env) : Log := (e.base+87,zeroStatus)::endLog e

private def found (e : Env) (m : Memory) (a : Args) (i : Nat) : Log :=
  (e.base+62,op18)::(e.base+65,op19)::(e.base+69,op20)::
  (if kind m a i = 1 then (e.base+71,op21)::(e.base+75,op22)::endLog e else failLog e)

private def foundData (e : Env) (m : Memory) (a : Args) (i : Nat) : List DataAccess :=
  ⟨false,addr (row a i+16),4⟩ ::
  (if kind m a i = 1 then ⟨false,addr (row a i+8),8⟩::exitData e a else exitData e a)

private def checkLog (e : Env) (m : Memory) (a : Args) (i : Nat) (next : Log) : Nat → Log
  | 0 => (e.base+39,op11)::(e.base+42,op12)::found e m a i
  | j+1 =>
    (e.base+39,op11)::(e.base+42,op12)::(e.base+44,op13)::(e.base+48,op14)::
    (e.base+53,op15)::(e.base+58,op16)::
      (if hit m a i j then (e.base+60,op17)::checkLog e m a i next j else next)

private def checkData (e : Env) (m : Memory) (a : Args) (i : Nat)
    (next : List DataAccess) : Nat → List DataAccess
  | 0 => foundData e m a i
  | j+1 =>
    ⟨false,addr (keyPtr m a i+j),1⟩::⟨false,addr (a.query+8+j),1⟩::
      (if hit m a i j then checkData e m a i next j else next)

private def advance (e : Env) (l : Log) :=
  (e.base+77,op23)::(e.base+81,op24)::(e.base+85,op25)::l

private def path (e : Env) (m : Memory) (a : Args) (i : Nat) : Nat → Log
  | 0 => (e.base+17,op3)::(e.base+20,op4)::failLog e
  | n+1 => (e.base+17,op3)::(e.base+20,op4)::(e.base+22,op5)::(e.base+25,op6)::(e.base+28,op7)::
    (if keyLen m a i = a.len then (e.base+30,op8)::(e.base+33,op9)::(e.base+36,op10)::
      checkLog e m a i (advance e (path e m a (i+1) n)) a.len else advance e (path e m a (i+1) n))

private def items (e : Env) (m : Memory) (a : Args) (i : Nat) : Nat → List DataAccess
  | 0 => exitData e a
  | n+1 => ⟨false,addr (row a i+4),4⟩::
    (if keyLen m a i = a.len then ⟨false,addr (row a i),4⟩::
      checkData e m a i (items e m a (i+1) n) a.len else items e m a (i+1) n)

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+0,op0)::(e.base+7,op1)::(e.base+14,op2)::path e m a 0 a.count

def accesses (e : Env) (m : Memory) (a : Args) :=
  ⟨false,addr (a.enr+128),8⟩::⟨false,addr a.query,8⟩::items e m a 0 a.count

private structure Row (e : Env) (a : Args) (i n : Nat) (s : Cpu) (pc : Nat) : Prop where
  atPC : At e s pc e.cpu.mem
  ptr : s.regs.get .rdi = addr (row a i)
  left : s.regs.get .r8 = addr n
  len : s.regs.get .r10 = addr a.len

private theorem miss (he : Entry m a) (ha : admitted e m a) (s : Cpu) (h : At e s 87 e.cpu.mem) :
    Runs e a s 0 (failLog e) (exitData e a) := by
  obtain ⟨t,w⟩ : ∃ t, t = step zeroStatus s := ⟨_,rfl⟩
  obtain ⟨ht,z⟩ := zeroed h w
  exact prepend ha h (loaded ha h) rfl (by decide) w rfl rfl rfl (items := []) rfl
    (finish he ha t ht 0 z)

private theorem resultRow (he : Entry m a) (ha : admitted e m a) {i : Nat} (hi : i < a.count)
    (s21 : Cpu) (h21 : At e s21 71 e.cpu.mem) (hp : s21.regs.get .rdi = addr (row a i)) :
    Runs e a s21 (descriptor m a i) ((e.base+71,op21)::(e.base+75,op22)::endLog e)
      (⟨false,addr (row a i+8),8⟩::exitData e a) := by
  obtain ⟨s22,w21⟩ : ∃ t, t = step op21 s21 := ⟨_,rfl⟩
  have h22 : At e s22 75 e.cpu.mem := by
    rw [w21,step21 h21.live]
    refine h21.same (len := 4) h21.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  have loc21 : s21.regs.get .rdi + 8 = addr (row a i+8) := by
    rw [hp];exact (BitVec.ofNat_add ..).symm
  have obs21 : accessOf op21 s21 = [⟨false,addr (row a i+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op21,Ea.addr,Ea.offset]
    exact loc21
  have val21 : s22.regs.get .rax = addr (descriptor m a i) := by
    rw [w21,step21 h21.live]
    change s21.mem.readSize .q (s21.regs.get .rdi + 8) = _
    rw [loc21,h21.memory]
    exact readSize_q_eq_ofNat_u64At _ m (row a i+8) ha.2.memory (rowFit he hi (by omega) (by omega))
  obtain ⟨s23,w22⟩ : ∃ t, t = step op22 s22 := ⟨_,rfl⟩
  have jump : s22.rip + addr 2 + (12) = e.base + addr 89 := by
    rw [h22.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s22.rip + addr 2 + (12)) = true := by
    rw [jump]
    exact ((loaded ha h22).2 ⟨89,by rw [bodySize];decide⟩).1
  have jmp : At e s23 89 e.cpu.mem ∧ s23.regs = s22.regs := by
    rw [w22,op22,step_jmp_rel (12) h22.live canon]
    refine ⟨⟨h22.live,jump,h22.memory,h22.regs,h22.direction,?_⟩,rfl⟩
    rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h22.fp

  have rest := finish he ha s23 jmp.1 (descriptor m a i) (by rw [jmp.2,val21])
  have tail22 := prepend ha h22 (loaded ha h22) rfl (by decide) w22 rfl rfl rfl (items := []) rfl rest
  have tail21 := prepend ha h21 (loaded ha h21) rfl (by decide) w21 rfl rfl rfl obs21 tail22
  exact tail21


private theorem selectRow (he : Entry m a) (ha : admitted e m a) {i : Nat} (hi : i < a.count)
    (s18 : Cpu) (h18 : At e s18 62 e.cpu.mem) (hp : s18.regs.get .rdi = addr (row a i)) :
    Runs e a s18 (if kind m a i = 1 then descriptor m a i else 0)
      (found e m a i) (foundData e m a i) := by
  obtain ⟨s19,w18⟩ : ∃ t, t = step op18 s18 := ⟨_,rfl⟩
  have h19 : At e s19 65 e.cpu.mem := by
    rw [w18,step18 h18.live]
    refine h18.same (len := 3) h18.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  have loc18 : s18.regs.get .rdi + 16 = addr (row a i+16) := by
    rw [hp];exact (BitVec.ofNat_add ..).symm
  have obs18 : accessOf op18 s18 = [⟨false,addr (row a i+16),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op18,Ea.addr,Ea.offset]
    exact loc18
  have val18 : s19.regs.get .rax = addr (kind m a i) := by
    rw [w18,step18 h18.live]
    change Value.writeView .d (s18.regs.get .rax) (s18.mem.readSize .d (s18.regs.get .rdi + 16)) = _
    rw [loc18]
    exact shortRead ha h18 _ (row a i+16) (rowFit he hi (by omega) (by omega))
  obtain ⟨s20,w19⟩ : ∃ t, t = step op19 s19 := ⟨_,rfl⟩
  have h20 : At e s20 69 e.cpu.mem := by
    rw [w19,step19 h19.live]
    refine h19.same (len := 4) h19.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  have flag : Cc.ne.eval s20.flags = decide (¬kind m a i = 1) := by
    rw [w19,step19 h19.live,val18]
    change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    rw [cc_eq,decide_not]
    exact congrArg Bool.not (decide_eq_decide.mpr (eqAddr _ 1 (u32Bound _ _) (by decide)))
  obtain ⟨s21,w20⟩ : ∃ t, t = step op20 s20 := ⟨_,rfl⟩
  have fall : s20.rip + addr 2 = e.base + addr 71 := by rw [h20.pc,BitVec.add_assoc];rfl
  have jump : s20.rip + addr 2 + 16 = e.base + addr 87 := by rw [fall,BitVec.add_assoc];rfl
  have canon : canonical (s20.rip + addr 2 + 16) = true := by
    rw [jump]
    exact ((loaded ha h20).2 ⟨87,by rw [bodySize];decide⟩).1
  have eq : s21 = {s20 with rip := if ¬kind m a i = 1 then e.base+addr 87 else e.base+addr 71} := by
    rw [w20,op20,step_jcc .ne _ h20.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have ht : At e s21 (if ¬kind m a i = 1 then 87 else 71) e.cpu.mem := by
    rw [eq]
    refine ⟨h20.live,?_,h20.memory,h20.regs,h20.direction,h20.fp⟩
    split <;> rfl
  have rg : s21.regs = s20.regs := by rw [eq]

  unfold found foundData
  by_cases ok : kind m a i = 1
  · simp only [ok,not_true_eq_false,ite_true,ite_false] at ht ⊢
    have rest := resultRow he ha hi s21 ht (by rw [rg,w19,step19 h19.live,w18,step18 h18.live];exact hp)
    have tail20 := prepend ha h20 (loaded ha h20) rfl (by decide) w20 rfl rfl rfl (items := []) rfl rest
    have tail19 := prepend ha h19 (loaded ha h19) rfl (by decide) w19 rfl rfl rfl (items := []) rfl tail20
    have tail18 := prepend ha h18 (loaded ha h18) rfl (by decide) w18 rfl rfl rfl obs18 tail19
    exact tail18

  · simp only [ok,not_false_eq_true,ite_true,ite_false] at ht ⊢
    have rest := miss he ha s21 ht
    have tail20 := prepend ha h20 (loaded ha h20) rfl (by decide) w20 rfl rfl rfl (items := []) rfl rest
    have tail19 := prepend ha h19 (loaded ha h19) rfl (by decide) w19 rfl rfl rfl (items := []) rfl tail20
    have tail18 := prepend ha h18 (loaded ha h18) rfl (by decide) w18 rfl rfl rfl obs18 tail19
    exact tail18


private def NextRow (e : Env) (m : Memory) (a : Args) (i n : Nat) :=
  ∀ t, Row e a i (n+1) t 77 → Runs e a t (search m a (i+1) n)
    (advance e (path e m a (i+1) n)) (items e m a (i+1) n)

private theorem advanceRow (ha : admitted e m a) {i n : Nat}
    (next : ∀ t, Row e a (i+1) n t 17 → Runs e a t (search m a (i+1) n)
      (path e m a (i+1) n) (items e m a (i+1) n)) :
    NextRow e m a i n := by
  intro s23 h
  have h23 := h.atPC
  obtain ⟨s24,w23⟩ : ∃ t, t = step op23 s23 := ⟨_,rfl⟩
  have h24 : At e s24 81 e.cpu.mem := by
    rw [w23,step23 h23.live]
    refine h23.same (len := 4) h23.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  obtain ⟨s25,w24⟩ : ∃ t, t = step op24 s24 := ⟨_,rfl⟩
  have h25 : At e s25 85 e.cpu.mem := by
    rw [w24,step24 h24.live]
    refine h24.same (len := 4) h24.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  obtain ⟨s26,w25⟩ : ∃ t, t = step op25 s25 := ⟨_,rfl⟩
  have jump : s25.rip + addr 2 + (-70) = e.base + addr 17 := by
    rw [h25.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s25.rip + addr 2 + (-70)) = true := by
    rw [jump]
    exact ((loaded ha h25).2 ⟨17,by rw [bodySize];decide⟩).1
  have jmp : At e s26 17 e.cpu.mem ∧ s26.regs = s25.regs := by
    rw [w25,op25,step_jmp_rel (-70) h25.live canon]
    refine ⟨⟨h25.live,jump,h25.memory,h25.regs,h25.direction,?_⟩,rfl⟩
    rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h25.fp

  have row' : Row e a (i+1) n s26 17 := by
    refine ⟨jmp.1,?_,?_,?_⟩
    · rw [jmp.2,w24,step24 h24.live,w23,step23 h23.live]
      change s23.regs.get .rdi + 24 = _
      rw [h.ptr]
      exact (BitVec.ofNat_add (n := 64) (row a i) 24).symm
    · rw [jmp.2,w24,step24 h24.live,w23,step23 h23.live]
      change s23.regs.get .r8 - 1 = _
      rw [h.left];unfold addr;rw [BitVec.ofNat_add];bv_omega
    · rw [jmp.2,w24,step24 h24.live,w23,step23 h23.live]
      exact h.len
  have rest := next s26 row'
  have tail25 := prepend ha h25 (loaded ha h25) rfl (by decide) w25 rfl rfl rfl (items := []) rfl rest
  have tail24 := prepend ha h24 (loaded ha h24) rfl (by decide) w24 rfl rfl rfl (items := []) rfl tail25
  have tail23 := prepend ha h23 (loaded ha h23) rfl (by decide) w23 rfl rfl rfl (items := []) rfl tail24
  exact tail23


private def choice (m : Memory) (a : Args) (i n j : Nat) :=
  if matchesAt m a i j then (if kind m a i = 1 then descriptor m a i else 0)
  else search m a (i+1) n

private def Bytes (e : Env) (m : Memory) (a : Args) (i n j : Nat) :=
  ∀ t, Row e a i (n+1) t 39 → t.regs.get .r9 = addr (keyPtr m a i) → t.regs.get .r11 = addr j →
    Runs e a t (choice m a i n j)
      (checkLog e m a i (advance e (path e m a (i+1) n)) j)
      (checkData e m a i (items e m a (i+1) n) j)

private theorem repeatStep (ha : admitted e m a) {i n j : Nat}
    (again : Bytes e m a i n j)
    (s17 : Cpu) (h : Row e a i (n+1) s17 60)
    (ptr : s17.regs.get .r9 = addr (keyPtr m a i)) (rem : s17.regs.get .r11 = addr j) :
    Runs e a s17 (choice m a i n j)
      ((e.base+60,op17)::checkLog e m a i (advance e (path e m a (i+1) n)) j)
      (checkData e m a i (items e m a (i+1) n) j) := by
  have h17 := h.atPC
  obtain ⟨s18,w17⟩ : ∃ t, t = step op17 s17 := ⟨_,rfl⟩
  have jump : s17.rip + addr 2 + (-23) = e.base + addr 39 := by
    rw [h17.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have canon : canonical (s17.rip + addr 2 + (-23)) = true := by
    rw [jump]
    exact ((loaded ha h17).2 ⟨39,by rw [bodySize];decide⟩).1
  have jmp : At e s18 39 e.cpu.mem ∧ s18.regs = s17.regs := by
    rw [w17,op17,step_jmp_rel (-23) h17.live canon]
    refine ⟨⟨h17.live,jump,h17.memory,h17.regs,h17.direction,?_⟩,rfl⟩
    rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h17.fp

  have row' : Row e a i (n+1) s18 39 :=
    ⟨jmp.1,by rw [jmp.2,h.ptr],by rw [jmp.2,h.left],by rw [jmp.2,h.len]⟩
  have rest := again s18 row' (by rw [jmp.2,ptr]) (by rw [jmp.2,rem])
  have tail17 := prepend ha h17 (loaded ha h17) rfl (by decide) w17 rfl rfl rfl (items := []) rfl rest
  exact tail17


private theorem compareStep (ha : admitted e m a) {i n j : Nat}
    (next : NextRow e m a i n) (again : Bytes e m a i n j)
    (s13 : Cpu) (h : Row e a i (n+1) s13 44)
    (ptr : s13.regs.get .r9 = addr (keyPtr m a i)) (rem : s13.regs.get .r11 = addr (j+1)) :
    Runs e a s13 (choice m a i n (j+1))
      ((e.base+44,op13)::(e.base+48,op14)::(e.base+53,op15)::(e.base+58,op16)::
        (if hit m a i j then (e.base+60,op17)::checkLog e m a i (advance e (path e m a (i+1) n)) j
         else advance e (path e m a (i+1) n)))
      (⟨false,addr (keyPtr m a i+j),1⟩::⟨false,addr (a.query+8+j),1⟩::
        (if hit m a i j then checkData e m a i (items e m a (i+1) n) j
         else items e m a (i+1) n)) := by
  have h13 := h.atPC
  obtain ⟨s14,w13⟩ : ∃ t, t = step op13 s13 := ⟨_,rfl⟩
  have h14 : At e s14 48 e.cpu.mem := by
    rw [w13,step13 h13.live]
    refine h13.same (len := 4) h13.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  obtain ⟨s15,w14⟩ : ∃ t, t = step op14 s14 := ⟨_,rfl⟩
  have h15 : At e s15 53 e.cpu.mem := by
    rw [w14,step14 h14.live]
    refine h14.same (len := 5) h14.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  obtain ⟨s16,w15⟩ : ∃ t, t = step op15 s15 := ⟨_,rfl⟩
  have h16 : At e s16 58 e.cpu.mem := by
    rw [w15,step15 h15.live]
    refine h15.same (len := 5) h15.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction

  have left : s14.regs.get .r11 = addr j := by
    rw [w13,step13 h13.live]
    change s13.regs.get .r11 - 1 = _
    rw [rem];unfold addr;rw [BitVec.ofNat_add];bv_omega
  have loc14 : s14.regs.get .r9 + s14.regs.get .r11 = addr (keyPtr m a i+j) := by
    have p : s14.regs.get .r9 = addr (keyPtr m a i) := by rw [w13,step13 h13.live];exact ptr
    rw [left,p,← BitVec.ofNat_add]
  have loc15 : s15.regs.get .rdx + s15.regs.get .r11 + 8 = addr (a.query+8+j) := by
    have p : s15.regs.get .rdx = addr a.query :=
      (h15.regs .rdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (ha.2.argValues 2 (by simp [argsList]))
    have q : s15.regs.get .r11 = addr j := by rw [w14,step14 h14.live];exact left
    rw [p,q,← BitVec.ofNat_add,show a.query+8+j = a.query+j+8 by omega]
    exact (BitVec.ofNat_add ..).symm
  have obs14 : accessOf op14 s14 = [⟨false,addr (keyPtr m a i+j),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op14,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl]
    exact loc14
  have obs15 : accessOf op15 s15 = [⟨false,addr (a.query+8+j),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op15,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl]
    exact loc15
  have val14 : s15.regs.get .rax = (m (addr (keyPtr m a i+j))).setWidth 64 := by
    rw [w14,step14 h14.live]
    change (s14.mem.read (s14.regs.get .r9+s14.regs.get .r11)).setWidth 64 = _
    rw [loc14,h14.memory,ha.2.memory]
  have flag : Cc.ne.eval s16.flags = decide (¬hit m a i j) := by
    rw [w15,step15 h15.live,loc15,lowByte _ _ val14]
    have hread : s15.mem.readSize .b (addr (a.query+8+j)) = (m (addr (a.query+8+j))).setWidth 64 := by
      simp [Mem.readSize,Mem.readN,h15.memory,ha.2.memory]
    rw [hread,Cpu.setRip_flags,Cpu.setFlags_flags]
    change (! (Flags.sub .b _ _ _).zf) = _
    rw [byteEq,decide_not]
    simp only [hit,eq_comm]
  obtain ⟨s17,w16⟩ : ∃ t, t = step op16 s16 := ⟨_,rfl⟩
  have fall : s16.rip + addr 2 = e.base + addr 60 := by rw [h16.pc,BitVec.add_assoc];rfl
  have jump : s16.rip + addr 2 + 17 = e.base + addr 77 := by rw [fall,BitVec.add_assoc];rfl
  have canon : canonical (s16.rip + addr 2 + 17) = true := by
    rw [jump]
    exact ((loaded ha h16).2 ⟨77,by rw [bodySize];decide⟩).1
  have eq : s17 = {s16 with rip := if ¬hit m a i j then e.base+addr 77 else e.base+addr 60} := by
    rw [w16,op16,step_jcc .ne _ h16.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have ht : At e s17 (if ¬hit m a i j then 77 else 60) e.cpu.mem := by
    rw [eq]
    refine ⟨h16.live,?_,h16.memory,h16.regs,h16.direction,h16.fp⟩
    split <;> rfl
  have rg : s17.regs = s16.regs := by rw [eq]

  have row' : Row e a i (n+1) s17 (if ¬hit m a i j then 77 else 60) := by
    refine ⟨ht,?_,?_,?_⟩ <;> rw [rg,w15,step15 h15.live,w14,step14 h14.live,w13,step13 h13.live]
    · exact h.ptr
    · exact h.left
    · exact h.len
  by_cases ok : hit m a i j
  · simp only [ok,not_true_eq_false,ite_false] at row'
    have rest := repeatStep ha again s17 row'
      (by rw [rg,w15,step15 h15.live,w14,step14 h14.live,w13,step13 h13.live];exact ptr)
      (by rw [rg,w15,step15 h15.live,w14,step14 h14.live];exact left)
    simp only [choice,matchesAt,ok,ite_true] at rest ⊢
    have tail16 := prepend ha h16 (loaded ha h16) rfl (by decide) w16 rfl rfl rfl (items := []) rfl rest
    have tail15 := prepend ha h15 (loaded ha h15) rfl (by decide) w15 rfl rfl rfl obs15 tail16
    have tail14 := prepend ha h14 (loaded ha h14) rfl (by decide) w14 rfl rfl rfl obs14 tail15
    have tail13 := prepend ha h13 (loaded ha h13) rfl (by decide) w13 rfl rfl rfl (items := []) rfl tail14
    exact tail13

  · simp only [ok,not_false_eq_true,ite_true] at row'
    have rest := next s17 row'
    simp only [choice,matchesAt,ok,ite_false,Bool.false_eq_true]
    have tail16 := prepend ha h16 (loaded ha h16) rfl (by decide) w16 rfl rfl rfl (items := []) rfl rest
    have tail15 := prepend ha h15 (loaded ha h15) rfl (by decide) w15 rfl rfl rfl obs15 tail16
    have tail14 := prepend ha h14 (loaded ha h14) rfl (by decide) w14 rfl rfl rfl obs14 tail15
    have tail13 := prepend ha h13 (loaded ha h13) rfl (by decide) w13 rfl rfl rfl (items := []) rfl tail14
    exact tail13


private theorem compareKey (he : Entry m a) (ha : admitted e m a) {i n : Nat}
    (hi : i < a.count) (next : NextRow e m a i n)
    (j : Nat) (hj : j ≤ a.len) : Bytes e m a i n j := by
  have lt : j < 2^64 := by have := he.shortKey;omega
  induction j <;> intro s11 h ptr rem <;> have h11 := h.atPC
  · obtain ⟨s12,w11⟩ : ∃ t, t = step op11 s11 := ⟨_,rfl⟩
    have h12 : At e s12 42 e.cpu.mem := by
      rw [w11,step11 h11.live]
      refine h11.same (len := 3) h11.live rfl rfl ?_ rfl rfl
      intro g v1 v2 v3 v4 v5 v6
      cases g <;> first | rfl | contradiction
    have flag : Cc.e.eval s12.flags = decide (0 = 0) := by
      rw [w11,step11 h11.live,rem]
      change Cc.e.eval (Flags.logic .q _ _ _) = _
      simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,← BitVec.toNat_inj,addr,Nat.mod_eq_of_lt lt]
    obtain ⟨s13,w12⟩ : ∃ t, t = step op12 s12 := ⟨_,rfl⟩
    have fall : s12.rip + addr 2 = e.base + addr 44 := by rw [h12.pc,BitVec.add_assoc];rfl
    have jump : s12.rip + addr 2 + 18 = e.base + addr 62 := by rw [fall,BitVec.add_assoc];rfl
    have canon : canonical (s12.rip + addr 2 + 18) = true := by
      rw [jump]
      exact ((loaded ha h12).2 ⟨62,by rw [bodySize];decide⟩).1
    have eq : s13 = {s12 with rip := if 0 = 0 then e.base+addr 62 else e.base+addr 44} := by
      rw [w12,op12,step_jcc .e _ h12.live (fun _ => canon)]
      simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
      rw [jump,fall]
    have ht : At e s13 (if 0 = 0 then 62 else 44) e.cpu.mem := by
      rw [eq]
      refine ⟨h12.live,?_,h12.memory,h12.regs,h12.direction,h12.fp⟩
      split <;> rfl
    have rg : s13.regs = s12.regs := by rw [eq]
    simp only [ite_true] at ht
    have rest := selectRow he ha hi s13 ht (by rw [rg,w11,step11 h11.live];exact h.ptr)
    have tail12 := prepend ha h12 (loaded ha h12) rfl (by decide) w12 rfl rfl rfl (items := []) rfl rest
    have tail11 := prepend ha h11 (loaded ha h11) rfl (by decide) w11 rfl rfl rfl (items := []) rfl tail12
    exact tail11

  · rename_i j ih
    obtain ⟨s12,w11⟩ : ∃ t, t = step op11 s11 := ⟨_,rfl⟩
    have h12 : At e s12 42 e.cpu.mem := by
      rw [w11,step11 h11.live]
      refine h11.same (len := 3) h11.live rfl rfl ?_ rfl rfl
      intro g v1 v2 v3 v4 v5 v6
      cases g <;> first | rfl | contradiction
    have flag : Cc.e.eval s12.flags = decide (j+1 = 0) := by
      rw [w11,step11 h11.live,rem]
      change Cc.e.eval (Flags.logic .q _ _ _) = _
      simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,← BitVec.toNat_inj,addr,Nat.mod_eq_of_lt lt]
    obtain ⟨s13,w12⟩ : ∃ t, t = step op12 s12 := ⟨_,rfl⟩
    have fall : s12.rip + addr 2 = e.base + addr 44 := by rw [h12.pc,BitVec.add_assoc];rfl
    have jump : s12.rip + addr 2 + 18 = e.base + addr 62 := by rw [fall,BitVec.add_assoc];rfl
    have canon : canonical (s12.rip + addr 2 + 18) = true := by
      rw [jump]
      exact ((loaded ha h12).2 ⟨62,by rw [bodySize];decide⟩).1
    have eq : s13 = {s12 with rip := if j+1 = 0 then e.base+addr 62 else e.base+addr 44} := by
      rw [w12,op12,step_jcc .e _ h12.live (fun _ => canon)]
      simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
      rw [jump,fall]
    have ht : At e s13 (if j+1 = 0 then 62 else 44) e.cpu.mem := by
      rw [eq]
      refine ⟨h12.live,?_,h12.memory,h12.regs,h12.direction,h12.fp⟩
      split <;> rfl
    have rg : s13.regs = s12.regs := by rw [eq]
    simp only [Nat.succ_ne_zero,ite_false] at ht
    have row' : Row e a i (n+1) s13 44 := by
      refine ⟨ht,?_,?_,?_⟩ <;> rw [rg,w11,step11 h11.live]
      · exact h.ptr
      · exact h.left
      · exact h.len
    have rest := compareStep ha next (ih (by omega) (by omega)) s13 row'
      (by rw [rg,w11,step11 h11.live];exact ptr) (by rw [rg,w11,step11 h11.live];exact rem)
    have tail12 := prepend ha h12 (loaded ha h12) rfl (by decide) w12 rfl rfl rfl (items := []) rfl rest
    have tail11 := prepend ha h11 (loaded ha h11) rfl (by decide) w11 rfl rfl rfl (items := []) rfl tail12
    exact tail11


private theorem beginKey (he : Entry m a) (ha : admitted e m a) {i n : Nat}
    (hi : i < a.count) (next : NextRow e m a i n)
    (s8 : Cpu) (h : Row e a i (n+1) s8 30) :
    Runs e a s8 (choice m a i n a.len)
      ((e.base+30,op8)::(e.base+33,op9)::(e.base+36,op10)::
        checkLog e m a i (advance e (path e m a (i+1) n)) a.len)
      (⟨false,addr (row a i),4⟩::checkData e m a i (items e m a (i+1) n) a.len) := by
  have h8 := h.atPC
  obtain ⟨s9,w8⟩ : ∃ t, t = step op8 s8 := ⟨_,rfl⟩
  have h9 : At e s9 33 e.cpu.mem := by
    rw [w8,step8 h8.live]
    refine h8.same (len := 3) h8.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  have loc8 : s8.regs.get .rdi = addr (row a i) := by
    rw [h.ptr]
  have obs8 : accessOf op8 s8 = [⟨false,addr (row a i),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op8,Ea.addr,Ea.offset]
    exact loc8
  have val8 : s9.regs.get .r9 = addr (keyOff m a i) := by
    rw [w8,step8 h8.live]
    change Value.writeView .d (s8.regs.get .r9) (s8.mem.readSize .d (s8.regs.get .rdi)) = _
    rw [loc8]
    exact shortRead ha h8 _ (row a i) (rowFit he hi (by omega) (by omega))
  obtain ⟨s10,w9⟩ : ∃ t, t = step op9 s9 := ⟨_,rfl⟩
  have h10 : At e s10 36 e.cpu.mem := by
    rw [w9,step9 h9.live]
    refine h9.same (len := 3) h9.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  obtain ⟨s11,w10⟩ : ∃ t, t = step op10 s10 := ⟨_,rfl⟩
  have h11 : At e s11 39 e.cpu.mem := by
    rw [w10,step10 h10.live]
    refine h10.same (len := 3) h10.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  have row' : Row e a i (n+1) s11 39 := by
    refine ⟨h11,?_,?_,?_⟩ <;> rw [w10,step10 h10.live,w9,step9 h9.live,w8,step8 h8.live]
    · exact h.ptr
    · exact h.left
    · exact h.len
  have data : s9.regs.get .rsi = addr a.bytes :=
    (h9.regs .rsi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 1 (by simp [argsList]))
  have ptr : s11.regs.get .r9 = addr (keyPtr m a i) := by
    rw [w10,step10 h10.live,w9,step9 h9.live]
    change s9.regs.get .r9 + s9.regs.get .rsi = _
    rw [val8,data,BitVec.add_comm,← BitVec.ofNat_add]
    rfl
  have rest := compareKey he ha hi next a.len (by omega) s11 row' ptr
    (by rw [w10,step10 h10.live,w9,step9 h9.live,w8,step8 h8.live];exact h.len)
  have tail10 := prepend ha h10 (loaded ha h10) rfl (by decide) w10 rfl rfl rfl (items := []) rfl rest
  have tail9 := prepend ha h9 (loaded ha h9) rfl (by decide) w9 rfl rfl rfl (items := []) rfl tail10
  have tail8 := prepend ha h8 (loaded ha h8) rfl (by decide) w8 rfl rfl rfl obs8 tail9
  exact tail8


private theorem tryRow (he : Entry m a) (ha : admitted e m a) {i n : Nat}
    (hi : i < a.count) (next : NextRow e m a i n)
    (s5 : Cpu) (h : Row e a i (n+1) s5 22) :
    Runs e a s5 (search m a i (n+1))
      ((e.base+22,op5)::(e.base+25,op6)::(e.base+28,op7)::
        (if keyLen m a i = a.len then (e.base+30,op8)::(e.base+33,op9)::(e.base+36,op10)::
          checkLog e m a i (advance e (path e m a (i+1) n)) a.len else advance e (path e m a (i+1) n)))
      (items e m a i (n+1)) := by
  have h5 := h.atPC
  obtain ⟨s6,w5⟩ : ∃ t, t = step op5 s5 := ⟨_,rfl⟩
  have h6 : At e s6 25 e.cpu.mem := by
    rw [w5,step5 h5.live]
    refine h5.same (len := 3) h5.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  have loc5 : s5.regs.get .rdi + 4 = addr (row a i+4) := by
    rw [h.ptr];exact (BitVec.ofNat_add ..).symm
  have obs5 : accessOf op5 s5 = [⟨false,addr (row a i+4),4⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op5,Ea.addr,Ea.offset]
    exact loc5
  have val5 : s6.regs.get .rax = addr (keyLen m a i) := by
    rw [w5,step5 h5.live]
    change Value.writeView .d (s5.regs.get .rax) (s5.mem.readSize .d (s5.regs.get .rdi + 4)) = _
    rw [loc5]
    exact shortRead ha h5 _ (row a i+4) (rowFit he hi (by omega) (by omega))
  obtain ⟨s7,w6⟩ : ∃ t, t = step op6 s6 := ⟨_,rfl⟩
  have h7 : At e s7 28 e.cpu.mem := by
    rw [w6,step6 h6.live]
    refine h6.same (len := 3) h6.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  have flag : Cc.ne.eval s7.flags = decide (¬keyLen m a i = a.len) := by
    have len : s6.regs.get .r10 = addr a.len := by rw [w5,step5 h5.live];exact h.len
    rw [w6,step6 h6.live,val5,len]
    change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
    rw [cc_eq,decide_not]
    exact congrArg Bool.not (decide_eq_decide.mpr (eqAddr _ _ (u32Bound _ _) (keyFits he i).2.2.2.1))
  obtain ⟨s8,w7⟩ : ∃ t, t = step op7 s7 := ⟨_,rfl⟩
  have fall : s7.rip + addr 2 = e.base + addr 30 := by rw [h7.pc,BitVec.add_assoc];rfl
  have jump : s7.rip + addr 2 + 47 = e.base + addr 77 := by rw [fall,BitVec.add_assoc];rfl
  have canon : canonical (s7.rip + addr 2 + 47) = true := by
    rw [jump]
    exact ((loaded ha h7).2 ⟨77,by rw [bodySize];decide⟩).1
  have eq : s8 = {s7 with rip := if ¬keyLen m a i = a.len then e.base+addr 77 else e.base+addr 30} := by
    rw [w7,op7,step_jcc .ne _ h7.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  have ht : At e s8 (if ¬keyLen m a i = a.len then 77 else 30) e.cpu.mem := by
    rw [eq]
    refine ⟨h7.live,?_,h7.memory,h7.regs,h7.direction,h7.fp⟩
    split <;> rfl
  have rg : s8.regs = s7.regs := by rw [eq]
  have row' : Row e a i (n+1) s8 (if ¬keyLen m a i = a.len then 77 else 30) := by
    refine ⟨ht,?_,?_,?_⟩ <;> rw [rg,w6,step6 h6.live,w5,step5 h5.live]
    · exact h.ptr
    · exact h.left
    · exact h.len
  by_cases ok : keyLen m a i = a.len
  · simp only [items,search,ok,true_and,not_true_eq_false,ite_true,ite_false] at row' ⊢
    have rest := beginKey he ha hi next s8 row'
    have tail7 := prepend ha h7 (loaded ha h7) rfl (by decide) w7 rfl rfl rfl (items := []) rfl rest
    have tail6 := prepend ha h6 (loaded ha h6) rfl (by decide) w6 rfl rfl rfl (items := []) rfl tail7
    have tail5 := prepend ha h5 (loaded ha h5) rfl (by decide) w5 rfl rfl rfl obs5 tail6
    exact tail5

  · simp only [items,search,ok,false_and,not_false_eq_true,ite_true,ite_false] at row' ⊢
    have rest := next s8 row'
    have tail7 := prepend ha h7 (loaded ha h7) rfl (by decide) w7 rfl rfl rfl (items := []) rfl rest
    have tail6 := prepend ha h6 (loaded ha h6) rfl (by decide) w6 rfl rfl rfl (items := []) rfl tail7
    have tail5 := prepend ha h5 (loaded ha h5) rfl (by decide) w5 rfl rfl rfl obs5 tail6
    exact tail5


private theorem loop (he : Entry m a) (ha : admitted e m a) (i n : Nat) (fit : i+n = a.count)
    (s3 : Cpu) (h : Row e a i n s3 17) :
    Runs e a s3 (search m a i n) (path e m a i n) (items e m a i n) := by
  have lt : n < 2^64 := by have := he.pairBound;omega
  have h3 := h.atPC
  induction n generalizing i s3 with
  | zero =>
    obtain ⟨s4,w3⟩ : ∃ t, t = step op3 s3 := ⟨_,rfl⟩
    have h4 : At e s4 20 e.cpu.mem := by
      rw [w3,step3 h3.live]
      refine h3.same (len := 3) h3.live rfl rfl ?_ rfl rfl
      intro g v1 v2 v3 v4 v5 v6
      cases g <;> first | rfl | contradiction
    have flag : Cc.e.eval s4.flags = decide (0 = 0) := by
      rw [w3,step3 h3.live,h.left]
      change Cc.e.eval (Flags.logic .q _ _ _) = _
      simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,← BitVec.toNat_inj,addr,Nat.mod_eq_of_lt lt]
    obtain ⟨s5,w4⟩ : ∃ t, t = step op4 s4 := ⟨_,rfl⟩
    have fall : s4.rip + addr 2 = e.base + addr 22 := by rw [h4.pc,BitVec.add_assoc];rfl
    have jump : s4.rip + addr 2 + 65 = e.base + addr 87 := by rw [fall,BitVec.add_assoc];rfl
    have canon : canonical (s4.rip + addr 2 + 65) = true := by
      rw [jump]
      exact ((loaded ha h4).2 ⟨87,by rw [bodySize];decide⟩).1
    have eq : s5 = {s4 with rip := if 0 = 0 then e.base+addr 87 else e.base+addr 22} := by
      rw [w4,op4,step_jcc .e _ h4.live (fun _ => canon)]
      simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
      rw [jump,fall]
    have ht : At e s5 (if 0 = 0 then 87 else 22) e.cpu.mem := by
      rw [eq]
      refine ⟨h4.live,?_,h4.memory,h4.regs,h4.direction,h4.fp⟩
      split <;> rfl
    have rg : s5.regs = s4.regs := by rw [eq]
    simp only [ite_true] at ht
    have rest := miss he ha s5 ht
    have tail4 := prepend ha h4 (loaded ha h4) rfl (by decide) w4 rfl rfl rfl (items := []) rfl rest
    have tail3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail4
    exact tail3

  | succ n ih =>
    obtain ⟨s4,w3⟩ : ∃ t, t = step op3 s3 := ⟨_,rfl⟩
    have h4 : At e s4 20 e.cpu.mem := by
      rw [w3,step3 h3.live]
      refine h3.same (len := 3) h3.live rfl rfl ?_ rfl rfl
      intro g v1 v2 v3 v4 v5 v6
      cases g <;> first | rfl | contradiction
    have flag : Cc.e.eval s4.flags = decide (n+1 = 0) := by
      rw [w3,step3 h3.live,h.left]
      change Cc.e.eval (Flags.logic .q _ _ _) = _
      simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,← BitVec.toNat_inj,addr,Nat.mod_eq_of_lt lt]
    obtain ⟨s5,w4⟩ : ∃ t, t = step op4 s4 := ⟨_,rfl⟩
    have fall : s4.rip + addr 2 = e.base + addr 22 := by rw [h4.pc,BitVec.add_assoc];rfl
    have jump : s4.rip + addr 2 + 65 = e.base + addr 87 := by rw [fall,BitVec.add_assoc];rfl
    have canon : canonical (s4.rip + addr 2 + 65) = true := by
      rw [jump]
      exact ((loaded ha h4).2 ⟨87,by rw [bodySize];decide⟩).1
    have eq : s5 = {s4 with rip := if n+1 = 0 then e.base+addr 87 else e.base+addr 22} := by
      rw [w4,op4,step_jcc .e _ h4.live (fun _ => canon)]
      simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
      rw [jump,fall]
    have ht : At e s5 (if n+1 = 0 then 87 else 22) e.cpu.mem := by
      rw [eq]
      refine ⟨h4.live,?_,h4.memory,h4.regs,h4.direction,h4.fp⟩
      split <;> rfl
    have rg : s5.regs = s4.regs := by rw [eq]
    simp only [Nat.succ_ne_zero,ite_false] at ht
    have row' : Row e a i (n+1) s5 22 := by
      refine ⟨ht,?_,?_,?_⟩ <;> rw [rg,w3,step3 h3.live]
      · exact h.ptr
      · exact h.left
      · exact h.len
    have next : NextRow e m a i n :=
      advanceRow ha (fun t ht => ih (i+1) (by omega) t ht (by omega) ht.atPC)
    have rest := tryRow he ha (by omega) next s5 row'
    have tail4 := prepend ha h4 (loaded ha h4) rfl (by decide) w4 rfl rfl rfl (items := []) rfl rest
    have tail3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail4
    exact tail3

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  let s0 := e.cpu
  have h0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  have p : s0.regs.get .rdi = addr a.enr := ha.2.argValues 0 (by simp [argsList])
  obtain ⟨s1,w0⟩ : ∃ t, t = step op0 s0 := ⟨_,rfl⟩
  have h1 : At e s1 7 e.cpu.mem := by
    rw [w0,step0 h0.live]
    refine h0.same (len := 7) h0.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  have loc0 : s0.regs.get .rdi + 128 = addr (a.enr+128) := by
    rw [p];exact (BitVec.ofNat_add ..).symm
  have obs0 : accessOf op0 s0 = [⟨false,addr (a.enr+128),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op0,Ea.addr,Ea.offset]
    exact loc0
  have val0 : s1.regs.get .r8 = addr (a.count) := by
    rw [w0,step0 h0.live]
    change s0.mem.readSize .q (s0.regs.get .rdi + 128) = _
    rw [loc0,h0.memory,← he.countEq]
    exact readSize_q_eq_ofNat_u64At _ m (a.enr+128) ha.2.memory (by have := he.enrFit;unfold Fits at *;omega)
  obtain ⟨s2,w1⟩ : ∃ t, t = step op1 s1 := ⟨_,rfl⟩
  have h2 : At e s2 14 e.cpu.mem := by
    rw [w1,step1 h1.live]
    refine h1.same (len := 7) h1.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction

  have query : s2.regs.get .rdx = addr a.query :=
    (h2.regs .rdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 2 (by simp [argsList]))
  obtain ⟨s3,w2⟩ : ∃ t, t = step op2 s2 := ⟨_,rfl⟩
  have h3 : At e s3 17 e.cpu.mem := by
    rw [w2,step2 h2.live]
    refine h2.same (len := 3) h2.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6
    cases g <;> first | rfl | contradiction
  have loc2 : s2.regs.get .rdx = addr (a.query) := by
    rw [query]
  have obs2 : accessOf op2 s2 = [⟨false,addr (a.query),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op2,Ea.addr,Ea.offset]
    exact loc2
  have val2 : s3.regs.get .r10 = addr (a.len) := by
    rw [w2,step2 h2.live]
    change s2.mem.readSize .q (s2.regs.get .rdx) = _
    rw [loc2,h2.memory,← he.lenEq]
    exact readSize_q_eq_ofNat_u64At _ m (a.query) ha.2.memory (by have := he.queryFit;unfold Fits at *;omega)

  have row' : Row e a 0 a.count s3 17 := by
    refine ⟨h3,?_,?_,val2⟩
    · rw [w2,step2 h2.live,w1,step1 h1.live,w0,step0 h0.live]
      change s0.regs.get .rdi + 136 = _
      rw [p]
      exact (BitVec.ofNat_add (n := 64) a.enr 136).symm
    · rw [w2,step2 h2.live,w1,step1 h1.live]
      exact val0
  have rest := loop he ha 0 a.count (by omega) s3 row'
  rw [ref_eq he]
  have tail2 := prepend ha h2 (loaded ha h2) rfl (by decide) w2 rfl rfl rfl obs2 rest
  have tail1 := prepend ha h1 (loaded ha h1) rfl (by decide) w1 rfl rfl rfl (items := []) rfl tail2
  have tail0 := prepend ha h0 (loaded ha h0) rfl (by decide) w0 rfl rfl rfl obs0 tail1
  exact tail0

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)



private def Legal (e : Env) (a : Args) (l : List DataAccess) :=
  ∀ x ∈ l, x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
    ∃ p n, Covers a p n ∧ x = ⟨false,addr p,n⟩

private theorem Legal.read {l : List DataAccess} {p n : Nat} (h : Legal e a l)
    (cov : Covers a p n) : Legal e a (⟨false,addr p,n⟩::l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact Or.inr (Or.inr ⟨p,n,cov,rfl⟩)
  · exact h x hx

private theorem allowed (e : Env) (he : Entry m a) : Legal e a (accesses e m a) := by
  have last : Legal e a (exitData e a) := by
    intro x hx
    simp [exitData] at hx
    exact hx.symm.imp_right Or.inl
  have check (i : Nat) (hi : i < a.count) (len : keyLen m a i = a.len)
      {l : List DataAccess} (next : Legal e a l) (j : Nat) (hj : j ≤ a.len) :
      Legal e a (checkData e m a i l j) := by
    induction j with
    | zero =>
      rw [checkData,foundData]
      apply Legal.read _ (rowRead he hi (by omega) (by omega))
      split
      · exact last.read (rowRead he hi (by omega) (by omega))
      · exact last
    | succ j ih =>
      rw [checkData]
      apply Legal.read _ (keyRead he hi (by omega))
      apply Legal.read _ (queryRead he (by omega))
      split
      · exact ih (by omega)
      · exact next
  have aux (i n : Nat) (fit : i+n = a.count) : Legal e a (items e m a i n) := by
    induction n generalizing i with
    | zero => exact last
    | succ n ih =>
      have hi : i < a.count := by omega
      have tail := ih (i+1) (by omega)
      rw [items]
      apply Legal.read _ (rowRead he hi (by omega) (by omega))
      split
      · rename_i len
        exact (check i hi len tail a.len (by omega)).read (rowRead he hi (by omega) (by omega))
      · exact tail
  exact ((aux 0 a.count (by omega)).read (lengthRead he)).read (pairsRead he)

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq


  rcases allowed e he x hraw with rfl | rfl | ⟨p,n,cov,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]; exact writeAccess he hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact cov j (List.mem_range.mp hj)

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn





private theorem pathSize (e : Env) (he : Entry m a) : (trace e m a).length ≤ stepBound m a := by
  have small := he.shortKey
  have check (i : Nat) (l : Log) (j : Nat) :
      (checkLog e m a i l j).length ≤ l.length+10+7*j := by
    induction j with
    | zero =>
      rw [checkLog,found]
      split <;> simp [endLog,failLog]
    | succ j ih =>
      rw [checkLog]
      split <;> simp only [List.length_cons] <;> omega
  have aux (i n : Nat) : (path e m a i n).length ≤ 128*n+6 := by
    induction n generalizing i with
    | zero => simp [path,failLog,endLog]
    | succ n ih =>
      have tail := ih (i+1)
      have key := check i (advance e (path e m a (i+1) n)) a.len
      rw [path]
      split <;> simp only [advance,List.length_cons] at key ⊢ <;> omega
  simp only [trace,stepBound,List.length_cons]
  have := aux 0 a.count
  omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len := pathSize e he
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have holds : HoldsU64 f.mem.read a.out (ref m a) := by
    have h : ref m a < 2^64 := by rw [ref_eq he];exact searchBound _ _ _ _
    refine ⟨h,?_⟩
    rw [mem]
    exact (readLE_write8 e.cpu.mem a.out (addr (ref m a)) he.outFits).trans
      (show (addr (ref m a)).toNat = ref m a from Nat.mod_eq_of_lt h)
  refine ⟨{ result := ⟨hs,holds⟩
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => by change f.mem.read q = _; rw [mem,unchanged (e := e) (v := ref m a) he q hq,ha.2.memory]
            rollback := fun _ _ h => h.elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := ?_
            steps := ?_ }, habi⟩
  · change stackUse e _ ≤ 8
    rw [stackExact hsp]; exact Nat.le_refl _
    cases ht : tr.map Prod.snd with
    | nil => contradiction
    | cons => simp [observe]
  · exact len

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl


private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by

  have sp := hp.2.2.2.2.2.1
  have aux (i n : Nat) (fit : i+n = a.count) :
      path e₁ m₁ a i n = path e₂ m₂ a i n ∧ items e₁ m₁ a i n = items e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp [path,items,failLog,endLog,exitData,hp.1,sp]
    | succ n ih =>
      obtain ⟨pl,da⟩ := ih (i+1) (by omega)
      have h := publicRow he (fun p read => hm p read (by simp [contract,spec])) (by omega : i < a.count)
      have check (len : keyLen m₁ a i = a.len) (j : Nat) (hj : j ≤ a.len) :
          checkLog e₁ m₁ a i (advance e₁ (path e₁ m₁ a (i+1) n)) j =
          checkLog e₂ m₂ a i (advance e₂ (path e₂ m₂ a (i+1) n)) j ∧
          checkData e₁ m₁ a i (items e₁ m₁ a (i+1) n) j =
          checkData e₂ m₂ a i (items e₂ m₂ a (i+1) n) j := by
        induction j with
        | zero =>
          simp only [checkLog,checkData,found,foundData,h.kindEq,failLog,exitData,endLog,hp.1,sp,and_self]
        | succ j step =>
          obtain ⟨l,r⟩ := step (by omega)
          rw [checkLog,checkLog,checkData,checkData,l,r]
          simp only [advance,pl,da,h.cmp j (by omega) len,h.ptr,hp.1,and_self]
      rw [path,path,items,items,← h.len]
      by_cases len : keyLen m₁ a i = a.len
      · obtain ⟨l,r⟩ := check len a.len (by omega)
        simp only [len,ite_true,l,r,hp.1,and_self]
      · simp only [len,ite_false,advance,pl,da,hp.1,and_self]
  obtain ⟨l,r⟩ := aux 0 a.count (by omega)
  simp only [trace,accesses,l,r,hp.1,and_self]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath he₁ hpub hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,_,hacc₂,hc₂,_⟩ := v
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

abbrev ControlTrace : Prop := Lantern.Reference.NodeEnrPair.ControlTrace machine controlExecution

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
theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.mainnet, 0x20038, 0x22000, 0x23000, 0x30000, 0, 0, 0⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.enr)).set .rsi (addr args.bytes)).set .rdx (addr args.query)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (intro i hi; change i < 0 at hi; omega) | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
  have hload : bytesLoaded (imageBytes) base mem := by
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
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 3208 p ∨ Within 0x22000 0 p ∨ Within 0x23000 16 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.NodeEnrPair
