import LanternProofs.X86_64.lantern_seen_size.Products
import LanternProofs.X86_64.lantern_base64url.Steps
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AppDecimal
import LanternModels.X86_64.lantern_app_decimalImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.AppDecimal

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppDecimal Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_app_decimal.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 11*a.count+9



private def i0 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
private def i3 : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
private def i6 : Instr := ⟨.jcc .e 53, 2⟩
private def i8 : Instr := ⟨.mov .q (.reg .r10) (.reg .rdx), 3⟩
private def i11 : Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩
private def i16 : Instr := ⟨.mov .d (.reg .r9) (.imm 10), 6⟩
private def i22 : Instr := ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi }), 3⟩
private def i25 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 48), 4⟩
private def i29 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 9), 4⟩
private def i33 : Instr := ⟨.jcc .a 26, 2⟩
private def i35 : Instr := ⟨.muldiv .mul .q (.reg .r9), 3⟩
private def i38 : Instr := ⟨.jcc .b 21, 2⟩
private def i40 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩
private def i43 : Instr := ⟨.jcc .b 16, 2⟩
private def i45 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 1), 4⟩
private def i49 : Instr := ⟨.bin .sub .q (.reg .rsi) (.imm 1), 4⟩
private def i53 : Instr := ⟨.jcc .ne (-33), 2⟩
private def i55 : Instr := ⟨.mov .q (.mem { base := some .r10 }) (.reg .rax), 3⟩
private def i58 : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def i60 : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36
private def i61 : Instr := ⟨.mov .d (.reg .rax) (.imm 61), 5⟩
private def i66 : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x48, 0x8b, 0x36]),
   (3, i3, [0x48, 0x85, 0xf6]),
   (6, i6, [0x74, 0x35]),
   (8, i8, [0x49, 0x89, 0xd2]),
   (11, i11, [0xb8, 0x00, 0x00, 0x00, 0x00]),
   (16, i16, [0x41, 0xb9, 0x0a, 0x00, 0x00, 0x00]),
   (22, i22, [0x0f, 0xb6, 0x0f]),
   (25, i25, [0x48, 0x83, 0xe9, 0x30]),
   (29, i29, [0x48, 0x83, 0xf9, 0x09]),
   (33, i33, [0x77, 0x1a]),
   (35, i35, [0x49, 0xf7, 0xe1]),
   (38, i38, [0x72, 0x15]),
   (40, i40, [0x48, 0x01, 0xc8]),
   (43, i43, [0x72, 0x10]),
   (45, i45, [0x48, 0x83, 0xc7, 0x01]),
   (49, i49, [0x48, 0x83, 0xee, 0x01]),
   (53, i53, [0x75, 0xdf]),
   (55, i55, [0x49, 0x89, 0x02]),
   (58, i58, [0x31, 0xc0]),
   (60, i60, [0xc3]),
   (61, i61, [0xb8, 0x3d, 0x00, 0x00, 0x00]),
   (66, i66, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 67 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rdx → g ≠ .rdi → g ≠ .rcx → g ≠ .r9 → g ≠ .r10 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rdx → g ≠ .rdi → g ≠ .rcx → g ≠ .r9 → g ≠ .r10 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hx hd he8 h9 h10 => (regs g hg hc hx hd he8 h9 h10).trans (h.regs g hg hc hx hd he8 h9 h10),
    direction.trans h.direction, fp.trans h.fp⟩

private theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step i58 s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i58, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

private theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step i60 s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i60, Lantern.Proofs.X86_64.lantern_app_fork.i36,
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
    X86.step i55 s =
      (s.writeMem .q (s.regs.get .r10) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i55, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)
private def output (e : Env) (a : Args) (v : Option Nat) :=
  match v with
  | none => e.cpu.mem
  | some n => e.cpu.mem.writeSize .q (addr a.out) (addr n)

private def status (v : Option Nat) : Nat := if v.isSome then Status.OK else invalid

private def Runs (e : Env) (a : Args) (s : Cpu) (v : Option Nat) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = status v ∧
    machine.returned e f ∧ f.mem = output e a v ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded imageBytes e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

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
    (fits : i + op.len ≤ 67) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {n : Option Nat} {rest : Log} {remaining : List DataAccess}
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
    (v : Option Nat) (i : Nat) (op : instrAt i = some i60) (bound : i+1 ≤ 67)
    (s : Cpu) (p : At e s i (output e a v)) (zero : (s.regs.get .rax).toNat = status v) :
    Runs e a s v [(e.base + addr i,i60)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    cases v with
    | none => rfl
    | some n => exact unchanged he _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw)
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step i60 s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rsi ∧ g ≠ .rdx ∧ g ≠ .rdi ∧ g ≠ .rcx ∧ g ≠ .r9 ∧ g ≠ .r10 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2)
  have post : (f.regs.get .rax).toNat = status v :=
    (congrArg BitVec.toNat (gf .rax (by decide))).trans zero
  have loadedOut : bytesLoaded imageBytes e.base (output e a v) := by
    cases v with
    | none => exact ha.1.loaded ▸ ha.2.loaded
    | some n => exact afterStore he ha n
  refine ⟨f,?_,rfl,post,⟨preserved,(returnFP p.live can).trans p.fp⟩,mf.trans p.memory,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ loadedOut) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,i60)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem setFlag {e : Env} {a : Args} {m : Memory} (_ha : admitted e m a)
    (i v : Nat) (s b : Cpu) (p : At e s i e.cpu.mem) (hb : b = step i55 s)
    (val : s.regs.get .rax = addr v) (outArg : s.regs.get .r10 = addr a.out) :
    At e b (i+3) (output e a v) ∧ accessOf i55 s = [⟨true,addr a.out,8⟩] := by
  rw [hb,storeStep p.live]
  refine ⟨⟨p.live,?_,?_,p.regs,p.direction,p.fp⟩,?_⟩
  · change s.rip + addr 3 = _
    rw [p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · change s.mem.writeSize .q _ _ = _
    rw [p.memory,outArg,val]; rfl
  · simp [accessOf,dataAccesses,operandAccess,i55,Ea.addr,Ea.offset,outArg]

private theorem zeroed {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step i58 s) :
    At e b (i+2) mem ∧ b.regs.get .rax = 0 := by
  obtain ⟨l,m,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  rw [hb]
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ _ _ _ => g x hx) df (zeroFP h.live),v⟩


private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]


private def endLog (e : Env) : Log :=
  [(e.base+55,i55),(e.base+58,i58),(e.base+60,i60)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 55 e.cpu.mem)
    (v : Nat) (val : b.regs.get .rax = addr v) (outArg : b.regs.get .r10 = addr a.out) :
    Runs e a b (some v) (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i55 b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step i58 c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 55 v b c B hc val outArg
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha (some v) 60 rfl (by decide) d D (by rw [z];rfl)
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear



private def failLog (e : Env) : Log := [(e.base+61,i61),(e.base+66,i66)]

private theorem fail {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 61 e.cpu.mem) :
    Runs e a b none (failLog e) [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  let c := step i61 b
  have live : b.stopped = false := by simp [Cpu.stopped,B.live]
  have op : c = (b.setReg .d .rax 61).setRip (b.rip+5) := by
    simp [c,X86.step,i61,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand]
    rfl
  have C : At e c 66 e.cpu.mem := by
    rw [op]
    refine B.same (len := 5) B.live rfl rfl ?_ rfl rfl
    intro g ng h1 h2 h3 h4 h5 h6
    cases g <;> first | rfl | contradiction
  have statusOk : (c.regs.get .rax).toNat = status none := by
    rw [op]
    rfl
  have last := done he ha none 66 rfl (by decide) c C statusOk
  exact prepend ha B (loaded ha B) (op := i61) rfl (by decide) rfl rfl rfl rfl (items := []) rfl last

private theorem cc_a_sub_q (x y : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q x y f) = decide (y.toNat < x.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, trunc_q, Flags.subCF, uval_q]
  have hiz : Value.isZero .q (x - y) = decide (x = y) := by
    unfold Value.isZero
    rw [trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro hsub; bv_omega
    · intro heq; rw [heq, BitVec.sub_self]; rfl
  rw [hiz]
  by_cases hlt : x.toNat < y.toNat
  · have hne : x ≠ y := fun h => by subst h; omega
    simp [hlt, hne]; omega
  · by_cases heq : x = y
    · subst heq; simp [Nat.lt_irrefl]
    · have hyx : y.toNat < x.toNat := by
        have hne_nat : x.toNat ≠ y.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      simp [hlt, heq, hyx]


private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s =
      (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem i3Step {s : Cpu} (h : s.ms = none) :
    X86.step i3 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rsi) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem i22Step {s : Cpu} (h : s.ms = none) :
    X86.step i22 s =
      (s.setReg .q .rcx ((s.mem.read (s.regs.get .rdi)).setWidth 64)).setRip (s.rip + 3) := by
  have h' := Lantern.Proofs.X86_64.lantern_base64url.step_movzx_d_b s h .rcx { base := some .rdi } 3 rfl
  rw [i22,h']
  simp [Ea.addr,Ea.offset,Cpu.setReg,Cpu.setRip,Value.writeView_q]

private theorem i45Step {s : Cpu} (h : s.ms = none) :
    X86.step i45 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) 1 s.flags)).setReg .q .rdi (s.regs.get .rdi + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i45,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem i49Step {s : Cpu} (h : s.ms = none) :
    X86.step i49 s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rsi) 1 s.flags)).setReg .q .rsi (s.regs.get .rsi - 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i49,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult]

private theorem i8Step {s : Cpu} (h : s.ms = none) :
    X86.step i8 s = (s.setReg .q .r10 (s.regs.get .rdx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i11Step {s : Cpu} (h : s.ms = none) :
    X86.step i11 s = (s.setReg .d .rax 0).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i16Step {s : Cpu} (h : s.ms = none) :
    X86.step i16 s = (s.setReg .d .r9 10).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i16,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i25Step {s : Cpu} (h : s.ms = none) :
    X86.step i25 s = ((s.setFlags (Flags.sub .q (s.regs.get .rcx) 48 s.flags)).setReg .q .rcx (s.regs.get .rcx - 48)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i25,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i29Step {s : Cpu} (h : s.ms = none) :
    X86.step i29 s = (s.setFlags (Flags.sub .q (s.regs.get .rcx) 9 s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i40Step {s : Cpu} (h : s.ms = none) :
    X86.step i40 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i40,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl


private theorem i35Step {s : Cpu} (h : s.ms = none) :
    X86.step i35 s =
      let a := s.regs.get .r9
      let lo := s.regs.get .rax
      let pair := Value.mulPair .q lo a
      let ovf := Value.mulOverflow .q lo a
      let s1 := s.undefBit.2.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.mulFlags ovf s.undefBit.1 s.undefBit.2.undefBit.1
        s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s1.flags)).setMdPair
        .q pair.1 pair.2).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [i35,X86.step,hlive,Op.lockIllegal,Cpu.readOperand,getReg_q]

private def failure (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]

private def path (e : Env) (m : Memory) (a : Args) (i v : Nat) : Nat → Log
  | 0 => endLog e
  | n+1 =>
    let b := digit m a i
    (e.base+22,i22)::(e.base+25,i25)::(e.base+29,i29)::(e.base+33,i33)::
    if 48 ≤ b ∧ b ≤ 57 then
      (e.base+35,i35)::(e.base+38,i38)::
      if 10*v < 2^64 then
        let w := 10*v+(b-48)
        (e.base+40,i40)::(e.base+43,i43)::
        if w < 2^64 then
          (e.base+45,i45)::(e.base+49,i49)::(e.base+53,i53)::path e m a (i+1) w n
        else failLog e
      else failLog e
    else failLog e

private def items (e : Env) (m : Memory) (a : Args) (i v : Nat) : Nat → List DataAccess
  | 0 => exitData e a
  | n+1 =>
    let b := digit m a i
    ⟨false,addr (a.left+i),1⟩ ::
    if 48 ≤ b ∧ b ≤ 57 then
      if 10*v < 2^64 then
        let w := 10*v+(b-48)
        if w < 2^64 then items e m a (i+1) w n else failure e
      else failure e
    else failure e

def trace (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 0,i0)::(e.base+3,i3)::(e.base+6,i6)::
    if a.count = 0 then failLog e
    else (e.base+8,i8)::(e.base+11,i11)::(e.base+16,i16)::path e m a 0 0 a.count

def accesses (e : Env) (m : Memory) (a : Args) :=
  (⟨false,addr a.query,8⟩ : DataAccess)::if a.count = 0 then failure e else items e m a 0 0 a.count

open Lantern.Proofs.X86_64.lantern_seen_size (mulLow mulCarry addCarry)

private theorem digitBound (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    digit m a i < 256 := (m (addr (a.left+i))).isLt

private theorem castDigit (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    (m (addr (a.left+i))).zeroExtend 64 = addr (digit m a i) := by
  apply BitVec.eq_of_toNat_eq
  unfold BitVec.zeroExtend
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  rfl

private theorem underflow (b : Nat) (hb : b < 256) :
    9 < (addr b - 48).toNat ↔ ¬(48 ≤ b ∧ b ≤ 57) := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [show (48 : BitVec 64).toNat = 48 from rfl]
  omega


set_option maxHeartbeats 4000000 in
private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n i v : Nat) (fit : i+n = a.count) (bound : v < 2^64)
    (s22 : Cpu) (h22 : At e s22 (if n=0 then 55 else 22) e.cpu.mem)
    (l : s22.regs.get .rdi = addr (a.left+i)) (cnt : s22.regs.get .rsi = addr n)
    (val : s22.regs.get .rax = addr v) (ten : s22.regs.get .r9 = addr 10)
    (outArg : s22.regs.get .r10 = addr a.out) :
    Runs e a s22 (scan m a i v n) (path e m a i v n) (items e m a i v n) := by
  induction n generalizing i v s22 with
  | zero => exact finish he ha s22 h22 v val outArg
  | succ n ih =>
    change At e s22 22 e.cpu.mem at h22
    rw [scan,path,items]
    let b := digit m a i
    dsimp only
    generalize hx : digit m a i = x
    have ex : x = b := hx.symm
    rw [ex]
    have hb : b < 256 := digitBound m a i
    obtain ⟨s25,w22⟩ : ∃ t, t = step i22 s22 := ⟨_,rfl⟩
    have h25 : At e s25 25 e.cpu.mem := by
      rw [w22,i22Step h22.live]
      refine h22.same (len := 3) h22.live rfl rfl ?_ rfl rfl
      intro g v1 v2 v3 v4 v5 v6 v7
      cases g <;> first | rfl | contradiction
    obtain ⟨s29,w25⟩ : ∃ t, t = step i25 s25 := ⟨_,rfl⟩
    have h29 : At e s29 29 e.cpu.mem := by
      rw [w25,i25Step h25.live]
      refine h25.same (len := 4) h25.live rfl rfl ?_ rfl rfl
      intro g v1 v2 v3 v4 v5 v6 v7
      cases g <;> first | rfl | contradiction
    obtain ⟨s33,w29⟩ : ∃ t, t = step i29 s29 := ⟨_,rfl⟩
    have h33 : At e s33 33 e.cpu.mem := by
      rw [w29,i29Step h29.live]
      refine h29.same (len := 4) h29.live rfl rfl ?_ rfl rfl
      intro g v1 v2 v3 v4 v5 v6 v7
      cases g <;> first | rfl | contradiction

    have obs22 : accessOf i22 s22 = [⟨false,addr (a.left+i),1⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i22,Ea.addr,Ea.offset,l]
    have rcx25 : s25.regs.get .rcx = addr b := by
      rw [w22,i22Step h22.live]
      change (s22.mem.read (s22.regs.get .rdi)).setWidth 64 = _
      rw [l,h22.memory,ha.2.memory]
      exact castDigit m a i
    have rcx29 : s29.regs.get .rcx = addr b - 48 := by
      rw [w25,i25Step h25.live,rcx25];rfl
    have flag33 : Cc.a.eval s33.flags = decide (¬(48 ≤ b ∧ b ≤ 57)) := by
      rw [w29,i29Step h29.live,rcx29]
      change Cc.a.eval (Flags.sub .q (addr b - 48) 9 s29.flags) = _
      rw [cc_a_sub_q]
      change decide (9 < (addr b - 48).toNat) = _
      simp only [underflow b hb]
    obtain ⟨s35,w33⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
    have fall33 : s33.rip + addr 2 = e.base + addr 35 := by rw [h33.pc,BitVec.add_assoc]; rfl
    have jump33 : s33.rip + addr 2 + 26 = e.base + addr 61 := by rw [fall33,BitVec.add_assoc]; rfl
    have canon33 : canonical (s33.rip + addr 2 + 26) = true := by
      rw [jump33]
      exact ((loaded ha h33).2 ⟨61,by rw [bodySize]; decide⟩).1
    have eq33 : s35 = {s33 with rip := if ¬(48 ≤ b ∧ b ≤ 57) then e.base+addr 61 else e.base+addr 35} := by
      rw [w33,i33,step_jcc .a _ h33.live (fun _ => canon33)]
      simp only [flag33,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
      rw [jump33,fall33]
    have h35 : At e s35 (if ¬(48 ≤ b ∧ b ≤ 57) then 61 else 35) e.cpu.mem := by
      rw [eq33]
      refine ⟨h33.live,?_,h33.memory,h33.regs,h33.direction,h33.fp⟩
      split <;> rfl
    have regs35 : s35.regs = s33.regs := by rw [eq33]
    by_cases valid : 48 ≤ b ∧ b ≤ 57
    case neg =>
      simp only [show ¬(48 ≤ b ∧ b ≤ 57) from valid,not_false_eq_true,↓reduceIte] at h35 ⊢
      have tail := fail he ha s35 h35
      have tail33 := prepend ha h33 (loaded ha h33) rfl (by decide) w33 rfl rfl rfl (items := []) rfl tail
      have tail29 := prepend ha h29 (loaded ha h29) rfl (by decide) w29 rfl rfl rfl (items := []) rfl tail33
      have tail25 := prepend ha h25 (loaded ha h25) rfl (by decide) w25 rfl rfl rfl (items := []) rfl tail29
      exact prepend ha h22 (loaded ha h22) rfl (by decide) w22 rfl rfl rfl obs22 tail25
    simp only [show 48 ≤ b ∧ b ≤ 57 from valid,not_true_eq_false,↓reduceIte] at h35 ⊢
    have rax35 : s35.regs.get .rax = addr v := by rw [regs35,w29,i29Step h29.live,w25,i25Step h25.live,w22,i22Step h22.live];exact val
    have r9_35 : s35.regs.get .r9 = addr 10 := by rw [regs35,w29,i29Step h29.live,w25,i25Step h25.live,w22,i22Step h22.live];exact ten
    obtain ⟨s38,w35⟩ : ∃ t, t = step i35 s35 := ⟨_,rfl⟩
    have h38 : At e s38 38 e.cpu.mem := by
      rw [w35,i35Step h35.live]
      refine h35.same (len := 3) h35.live rfl rfl ?_ rfl rfl
      intro g v1 v2 v3 v4 v5 v6 v7
      cases g <;> first | rfl | contradiction

    have flag38 : Cc.b.eval s38.flags = decide (¬(10*v < 2^64)) := by
      rw [w35,i35Step h35.live,rax35,r9_35]
      change Value.mulOverflow .q (addr v) (addr 10) = _
      rw [mulCarry bound (by decide),Nat.mul_comm v]
      simp only [Nat.not_lt]
    obtain ⟨s40,w38⟩ : ∃ t, t = step i38 s38 := ⟨_,rfl⟩
    have fall38 : s38.rip + addr 2 = e.base + addr 40 := by rw [h38.pc,BitVec.add_assoc]; rfl
    have jump38 : s38.rip + addr 2 + 21 = e.base + addr 61 := by rw [fall38,BitVec.add_assoc]; rfl
    have canon38 : canonical (s38.rip + addr 2 + 21) = true := by
      rw [jump38]
      exact ((loaded ha h38).2 ⟨61,by rw [bodySize]; decide⟩).1
    have eq38 : s40 = {s38 with rip := if ¬(10*v < 2^64) then e.base+addr 61 else e.base+addr 40} := by
      rw [w38,i38,step_jcc .b _ h38.live (fun _ => canon38)]
      simp only [flag38,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
      rw [jump38,fall38]
    have h40 : At e s40 (if ¬(10*v < 2^64) then 61 else 40) e.cpu.mem := by
      rw [eq38]
      refine ⟨h38.live,?_,h38.memory,h38.regs,h38.direction,h38.fp⟩
      split <;> rfl
    have regs40 : s40.regs = s38.regs := by rw [eq38]
    by_cases okMul : 10*v < 2^64
    case neg =>
      simp only [show ¬(10*v < 2^64) from okMul,not_false_eq_true,↓reduceIte] at h40 ⊢
      have tail := fail he ha s40 h40
      have tail38 := prepend ha h38 (loaded ha h38) rfl (by decide) w38 rfl rfl rfl (items := []) rfl tail
      have tail35 := prepend ha h35 (loaded ha h35) rfl (by decide) w35 rfl rfl rfl (items := []) rfl tail38
      have tail33 := prepend ha h33 (loaded ha h33) rfl (by decide) w33 rfl rfl rfl (items := []) rfl tail35
      have tail29 := prepend ha h29 (loaded ha h29) rfl (by decide) w29 rfl rfl rfl (items := []) rfl tail33
      have tail25 := prepend ha h25 (loaded ha h25) rfl (by decide) w25 rfl rfl rfl (items := []) rfl tail29
      exact prepend ha h22 (loaded ha h22) rfl (by decide) w22 rfl rfl rfl obs22 tail25
    simp only [show 10*v < 2^64 from okMul,not_true_eq_false,↓reduceIte] at h40 ⊢
    have low : s40.regs.get .rax = addr (10*v) := by
      rw [regs40,w35,i35Step h35.live,rax35,r9_35]
      change (Value.mulPair .q (addr v) (addr 10)).1 = _
      rw [mulLow bound (by decide),Nat.mul_comm v]
    have digit40 : s40.regs.get .rcx = addr (b-48) := by
      rw [regs40,w35,i35Step h35.live]
      change s35.regs.get .rcx = _
      rw [regs35,w29,i29Step h29.live]
      change s29.regs.get .rcx = _
      rw [rcx29]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,show (48 : BitVec 64).toNat = 48 from rfl]
      omega
    obtain ⟨s43,w40⟩ : ∃ t, t = step i40 s40 := ⟨_,rfl⟩
    have h43 : At e s43 43 e.cpu.mem := by
      rw [w40,i40Step h40.live]
      refine h40.same (len := 3) h40.live rfl rfl ?_ rfl rfl
      intro g v1 v2 v3 v4 v5 v6 v7
      cases g <;> first | rfl | contradiction

    have flag43 : Cc.b.eval s43.flags = decide (¬(10*v+(b-48) < 2^64)) := by
      rw [w40,i40Step h40.live,low,digit40]
      change (Flags.add .q (addr (10*v)) (addr (b-48)) s40.flags).cf = _
      rw [addCarry okMul (by omega)]
      simp only [Nat.not_lt]
    obtain ⟨s45,w43⟩ : ∃ t, t = step i43 s43 := ⟨_,rfl⟩
    have fall43 : s43.rip + addr 2 = e.base + addr 45 := by rw [h43.pc,BitVec.add_assoc]; rfl
    have jump43 : s43.rip + addr 2 + 16 = e.base + addr 61 := by rw [fall43,BitVec.add_assoc]; rfl
    have canon43 : canonical (s43.rip + addr 2 + 16) = true := by
      rw [jump43]
      exact ((loaded ha h43).2 ⟨61,by rw [bodySize]; decide⟩).1
    have eq43 : s45 = {s43 with rip := if ¬(10*v+(b-48) < 2^64) then e.base+addr 61 else e.base+addr 45} := by
      rw [w43,i43,step_jcc .b _ h43.live (fun _ => canon43)]
      simp only [flag43,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
      rw [jump43,fall43]
    have h45 : At e s45 (if ¬(10*v+(b-48) < 2^64) then 61 else 45) e.cpu.mem := by
      rw [eq43]
      refine ⟨h43.live,?_,h43.memory,h43.regs,h43.direction,h43.fp⟩
      split <;> rfl
    have regs45 : s45.regs = s43.regs := by rw [eq43]
    by_cases ok : 10*v+(b-48) < 2^64
    case neg =>
      simp only [show ¬(10*v+(b-48) < 2^64) from ok,not_false_eq_true,↓reduceIte] at h45 ⊢
      have tail := fail he ha s45 h45
      have tail43 := prepend ha h43 (loaded ha h43) rfl (by decide) w43 rfl rfl rfl (items := []) rfl tail
      have tail40 := prepend ha h40 (loaded ha h40) rfl (by decide) w40 rfl rfl rfl (items := []) rfl tail43
      have tail38 := prepend ha h38 (loaded ha h38) rfl (by decide) w38 rfl rfl rfl (items := []) rfl tail40
      have tail35 := prepend ha h35 (loaded ha h35) rfl (by decide) w35 rfl rfl rfl (items := []) rfl tail38
      have tail33 := prepend ha h33 (loaded ha h33) rfl (by decide) w33 rfl rfl rfl (items := []) rfl tail35
      have tail29 := prepend ha h29 (loaded ha h29) rfl (by decide) w29 rfl rfl rfl (items := []) rfl tail33
      have tail25 := prepend ha h25 (loaded ha h25) rfl (by decide) w25 rfl rfl rfl (items := []) rfl tail29
      exact prepend ha h22 (loaded ha h22) rfl (by decide) w22 rfl rfl rfl obs22 tail25
    simp only [show 10*v+(b-48) < 2^64 from ok,not_true_eq_false,↓reduceIte] at h45 ⊢
    have cnt45 : s45.regs.get .rsi = addr (n+1) := by
      rw [regs45,w40,i40Step h40.live]
      change s40.regs.get .rsi = _
      rw [regs40,w35,i35Step h35.live]
      change s35.regs.get .rsi = _
      rw [regs35,w29,i29Step h29.live,w25,i25Step h25.live,w22,i22Step h22.live];exact cnt
    have l45 : s45.regs.get .rdi = addr (a.left+i) := by
      rw [regs45,w40,i40Step h40.live]
      change s40.regs.get .rdi = _
      rw [regs40,w35,i35Step h35.live]
      change s35.regs.get .rdi = _
      rw [regs35,w29,i29Step h29.live,w25,i25Step h25.live,w22,i22Step h22.live];exact l
    obtain ⟨s49,w45⟩ : ∃ t, t = step i45 s45 := ⟨_,rfl⟩
    have h49 : At e s49 49 e.cpu.mem := by
      rw [w45,i45Step h45.live]
      refine h45.same (len := 4) h45.live rfl rfl ?_ rfl rfl
      intro g v1 v2 v3 v4 v5 v6 v7
      cases g <;> first | rfl | contradiction
    obtain ⟨s53,w49⟩ : ∃ t, t = step i49 s49 := ⟨_,rfl⟩
    have h53 : At e s53 53 e.cpu.mem := by
      rw [w49,i49Step h49.live]
      refine h49.same (len := 4) h49.live rfl rfl ?_ rfl rfl
      intro g v1 v2 v3 v4 v5 v6 v7
      cases g <;> first | rfl | contradiction

    have cnt49 : s49.regs.get .rsi = addr (n+1) := by rw [w45,i45Step h45.live];exact cnt45
    have flag53 : Cc.ne.eval s53.flags = decide (¬n = 0) := by
      rw [w49,i49Step h49.live,cnt49]
      change (!Cc.e.eval (Flags.sub .q _ _ _)) = _
      rw [cc_eq]
      have t := countBound he
      have eq : addr (n+1) = 1 ↔ n = 0 := by
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n+1 < 2^64)]
        rw [show (1 : BitVec 64).toNat = 1 from rfl];omega
      simp only [eq,decide_not]
    obtain ⟨s55,w53⟩ : ∃ t, t = step i53 s53 := ⟨_,rfl⟩
    have fall53 : s53.rip + addr 2 = e.base + addr 55 := by rw [h53.pc,BitVec.add_assoc]; rfl
    have jump53 : s53.rip + addr 2 + (-33) = e.base + addr 22 := by rw [fall53,BitVec.add_assoc]; rfl
    have canon53 : canonical (s53.rip + addr 2 + (-33)) = true := by
      rw [jump53]
      exact ((loaded ha h53).2 ⟨22,by rw [bodySize]; decide⟩).1
    have eq53 : s55 = {s53 with rip := if ¬n = 0 then e.base+addr 22 else e.base+addr 55} := by
      rw [w53,i53,step_jcc .ne _ h53.live (fun _ => canon53)]
      simp only [flag53,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
      rw [jump53,fall53]
    have h55 : At e s55 (if ¬n = 0 then 22 else 55) e.cpu.mem := by
      rw [eq53]
      refine ⟨h53.live,?_,h53.memory,h53.regs,h53.direction,h53.fp⟩
      split <;> rfl
    have regs55 : s55.regs = s53.regs := by rw [eq53]
    rw [ite_not] at h55
    have tail := ih (i+1) (10*v+(b-48)) (by omega) ok s55 h55
      (by rw [regs55,w49,i49Step h49.live,w45,i45Step h45.live]
          change s45.regs.get .rdi + 1 = _
          rw [l45,← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm)
      (by rw [regs55,w49,i49Step h49.live]
          change s49.regs.get .rsi - 1 = _
          rw [cnt49];unfold addr;rw [BitVec.ofNat_add];bv_omega)
      (by rw [regs55,w49,i49Step h49.live,w45,i45Step h45.live]
          change s45.regs.get .rax = _
          rw [regs45,w40,i40Step h40.live]
          change s40.regs.get .rax + s40.regs.get .rcx = _
          rw [low,digit40]; exact (BitVec.ofNat_add ..).symm)
      (by rw [regs55,w49,i49Step h49.live,w45,i45Step h45.live]
          change s45.regs.get .r9 = _
          rw [regs45,w40,i40Step h40.live]
          change s40.regs.get .r9 = _
          rw [regs40,w35,i35Step h35.live];exact r9_35)
      (by rw [regs55,w49,i49Step h49.live,w45,i45Step h45.live]
          change s45.regs.get .r10 = _
          rw [regs45,w40,i40Step h40.live]
          change s40.regs.get .r10 = _
          rw [regs40,w35,i35Step h35.live]
          change s35.regs.get .r10 = _
          rw [regs35,w29,i29Step h29.live,w25,i25Step h25.live,w22,i22Step h22.live];exact outArg)
    have tail53 := prepend ha h53 (loaded ha h53) rfl (by decide) w53 rfl rfl rfl (items := []) rfl tail
    have tail49 := prepend ha h49 (loaded ha h49) rfl (by decide) w49 rfl rfl rfl (items := []) rfl tail53
    have tail45 := prepend ha h45 (loaded ha h45) rfl (by decide) w45 rfl rfl rfl (items := []) rfl tail49
    have tail43 := prepend ha h43 (loaded ha h43) rfl (by decide) w43 rfl rfl rfl (items := []) rfl tail45
    have tail40 := prepend ha h40 (loaded ha h40) rfl (by decide) w40 rfl rfl rfl (items := []) rfl tail43
    have tail38 := prepend ha h38 (loaded ha h38) rfl (by decide) w38 rfl rfl rfl (items := []) rfl tail40
    have tail35 := prepend ha h35 (loaded ha h35) rfl (by decide) w35 rfl rfl rfl (items := []) rfl tail38
    have tail33 := prepend ha h33 (loaded ha h33) rfl (by decide) w33 rfl rfl rfl (items := []) rfl tail35
    have tail29 := prepend ha h29 (loaded ha h29) rfl (by decide) w29 rfl rfl rfl (items := []) rfl tail33
    have tail25 := prepend ha h25 (loaded ha h25) rfl (by decide) w25 rfl rfl rfl (items := []) rfl tail29
    exact prepend ha h22 (loaded ha h22) rfl (by decide) w22 rfl rfl rfl obs22 tail25

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  let s0 := e.cpu
  have h0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  obtain ⟨s3,w0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  have h3 : At e s3 3 e.cpu.mem := by
    rw [w0,i0Step h0.live]
    refine h0.same (len := 3) h0.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6 v7
    cases g <;> first | rfl | contradiction
  obtain ⟨s6,w3⟩ : ∃ t, t = step i3 s3 := ⟨_,rfl⟩
  have h6 : At e s6 6 e.cpu.mem := by
    rw [w3,i3Step h3.live]
    refine h3.same (len := 3) h3.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6 v7
    cases g <;> first | rfl | contradiction

  have q : s0.regs.get .rsi = addr a.query := ha.2.argValues 1 (by simp [argsList])
  have obs0 : accessOf i0 s0 = [⟨false,addr a.query,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,q]
  have u : s3.regs.get .rsi = addr a.count := by
    rw [w0,i0Step h0.live]
    change s0.mem.readSize .q (s0.regs.get .rsi) = _
    rw [q,h0.memory,← he.countEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.queryFit
  have flag6 : Cc.e.eval s6.flags = decide (a.count = 0) := by
    rw [w3,i3Step h3.live,u]
    change Cc.e.eval (Flags.logic .q _ _ _) = _
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,← BitVec.toNat_inj,addr,Nat.mod_eq_of_lt (countBound he)]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (countBound he)]
  obtain ⟨s8,w6⟩ : ∃ t, t = step i6 s6 := ⟨_,rfl⟩
  have fall6 : s6.rip + addr 2 = e.base + addr 8 := by rw [h6.pc,BitVec.add_assoc]; rfl
  have jump6 : s6.rip + addr 2 + 53 = e.base + addr 61 := by rw [fall6,BitVec.add_assoc]; rfl
  have canon6 : canonical (s6.rip + addr 2 + 53) = true := by
    rw [jump6]
    exact ((loaded ha h6).2 ⟨61,by rw [bodySize]; decide⟩).1
  have eq6 : s8 = {s6 with rip := if a.count = 0 then e.base+addr 61 else e.base+addr 8} := by
    rw [w6,i6,step_jcc .e _ h6.live (fun _ => canon6)]
    simp only [flag6,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump6,fall6]
  have h8 : At e s8 (if a.count = 0 then 61 else 8) e.cpu.mem := by
    rw [eq6]
    refine ⟨h6.live,?_,h6.memory,h6.regs,h6.direction,h6.fp⟩
    split <;> rfl
  have regs8 : s8.regs = s6.regs := by rw [eq6]

  rw [ref_eq,trace,accesses]
  by_cases empty : a.count = 0
  · rw [ite_eq_left empty,ite_eq_left empty,ite_eq_left empty]
    rw [ite_eq_left empty] at h8
    have tail := fail he ha s8 h8
    have tail6 := prepend ha h6 (loaded ha h6) rfl (by decide) w6 rfl rfl rfl (items := []) rfl tail
    have tail3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail6
    exact prepend ha h0 (loaded ha h0) rfl (by decide) w0 rfl rfl rfl obs0 tail3

  rw [ite_eq_right empty,ite_eq_right empty,ite_eq_right empty]
  rw [ite_eq_right empty] at h8
  obtain ⟨s11,w8⟩ : ∃ t, t = step i8 s8 := ⟨_,rfl⟩
  have h11 : At e s11 11 e.cpu.mem := by
    rw [w8,i8Step h8.live]
    refine h8.same (len := 3) h8.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6 v7
    cases g <;> first | rfl | contradiction
  obtain ⟨s16,w11⟩ : ∃ t, t = step i11 s11 := ⟨_,rfl⟩
  have h16 : At e s16 16 e.cpu.mem := by
    rw [w11,i11Step h11.live]
    refine h11.same (len := 5) h11.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6 v7
    cases g <;> first | rfl | contradiction
  obtain ⟨s22,w16⟩ : ∃ t, t = step i16 s16 := ⟨_,rfl⟩
  have h22 : At e s22 22 e.cpu.mem := by
    rw [w16,i16Step h16.live]
    refine h16.same (len := 6) h16.live rfl rfl ?_ rfl rfl
    intro g v1 v2 v3 v4 v5 v6 v7
    cases g <;> first | rfl | contradiction

  have tail := loop he ha a.count 0 0 (Nat.zero_add _) (by decide) s22 (by rw [ite_eq_right empty]; exact h22)
    (by rw [w16,i16Step h16.live,w11,i11Step h11.live,w8,i8Step h8.live,Nat.add_zero]
        change s8.regs.get .rdi = _
        rw [regs8,w3,i3Step h3.live,w0,i0Step h0.live];exact ha.2.argValues 0 (by simp [argsList]))
    (by rw [w16,i16Step h16.live,w11,i11Step h11.live,w8,i8Step h8.live]
        change s8.regs.get .rsi = _
        rw [regs8,w3,i3Step h3.live];exact u)
    (by rw [w16,i16Step h16.live,w11,i11Step h11.live];rfl)
    (by rw [w16,i16Step h16.live];rfl)
    (by rw [w16,i16Step h16.live,w11,i11Step h11.live,w8,i8Step h8.live]
        change s8.regs.get .rdx = _
        rw [regs8,w3,i3Step h3.live,w0,i0Step h0.live];exact ha.2.argValues 2 (by simp [argsList]))
  have tail16 := prepend ha h16 (loaded ha h16) rfl (by decide) w16 rfl rfl rfl (items := []) rfl tail
  have tail11 := prepend ha h11 (loaded ha h11) rfl (by decide) w11 rfl rfl rfl (items := []) rfl tail16
  have tail8 := prepend ha h8 (loaded ha h8) rfl (by decide) w8 rfl rfl rfl (items := []) rfl tail11
  have tail6 := prepend ha h6 (loaded ha h6) rfl (by decide) w6 rfl rfl rfl (items := []) rfl tail8
  have tail3 := prepend ha h3 (loaded ha h3) rfl (by decide) w3 rfl rfl rfl (items := []) rfl tail6
  exact prepend ha h0 (loaded ha h0) rfl (by decide) w0 rfl rfl rfl obs0 tail3

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : contract.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)



private theorem allowed (e : Env) (m : Memory) (a : Args)
    (x : DataAccess) (h : x ∈ accesses e m a) :
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ j, j+1 ≤ a.count ∧ x = ⟨false,addr (a.left+j),1⟩) ∨
      x = ⟨false,addr a.query,8⟩ := by
  rw [accesses,List.mem_cons] at h
  rcases h with h|h
  · exact Or.inr (Or.inr (Or.inr h))
  have bad (hx : x ∈ failure e) : x = ⟨false,e.cpu.regs.get .rsp,8⟩ := by simpa [failure] using hx
  split at h
  case isTrue => exact Or.inl (bad h)
  suffices ∀ k d v, d+k ≤ a.count → x ∈ items e m a d v k →
      x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ j, j+1 ≤ a.count ∧ x = ⟨false,addr (a.left+j),1⟩) ∨
      x = ⟨false,addr a.query,8⟩ from this _ _ _ (by omega) h
  intro k
  induction k with
  | zero =>
    intro d v _ hx
    simp [items,exitData] at hx
    exact hx.symm.imp_right Or.inl
  | succ k ih =>
    intro d v fit hx
    rw [items,List.mem_cons] at hx
    rcases hx with hx|hx
    · exact Or.inr (Or.inr (Or.inl ⟨d,by omega,hx⟩))
    · split at hx
      · split at hx
        · dsimp only at hx
          split at hx
          · exact ih (d+1) _ (by omega) hx
          · exact Or.inl (bad hx)
        · exact Or.inl (bad hx)
      · exact Or.inl (bad hx)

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


  rcases allowed e m a x hraw with rfl | rfl | ⟨d,fit,rfl⟩ | rfl
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]; exact writeAccess he hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound : j < 1 := List.mem_range.mp hj
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.leftFit (by omega : d+j < a.count))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (within_of_add he.queryFit (List.mem_range.mp hj))

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn



private theorem pathSize (e : Env) (m : Memory) (a : Args) (n i v : Nat) :
    (path e m a i v n).length ≤ 11*n+3 := by
  induction n generalizing i v with
  | zero => simp [path,endLog]
  | succ n ih =>
    rw [path]
    split
    · split
      · dsimp only
        split
        · simp only [List.length_cons]
          have := ih (i+1) (10*v+(digit m a i-48))
          omega
        · simp [failLog]; omega
      · simp [failLog]; omega
    · simp [failLog]; omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := by
    unfold trace stepBound
    split
    · simp [failLog]
    · simp only [List.length_cons]
      have := pathSize e m a a.count 0 0
      omega
  have live : (trace e m a).map Prod.snd ≠ [] := by
    simp [trace]
  generalize trace e m a = tr at hrun len live
  obtain ⟨f,hr,hcl,hs,habi,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  have post : result m a (f.regs.get .rax).toNat f.mem.read := by
    unfold result
    rw [hs,mem]
    unfold ref
    cases reference (input m a 0 a.count) with
    | none => rfl
    | some n =>
      have h : n.toNat < 2^64 := n.toBitVec.isLt
      refine ⟨rfl,h,?_⟩
      exact (readLE_write8 e.cpu.mem a.out (addr n.toNat) he.outFits).trans
        (show (addr n.toNat).toNat = n.toNat from Nat.mod_eq_of_lt h)
  have frame (q : Val) (hq : ¬Within a.out 8 q) : f.mem.read q = m q := by
    rw [mem]
    cases ref m a with
    | none => exact ha.2.memory q
    | some n => exact (unchanged (e := e) (v := n) he q hq).trans (ha.2.memory q)
  refine ⟨{ result := post
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => frame q hq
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

  have agree (i : Nat) (lt : i < a.count) : digit m₁ a i = digit m₂ a i := by
    unfold digit byteAt
    rw [show addr (a.left+i) = addr a.left + addr i from BitVec.ofNat_add ..,
      hm _ (Or.inl (within_of_add he.leftFit lt)) (fun h => h)]
  have aux (k d v : Nat) (fit : d+k ≤ a.count) :
      path e₁ m₁ a d v k = path e₂ m₂ a d v k ∧ items e₁ m₁ a d v k = items e₂ m₂ a d v k := by
    induction k generalizing d v with
    | zero => simp [path,items,endLog,exitData,hp.1,hp.2.2.2.2.2.1]
    | succ k ih =>
      have same := ih (d+1) (10*v+(digit m₂ a d-48)) (by omega)
      have eq := agree d (by omega)
      simp only [path,items,failLog,failure,hp.1,hp.2.2.2.2.2.1,eq,same.1,same.2,and_self]
  have all := aux a.count 0 0 (by omega)
  simp only [trace,accesses,failLog,failure,hp.1,hp.2.2.2.2.2.1,all.1,all.2,and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.AppDecimal.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x22000, 0x30000, 0⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.left)).set .rsi (addr args.query)).set .rdx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (decide +kernel)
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
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 0 p ∨ Within 0x22000 8 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega


end Lantern.X86_64.AppDecimal
