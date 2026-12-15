import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternProofs.X86_64.lantern_seen_size.Products
import LanternProofs.X86_64.lantern_base64url.Steps
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AppIpv4
import LanternModels.X86_64.lantern_app_ipv4Image
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.AppIpv4

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppIpv4 Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 750000
set_option maxRecDepth 8192

private abbrev contract := spec


abbrev imageBytes := lantern_app_ipv4.bytes0

abbrev stepBound (_ : Memory) (a : Args) : Nat := 24*a.count+22



private def i0 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi, disp := 0 }), 3⟩
private def i3 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i5 : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
private def i8 : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
private def i11 : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩
private def i14 : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
private def i17 : Instr := ⟨.jcc .e 49, 2⟩
private def i19 : Instr := ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi }), 3⟩
private def i22 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm (46)), 4⟩
private def i26 : Instr := ⟨.jcc .e 40, 2⟩
private def i28 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm (48)), 4⟩
private def i32 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm (10)), 4⟩
private def i36 : Instr := ⟨.jcc .ae 92, 2⟩
private def i38 : Instr := ⟨.bin .cmp .q (.reg .r10) (.imm (3)), 4⟩
private def i42 : Instr := ⟨.jcc .ae 86, 2⟩
private def i44 : Instr := ⟨.lea .q .r9 { base := some .r9, index := some .r9, scale := .s4 }, 4⟩
private def i48 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .r9), 3⟩
private def i51 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩
private def i54 : Instr := ⟨.bin .add .q (.reg .r10) (.imm (1)), 4⟩
private def i58 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm (1)), 4⟩
private def i62 : Instr := ⟨.bin .sub .q (.reg .rsi) (.imm (1)), 4⟩
private def i66 : Instr := ⟨.jmp (.rel (-54)), 2⟩
private def i68 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩
private def i71 : Instr := ⟨.jcc .e 57, 2⟩
private def i73 : Instr := ⟨.bin .cmp .q (.reg .r9) (.imm (256)), 7⟩
private def i80 : Instr := ⟨.jcc .ae 48, 2⟩
private def i82 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 8), 4⟩
private def i86 : Instr := ⟨.shift .shl .q (.reg .r9) (.imm8 24), 4⟩
private def i90 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r9), 3⟩
private abbrev i93 := i14
private def i96 : Instr := ⟨.jcc .e 20, 2⟩
private def i98 : Instr := ⟨.bin .cmp .q (.reg .r8) (.imm (3)), 4⟩
private def i102 : Instr := ⟨.jcc .ae 26, 2⟩
private def i104 : Instr := ⟨.bin .add .q (.reg .r8) (.imm (1)), 4⟩
private abbrev i108 := i58
private abbrev i112 := i62
private def i116 : Instr := ⟨.jmp (.rel (-110)), 2⟩
private abbrev i118 := i98
private def i122 : Instr := ⟨.jcc .ne 6, 2⟩
private def i124 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private abbrev i127 := i3
private def i129 : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36
private def i130 : Instr := ⟨.mov .d (.reg .rax) (.imm (61)), 5⟩
private abbrev i135 := i129

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x48, 0x8b, 0x36]),
   (3, i3, [0x31, 0xc0]),
   (5, i5, [0x45, 0x31, 0xc0]),
   (8, i8, [0x45, 0x31, 0xc9]),
   (11, i11, [0x45, 0x31, 0xd2]),
   (14, i14, [0x48, 0x85, 0xf6]),
   (17, i17, [0x74, 0x31]),
   (19, i19, [0x0f, 0xb6, 0x0f]),
   (22, i22, [0x48, 0x83, 0xf9, 0x2e]),
   (26, i26, [0x74, 0x28]),
   (28, i28, [0x48, 0x83, 0xe9, 0x30]),
   (32, i32, [0x48, 0x83, 0xf9, 0x0a]),
   (36, i36, [0x73, 0x5c]),
   (38, i38, [0x49, 0x83, 0xfa, 0x03]),
   (42, i42, [0x73, 0x56]),
   (44, i44, [0x4f, 0x8d, 0x0c, 0x89]),
   (48, i48, [0x4d, 0x01, 0xc9]),
   (51, i51, [0x49, 0x01, 0xc9]),
   (54, i54, [0x49, 0x83, 0xc2, 0x01]),
   (58, i58, [0x48, 0x83, 0xc7, 0x01]),
   (62, i62, [0x48, 0x83, 0xee, 0x01]),
   (66, i66, [0xeb, 0xca]),
   (68, i68, [0x4d, 0x85, 0xd2]),
   (71, i71, [0x74, 0x39]),
   (73, i73, [0x49, 0x81, 0xf9, 0x00, 0x01, 0x00, 0x00]),
   (80, i80, [0x73, 0x30]),
   (82, i82, [0x48, 0xc1, 0xe8, 0x08]),
   (86, i86, [0x49, 0xc1, 0xe1, 0x18]),
   (90, i90, [0x4c, 0x01, 0xc8]),
   (93, i93, [0x48, 0x85, 0xf6]),
   (96, i96, [0x74, 0x14]),
   (98, i98, [0x49, 0x83, 0xf8, 0x03]),
   (102, i102, [0x73, 0x1a]),
   (104, i104, [0x49, 0x83, 0xc0, 0x01]),
   (108, i108, [0x48, 0x83, 0xc7, 0x01]),
   (112, i112, [0x48, 0x83, 0xee, 0x01]),
   (116, i116, [0xeb, 0x92]),
   (118, i118, [0x49, 0x83, 0xf8, 0x03]),
   (122, i122, [0x75, 0x06]),
   (124, i124, [0x48, 0x89, 0x02]),
   (127, i127, [0x31, 0xc0]),
   (129, i129, [0xc3]),
   (130, i130, [0xb8, 0x3d, 0x00, 0x00, 0x00]),
   (135, i135, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 136 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .r8 → g ≠ .rdi → g ≠ .rcx → g ≠ .r9 → g ≠ .r10 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .r8 → g ≠ .rdi → g ≠ .rcx → g ≠ .r9 → g ≠ .r10 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hx hd he8 h9 h10 => (regs g hg hc hx hd he8 h9 h10).trans (h.regs g hg hc hx hd he8 h9 h10),
    direction.trans h.direction, fp.trans h.fp⟩

private theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step i127 s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i127, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

private theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step i129 s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i129, Lantern.Proofs.X86_64.lantern_app_fork.i36,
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
    X86.step i124 s =
      (s.writeMem .q (s.regs.get .rdx) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i124, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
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
    (fits : i + op.len ≤ 136) (ht : t = step op s)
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
    (v : Option Nat) (i : Nat) (op : instrAt i = some i129) (bound : i+1 ≤ 136)
    (s : Cpu) (p : At e s i (output e a v)) (zero : (s.regs.get .rax).toNat = status v) :
    Runs e a s v [(e.base + addr i,i129)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    cases v with
    | none => rfl
    | some n => exact unchanged he _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw)
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step i129 s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rsi ∧ g ≠ .r8 ∧ g ≠ .rdi ∧ g ≠ .rcx ∧ g ≠ .r9 ∧ g ≠ .r10 := by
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
    change x ∈ [(s,i129)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem setFlag {e : Env} {a : Args} {m : Memory} (_ha : admitted e m a)
    (i v : Nat) (s b : Cpu) (p : At e s i e.cpu.mem) (hb : b = step i124 s)
    (val : s.regs.get .rax = addr v) (outArg : s.regs.get .rdx = addr a.out) :
    At e b (i+3) (output e a v) ∧ accessOf i124 s = [⟨true,addr a.out,8⟩] := by
  rw [hb,storeStep p.live]
  refine ⟨⟨p.live,?_,?_,p.regs,p.direction,p.fp⟩,?_⟩
  · change s.rip + addr 3 = _
    rw [p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · change s.mem.writeSize .q _ _ = _
    rw [p.memory,outArg,val]; rfl
  · simp [accessOf,dataAccesses,operandAccess,i124,Ea.addr,Ea.offset,outArg]

private theorem zeroed {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step i127 s) :
    At e b (i+2) mem ∧ b.regs.get .rax = 0 := by
  obtain ⟨l,m,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  rw [hb]
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ _ _ _ => g x hx) df (zeroFP h.live),v⟩


private def exitData (e : Env) (a : Args) : List DataAccess :=
  [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩]


private def endLog (e : Env) : Log :=
  [(e.base+124,i124),(e.base+127,i127),(e.base+129,i129)]

private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 124 e.cpu.mem)
    (v : Nat) (val : b.regs.get .rax = addr v) (outArg : b.regs.get .rdx = addr a.out) :
    Runs e a b (some v) (endLog e) (exitData e a) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i124 b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step i127 c := ⟨_,rfl⟩
  obtain ⟨C,w⟩ := setFlag ha 124 v b c B hc val outArg
  obtain ⟨D,z⟩ := zeroed C hd
  have last := done he ha (some v) 129 rfl (by decide) d D (by rw [z];rfl)
  have clear := prepend ha C (C.memory.symm ▸ afterStore he ha v) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl last
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w clear



private def failLog (e : Env) : Log := [(e.base+130,i130),(e.base+135,i135)]

private theorem fail {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (b : Cpu) (B : At e b 130 e.cpu.mem) :
    Runs e a b none (failLog e) [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  let c := step i130 b
  have live : b.stopped = false := by simp [Cpu.stopped,B.live]
  have op : c = (b.setReg .d .rax 61).setRip (b.rip+5) := by
    simp [c,X86.step,i130,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand]
    rfl
  have C : At e c 135 e.cpu.mem := by
    rw [op]
    refine B.same (len := 5) B.live rfl rfl ?_ rfl rfl
    intro g ng h1 h2 h3 h4 h5 h6
    cases g <;> first | rfl | contradiction
  have statusOk : (c.regs.get .rax).toNat = status none := by
    rw [op]
    rfl
  have last := done he ha none 135 rfl (by decide) c C statusOk
  exact prepend ha B (loaded ha B) (op := i130) rfl (by decide) rfl rfl rfl rfl (items := []) rfl last

private theorem ccBelow (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def]

private theorem chooseVal (P : Prop) [Decidable P] (x y : Val) :
    (if decide P then x else y) = (if P then x else y) := by by_cases hp : P <;> simp [hp]

private theorem i19Step {s : Cpu} (h : s.ms = none) :
    X86.step i19 s =
      (s.setReg .q .rcx ((s.mem.read (s.regs.get .rdi)).setWidth 64)).setRip (s.rip + 3) := by
  have h' := Lantern.Proofs.X86_64.lantern_base64url.step_movzx_d_b s h .rcx { base := some .rdi } 3 rfl
  rw [i19,h']
  simp [Ea.addr,Ea.offset,Cpu.setReg,Cpu.setRip,Value.writeView_q]

private theorem i44Step {s : Cpu} (h : s.ms = none) :
    step i44 s = (s.setReg .q .r9 (s.regs.get .r9 + s.regs.get .r9 * 4)).setRip (s.rip+4) := by
  have live : s.stopped = false := by simp [Cpu.stopped,h]
  simp [step,i44,live,Op.lockIllegal,Ea.addr,Ea.offset,show Scale.s4.toVal = 4 from rfl]
  <;> rfl

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s =
      (s.setReg .q .rsi ((s.mem.readSize .q (s.regs.get .rsi + addr 0)))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i3Step {s : Cpu} (h : s.ms = none) :
    X86.step i3 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i5Step {s : Cpu} (h : s.ms = none) :
    X86.step i5 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r8 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i5,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i8Step {s : Cpu} (h : s.ms = none) :
    X86.step i8 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r9 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i11Step {s : Cpu} (h : s.ms = none) :
    X86.step i11 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .r10 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i28Step {s : Cpu} (h : s.ms = none) :
    X86.step i28 s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rcx) (48#64) s.flags)).setReg .q .rcx (s.regs.get .rcx - 48#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i28,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i48Step {s : Cpu} (h : s.ms = none) :
    X86.step i48 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .r9) s.flags)).setReg .q .r9 (s.regs.get .r9 + s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i48,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i51Step {s : Cpu} (h : s.ms = none) :
    X86.step i51 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rcx) s.flags)).setReg .q .r9 (s.regs.get .r9 + s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i51,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i54Step {s : Cpu} (h : s.ms = none) :
    X86.step i54 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r10) (1#64) s.flags)).setReg .q .r10 (s.regs.get .r10 + 1#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i54,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i58Step {s : Cpu} (h : s.ms = none) :
    X86.step i58 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rdi) (1#64) s.flags)).setReg .q .rdi (s.regs.get .rdi + 1#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i58,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i62Step {s : Cpu} (h : s.ms = none) :
    X86.step i62 s =
      ((s.setFlags (Flags.sub .q (s.regs.get .rsi) (1#64) s.flags)).setReg .q .rsi (s.regs.get .rsi - 1#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i62,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i90Step {s : Cpu} (h : s.ms = none) :
    X86.step i90 s =
      ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .r9) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i90,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i104Step {s : Cpu} (h : s.ms = none) :
    X86.step i104 s =
      ((s.setFlags (Flags.add .q (s.regs.get .r8) (1#64) s.flags)).setReg .q .r8 (s.regs.get .r8 + 1#64)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i104,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl


open Lantern.Proofs.X86_64.lantern_trie_hp (shifted shrStep shlStep)

private theorem i14Step {s : Cpu} (h : s.ms = none) :
    X86.step i14 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rsi) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i14,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]

private theorem i68Step {s : Cpu} (h : s.ms = none) :
    X86.step i68 s =
      (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i68,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q]

private theorem i22Step {s : Cpu} (h : s.ms = none) :
    X86.step i22 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rcx) (46#64) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i22,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i32Step {s : Cpu} (h : s.ms = none) :
    X86.step i32 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rcx) (10#64) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i32,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i38Step {s : Cpu} (h : s.ms = none) :
    X86.step i38 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) (3#64) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i38,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i73Step {s : Cpu} (h : s.ms = none) :
    X86.step i73 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r9) (256#64) s.flags)).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i73,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem i98Step {s : Cpu} (h : s.ms = none) :
    X86.step i98 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r8) (3#64) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i98,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,trunc_q]
  <;> rfl

private theorem shifted_rax {e : Env} {s : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (kind : ShiftKind) (bits : Nat) (v : Val) :
    let b := shifted s kind .rax bits v 4
    At e b (i+4) mem ∧ b.regs.get .rax = v ∧ ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  intro b
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | contradiction
  · intro g hg
    cases g <;> first | rfl | contradiction

private theorem shifted_r9 {e : Env} {s : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (kind : ShiftKind) (bits : Nat) (v : Val) :
    let b := shifted s kind .r9 bits v 4
    At e b (i+4) mem ∧ b.regs.get .r9 = v ∧ ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  intro b
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | contradiction
  · intro g hg
    cases g <;> first | rfl | contradiction

private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .rsi = ((s.mem.readSize .q (s.regs.get .rsi + addr 0))) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | exact (hi rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i3Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i3Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i5Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i5 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (0) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i5Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i8Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i8 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (0) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i8Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i11Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i11 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (0) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i11Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i14Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i14 s) :
    At e b (i+3) mem ∧ Cc.eval .e b.flags = decide (s.regs.get .rsi = 0#64) ∧ b.regs = s.regs := by
  rw [hb,i14Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem i19Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i19 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = ((s.mem.read (s.regs.get .rdi)).setWidth 64) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i19Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | exact (hc rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i22Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i22 s) :
    At e b (i+4) mem ∧ Cc.eval .e b.flags = decide (s.regs.get .rcx = 46#64) ∧ b.regs = s.regs := by
  rw [hb,i22Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  exact cc_eq _ _ _

private theorem i28Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i28 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx - 48#64) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i28Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | exact (hc rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i32Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i32 s) :
    At e b (i+4) mem ∧ Cc.eval .ae b.flags = decide ((10#64).toNat ≤ (s.regs.get .rcx).toNat) ∧ b.regs = s.regs := by
  rw [hb,i32Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
  rw [ccBelow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,Nat.not_lt,decide_eq_true_eq]

private theorem i38Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i38 s) :
    At e b (i+4) mem ∧ Cc.eval .ae b.flags = decide ((3#64).toNat ≤ (s.regs.get .r10).toNat) ∧ b.regs = s.regs := by
  rw [hb,i38Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
  rw [ccBelow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,Nat.not_lt,decide_eq_true_eq]

private theorem i44Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i44 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + s.regs.get .r9 * 4) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i44Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i48Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i48 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + s.regs.get .r9) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i48Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i51Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i51 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + s.regs.get .rcx) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i51Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | exact (h9 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i54Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i54 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 + 1#64) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i54Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | exact (h10 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i58Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i58 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + 1#64) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i58Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | exact (hd rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i62Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i62 s) :
    At e b (i+4) mem ∧ b.regs.get .rsi = (s.regs.get .rsi - 1#64) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i62Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | exact (hi rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i68Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i68 s) :
    At e b (i+3) mem ∧ Cc.eval .e b.flags = decide (s.regs.get .r10 = 0#64) ∧ b.regs = s.regs := by
  rw [hb,i68Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem i73Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i73 s) :
    At e b (i+7) mem ∧ Cc.eval .ae b.flags = decide ((256#64).toNat ≤ (s.regs.get .r9).toNat) ∧ b.regs = s.regs := by
  rw [hb,i73Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
  rw [ccBelow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,Nat.not_lt,decide_eq_true_eq]

private theorem i82Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i82 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.regs.get .rax >>> (8 : Nat)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have eq : step i82 s = shifted s .shr .rax 8 (s.regs.get .rax >>> (8 : Nat)) 4 :=
    shrStep s .rax 8 8 4 h.live (by decide) (by decide)
  rw [hb,eq]
  exact shifted_rax h _ _ _

private theorem i86Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i86 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (s.regs.get .r9 <<< (24 : Nat)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  have eq : step i86 s = shifted s .shl .r9 24 (s.regs.get .r9 <<< (24 : Nat)) 4 :=
    shlStep s .r9 24 24 4 h.live (by decide) (by decide)
  rw [hb,eq]
  exact shifted_r9 h _ _ _

private theorem i90Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i90 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax + s.regs.get .r9) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i90Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | exact (ha rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i98Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i98 s) :
    At e b (i+4) mem ∧ Cc.eval .ae b.flags = decide ((3#64).toNat ≤ (s.regs.get .r8).toNat) ∧ b.regs = s.regs := by
  rw [hb,i98Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,?_,rfl⟩
  change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
  rw [ccBelow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,Nat.not_lt,decide_eq_true_eq]

private theorem i104Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i104 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.regs.get .r8 + 1#64) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i104Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g ha hi h8 hd hc h9 h10
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem jump17 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 17 e.cpu.mem) (ht : t = step i17 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 68 else 19) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 19 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + 49 = e.base + addr 68 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 49) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨68,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 68 else e.base+addr 19} := by
    rw [ht,i17,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump26 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 26 e.cpu.mem) (ht : t = step i26 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 68 else 28) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 28 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + 40 = e.base + addr 68 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 40) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨68,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 68 else e.base+addr 28} := by
    rw [ht,i26,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump36 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 36 e.cpu.mem) (ht : t = step i36 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 130 else 38) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 38 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + 92 = e.base + addr 130 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 92) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨130,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 130 else e.base+addr 38} := by
    rw [ht,i36,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump42 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 42 e.cpu.mem) (ht : t = step i42 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 130 else 44) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 44 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + 86 = e.base + addr 130 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 86) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨130,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 130 else e.base+addr 44} := by
    rw [ht,i42,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump66 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 66 e.cpu.mem) (ht : t = step i66 s) :
    At e t 14 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-54) = e.base + addr 14 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-54)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨14,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i66,step_jmp_rel (-54) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem jump71 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 71 e.cpu.mem) (ht : t = step i71 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 130 else 73) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 73 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + 57 = e.base + addr 130 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 57) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨130,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 130 else e.base+addr 73} := by
    rw [ht,i71,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump80 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 80 e.cpu.mem) (ht : t = step i80 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 130 else 82) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 82 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + 48 = e.base + addr 130 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 48) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨130,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 130 else e.base+addr 82} := by
    rw [ht,i80,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump96 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 96 e.cpu.mem) (ht : t = step i96 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 118 else 98) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 98 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + 20 = e.base + addr 118 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 20) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨118,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 118 else e.base+addr 98} := by
    rw [ht,i96,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump102 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 102 e.cpu.mem) (ht : t = step i102 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 130 else 104) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 104 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + 26 = e.base + addr 130 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 26) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨130,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 130 else e.base+addr 104} := by
    rw [ht,i102,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem jump116 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 116 e.cpu.mem) (ht : t = step i116 s) :
    At e t 8 e.cpu.mem ∧ t.regs = s.regs := by
  have jump : s.rip + addr 2 + (-110) = e.base + addr 8 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (-110)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨8,by rw [bodySize]; decide⟩).1
  have live : Live s := h.live
  rw [ht,i116,step_jmp_rel (-110) live canon]
  refine ⟨⟨h.live,jump,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
  exact h.fp


private theorem jump122 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 122 e.cpu.mem) (ht : t = step i122 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ne s.flags = decide P) :
    At e t (if P then 130 else 124) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 124 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + 6 = e.base + addr 130 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + 6) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨130,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 130 else e.base+addr 124} := by
    rw [ht,i122,step_jcc .ne _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private def failure (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]

def path (e : Env) (m : Memory) (a : Args) : Nat → Nat → Nat → Nat → Nat → Nat → Log
  | _, _, g, v, d, 0 =>
    (e.base+addr 14,i14) :: (e.base+addr 17,i17) :: (e.base+addr 68,i68) :: (e.base+addr 71,i71) :: (if d = 0 then failLog e else
        (e.base+addr 73,i73) :: (e.base+addr 80,i80) :: (if v < 256 then
          (e.base+addr 82,i82) :: (e.base+addr 86,i86) :: (e.base+addr 90,i90) :: (e.base+addr 93,i93) ::
        (e.base+addr 96,i96) :: (e.base+addr 118,i118) :: (e.base+addr 122,i122) :: (if g = 3 then endLog e else failLog e)
        else failLog e))
  | i, p, g, v, d, n+1 =>
    let b := digit m a i
    (e.base+addr 14,i14) :: (e.base+addr 17,i17) :: (e.base+addr 19,i19) :: (e.base+addr 22,i22) ::
        (e.base+addr 26,i26) :: (if b = 46 then
      (e.base+addr 68,i68) :: (e.base+addr 71,i71) :: (if d = 0 then failLog e else
        (e.base+addr 73,i73) :: (e.base+addr 80,i80) :: (if v < 256 then
          (e.base+addr 82,i82) :: (e.base+addr 86,i86) :: (e.base+addr 90,i90) :: (e.base+addr 93,i93) ::
        (e.base+addr 96,i96) :: (e.base+addr 98,i98) :: (e.base+addr 102,i102) :: (if g < 3 then
            (e.base+addr 104,i104) :: (e.base+addr 108,i108) :: (e.base+addr 112,i112) :: (e.base+addr 116,i116) ::
        (e.base+addr 8,i8) :: (e.base+addr 11,i11) :: path e m a (i+1) (pack p v) (g+1) 0 0 n
          else failLog e)
        else failLog e))
    else
      (e.base+addr 28,i28) :: (e.base+addr 32,i32) :: (e.base+addr 36,i36) :: (if 48 ≤ b ∧ b ≤ 57 then
        (e.base+addr 38,i38) :: (e.base+addr 42,i42) :: (if d < 3 then
          (e.base+addr 44,i44) :: (e.base+addr 48,i48) :: (e.base+addr 51,i51) :: (e.base+addr 54,i54) ::
        (e.base+addr 58,i58) :: (e.base+addr 62,i62) :: (e.base+addr 66,i66) :: path e m a (i+1) p g (10*v+(b-48)) (d+1) n
        else failLog e)
      else failLog e))

def trace (e : Env) (m : Memory) (a : Args) :=
  (e.base+addr 0,i0) :: (e.base+addr 3,i3) :: (e.base+addr 5,i5) :: (e.base+addr 8,i8) ::
        (e.base+addr 11,i11) :: path e m a 0 0 0 0 0 a.count

def items (e : Env) (m : Memory) (a : Args) : Nat → Nat → Nat → Nat → Nat → Nat → List DataAccess
  | _, _, g, v, d, 0 =>
    (if d = 0 then failure e else
        (if v < 256 then
          (if g = 3 then exitData e a else failure e)
        else failure e))
  | i, p, g, v, d, n+1 =>
    let b := digit m a i
    ⟨false,addr (a.left+i),1⟩ :: (if b = 46 then
      (if d = 0 then failure e else
        (if v < 256 then
          (if g < 3 then
            items e m a (i+1) (pack p v) (g+1) 0 0 n
          else failure e)
        else failure e))
    else
      (if 48 ≤ b ∧ b ≤ 57 then
        (if d < 3 then
          items e m a (i+1) p g (10*v+(b-48)) (d+1) n
        else failure e)
      else failure e))

def accesses (e : Env) (m : Memory) (a : Args) :=
  ⟨false,addr a.query,8⟩ :: items e m a 0 0 0 0 0 a.count

private theorem digitBound (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    digit m a i < 256 := (m (addr (a.left+i))).isLt

private theorem castDigit (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    (m (addr (a.left+i))).zeroExtend 64 = addr (digit m a i) := by
  apply BitVec.eq_of_toNat_eq
  unfold BitVec.zeroExtend
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  rfl


private theorem natWord (v : Nat) (lt : v < 2^64) : (addr v).toNat = v := Nat.mod_eq_of_lt lt

private theorem subOne (n : Nat) : addr (n+1) - 1#64 = addr n := by
  unfold addr
  rw [BitVec.ofNat_add,show BitVec.ofNat 64 1 = 1 from rfl,BitVec.add_sub_cancel]

private theorem outReg {e : Env} {m : Memory} {a : Args} {s : Cpu} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) : s.regs.get .rdx = addr a.out :=
  (h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (ha.2.argValues 2 (by simp [argsList]))

private theorem appendDigit {v b : Nat} (ok : 48 ≤ b) :
    let x := addr v + addr v * 4
    x + x + (addr b - 48#64) = addr (10*v+(b-48)) := by
  intro x
  rw [← digitStep ok]
  unfold x
  bv_omega

private def Chain (e : Env) (m : Memory) (a : Args) (i p g v d n : Nat) : Prop :=
  ∀ s, At e s 14 e.cpu.mem → s.regs.get .rdi = addr (a.left+i) → s.regs.get .rsi = addr n →
    s.regs.get .rax = addr p → s.regs.get .r8 = addr g →
    s.regs.get .r9 = addr v → s.regs.get .r10 = addr d →
    Runs e a s (scan m a i p g v d n) (path e m a i p g v d n) (items e m a i p g v d n)

private theorem reset {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
    (n i p g : Nat) (next : Chain e m a i p g 0 0 n)
    (s8 : Cpu) (h8 : At e s8 8 e.cpu.mem)
    (ptr : s8.regs.get .rdi = addr (a.left+i)) (rem : s8.regs.get .rsi = addr n)
    (acc : s8.regs.get .rax = addr p) (groups : s8.regs.get .r8 = addr g) :
    Runs e a s8 (scan m a i p g 0 0 n)
      ((e.base+addr 8,i8) :: (e.base+addr 11,i11) :: path e m a i p g 0 0 n) (items e m a i p g 0 0 n) := by
  obtain ⟨s11,eq8⟩ : ∃ b, b = step i8 s8 := ⟨_,rfl⟩
  obtain ⟨h11,set8,keep8⟩ := i8Write h8 eq8
  have val8 : s11.regs.get .r9 = addr 0 := by
    rw [set8]
    <;> rfl
  obtain ⟨s14,eq11⟩ : ∃ b, b = step i11 s11 := ⟨_,rfl⟩
  obtain ⟨h14,set11,keep11⟩ := i11Write h11 eq11
  have val11 : s14.regs.get .r10 = addr 0 := by
    rw [set11]
    <;> rfl
  have tail := next s14 h14
    (by rw [keep11 .rdi (by decide),keep8 .rdi (by decide),ptr])
    (by rw [keep11 .rsi (by decide),keep8 .rsi (by decide),rem])
    (by rw [keep11 .rax (by decide),keep8 .rax (by decide),acc])
    (by rw [keep11 .r8 (by decide),keep8 .r8 (by decide),groups])
    (by rw [keep11 .r9 (by decide),val8])
    (by rw [val11])
  have run11 := prepend ha h11 (loaded ha h11) (op := i11) rfl (by decide) eq11 rfl rfl rfl (items := []) rfl tail
  have run8 := prepend ha h8 (loaded ha h8) (op := i8) rfl (by decide) eq8 rfl rfl rfl (items := []) rfl run11
  exact run8

set_option maxHeartbeats 2200000 in
private theorem loop {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n i p g v d : Nat) (total : i+n = a.count) (bp : p < 2^32) (bg : g ≤ 3)
    (bv : v < 10^d) (bd : d ≤ 3) : Chain e m a i p g v d n := by
  induction n generalizing i p g v d with
  | zero =>
    intro s14 h14 ptr rem acc groups num digits
    have bound := countBound he
    have vv : v < 1000 := Nat.lt_of_lt_of_le bv (Nat.pow_le_pow_right (by decide : 0 < 10) bd)
    simp only [scan,path,items]
    obtain ⟨s17,eq14⟩ : ∃ b, b = step i14 s14 := ⟨_,rfl⟩
    obtain ⟨h17,set14,regs14⟩ := i14Write h14 eq14
    obtain ⟨s19,eq17⟩ : ∃ b, b = step i17 s17 := ⟨_,rfl⟩
    obtain ⟨h19,regs17⟩ := jump17 ha h17 eq17 (True) (by
      rw [set14]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq]
      rw [rem];exact iff_true_intro rfl)
    rw [ite_eq_left trivial] at h19
    let s68 := s19
    have h68 : At e s68 68 e.cpu.mem := h19
    obtain ⟨s71,eq68⟩ : ∃ b, b = step i68 s68 := ⟨_,rfl⟩
    obtain ⟨h71,set68,regs68⟩ := i68Write h68 eq68
    obtain ⟨s73,eq71⟩ : ∃ b, b = step i71 s71 := ⟨_,rfl⟩
    obtain ⟨h73,regs71⟩ := jump71 ha h71 eq71 (d = 0) (by
      rw [set68]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq]
      rw [regs17,regs14,digits,← BitVec.toNat_inj,natWord d (by omega)];rfl)
    by_cases empty : d = 0
    case pos =>
      rw [ite_eq_left empty] at h73
      simp only [ite_eq_left empty]
      have tail := fail he ha _ h73
      have run71 := prepend ha h71 (loaded ha h71) (op := i71) rfl (by decide) eq71 rfl rfl rfl (items := []) rfl tail
      have run68 := prepend ha h68 (loaded ha h68) (op := i68) rfl (by decide) eq68 rfl rfl rfl (items := []) rfl run71
      have run17 := prepend ha h17 (loaded ha h17) (op := i17) rfl (by decide) eq17 rfl rfl rfl (items := []) rfl run68
      have run14 := prepend ha h14 (loaded ha h14) (op := i14) rfl (by decide) eq14 rfl rfl rfl (items := []) rfl run17
      exact run14
    rw [ite_eq_right empty] at h73
    simp only [ite_eq_right empty]
    obtain ⟨s80,eq73⟩ : ∃ b, b = step i73 s73 := ⟨_,rfl⟩
    obtain ⟨h80,set73,regs73⟩ := i73Write h73 eq73
    obtain ⟨s82,eq80⟩ : ∃ b, b = step i80 s80 := ⟨_,rfl⟩
    obtain ⟨h82,regs80⟩ := jump80 ha h80 eq80 (¬ v < 256) (by
      rw [set73]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq]
      rw [regs71,regs68,regs17,regs14,num,natWord v (by omega),Nat.not_lt];rfl)
    by_cases ok : v < 256
    case neg =>
      rw [ite_eq_left ok] at h82
      simp only [ite_eq_right ok]
      have tail := fail he ha _ h82
      have run80 := prepend ha h80 (loaded ha h80) (op := i80) rfl (by decide) eq80 rfl rfl rfl (items := []) rfl tail
      have run73 := prepend ha h73 (loaded ha h73) (op := i73) rfl (by decide) eq73 rfl rfl rfl (items := []) rfl run80
      have run71 := prepend ha h71 (loaded ha h71) (op := i71) rfl (by decide) eq71 rfl rfl rfl (items := []) rfl run73
      have run68 := prepend ha h68 (loaded ha h68) (op := i68) rfl (by decide) eq68 rfl rfl rfl (items := []) rfl run71
      have run17 := prepend ha h17 (loaded ha h17) (op := i17) rfl (by decide) eq17 rfl rfl rfl (items := []) rfl run68
      have run14 := prepend ha h14 (loaded ha h14) (op := i14) rfl (by decide) eq14 rfl rfl rfl (items := []) rfl run17
      exact run14
    rw [ite_eq_right (not_not_intro ok)] at h82
    simp only [ite_eq_left ok]
    obtain ⟨s86,eq82⟩ : ∃ b, b = step i82 s82 := ⟨_,rfl⟩
    obtain ⟨h86,set82,keep82⟩ := i82Write h82 eq82
    have val82 : s86.regs.get .rax = addr p >>> (8 : Nat) := by
      rw [set82,regs80,regs73,regs71,regs68,regs17,regs14,acc]
      <;> rfl
    obtain ⟨s90,eq86⟩ : ∃ b, b = step i86 s86 := ⟨_,rfl⟩
    obtain ⟨h90,set86,keep86⟩ := i86Write h86 eq86
    have val86 : s90.regs.get .r9 = addr v <<< (24 : Nat) := by
      rw [set86,keep82 .r9 (by decide),regs80,regs73,regs71,regs68,regs17,regs14,num]
      <;> rfl
    obtain ⟨s93,eq90⟩ : ∃ b, b = step i90 s90 := ⟨_,rfl⟩
    obtain ⟨h93,set90,keep90⟩ := i90Write h90 eq90
    have val90 : s93.regs.get .rax = addr (pack p v) := by
      rw [set90,keep86 .rax (by decide),val82,val86]
      rw [shiftPack bp]
      <;> rfl
    obtain ⟨s96,eq93⟩ : ∃ b, b = step i93 s93 := ⟨_,rfl⟩
    obtain ⟨h96,set93,regs93⟩ := i14Write h93 eq93
    obtain ⟨s98,eq96⟩ : ∃ b, b = step i96 s96 := ⟨_,rfl⟩
    obtain ⟨h98,regs96⟩ := jump96 ha h96 eq96 (True) (by
      rw [set93]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq]
      rw [keep90 .rsi (by decide),keep86 .rsi (by decide),keep82 .rsi (by decide),regs80,regs73,regs71,regs68,regs17,regs14,rem];exact iff_true_intro rfl)
    rw [ite_eq_left trivial] at h98
    let s118 := s98
    have h118 : At e s118 118 e.cpu.mem := h98
    obtain ⟨s122,eq118⟩ : ∃ b, b = step i118 s118 := ⟨_,rfl⟩
    obtain ⟨h122,set118,regs118⟩ := i98Write h118 eq118
    obtain ⟨s124,eq122⟩ : ∃ b, b = step i122 s122 := ⟨_,rfl⟩
    obtain ⟨h124,regs122⟩ := jump122 ha h122 eq122 (¬ g = 3) (by
      change (!Cc.eval .e s122.flags) = _
      have eqFlag : Cc.eval .e s122.flags = decide (s118.regs.get .r8 = 3#64) := by
        rw [eq118,i98Step h118.live]
        exact cc_eq _ _ _
      rw [eqFlag,regs96,regs93,keep90 .r8 (by decide),keep86 .r8 (by decide),keep82 .r8 (by decide),regs80,regs73,regs71,regs68,regs17,regs14,groups]
      apply Bool.eq_iff_iff.mpr
      rw [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,← BitVec.toNat_inj,natWord g (by omega)];rfl)
    by_cases last : g = 3
    case neg =>
      rw [ite_eq_left last] at h124
      simp only [ite_eq_right last]
      have tail := fail he ha _ h124
      have run122 := prepend ha h122 (loaded ha h122) (op := i122) rfl (by decide) eq122 rfl rfl rfl (items := []) rfl tail
      have run118 := prepend ha h118 (loaded ha h118) (op := i118) rfl (by decide) eq118 rfl rfl rfl (items := []) rfl run122
      have run96 := prepend ha h96 (loaded ha h96) (op := i96) rfl (by decide) eq96 rfl rfl rfl (items := []) rfl run118
      have run93 := prepend ha h93 (loaded ha h93) (op := i93) rfl (by decide) eq93 rfl rfl rfl (items := []) rfl run96
      have run90 := prepend ha h90 (loaded ha h90) (op := i90) rfl (by decide) eq90 rfl rfl rfl (items := []) rfl run93
      have run86 := prepend ha h86 (loaded ha h86) (op := i86) rfl (by decide) eq86 rfl rfl rfl (items := []) rfl run90
      have run82 := prepend ha h82 (loaded ha h82) (op := i82) rfl (by decide) eq82 rfl rfl rfl (items := []) rfl run86
      have run80 := prepend ha h80 (loaded ha h80) (op := i80) rfl (by decide) eq80 rfl rfl rfl (items := []) rfl run82
      have run73 := prepend ha h73 (loaded ha h73) (op := i73) rfl (by decide) eq73 rfl rfl rfl (items := []) rfl run80
      have run71 := prepend ha h71 (loaded ha h71) (op := i71) rfl (by decide) eq71 rfl rfl rfl (items := []) rfl run73
      have run68 := prepend ha h68 (loaded ha h68) (op := i68) rfl (by decide) eq68 rfl rfl rfl (items := []) rfl run71
      have run17 := prepend ha h17 (loaded ha h17) (op := i17) rfl (by decide) eq17 rfl rfl rfl (items := []) rfl run68
      have run14 := prepend ha h14 (loaded ha h14) (op := i14) rfl (by decide) eq14 rfl rfl rfl (items := []) rfl run17
      exact run14
    rw [ite_eq_right (not_not_intro last)] at h124
    simp only [ite_eq_left last]
    have tail := finish he ha s124 h124 (pack p v)
      (by rw [regs122,regs118,regs96,regs93,val90]) (outReg ha h124)
    have run122 := prepend ha h122 (loaded ha h122) (op := i122) rfl (by decide) eq122 rfl rfl rfl (items := []) rfl tail
    have run118 := prepend ha h118 (loaded ha h118) (op := i118) rfl (by decide) eq118 rfl rfl rfl (items := []) rfl run122
    have run96 := prepend ha h96 (loaded ha h96) (op := i96) rfl (by decide) eq96 rfl rfl rfl (items := []) rfl run118
    have run93 := prepend ha h93 (loaded ha h93) (op := i93) rfl (by decide) eq93 rfl rfl rfl (items := []) rfl run96
    have run90 := prepend ha h90 (loaded ha h90) (op := i90) rfl (by decide) eq90 rfl rfl rfl (items := []) rfl run93
    have run86 := prepend ha h86 (loaded ha h86) (op := i86) rfl (by decide) eq86 rfl rfl rfl (items := []) rfl run90
    have run82 := prepend ha h82 (loaded ha h82) (op := i82) rfl (by decide) eq82 rfl rfl rfl (items := []) rfl run86
    have run80 := prepend ha h80 (loaded ha h80) (op := i80) rfl (by decide) eq80 rfl rfl rfl (items := []) rfl run82
    have run73 := prepend ha h73 (loaded ha h73) (op := i73) rfl (by decide) eq73 rfl rfl rfl (items := []) rfl run80
    have run71 := prepend ha h71 (loaded ha h71) (op := i71) rfl (by decide) eq71 rfl rfl rfl (items := []) rfl run73
    have run68 := prepend ha h68 (loaded ha h68) (op := i68) rfl (by decide) eq68 rfl rfl rfl (items := []) rfl run71
    have run17 := prepend ha h17 (loaded ha h17) (op := i17) rfl (by decide) eq17 rfl rfl rfl (items := []) rfl run68
    have run14 := prepend ha h14 (loaded ha h14) (op := i14) rfl (by decide) eq14 rfl rfl rfl (items := []) rfl run17
    exact run14

  | succ n ih =>
    intro s14 h14 ptr rem acc groups num digits
    have bound := countBound he
    have vv : v < 1000 := Nat.lt_of_lt_of_le bv (Nat.pow_le_pow_right (by decide : 0 < 10) bd)
    simp only [scan,path,items]
    obtain ⟨s17,eq14⟩ : ∃ b, b = step i14 s14 := ⟨_,rfl⟩
    obtain ⟨h17,set14,regs14⟩ := i14Write h14 eq14
    obtain ⟨s19,eq17⟩ : ∃ b, b = step i17 s17 := ⟨_,rfl⟩
    obtain ⟨h19,regs17⟩ := jump17 ha h17 eq17 (False) (by
      rw [set14]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq]
      rw [rem,← BitVec.toNat_inj,natWord (n+1) (by omega)]
      change (n+1 = 0 ↔ False);simp)
    rw [ite_eq_right (by decide : ¬False)] at h19
    obtain ⟨s22,eq19⟩ : ∃ b, b = step i19 s19 := ⟨_,rfl⟩
    obtain ⟨h22,set19,keep19⟩ := i19Write h19 eq19
    let b := digit m a i
    rw [show digit m a i = b from rfl]
    have hb : b < 256 := byteBound m a i
    have p19 : s19.regs.get .rdi = addr (a.left+i) := by rw [regs17,regs14,ptr]
    have val19 : s22.regs.get .rcx = addr b := by
      rw [set19,p19,h19.memory,ha.2.memory]
      exact castDigit m a i
    have obs19 : accessOf i19 s19 = [⟨false,addr (a.left+i),1⟩] := by
      simp [accessOf,dataAccesses,operandAccess,i19,Ea.addr,Ea.offset,p19]
    obtain ⟨s26,eq22⟩ : ∃ b, b = step i22 s22 := ⟨_,rfl⟩
    obtain ⟨h26,set22,regs22⟩ := i22Write h22 eq22
    obtain ⟨s28,eq26⟩ : ∃ b, b = step i26 s26 := ⟨_,rfl⟩
    obtain ⟨h28,regs26⟩ := jump26 ha h26 eq26 (b = 46) (by
      rw [set22]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq]
      rw [val19,← BitVec.toNat_inj,natWord b (by omega)];rfl)
    by_cases dot : b = 46
    · rw [ite_eq_left dot] at h28
      simp only [ite_eq_left dot]
      let s68 := s28
      have h68 : At e s68 68 e.cpu.mem := h28
      obtain ⟨s71,eq68⟩ : ∃ b, b = step i68 s68 := ⟨_,rfl⟩
      obtain ⟨h71,set68,regs68⟩ := i68Write h68 eq68
      obtain ⟨s73,eq71⟩ : ∃ b, b = step i71 s71 := ⟨_,rfl⟩
      obtain ⟨h73,regs71⟩ := jump71 ha h71 eq71 (d = 0) (by
        rw [set68]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq,decide_eq_true_eq]
        rw [regs26,regs22,keep19 .r10 (by decide),regs17,regs14,digits,← BitVec.toNat_inj,natWord d (by omega)];rfl)
      by_cases empty : d = 0
      case pos =>
        rw [ite_eq_left empty] at h73
        simp only [ite_eq_left empty]
        have tail := fail he ha _ h73
        have run71 := prepend ha h71 (loaded ha h71) (op := i71) rfl (by decide) eq71 rfl rfl rfl (items := []) rfl tail
        have run68 := prepend ha h68 (loaded ha h68) (op := i68) rfl (by decide) eq68 rfl rfl rfl (items := []) rfl run71
        have run26 := prepend ha h26 (loaded ha h26) (op := i26) rfl (by decide) eq26 rfl rfl rfl (items := []) rfl run68
        have run22 := prepend ha h22 (loaded ha h22) (op := i22) rfl (by decide) eq22 rfl rfl rfl (items := []) rfl run26
        have run19 := prepend ha h19 (loaded ha h19) (op := i19) rfl (by decide) eq19 rfl rfl rfl obs19 run22
        have run17 := prepend ha h17 (loaded ha h17) (op := i17) rfl (by decide) eq17 rfl rfl rfl (items := []) rfl run19
        have run14 := prepend ha h14 (loaded ha h14) (op := i14) rfl (by decide) eq14 rfl rfl rfl (items := []) rfl run17
        exact run14
      rw [ite_eq_right empty] at h73
      simp only [ite_eq_right empty]
      obtain ⟨s80,eq73⟩ : ∃ b, b = step i73 s73 := ⟨_,rfl⟩
      obtain ⟨h80,set73,regs73⟩ := i73Write h73 eq73
      obtain ⟨s82,eq80⟩ : ∃ b, b = step i80 s80 := ⟨_,rfl⟩
      obtain ⟨h82,regs80⟩ := jump80 ha h80 eq80 (¬ v < 256) (by
        rw [set73]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq,decide_eq_true_eq]
        rw [regs71,regs68,regs26,regs22,keep19 .r9 (by decide),regs17,regs14,num,natWord v (by omega),Nat.not_lt];rfl)
      by_cases ok : v < 256
      case neg =>
        rw [ite_eq_left ok] at h82
        simp only [ite_eq_right ok]
        have tail := fail he ha _ h82
        have run80 := prepend ha h80 (loaded ha h80) (op := i80) rfl (by decide) eq80 rfl rfl rfl (items := []) rfl tail
        have run73 := prepend ha h73 (loaded ha h73) (op := i73) rfl (by decide) eq73 rfl rfl rfl (items := []) rfl run80
        have run71 := prepend ha h71 (loaded ha h71) (op := i71) rfl (by decide) eq71 rfl rfl rfl (items := []) rfl run73
        have run68 := prepend ha h68 (loaded ha h68) (op := i68) rfl (by decide) eq68 rfl rfl rfl (items := []) rfl run71
        have run26 := prepend ha h26 (loaded ha h26) (op := i26) rfl (by decide) eq26 rfl rfl rfl (items := []) rfl run68
        have run22 := prepend ha h22 (loaded ha h22) (op := i22) rfl (by decide) eq22 rfl rfl rfl (items := []) rfl run26
        have run19 := prepend ha h19 (loaded ha h19) (op := i19) rfl (by decide) eq19 rfl rfl rfl obs19 run22
        have run17 := prepend ha h17 (loaded ha h17) (op := i17) rfl (by decide) eq17 rfl rfl rfl (items := []) rfl run19
        have run14 := prepend ha h14 (loaded ha h14) (op := i14) rfl (by decide) eq14 rfl rfl rfl (items := []) rfl run17
        exact run14
      rw [ite_eq_right (not_not_intro ok)] at h82
      simp only [ite_eq_left ok]
      obtain ⟨s86,eq82⟩ : ∃ b, b = step i82 s82 := ⟨_,rfl⟩
      obtain ⟨h86,set82,keep82⟩ := i82Write h82 eq82
      have val82 : s86.regs.get .rax = addr p >>> (8 : Nat) := by
        rw [set82,regs80,regs73,regs71,regs68,regs26,regs22,keep19 .rax (by decide),regs17,regs14,acc]
        <;> rfl
      obtain ⟨s90,eq86⟩ : ∃ b, b = step i86 s86 := ⟨_,rfl⟩
      obtain ⟨h90,set86,keep86⟩ := i86Write h86 eq86
      have val86 : s90.regs.get .r9 = addr v <<< (24 : Nat) := by
        rw [set86,keep82 .r9 (by decide),regs80,regs73,regs71,regs68,regs26,regs22,keep19 .r9 (by decide),regs17,regs14,num]
        <;> rfl
      obtain ⟨s93,eq90⟩ : ∃ b, b = step i90 s90 := ⟨_,rfl⟩
      obtain ⟨h93,set90,keep90⟩ := i90Write h90 eq90
      have val90 : s93.regs.get .rax = addr (pack p v) := by
        rw [set90,keep86 .rax (by decide),val82,val86]
        rw [shiftPack bp]
        <;> rfl
      obtain ⟨s96,eq93⟩ : ∃ b, b = step i93 s93 := ⟨_,rfl⟩
      obtain ⟨h96,set93,regs93⟩ := i14Write h93 eq93
      obtain ⟨s98,eq96⟩ : ∃ b, b = step i96 s96 := ⟨_,rfl⟩
      obtain ⟨h98,regs96⟩ := jump96 ha h96 eq96 (False) (by
        rw [set93]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq,decide_eq_true_eq]
        rw [keep90 .rsi (by decide),keep86 .rsi (by decide),keep82 .rsi (by decide),regs80,regs73,regs71,regs68,regs26,regs22,keep19 .rsi (by decide),regs17,regs14,rem,← BitVec.toNat_inj,natWord (n+1) (by omega)]
        change (n+1 = 0 ↔ False);simp)
      rw [ite_eq_right (by decide : ¬False)] at h98
      obtain ⟨s102,eq98⟩ : ∃ b, b = step i98 s98 := ⟨_,rfl⟩
      obtain ⟨h102,set98,regs98⟩ := i98Write h98 eq98
      obtain ⟨s104,eq102⟩ : ∃ b, b = step i102 s102 := ⟨_,rfl⟩
      obtain ⟨h104,regs102⟩ := jump102 ha h102 eq102 (¬ g < 3) (by
        rw [set98]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq,decide_eq_true_eq]
        rw [regs96,regs93,keep90 .r8 (by decide),keep86 .r8 (by decide),keep82 .r8 (by decide),regs80,regs73,regs71,regs68,regs26,regs22,keep19 .r8 (by decide),regs17,regs14,groups,natWord g (by omega),Nat.not_lt];rfl)
      by_cases slots : g < 3
      case neg =>
        rw [ite_eq_left slots] at h104
        simp only [ite_eq_right slots]
        have tail := fail he ha _ h104
        have run102 := prepend ha h102 (loaded ha h102) (op := i102) rfl (by decide) eq102 rfl rfl rfl (items := []) rfl tail
        have run98 := prepend ha h98 (loaded ha h98) (op := i98) rfl (by decide) eq98 rfl rfl rfl (items := []) rfl run102
        have run96 := prepend ha h96 (loaded ha h96) (op := i96) rfl (by decide) eq96 rfl rfl rfl (items := []) rfl run98
        have run93 := prepend ha h93 (loaded ha h93) (op := i93) rfl (by decide) eq93 rfl rfl rfl (items := []) rfl run96
        have run90 := prepend ha h90 (loaded ha h90) (op := i90) rfl (by decide) eq90 rfl rfl rfl (items := []) rfl run93
        have run86 := prepend ha h86 (loaded ha h86) (op := i86) rfl (by decide) eq86 rfl rfl rfl (items := []) rfl run90
        have run82 := prepend ha h82 (loaded ha h82) (op := i82) rfl (by decide) eq82 rfl rfl rfl (items := []) rfl run86
        have run80 := prepend ha h80 (loaded ha h80) (op := i80) rfl (by decide) eq80 rfl rfl rfl (items := []) rfl run82
        have run73 := prepend ha h73 (loaded ha h73) (op := i73) rfl (by decide) eq73 rfl rfl rfl (items := []) rfl run80
        have run71 := prepend ha h71 (loaded ha h71) (op := i71) rfl (by decide) eq71 rfl rfl rfl (items := []) rfl run73
        have run68 := prepend ha h68 (loaded ha h68) (op := i68) rfl (by decide) eq68 rfl rfl rfl (items := []) rfl run71
        have run26 := prepend ha h26 (loaded ha h26) (op := i26) rfl (by decide) eq26 rfl rfl rfl (items := []) rfl run68
        have run22 := prepend ha h22 (loaded ha h22) (op := i22) rfl (by decide) eq22 rfl rfl rfl (items := []) rfl run26
        have run19 := prepend ha h19 (loaded ha h19) (op := i19) rfl (by decide) eq19 rfl rfl rfl obs19 run22
        have run17 := prepend ha h17 (loaded ha h17) (op := i17) rfl (by decide) eq17 rfl rfl rfl (items := []) rfl run19
        have run14 := prepend ha h14 (loaded ha h14) (op := i14) rfl (by decide) eq14 rfl rfl rfl (items := []) rfl run17
        exact run14
      rw [ite_eq_right (not_not_intro slots)] at h104
      simp only [ite_eq_left slots]
      obtain ⟨s108,eq104⟩ : ∃ b, b = step i104 s104 := ⟨_,rfl⟩
      obtain ⟨h108,set104,keep104⟩ := i104Write h104 eq104
      have val104 : s108.regs.get .r8 = addr (g+1) := by
        rw [set104,regs102,regs98,regs96,regs93,keep90 .r8 (by decide),keep86 .r8 (by decide),keep82 .r8 (by decide),regs80,regs73,regs71,regs68,regs26,regs22,keep19 .r8 (by decide),regs17,regs14,groups]
        rw [show 1#64 = addr 1 from rfl,← BitVec.ofNat_add]
        <;> rfl
      obtain ⟨s112,eq108⟩ : ∃ b, b = step i108 s108 := ⟨_,rfl⟩
      obtain ⟨h112,set108,keep108⟩ := i58Write h108 eq108
      have val108 : s112.regs.get .rdi = addr (a.left+(i+1)) := by
        rw [set108,keep104 .rdi (by decide),regs102,regs98,regs96,regs93,keep90 .rdi (by decide),keep86 .rdi (by decide),keep82 .rdi (by decide),regs80,regs73,regs71,regs68,regs26,regs22,keep19 .rdi (by decide),regs17,regs14,ptr]
        rw [show 1#64 = addr 1 from rfl,← BitVec.ofNat_add,Nat.add_assoc]
        <;> rfl
      obtain ⟨s116,eq112⟩ : ∃ b, b = step i112 s112 := ⟨_,rfl⟩
      obtain ⟨h116,set112,keep112⟩ := i62Write h112 eq112
      have val112 : s116.regs.get .rsi = addr n := by
        rw [set112,keep108 .rsi (by decide),keep104 .rsi (by decide),regs102,regs98,regs96,regs93,keep90 .rsi (by decide),keep86 .rsi (by decide),keep82 .rsi (by decide),regs80,regs73,regs71,regs68,regs26,regs22,keep19 .rsi (by decide),regs17,regs14,rem]
        rw [subOne]
        <;> rfl
      obtain ⟨s8,eq116⟩ : ∃ b, b = step i116 s116 := ⟨_,rfl⟩
      obtain ⟨h8,regs116⟩ := jump116 ha h116 eq116
      have next := ih (i+1) (pack p v) (g+1) 0 0 (by omega) (packBound bp ok) (by omega) (by decide) (by decide)
      have tail := reset he ha _ _ _ _ next s8 h8
        (by rw [regs116,keep112 .rdi (by decide),val108])
        (by rw [regs116,val112])
        (by rw [regs116,keep112 .rax (by decide),keep108 .rax (by decide),keep104 .rax (by decide),regs102,regs98,regs96,regs93,val90])
        (by rw [regs116,keep112 .r8 (by decide),keep108 .r8 (by decide),val104])
      have run116 := prepend ha h116 (loaded ha h116) (op := i116) rfl (by decide) eq116 rfl rfl rfl (items := []) rfl tail
      have run112 := prepend ha h112 (loaded ha h112) (op := i112) rfl (by decide) eq112 rfl rfl rfl (items := []) rfl run116
      have run108 := prepend ha h108 (loaded ha h108) (op := i108) rfl (by decide) eq108 rfl rfl rfl (items := []) rfl run112
      have run104 := prepend ha h104 (loaded ha h104) (op := i104) rfl (by decide) eq104 rfl rfl rfl (items := []) rfl run108
      have run102 := prepend ha h102 (loaded ha h102) (op := i102) rfl (by decide) eq102 rfl rfl rfl (items := []) rfl run104
      have run98 := prepend ha h98 (loaded ha h98) (op := i98) rfl (by decide) eq98 rfl rfl rfl (items := []) rfl run102
      have run96 := prepend ha h96 (loaded ha h96) (op := i96) rfl (by decide) eq96 rfl rfl rfl (items := []) rfl run98
      have run93 := prepend ha h93 (loaded ha h93) (op := i93) rfl (by decide) eq93 rfl rfl rfl (items := []) rfl run96
      have run90 := prepend ha h90 (loaded ha h90) (op := i90) rfl (by decide) eq90 rfl rfl rfl (items := []) rfl run93
      have run86 := prepend ha h86 (loaded ha h86) (op := i86) rfl (by decide) eq86 rfl rfl rfl (items := []) rfl run90
      have run82 := prepend ha h82 (loaded ha h82) (op := i82) rfl (by decide) eq82 rfl rfl rfl (items := []) rfl run86
      have run80 := prepend ha h80 (loaded ha h80) (op := i80) rfl (by decide) eq80 rfl rfl rfl (items := []) rfl run82
      have run73 := prepend ha h73 (loaded ha h73) (op := i73) rfl (by decide) eq73 rfl rfl rfl (items := []) rfl run80
      have run71 := prepend ha h71 (loaded ha h71) (op := i71) rfl (by decide) eq71 rfl rfl rfl (items := []) rfl run73
      have run68 := prepend ha h68 (loaded ha h68) (op := i68) rfl (by decide) eq68 rfl rfl rfl (items := []) rfl run71
      have run26 := prepend ha h26 (loaded ha h26) (op := i26) rfl (by decide) eq26 rfl rfl rfl (items := []) rfl run68
      have run22 := prepend ha h22 (loaded ha h22) (op := i22) rfl (by decide) eq22 rfl rfl rfl (items := []) rfl run26
      have run19 := prepend ha h19 (loaded ha h19) (op := i19) rfl (by decide) eq19 rfl rfl rfl obs19 run22
      have run17 := prepend ha h17 (loaded ha h17) (op := i17) rfl (by decide) eq17 rfl rfl rfl (items := []) rfl run19
      have run14 := prepend ha h14 (loaded ha h14) (op := i14) rfl (by decide) eq14 rfl rfl rfl (items := []) rfl run17
      exact run14
    · rw [ite_eq_right dot] at h28
      simp only [ite_eq_right dot]
      obtain ⟨s32,eq28⟩ : ∃ b, b = step i28 s28 := ⟨_,rfl⟩
      obtain ⟨h32,set28,keep28⟩ := i28Write h28 eq28
      have val28 : s32.regs.get .rcx = addr b - 48#64 := by
        rw [set28,regs26,regs22,val19]
        <;> rfl
      obtain ⟨s36,eq32⟩ : ∃ b, b = step i32 s32 := ⟨_,rfl⟩
      obtain ⟨h36,set32,regs32⟩ := i32Write h32 eq32
      obtain ⟨s38,eq36⟩ : ∃ b, b = step i36 s36 := ⟨_,rfl⟩
      obtain ⟨h38,regs36⟩ := jump36 ha h36 eq36 (¬ (48 ≤ b ∧ b ≤ 57)) (by
        rw [set32]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq,decide_eq_true_eq]
        rw [val28,← validDigit m a i,Nat.not_lt];rfl)
      by_cases valid : 48 ≤ b ∧ b ≤ 57
      case neg =>
        rw [ite_eq_left valid] at h38
        simp only [ite_eq_right valid]
        have tail := fail he ha _ h38
        have run36 := prepend ha h36 (loaded ha h36) (op := i36) rfl (by decide) eq36 rfl rfl rfl (items := []) rfl tail
        have run32 := prepend ha h32 (loaded ha h32) (op := i32) rfl (by decide) eq32 rfl rfl rfl (items := []) rfl run36
        have run28 := prepend ha h28 (loaded ha h28) (op := i28) rfl (by decide) eq28 rfl rfl rfl (items := []) rfl run32
        have run26 := prepend ha h26 (loaded ha h26) (op := i26) rfl (by decide) eq26 rfl rfl rfl (items := []) rfl run28
        have run22 := prepend ha h22 (loaded ha h22) (op := i22) rfl (by decide) eq22 rfl rfl rfl (items := []) rfl run26
        have run19 := prepend ha h19 (loaded ha h19) (op := i19) rfl (by decide) eq19 rfl rfl rfl obs19 run22
        have run17 := prepend ha h17 (loaded ha h17) (op := i17) rfl (by decide) eq17 rfl rfl rfl (items := []) rfl run19
        have run14 := prepend ha h14 (loaded ha h14) (op := i14) rfl (by decide) eq14 rfl rfl rfl (items := []) rfl run17
        exact run14
      rw [ite_eq_right (not_not_intro valid)] at h38
      simp only [ite_eq_left valid]
      obtain ⟨s42,eq38⟩ : ∃ b, b = step i38 s38 := ⟨_,rfl⟩
      obtain ⟨h42,set38,regs38⟩ := i38Write h38 eq38
      obtain ⟨s44,eq42⟩ : ∃ b, b = step i42 s42 := ⟨_,rfl⟩
      obtain ⟨h44,regs42⟩ := jump42 ha h42 eq42 (¬ d < 3) (by
        rw [set38]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq,decide_eq_true_eq]
        rw [regs36,regs32,keep28 .r10 (by decide),regs26,regs22,keep19 .r10 (by decide),regs17,regs14,digits,natWord d (by omega),Nat.not_lt];rfl)
      by_cases width : d < 3
      case neg =>
        rw [ite_eq_left width] at h44
        simp only [ite_eq_right width]
        have tail := fail he ha _ h44
        have run42 := prepend ha h42 (loaded ha h42) (op := i42) rfl (by decide) eq42 rfl rfl rfl (items := []) rfl tail
        have run38 := prepend ha h38 (loaded ha h38) (op := i38) rfl (by decide) eq38 rfl rfl rfl (items := []) rfl run42
        have run36 := prepend ha h36 (loaded ha h36) (op := i36) rfl (by decide) eq36 rfl rfl rfl (items := []) rfl run38
        have run32 := prepend ha h32 (loaded ha h32) (op := i32) rfl (by decide) eq32 rfl rfl rfl (items := []) rfl run36
        have run28 := prepend ha h28 (loaded ha h28) (op := i28) rfl (by decide) eq28 rfl rfl rfl (items := []) rfl run32
        have run26 := prepend ha h26 (loaded ha h26) (op := i26) rfl (by decide) eq26 rfl rfl rfl (items := []) rfl run28
        have run22 := prepend ha h22 (loaded ha h22) (op := i22) rfl (by decide) eq22 rfl rfl rfl (items := []) rfl run26
        have run19 := prepend ha h19 (loaded ha h19) (op := i19) rfl (by decide) eq19 rfl rfl rfl obs19 run22
        have run17 := prepend ha h17 (loaded ha h17) (op := i17) rfl (by decide) eq17 rfl rfl rfl (items := []) rfl run19
        have run14 := prepend ha h14 (loaded ha h14) (op := i14) rfl (by decide) eq14 rfl rfl rfl (items := []) rfl run17
        exact run14
      rw [ite_eq_right (not_not_intro width)] at h44
      simp only [ite_eq_left width]
      obtain ⟨s48,eq44⟩ : ∃ b, b = step i44 s44 := ⟨_,rfl⟩
      obtain ⟨h48,set44,keep44⟩ := i44Write h44 eq44
      have val44 : s48.regs.get .r9 = (addr v + addr v * 4) := by
        rw [set44,regs42,regs38,regs36,regs32,keep28 .r9 (by decide),regs26,regs22,keep19 .r9 (by decide),regs17,regs14,num]
        <;> rfl
      obtain ⟨s51,eq48⟩ : ∃ b, b = step i48 s48 := ⟨_,rfl⟩
      obtain ⟨h51,set48,keep48⟩ := i48Write h48 eq48
      have val48 : s51.regs.get .r9 = (addr v + addr v * 4) + (addr v + addr v * 4) := by
        rw [set48,val44]
        <;> rfl
      obtain ⟨s54,eq51⟩ : ∃ b, b = step i51 s51 := ⟨_,rfl⟩
      obtain ⟨h54,set51,keep51⟩ := i51Write h51 eq51
      have val51 : s54.regs.get .r9 = addr (10*v+(b-48)) := by
        rw [set51,val48,keep48 .rcx (by decide),keep44 .rcx (by decide),regs42,regs38,regs36,regs32,val28]
        exact appendDigit valid.1
        <;> rfl
      obtain ⟨s58,eq54⟩ : ∃ b, b = step i54 s54 := ⟨_,rfl⟩
      obtain ⟨h58,set54,keep54⟩ := i54Write h54 eq54
      have val54 : s58.regs.get .r10 = addr (d+1) := by
        rw [set54,keep51 .r10 (by decide),keep48 .r10 (by decide),keep44 .r10 (by decide),regs42,regs38,regs36,regs32,keep28 .r10 (by decide),regs26,regs22,keep19 .r10 (by decide),regs17,regs14,digits]
        rw [show 1#64 = addr 1 from rfl,← BitVec.ofNat_add]
        <;> rfl
      obtain ⟨s62,eq58⟩ : ∃ b, b = step i58 s58 := ⟨_,rfl⟩
      obtain ⟨h62,set58,keep58⟩ := i58Write h58 eq58
      have val58 : s62.regs.get .rdi = addr (a.left+(i+1)) := by
        rw [set58,keep54 .rdi (by decide),keep51 .rdi (by decide),keep48 .rdi (by decide),keep44 .rdi (by decide),regs42,regs38,regs36,regs32,keep28 .rdi (by decide),regs26,regs22,keep19 .rdi (by decide),regs17,regs14,ptr]
        rw [show 1#64 = addr 1 from rfl,← BitVec.ofNat_add,Nat.add_assoc]
        <;> rfl
      obtain ⟨s66,eq62⟩ : ∃ b, b = step i62 s62 := ⟨_,rfl⟩
      obtain ⟨h66,set62,keep62⟩ := i62Write h62 eq62
      have val62 : s66.regs.get .rsi = addr n := by
        rw [set62,keep58 .rsi (by decide),keep54 .rsi (by decide),keep51 .rsi (by decide),keep48 .rsi (by decide),keep44 .rsi (by decide),regs42,regs38,regs36,regs32,keep28 .rsi (by decide),regs26,regs22,keep19 .rsi (by decide),regs17,regs14,rem]
        rw [subOne]
        <;> rfl
      obtain ⟨sAgain,eq66⟩ : ∃ b, b = step i66 s66 := ⟨_,rfl⟩
      obtain ⟨hAgain,regs66⟩ := jump66 ha h66 eq66
      have next := ih (i+1) p g (10*v+(b-48)) (d+1) (by omega) bp bg (by rw [Nat.pow_succ];omega) (by omega)
      have tail := next sAgain hAgain
        (by rw [regs66,keep62 .rdi (by decide),val58])
        (by rw [regs66,val62])
        (by rw [regs66,keep62 .rax (by decide),keep58 .rax (by decide),keep54 .rax (by decide),keep51 .rax (by decide),keep48 .rax (by decide),keep44 .rax (by decide),regs42,regs38,regs36,regs32,keep28 .rax (by decide),regs26,regs22,keep19 .rax (by decide),regs17,regs14,acc])
        (by rw [regs66,keep62 .r8 (by decide),keep58 .r8 (by decide),keep54 .r8 (by decide),keep51 .r8 (by decide),keep48 .r8 (by decide),keep44 .r8 (by decide),regs42,regs38,regs36,regs32,keep28 .r8 (by decide),regs26,regs22,keep19 .r8 (by decide),regs17,regs14,groups])
        (by rw [regs66,keep62 .r9 (by decide),keep58 .r9 (by decide),keep54 .r9 (by decide),val51])
        (by rw [regs66,keep62 .r10 (by decide),keep58 .r10 (by decide),val54])
      have run66 := prepend ha h66 (loaded ha h66) (op := i66) rfl (by decide) eq66 rfl rfl rfl (items := []) rfl tail
      have run62 := prepend ha h62 (loaded ha h62) (op := i62) rfl (by decide) eq62 rfl rfl rfl (items := []) rfl run66
      have run58 := prepend ha h58 (loaded ha h58) (op := i58) rfl (by decide) eq58 rfl rfl rfl (items := []) rfl run62
      have run54 := prepend ha h54 (loaded ha h54) (op := i54) rfl (by decide) eq54 rfl rfl rfl (items := []) rfl run58
      have run51 := prepend ha h51 (loaded ha h51) (op := i51) rfl (by decide) eq51 rfl rfl rfl (items := []) rfl run54
      have run48 := prepend ha h48 (loaded ha h48) (op := i48) rfl (by decide) eq48 rfl rfl rfl (items := []) rfl run51
      have run44 := prepend ha h44 (loaded ha h44) (op := i44) rfl (by decide) eq44 rfl rfl rfl (items := []) rfl run48
      have run42 := prepend ha h42 (loaded ha h42) (op := i42) rfl (by decide) eq42 rfl rfl rfl (items := []) rfl run44
      have run38 := prepend ha h38 (loaded ha h38) (op := i38) rfl (by decide) eq38 rfl rfl rfl (items := []) rfl run42
      have run36 := prepend ha h36 (loaded ha h36) (op := i36) rfl (by decide) eq36 rfl rfl rfl (items := []) rfl run38
      have run32 := prepend ha h32 (loaded ha h32) (op := i32) rfl (by decide) eq32 rfl rfl rfl (items := []) rfl run36
      have run28 := prepend ha h28 (loaded ha h28) (op := i28) rfl (by decide) eq28 rfl rfl rfl (items := []) rfl run32
      have run26 := prepend ha h26 (loaded ha h26) (op := i26) rfl (by decide) eq26 rfl rfl rfl (items := []) rfl run28
      have run22 := prepend ha h22 (loaded ha h22) (op := i22) rfl (by decide) eq22 rfl rfl rfl (items := []) rfl run26
      have run19 := prepend ha h19 (loaded ha h19) (op := i19) rfl (by decide) eq19 rfl rfl rfl obs19 run22
      have run17 := prepend ha h17 (loaded ha h17) (op := i17) rfl (by decide) eq17 rfl rfl rfl (items := []) rfl run19
      have run14 := prepend ha h14 (loaded ha h14) (op := i14) rfl (by decide) eq14 rfl rfl rfl (items := []) rfl run17
      exact run14

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e a e.cpu (ref m a) (trace e m a) (accesses e m a) := by
  let s0 := e.cpu
  have h0 : At e s0 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  obtain ⟨s3,eq0⟩ : ∃ b, b = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨h3,set0,keep0⟩ := i0Write h0 eq0

  have q : s0.regs.get .rsi = addr a.query := ha.2.argValues 1 (by simp [argsList])
  have obs0 : accessOf i0 s0 = [⟨false,addr a.query,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,q]
  have val0 : s3.regs.get .rsi = addr a.count := by
    rw [set0,show addr 0 = 0#64 from rfl,BitVec.add_zero,q,h0.memory,← he.countEq]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory he.queryFit
  have ptr : s0.regs.get .rdi = addr (a.left+0) := ha.2.argValues 0 (by simp [argsList])
  obtain ⟨s5,eq3⟩ : ∃ b, b = step i3 s3 := ⟨_,rfl⟩
  obtain ⟨h5,set3,keep3⟩ := i3Write h3 eq3
  have val3 : s5.regs.get .rax = addr 0 := by
    rw [set3]
    <;> rfl
  obtain ⟨s8,eq5⟩ : ∃ b, b = step i5 s5 := ⟨_,rfl⟩
  obtain ⟨h8,set5,keep5⟩ := i5Write h5 eq5
  have val5 : s8.regs.get .r8 = addr 0 := by
    rw [set5]
    <;> rfl
  rw [ref_eq,trace,accesses]
  have next := loop he ha a.count 0 0 0 0 0 (Nat.zero_add _) (by decide) (by decide) (by decide) (by decide)
  have tail := reset he ha _ _ _ _ next s8 h8
    (by rw [keep5 .rdi (by decide),keep3 .rdi (by decide),keep0 .rdi (by decide),ptr])
    (by rw [keep5 .rsi (by decide),keep3 .rsi (by decide),val0])
    (by rw [keep5 .rax (by decide),val3])
    (by rw [val5])
  have run5 := prepend ha h5 (loaded ha h5) (op := i5) rfl (by decide) eq5 rfl rfl rfl (items := []) rfl tail
  have run3 := prepend ha h3 (loaded ha h3) (op := i3) rfl (by decide) eq3 rfl rfl rfl (items := []) rfl run5
  have run0 := prepend ha h0 (loaded ha h0) (op := i0) rfl (by decide) eq0 rfl rfl rfl obs0 run3
  exact run0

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

  have success (hx : x ∈ exitData e a) : x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ := by
    simp [exitData] at hx
    exact hx.symm
  suffices ∀ n i p g v d, i+n ≤ a.count → x ∈ items e m a i p g v d n →
      x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ x = ⟨true,addr a.out,8⟩ ∨
      (∃ j, j+1 ≤ a.count ∧ x = ⟨false,addr (a.left+j),1⟩) ∨
      x = ⟨false,addr a.query,8⟩ from this _ _ _ _ _ _ (by omega) h
  intro n i p g v d fit hx
  induction n generalizing i p g v d with
  | zero =>
    simp only [items] at hx
    repeat' first | exact Or.inl (bad hx) | exact (success hx).imp_right Or.inl | split at hx
  | succ n ih =>
    simp only [items,List.mem_cons] at hx
    rcases hx with eq | hx
    · exact Or.inr (Or.inr (Or.inl ⟨i,by omega,eq⟩))
    repeat' first | exact Or.inl (bad hx) | exact ih (i+1) _ _ _ _ (by omega) hx | split at hx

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




private theorem pathSize (e : Env) (m : Memory) (a : Args) (n i p g v d : Nat) :
    (path e m a i p g v d n).length ≤ 24*n+17 := by
  induction n generalizing i p g v d with
  | zero =>
    simp only [path,List.length_cons]
    repeat' first | split | (simp [failLog,endLog])
  | succ n ih =>
    have a1 := ih (i+1) (pack p v) (g+1) 0 0
    have a2 := ih (i+1) p g (10*v+(digit m a i-48)) (d+1)
    simp only [path,List.length_cons]
    repeat' first | split | (simp only [failLog,List.length_cons,List.length_nil];omega)

private theorem bound {m : Memory} {a : Args} {x : Nat} (h : ref m a = some x) : x < 2^64 := by
  rw [ref_eq] at h
  suffices ∀ n i p g v d, p < 2^32 → scan m a i p g v d n = some x → x < 2^32 by
    have := this _ _ _ _ _ _ (by decide : 0 < 2^32) h
    omega
  intro n i p g v d bp hx
  induction n generalizing i p g v d with
  | zero =>
    simp only [scan] at hx
    split at hx
    · contradiction
    split at hx
    · rename_i hv
      split at hx
      · exact Option.some.inj hx ▸ packBound bp hv
      · contradiction
    · contradiction
  | succ n ih =>
    simp only [scan] at hx
    split at hx
    · split at hx
      · contradiction
      split at hx
      · rename_i hv
        split at hx
        · exact ih _ _ _ _ _ (packBound bp hv) hx
        · contradiction
      · contradiction
    · split at hx
      · split at hx
        · exact ih _ _ _ _ _ bp hx
        · contradiction
      · contradiction

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := by
    unfold trace stepBound
    simp only [List.length_cons]
    have := pathSize e m a a.count 0 0 0 0 0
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
    cases hn : ref m a with
    | none => rfl
    | some n =>
      have h := bound hn
      refine ⟨rfl,h,?_⟩
      exact (readLE_write8 e.cpu.mem a.out (addr n) he.outFits).trans
        (show (addr n).toNat = n from Nat.mod_eq_of_lt h)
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

  have aux (n i p g v d : Nat) (fit : i+n ≤ a.count) :
      path e₁ m₁ a i p g v d n = path e₂ m₂ a i p g v d n ∧
      items e₁ m₁ a i p g v d n = items e₂ m₂ a i p g v d n := by
    induction n generalizing i p g v d with
    | zero => simp only [path,items,endLog,exitData,failLog,failure,hp.1,hp.2.2.2.2.2.1,and_self]
    | succ n ih =>
      have same := ih (i+1) p g (10*v+(digit m₂ a i-48)) (d+1) (by omega)
      have dot := ih (i+1) (pack p v) (g+1) 0 0 (by omega)
      have eq := agree i (by omega)
      simp only [path,items,failLog,failure,hp.1,hp.2.2.2.2.2.1,eq,same.1,same.2,dot.1,dot.2,and_self]
  have all := aux a.count 0 0 0 0 0 (by omega)
  simp only [trace,accesses,hp.1,all.1,all.2,and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.AppIpv4.ControlTrace machine controlExecution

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


end Lantern.X86_64.AppIpv4
