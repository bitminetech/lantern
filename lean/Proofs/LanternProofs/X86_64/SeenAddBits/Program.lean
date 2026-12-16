import LanternProofs.SeenAppend
import LanternReference.ProduceCopyBits
import LanternModels.X86_64.lantern_seen_add_bitsImage

import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.SeenAddBits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenAddBits Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000



open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)

def imageBytes (_p : Preset) := lantern_seen_add_bits.bytes0
abbrev stepBound (_ : Memory) (_ : Args) := 2200
abbrev length (_p : Preset) := 132
theorem small (p : Preset) : length p ≤ 132 := by cases p <;> decide

def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

abbrev readAt (dest base : GPR) (off n : Nat) : Instr :=
  ⟨.mov .q (.reg dest) (.mem {base := some base,disp := addr off}), n⟩
abbrev storeAt (base : GPR) (off : Nat) (value : Operand) (n : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) value,n⟩


abbrev op0 : Instr := readAt .r10 .rdi 32 4
abbrev op4 : Instr := readAt .r9 .rdi 24 4
abbrev op8 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi),3⟩
abbrev op11 : Instr := ⟨.imulr .q .r11 (.reg .r10) (some 320),7⟩
abbrev op18 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .r11),3⟩
abbrev op21 : Instr := ⟨.un .inc .q (.reg .r10),3⟩
abbrev op24 : Instr := storeAt .rdi 32 (.reg .r10) 4
abbrev op28 : Instr := readAt .r11 .rsi 0 3
abbrev op31 : Instr := storeAt .r9 0 (.reg .r11) 3
abbrev op34 : Instr := readAt .r11 .rdx 0 3
abbrev op37 : Instr := storeAt .r9 8 (.reg .r11) 4
abbrev op41 : Instr := readAt .r11 .rdx 8 4
abbrev op45 : Instr := storeAt .r9 16 (.reg .r11) 4
abbrev op49 : Instr := readAt .r11 .rdx 16 4
abbrev op53 : Instr := storeAt .r9 24 (.reg .r11) 4
abbrev op57 : Instr := readAt .r11 .rdx 24 4
abbrev op61 : Instr := storeAt .r9 32 (.reg .r11) 4
abbrev op65 : Instr := readAt .r11 .rsi 8 4
abbrev op69 : Instr := storeAt .r9 40 (.reg .r11) 4
abbrev op73 : Instr := readAt .r11 .rsi 16 4
abbrev op77 : Instr := storeAt .r9 48 (.reg .r11) 4
abbrev op81 : Instr := readAt .r11 .rsi 24 4
abbrev op85 : Instr := storeAt .r9 56 (.reg .r11) 4
abbrev op89 : Instr := ⟨.bin .add .q (.reg .r11) (.imm 7),4⟩
abbrev op93 : Instr := ⟨.shift .shr .q (.reg .r11) (.imm8 3),4⟩
abbrev op97 : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10),3⟩
abbrev op100 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev op102 : Instr := ⟨.bin .cmp .q (.reg .r10) (.reg .r11),3⟩
abbrev op105 : Instr := ⟨.jcc .ae 5,2⟩
abbrev op107 : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .rcx, index := some .r10}),5⟩
abbrev op112 : Instr := ⟨.mov .b (.mem {base := some .r9, index := some .r10, disp := 64}) (.reg .rax),5⟩
abbrev op117 : Instr := ⟨.un .inc .q (.reg .r10),3⟩
abbrev op120 : Instr := ⟨.bin .cmp .q (.reg .r10) (.imm 256),7⟩
abbrev op127 : Instr := ⟨.jcc .b (-29),2⟩
abbrev op129 : Instr := zeroStatus
abbrev op131 : Instr := returnInstr

def program (_p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, op0, [76, 139, 87, 32]),
   (4, op4, [76, 139, 79, 24]),
   (8, op8, [73, 1, 249]),
   (11, op11, [77, 105, 218, 64, 1, 0, 0]),
   (18, op18, [77, 1, 217]),
   (21, op21, [73, 255, 194]),
   (24, op24, [76, 137, 87, 32]),
   (28, op28, [76, 139, 30]),
   (31, op31, [77, 137, 25]),
   (34, op34, [76, 139, 26]),
   (37, op37, [77, 137, 89, 8]),
   (41, op41, [76, 139, 90, 8]),
   (45, op45, [77, 137, 89, 16]),
   (49, op49, [76, 139, 90, 16]),
   (53, op53, [77, 137, 89, 24]),
   (57, op57, [76, 139, 90, 24]),
   (61, op61, [77, 137, 89, 32]),
   (65, op65, [76, 139, 94, 8]),
   (69, op69, [77, 137, 89, 40]),
   (73, op73, [76, 139, 94, 16]),
   (77, op77, [77, 137, 89, 48]),
   (81, op81, [76, 139, 94, 24]),
   (85, op85, [77, 137, 89, 56]),
   (89, op89, [73, 131, 195, 7]),
   (93, op93, [73, 193, 235, 3]),
   (97, op97, [69, 49, 210]),
   (100, op100, [49, 192]),
   (102, op102, [77, 57, 218]),
   (105, op105, [115, 5]),
   (107, op107, [66, 15, 182, 4, 17]),
   (112, op112, [67, 136, 68, 17, 64]),
   (117, op117, [73, 255, 194]),
   (120, op120, [73, 129, 250, 0, 1, 0, 0]),
   (127, op127, [114, 227]),
   (129, op129, [49, 192]),
   (131, op131, [195])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (p : Preset) : (imageBytes p).size = length p := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

abbrev contract := Lantern.Reference.SeenAddBits.spec

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a.preset ∧
  (∀ q, Readable a q → canonical q = true) ∧
  Admissible (argsList a) (contract.readable m a) (contract.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rcx → g ≠ .r8 → g ≠ .rdi → g ≠ .rdx → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .rcx → g ≠ .r8 → g ≠ .rdi → g ≠ .rdx → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hn hi hj => (regs g hg hc hd he8 h10 hs hn hi hj).trans (h.regs g hg hc hd he8 h10 hs hn hi hj),
    direction.trans h.direction, fp.trans h.fp⟩

theorem zeroFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step zeroStatus s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, zeroStatus, Lantern.Proofs.X86_64.lantern_app_fork.i34,
    hlive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rfl

theorem returnFP {s : Cpu} (h : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    floatingState (X86.step returnInstr s) = floatingState s := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, returnInstr, Lantern.Proofs.X86_64.lantern_app_fork.i36,
    Op.lockIllegal, Cpu.readMem, hlive, hcan, floatingState]
  constructor <;> rfl

theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    {p : Preset} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have z := bodySize p;have := small p;omega)

theorem codeRetAddr (e : Env) {p : Preset} (h : Image e p) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj


abbrev Log := List (Val × Instr)

def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧
    Post m a (f.regs.get .rax).toNat f.mem.read ∧
    machine.returned e f ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes a.preset) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.2.loaded

theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


theorem writeWord {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes a.preset) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes a.preset) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset;have := small a.preset;omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base s.mem)
    {op : Instr} (found : instrAt a.preset i = some op)
    (fits : i + op.len ≤ length a.preset) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
  obtain ⟨f,walk,closed,status,abi,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,status,abi,?_,?_,?_⟩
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


theorem done {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
    (i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ length a.preset)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base mem)
    (ok : Post m a (s.regs.get .rax).toNat mem.read) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.2 _ (ha.2.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2,ha.2.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans mem,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have nr : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (gf g nr).trans ?_
    apply p.regs <;> rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have post : Post m a (f.regs.get .rax).toNat f.mem.read := by
    rw [show f.regs.get .rax = _ from gf .rax (by decide),show f.mem = _ from mf.trans p.memory]
    exact ok
  refine ⟨f,?_,rfl,post,⟨preserved,(returnFP p.live can).trans p.fp⟩,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ bytes) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

abbrev Enc (p : Preset) (pc : Nat) (op : Instr) :=
  instrAt p pc = some op ∧ pc+op.len ≤ length p

theorem enc0 (p : Preset) : Enc p 0 op0 := by cases p <;> decide
theorem enc4 (p : Preset) : Enc p 4 op4 := by cases p <;> decide
theorem enc8 (p : Preset) : Enc p 8 op8 := by cases p <;> decide
theorem enc11 (p : Preset) : Enc p 11 op11 := by cases p <;> decide
theorem enc18 (p : Preset) : Enc p 18 op18 := by cases p <;> decide
theorem enc21 (p : Preset) : Enc p 21 op21 := by cases p <;> decide
theorem enc24 (p : Preset) : Enc p 24 op24 := by cases p <;> decide
theorem enc28 (p : Preset) : Enc p 28 op28 := by cases p <;> decide
theorem enc31 (p : Preset) : Enc p 31 op31 := by cases p <;> decide
theorem enc34 (p : Preset) : Enc p 34 op34 := by cases p <;> decide
theorem enc37 (p : Preset) : Enc p 37 op37 := by cases p <;> decide
theorem enc41 (p : Preset) : Enc p 41 op41 := by cases p <;> decide
theorem enc45 (p : Preset) : Enc p 45 op45 := by cases p <;> decide
theorem enc49 (p : Preset) : Enc p 49 op49 := by cases p <;> decide
theorem enc53 (p : Preset) : Enc p 53 op53 := by cases p <;> decide
theorem enc57 (p : Preset) : Enc p 57 op57 := by cases p <;> decide
theorem enc61 (p : Preset) : Enc p 61 op61 := by cases p <;> decide
theorem enc65 (p : Preset) : Enc p 65 op65 := by cases p <;> decide
theorem enc69 (p : Preset) : Enc p 69 op69 := by cases p <;> decide
theorem enc73 (p : Preset) : Enc p 73 op73 := by cases p <;> decide
theorem enc77 (p : Preset) : Enc p 77 op77 := by cases p <;> decide
theorem enc81 (p : Preset) : Enc p 81 op81 := by cases p <;> decide
theorem enc85 (p : Preset) : Enc p 85 op85 := by cases p <;> decide
theorem enc89 (p : Preset) : Enc p 89 op89 := by cases p <;> decide
theorem enc93 (p : Preset) : Enc p 93 op93 := by cases p <;> decide
theorem enc97 (p : Preset) : Enc p 97 op97 := by cases p <;> decide
theorem enc100 (p : Preset) : Enc p 100 op100 := by cases p <;> decide
theorem enc102 (p : Preset) : Enc p 102 op102 := by cases p <;> decide
theorem enc105 (p : Preset) : Enc p 105 op105 := by cases p <;> decide
theorem enc107 (p : Preset) : Enc p 107 op107 := by cases p <;> decide
theorem enc112 (p : Preset) : Enc p 112 op112 := by cases p <;> decide
theorem enc117 (p : Preset) : Enc p 117 op117 := by cases p <;> decide
theorem enc120 (p : Preset) : Enc p 120 op120 := by cases p <;> decide
theorem enc127 (p : Preset) : Enc p 127 op127 := by cases p <;> decide
theorem enc129 (p : Preset) : Enc p 129 op129 := by cases p <;> decide
theorem enc131 (p : Preset) : Enc p 131 op131 := by cases p <;> decide

end Lantern.X86_64.SeenAddBits
