import LanternReference.SeenSuperset
import LanternReference.ProduceCopyBits
import LanternModels.X86_64.lantern_seen_supersetImage

import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.SeenSuperset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenSuperset Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000



open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)

def imageBytes (_p : Preset) := lantern_seen_superset.bytes0
abbrev stepBound (m : Memory) (a : Args) := 16 + (48 + 12 * span a) * count m a
abbrev length (_p : Preset) := 171
theorem small (p : Preset) : length p ≤ 171 := by cases p <;> decide

def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

abbrev readAt (dest base : GPR) (off n : Nat) : Instr :=
  ⟨.mov .q (.reg dest) (.mem {base := some base,disp := addr off}), n⟩
abbrev storeAt (base : GPR) (off : Nat) (value : Operand) (n : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) value,n⟩


abbrev op0 : Instr := readAt .r10 .rdi 32 4
abbrev op4 : Instr := readAt .r9 .rdi 24 4
abbrev op8 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi),3⟩
abbrev op11 : Instr := ⟨.bin .test .q (.reg .r10) (.reg .r10),3⟩
abbrev op14 : Instr := ⟨.jcc .e 131,6⟩
abbrev op20 : Instr := readAt .rax .rsi 0 3
abbrev op23 : Instr := ⟨.bin .cmp .q (.mem {base := some .r9, disp := 0}) (.reg .rax),3⟩
abbrev op26 : Instr := ⟨.jcc .ne 108,2⟩
abbrev op28 : Instr := readAt .rax .rsi 8 4
abbrev op32 : Instr := ⟨.bin .cmp .q (.mem {base := some .r9, disp := 40}) (.reg .rax),4⟩
abbrev op36 : Instr := ⟨.jcc .ne 98,2⟩
abbrev op38 : Instr := readAt .rax .rsi 16 4
abbrev op42 : Instr := ⟨.bin .cmp .q (.mem {base := some .r9, disp := 48}) (.reg .rax),4⟩
abbrev op46 : Instr := ⟨.jcc .ne 88,2⟩
abbrev op48 : Instr := readAt .rax .rsi 24 4
abbrev op52 : Instr := ⟨.bin .cmp .q (.mem {base := some .r9, disp := 56}) (.reg .rax),4⟩
abbrev op56 : Instr := ⟨.jcc .ne 78,2⟩
abbrev op58 : Instr := readAt .rax .rdx 0 3
abbrev op61 : Instr := ⟨.bin .cmp .q (.mem {base := some .r9, disp := 8}) (.reg .rax),4⟩
abbrev op65 : Instr := ⟨.jcc .ne 69,2⟩
abbrev op67 : Instr := readAt .rax .rdx 8 4
abbrev op71 : Instr := ⟨.bin .cmp .q (.mem {base := some .r9, disp := 16}) (.reg .rax),4⟩
abbrev op75 : Instr := ⟨.jcc .ne 59,2⟩
abbrev op77 : Instr := readAt .rax .rdx 16 4
abbrev op81 : Instr := ⟨.bin .cmp .q (.mem {base := some .r9, disp := 24}) (.reg .rax),4⟩
abbrev op85 : Instr := ⟨.jcc .ne 49,2⟩
abbrev op87 : Instr := readAt .rax .rdx 24 4
abbrev op91 : Instr := ⟨.bin .cmp .q (.mem {base := some .r9, disp := 32}) (.reg .rax),4⟩
abbrev op95 : Instr := ⟨.jcc .ne 39,2⟩
abbrev op97 : Instr := readAt .rdi .rsi 24 4
abbrev op101 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 7),4⟩
abbrev op105 : Instr := ⟨.shift .shr .q (.reg .rdi) (.imm8 3),4⟩
abbrev op109 : Instr := ⟨.bin .xor .d (.reg .r11) (.reg .r11),3⟩
abbrev op112 : Instr := ⟨.bin .cmp .q (.reg .r11) (.reg .rdi),3⟩
abbrev op115 : Instr := ⟨.jcc .ae 44,2⟩
abbrev op117 : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .r9, index := some .r11, disp := 64}),6⟩
abbrev op123 : Instr := ⟨.un .not .d (.reg .rax),2⟩
abbrev op125 : Instr := ⟨.bin .test .b (.mem {base := some .rcx, index := some .r11}) (.reg .rax),4⟩
abbrev op129 : Instr := ⟨.jcc .ne 5,2⟩
abbrev op131 : Instr := ⟨.un .inc .q (.reg .r11),3⟩
abbrev op134 : Instr := ⟨.jmp (.rel (-24)),2⟩
abbrev op136 : Instr := ⟨.bin .add .q (.reg .r9) (.imm 320),7⟩
abbrev op143 : Instr := ⟨.un .dec .q (.reg .r10),3⟩
abbrev op146 : Instr := ⟨.jmp (.rel (-140)),5⟩
abbrev op151 : Instr := storeAt .r8 0 (.imm 0) 7
abbrev op158 : Instr := zeroStatus
abbrev op160 : Instr := returnInstr
abbrev op161 : Instr := storeAt .r8 0 (.imm 1) 7
abbrev op168 : Instr := zeroStatus
abbrev op170 : Instr := returnInstr

def program (_p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, op0, [76, 139, 87, 32]),
   (4, op4, [76, 139, 79, 24]),
   (8, op8, [73, 1, 249]),
   (11, op11, [77, 133, 210]),
   (14, op14, [15, 132, 131, 0, 0, 0]),
   (20, op20, [72, 139, 6]),
   (23, op23, [73, 57, 1]),
   (26, op26, [117, 108]),
   (28, op28, [72, 139, 70, 8]),
   (32, op32, [73, 57, 65, 40]),
   (36, op36, [117, 98]),
   (38, op38, [72, 139, 70, 16]),
   (42, op42, [73, 57, 65, 48]),
   (46, op46, [117, 88]),
   (48, op48, [72, 139, 70, 24]),
   (52, op52, [73, 57, 65, 56]),
   (56, op56, [117, 78]),
   (58, op58, [72, 139, 2]),
   (61, op61, [73, 57, 65, 8]),
   (65, op65, [117, 69]),
   (67, op67, [72, 139, 66, 8]),
   (71, op71, [73, 57, 65, 16]),
   (75, op75, [117, 59]),
   (77, op77, [72, 139, 66, 16]),
   (81, op81, [73, 57, 65, 24]),
   (85, op85, [117, 49]),
   (87, op87, [72, 139, 66, 24]),
   (91, op91, [73, 57, 65, 32]),
   (95, op95, [117, 39]),
   (97, op97, [72, 139, 126, 24]),
   (101, op101, [72, 131, 199, 7]),
   (105, op105, [72, 193, 239, 3]),
   (109, op109, [69, 49, 219]),
   (112, op112, [73, 57, 251]),
   (115, op115, [115, 44]),
   (117, op117, [67, 15, 182, 68, 25, 64]),
   (123, op123, [247, 208]),
   (125, op125, [66, 132, 4, 25]),
   (129, op129, [117, 5]),
   (131, op131, [73, 255, 195]),
   (134, op134, [235, 232]),
   (136, op136, [73, 129, 193, 64, 1, 0, 0]),
   (143, op143, [73, 255, 202]),
   (146, op146, [233, 116, 255, 255, 255]),
   (151, op151, [73, 199, 0, 0, 0, 0, 0]),
   (158, op158, [49, 192]),
   (160, op160, [195]),
   (161, op161, [73, 199, 0, 1, 0, 0, 0]),
   (168, op168, [49, 192]),
   (170, op170, [195])]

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

abbrev contract := Lantern.Reference.SeenSuperset.spec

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
theorem enc14 (p : Preset) : Enc p 14 op14 := by cases p <;> decide
theorem enc20 (p : Preset) : Enc p 20 op20 := by cases p <;> decide
theorem enc23 (p : Preset) : Enc p 23 op23 := by cases p <;> decide
theorem enc26 (p : Preset) : Enc p 26 op26 := by cases p <;> decide
theorem enc28 (p : Preset) : Enc p 28 op28 := by cases p <;> decide
theorem enc32 (p : Preset) : Enc p 32 op32 := by cases p <;> decide
theorem enc36 (p : Preset) : Enc p 36 op36 := by cases p <;> decide
theorem enc38 (p : Preset) : Enc p 38 op38 := by cases p <;> decide
theorem enc42 (p : Preset) : Enc p 42 op42 := by cases p <;> decide
theorem enc46 (p : Preset) : Enc p 46 op46 := by cases p <;> decide
theorem enc48 (p : Preset) : Enc p 48 op48 := by cases p <;> decide
theorem enc52 (p : Preset) : Enc p 52 op52 := by cases p <;> decide
theorem enc56 (p : Preset) : Enc p 56 op56 := by cases p <;> decide
theorem enc58 (p : Preset) : Enc p 58 op58 := by cases p <;> decide
theorem enc61 (p : Preset) : Enc p 61 op61 := by cases p <;> decide
theorem enc65 (p : Preset) : Enc p 65 op65 := by cases p <;> decide
theorem enc67 (p : Preset) : Enc p 67 op67 := by cases p <;> decide
theorem enc71 (p : Preset) : Enc p 71 op71 := by cases p <;> decide
theorem enc75 (p : Preset) : Enc p 75 op75 := by cases p <;> decide
theorem enc77 (p : Preset) : Enc p 77 op77 := by cases p <;> decide
theorem enc81 (p : Preset) : Enc p 81 op81 := by cases p <;> decide
theorem enc85 (p : Preset) : Enc p 85 op85 := by cases p <;> decide
theorem enc87 (p : Preset) : Enc p 87 op87 := by cases p <;> decide
theorem enc91 (p : Preset) : Enc p 91 op91 := by cases p <;> decide
theorem enc95 (p : Preset) : Enc p 95 op95 := by cases p <;> decide
theorem enc97 (p : Preset) : Enc p 97 op97 := by cases p <;> decide
theorem enc101 (p : Preset) : Enc p 101 op101 := by cases p <;> decide
theorem enc105 (p : Preset) : Enc p 105 op105 := by cases p <;> decide
theorem enc109 (p : Preset) : Enc p 109 op109 := by cases p <;> decide
theorem enc112 (p : Preset) : Enc p 112 op112 := by cases p <;> decide
theorem enc115 (p : Preset) : Enc p 115 op115 := by cases p <;> decide
theorem enc117 (p : Preset) : Enc p 117 op117 := by cases p <;> decide
theorem enc123 (p : Preset) : Enc p 123 op123 := by cases p <;> decide
theorem enc125 (p : Preset) : Enc p 125 op125 := by cases p <;> decide
theorem enc129 (p : Preset) : Enc p 129 op129 := by cases p <;> decide
theorem enc131 (p : Preset) : Enc p 131 op131 := by cases p <;> decide
theorem enc134 (p : Preset) : Enc p 134 op134 := by cases p <;> decide
theorem enc136 (p : Preset) : Enc p 136 op136 := by cases p <;> decide
theorem enc143 (p : Preset) : Enc p 143 op143 := by cases p <;> decide
theorem enc146 (p : Preset) : Enc p 146 op146 := by cases p <;> decide
theorem enc151 (p : Preset) : Enc p 151 op151 := by cases p <;> decide
theorem enc158 (p : Preset) : Enc p 158 op158 := by cases p <;> decide
theorem enc160 (p : Preset) : Enc p 160 op160 := by cases p <;> decide
theorem enc161 (p : Preset) : Enc p 161 op161 := by cases p <;> decide
theorem enc168 (p : Preset) : Enc p 168 op168 := by cases p <;> decide
theorem enc170 (p : Preset) : Enc p 170 op170 := by cases p <;> decide

end Lantern.X86_64.SeenSuperset
