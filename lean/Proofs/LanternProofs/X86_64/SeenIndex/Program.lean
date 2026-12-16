import LanternReference.SeenIndex
import LanternReference.ProduceCopyBits
import LanternModels.X86_64.lantern_seen_indexImage

import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.SeenIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenIndex Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000



open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)

def imageBytes (_p : Preset) := lantern_seen_index.bytes0
abbrev stepBound (m : Memory) (a : Args) := 32 + 8 * (layout m a).slots + (32 + 8 * (layout m a).slots) * (layout m a).count
abbrev length (_p : Preset) := 134
theorem small (p : Preset) : length p ≤ 134 := by cases p <;> decide

def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

abbrev readAt (dest base : GPR) (off n : Nat) : Instr :=
  ⟨.mov .q (.reg dest) (.mem {base := some base,disp := addr off}), n⟩
abbrev storeAt (base : GPR) (off : Nat) (value : Operand) (n : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) value,n⟩


abbrev op0 : Instr := readAt .r10 .rdi 88 4
abbrev op4 : Instr := readAt .r11 .rdi 80 4
abbrev op8 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .rdi),3⟩
abbrev op11 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r10),3⟩
abbrev op14 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩
abbrev op17 : Instr := ⟨.jcc .e 13,2⟩
abbrev op19 : Instr := ⟨.un .dec .q (.reg .rcx),3⟩
abbrev op22 : Instr := ⟨.mov .d (.mem {base := some .r11,index := some .rcx, scale := .s4}) (.imm 0),8⟩
abbrev op30 : Instr := ⟨.jmp (.rel (-18)),2⟩
abbrev op32 : Instr := ⟨.un .dec .q (.reg .r10),3⟩
abbrev op35 : Instr := readAt .rdx .rdi 16 4
abbrev op39 : Instr := readAt .rsi .rdi 8 4
abbrev op43 : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .rdi),3⟩
abbrev op46 : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8),3⟩
abbrev op49 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx),3⟩
abbrev op52 : Instr := ⟨.jcc .e 77,2⟩
abbrev op54 : Instr := ⟨.un .inc .q (.reg .r8),3⟩
abbrev op57 : Instr := readAt .r9 .rsi 0 3
abbrev op60 : Instr := ⟨.imulr .q .r9 (.reg .r9) (some 0xffffffff9e3779b1),7⟩
abbrev op67 : Instr := ⟨.bin .add .q (.reg .r9) (.mem {base := some .rsi,disp := 24}),4⟩
abbrev op71 : Instr := ⟨.imulr .q .r9 (.reg .r9) (some 0xffffffff9e3779b1),7⟩
abbrev op78 : Instr := ⟨.bin .add .q (.reg .r9) (.mem {base := some .rsi,disp := 16}),4⟩
abbrev op82 : Instr := ⟨.imulr .q .r9 (.reg .r9) (some 0xffffffff9e3779b1),7⟩
abbrev op89 : Instr := ⟨.bin .add .q (.reg .r9) (.mem {base := some .rsi,disp := 8}),4⟩
abbrev op93 : Instr := ⟨.mov .q (.reg .rax) (.reg .r9),3⟩
abbrev op96 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 29),4⟩
abbrev op100 : Instr := ⟨.bin .xor .q (.reg .r9) (.reg .rax),3⟩
abbrev op103 : Instr := ⟨.bin .and .q (.reg .r9) (.reg .r10),3⟩
abbrev op106 : Instr := ⟨.bin .cmp .d (.mem {base := some .r11,index := some .r9, scale := .s4}) (.imm 0),5⟩
abbrev op111 : Instr := ⟨.jcc .e 5,2⟩
abbrev op113 : Instr := ⟨.un .inc .q (.reg .r9),3⟩
abbrev op116 : Instr := ⟨.jmp (.rel (-15)),2⟩
abbrev op118 : Instr := ⟨.mov .d (.mem {base := some .r11,index := some .r9, scale := .s4}) (.reg .r8),4⟩
abbrev op122 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 32),4⟩
abbrev op126 : Instr := ⟨.un .dec .q (.reg .rdx),3⟩
abbrev op129 : Instr := ⟨.jmp (.rel (-82)),2⟩
abbrev op131 : Instr := zeroStatus
abbrev op133 : Instr := returnInstr

def program (_p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, op0, [76, 139, 87, 88]),
   (4, op4, [76, 139, 95, 80]),
   (8, op8, [73, 1, 251]),
   (11, op11, [76, 137, 209]),
   (14, op14, [72, 133, 201]),
   (17, op17, [116, 13]),
   (19, op19, [72, 255, 201]),
   (22, op22, [65, 199, 4, 139, 0, 0, 0, 0]),
   (30, op30, [235, 238]),
   (32, op32, [73, 255, 202]),
   (35, op35, [72, 139, 87, 16]),
   (39, op39, [72, 139, 119, 8]),
   (43, op43, [72, 1, 254]),
   (46, op46, [69, 49, 192]),
   (49, op49, [72, 133, 210]),
   (52, op52, [116, 77]),
   (54, op54, [73, 255, 192]),
   (57, op57, [76, 139, 14]),
   (60, op60, [77, 105, 201, 177, 121, 55, 158]),
   (67, op67, [76, 3, 78, 24]),
   (71, op71, [77, 105, 201, 177, 121, 55, 158]),
   (78, op78, [76, 3, 78, 16]),
   (82, op82, [77, 105, 201, 177, 121, 55, 158]),
   (89, op89, [76, 3, 78, 8]),
   (93, op93, [76, 137, 200]),
   (96, op96, [72, 193, 232, 29]),
   (100, op100, [73, 49, 193]),
   (103, op103, [77, 33, 209]),
   (106, op106, [67, 131, 60, 139, 0]),
   (111, op111, [116, 5]),
   (113, op113, [73, 255, 193]),
   (116, op116, [235, 241]),
   (118, op118, [71, 137, 4, 139]),
   (122, op122, [72, 131, 198, 32]),
   (126, op126, [72, 255, 202]),
   (129, op129, [235, 174]),
   (131, op131, [49, 192]),
   (133, op133, [195])]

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

abbrev contract := Lantern.Reference.SeenIndex.spec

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
theorem enc17 (p : Preset) : Enc p 17 op17 := by cases p <;> decide
theorem enc19 (p : Preset) : Enc p 19 op19 := by cases p <;> decide
theorem enc22 (p : Preset) : Enc p 22 op22 := by cases p <;> decide
theorem enc30 (p : Preset) : Enc p 30 op30 := by cases p <;> decide
theorem enc32 (p : Preset) : Enc p 32 op32 := by cases p <;> decide
theorem enc35 (p : Preset) : Enc p 35 op35 := by cases p <;> decide
theorem enc39 (p : Preset) : Enc p 39 op39 := by cases p <;> decide
theorem enc43 (p : Preset) : Enc p 43 op43 := by cases p <;> decide
theorem enc46 (p : Preset) : Enc p 46 op46 := by cases p <;> decide
theorem enc49 (p : Preset) : Enc p 49 op49 := by cases p <;> decide
theorem enc52 (p : Preset) : Enc p 52 op52 := by cases p <;> decide
theorem enc54 (p : Preset) : Enc p 54 op54 := by cases p <;> decide
theorem enc57 (p : Preset) : Enc p 57 op57 := by cases p <;> decide
theorem enc60 (p : Preset) : Enc p 60 op60 := by cases p <;> decide
theorem enc67 (p : Preset) : Enc p 67 op67 := by cases p <;> decide
theorem enc71 (p : Preset) : Enc p 71 op71 := by cases p <;> decide
theorem enc78 (p : Preset) : Enc p 78 op78 := by cases p <;> decide
theorem enc82 (p : Preset) : Enc p 82 op82 := by cases p <;> decide
theorem enc89 (p : Preset) : Enc p 89 op89 := by cases p <;> decide
theorem enc93 (p : Preset) : Enc p 93 op93 := by cases p <;> decide
theorem enc96 (p : Preset) : Enc p 96 op96 := by cases p <;> decide
theorem enc100 (p : Preset) : Enc p 100 op100 := by cases p <;> decide
theorem enc103 (p : Preset) : Enc p 103 op103 := by cases p <;> decide
theorem enc106 (p : Preset) : Enc p 106 op106 := by cases p <;> decide
theorem enc111 (p : Preset) : Enc p 111 op111 := by cases p <;> decide
theorem enc113 (p : Preset) : Enc p 113 op113 := by cases p <;> decide
theorem enc116 (p : Preset) : Enc p 116 op116 := by cases p <;> decide
theorem enc118 (p : Preset) : Enc p 118 op118 := by cases p <;> decide
theorem enc122 (p : Preset) : Enc p 122 op122 := by cases p <;> decide
theorem enc126 (p : Preset) : Enc p 126 op126 := by cases p <;> decide
theorem enc129 (p : Preset) : Enc p 129 op129 := by cases p <;> decide
theorem enc131 (p : Preset) : Enc p 131 op131 := by cases p <;> decide
theorem enc133 (p : Preset) : Enc p 133 op133 := by cases p <;> decide

end Lantern.X86_64.SeenIndex
