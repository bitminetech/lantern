import LanternReference.SeenFindKey
import LanternReference.ProduceCopyBits
import LanternModels.X86_64.lantern_seen_find_keyImage

import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.SeenFindKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000



open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)

def imageBytes (_p : Preset) := lantern_seen_find_key.bytes0
abbrev stepBound (m : Memory) (a : Args) := 24 + 24 * slots m a
abbrev length (_p : Preset) := 142
theorem small (p : Preset) : length p ≤ 142 := by cases p <;> decide

def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

abbrev readAt (dest base : GPR) (off n : Nat) : Instr :=
  ⟨.mov .q (.reg dest) (.mem {base := some base,disp := addr off}), n⟩
abbrev storeAt (base : GPR) (off : Nat) (value : Operand) (n : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base,disp := addr off}) value,n⟩


abbrev op0 : Instr := readAt .r9 .rsi 0 3
abbrev op3 : Instr := ⟨.imulr .q .r9 (.reg .r9) (some 0xffffffff9e3779b1),7⟩
abbrev op10 : Instr := ⟨.bin .add .q (.reg .r9) (.mem {base := some .rsi,disp := 24}),4⟩
abbrev op14 : Instr := ⟨.imulr .q .r9 (.reg .r9) (some 0xffffffff9e3779b1),7⟩
abbrev op21 : Instr := ⟨.bin .add .q (.reg .r9) (.mem {base := some .rsi,disp := 16}),4⟩
abbrev op25 : Instr := ⟨.imulr .q .r9 (.reg .r9) (some 0xffffffff9e3779b1),7⟩
abbrev op32 : Instr := ⟨.bin .add .q (.reg .r9) (.mem {base := some .rsi,disp := 8}),4⟩
abbrev op36 : Instr := ⟨.mov .q (.reg .rax) (.reg .r9),3⟩
abbrev op39 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 29),4⟩
abbrev op43 : Instr := ⟨.bin .xor .q (.reg .r9) (.reg .rax),3⟩
abbrev op46 : Instr := readAt .r10 .rdi 88 4
abbrev op50 : Instr := ⟨.un .dec .q (.reg .r10),3⟩
abbrev op53 : Instr := readAt .r11 .rdi 80 4
abbrev op57 : Instr := ⟨.bin .add .q (.reg .r11) (.reg .rdi),3⟩
abbrev op60 : Instr := ⟨.bin .and .q (.reg .r9) (.reg .r10),3⟩
abbrev op63 : Instr := ⟨.mov .d (.reg .rax) (.mem {base := some .r11,index := some .r9, scale := .s4}),4⟩
abbrev op67 : Instr := ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩
abbrev op69 : Instr := ⟨.jcc .e 56,2⟩
abbrev op71 : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 5),4⟩
abbrev op75 : Instr := ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi,disp := 8}),4⟩
abbrev op79 : Instr := readAt .rcx .rsi 0 3
abbrev op82 : Instr := ⟨.bin .cmp .q (.mem {base := some .rdi,index := some .rax,disp := -32}) (.reg .rcx),5⟩
abbrev op87 : Instr := ⟨.jcc .ne 33,2⟩
abbrev op89 : Instr := readAt .rcx .rsi 8 4
abbrev op93 : Instr := ⟨.bin .cmp .q (.mem {base := some .rdi,index := some .rax,disp := -24}) (.reg .rcx),5⟩
abbrev op98 : Instr := ⟨.jcc .ne 22,2⟩
abbrev op100 : Instr := readAt .rcx .rsi 16 4
abbrev op104 : Instr := ⟨.bin .cmp .q (.mem {base := some .rdi,index := some .rax,disp := -16}) (.reg .rcx),5⟩
abbrev op109 : Instr := ⟨.jcc .ne 11,2⟩
abbrev op111 : Instr := readAt .rcx .rsi 24 4
abbrev op115 : Instr := ⟨.bin .cmp .q (.mem {base := some .rdi,index := some .rax,disp := -8}) (.reg .rcx),5⟩
abbrev op120 : Instr := ⟨.jcc .e 9,2⟩
abbrev op122 : Instr := ⟨.un .inc .q (.reg .r9),3⟩
abbrev op125 : Instr := ⟨.jmp (.rel (-67)),2⟩
abbrev op127 : Instr := zeroStatus
abbrev op129 : Instr := ⟨.jmp (.rel 5),2⟩
abbrev op131 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev op136 : Instr := storeAt .rdx 0 (.reg .rax) 3
abbrev op139 : Instr := zeroStatus
abbrev op141 : Instr := returnInstr

def program (_p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, op0, [76, 139, 14]),
   (3, op3, [77, 105, 201, 177, 121, 55, 158]),
   (10, op10, [76, 3, 78, 24]),
   (14, op14, [77, 105, 201, 177, 121, 55, 158]),
   (21, op21, [76, 3, 78, 16]),
   (25, op25, [77, 105, 201, 177, 121, 55, 158]),
   (32, op32, [76, 3, 78, 8]),
   (36, op36, [76, 137, 200]),
   (39, op39, [72, 193, 232, 29]),
   (43, op43, [73, 49, 193]),
   (46, op46, [76, 139, 87, 88]),
   (50, op50, [73, 255, 202]),
   (53, op53, [76, 139, 95, 80]),
   (57, op57, [73, 1, 251]),
   (60, op60, [77, 33, 209]),
   (63, op63, [67, 139, 4, 139]),
   (67, op67, [133, 192]),
   (69, op69, [116, 56]),
   (71, op71, [72, 193, 224, 5]),
   (75, op75, [72, 3, 71, 8]),
   (79, op79, [72, 139, 14]),
   (82, op82, [72, 57, 76, 7, 224]),
   (87, op87, [117, 33]),
   (89, op89, [72, 139, 78, 8]),
   (93, op93, [72, 57, 76, 7, 232]),
   (98, op98, [117, 22]),
   (100, op100, [72, 139, 78, 16]),
   (104, op104, [72, 57, 76, 7, 240]),
   (109, op109, [117, 11]),
   (111, op111, [72, 139, 78, 24]),
   (115, op115, [72, 57, 76, 7, 248]),
   (120, op120, [116, 9]),
   (122, op122, [73, 255, 193]),
   (125, op125, [235, 189]),
   (127, op127, [49, 192]),
   (129, op129, [235, 5]),
   (131, op131, [184, 1, 0, 0, 0]),
   (136, op136, [72, 137, 2]),
   (139, op139, [49, 192]),
   (141, op141, [195])]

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

abbrev contract := Lantern.Reference.SeenFindKey.spec

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a.preset ∧
  (∀ q, Readable a q → canonical q = true) ∧
  Admissible (argsList .find a) (contract.readable m a) (contract.writable m a) e m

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
    Post .find m a (f.regs.get .rax).toNat f.mem.read ∧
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
    (allow : ∀ q, Within p 8 q → Writable .find a q) :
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


theorem done {e : Env} {m : Memory} {a : Args} (_he : Entry .find m a) (ha : admitted e m a)
    (i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ length a.preset)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base mem)
    (ok : Post .find m a (s.regs.get .rax).toNat mem.read) :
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
  have post : Post .find m a (f.regs.get .rax).toNat f.mem.read := by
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
theorem enc3 (p : Preset) : Enc p 3 op3 := by cases p <;> decide
theorem enc10 (p : Preset) : Enc p 10 op10 := by cases p <;> decide
theorem enc14 (p : Preset) : Enc p 14 op14 := by cases p <;> decide
theorem enc21 (p : Preset) : Enc p 21 op21 := by cases p <;> decide
theorem enc25 (p : Preset) : Enc p 25 op25 := by cases p <;> decide
theorem enc32 (p : Preset) : Enc p 32 op32 := by cases p <;> decide
theorem enc36 (p : Preset) : Enc p 36 op36 := by cases p <;> decide
theorem enc39 (p : Preset) : Enc p 39 op39 := by cases p <;> decide
theorem enc43 (p : Preset) : Enc p 43 op43 := by cases p <;> decide
theorem enc46 (p : Preset) : Enc p 46 op46 := by cases p <;> decide
theorem enc50 (p : Preset) : Enc p 50 op50 := by cases p <;> decide
theorem enc53 (p : Preset) : Enc p 53 op53 := by cases p <;> decide
theorem enc57 (p : Preset) : Enc p 57 op57 := by cases p <;> decide
theorem enc60 (p : Preset) : Enc p 60 op60 := by cases p <;> decide
theorem enc63 (p : Preset) : Enc p 63 op63 := by cases p <;> decide
theorem enc67 (p : Preset) : Enc p 67 op67 := by cases p <;> decide
theorem enc69 (p : Preset) : Enc p 69 op69 := by cases p <;> decide
theorem enc71 (p : Preset) : Enc p 71 op71 := by cases p <;> decide
theorem enc75 (p : Preset) : Enc p 75 op75 := by cases p <;> decide
theorem enc79 (p : Preset) : Enc p 79 op79 := by cases p <;> decide
theorem enc82 (p : Preset) : Enc p 82 op82 := by cases p <;> decide
theorem enc87 (p : Preset) : Enc p 87 op87 := by cases p <;> decide
theorem enc89 (p : Preset) : Enc p 89 op89 := by cases p <;> decide
theorem enc93 (p : Preset) : Enc p 93 op93 := by cases p <;> decide
theorem enc98 (p : Preset) : Enc p 98 op98 := by cases p <;> decide
theorem enc100 (p : Preset) : Enc p 100 op100 := by cases p <;> decide
theorem enc104 (p : Preset) : Enc p 104 op104 := by cases p <;> decide
theorem enc109 (p : Preset) : Enc p 109 op109 := by cases p <;> decide
theorem enc111 (p : Preset) : Enc p 111 op111 := by cases p <;> decide
theorem enc115 (p : Preset) : Enc p 115 op115 := by cases p <;> decide
theorem enc120 (p : Preset) : Enc p 120 op120 := by cases p <;> decide
theorem enc122 (p : Preset) : Enc p 122 op122 := by cases p <;> decide
theorem enc125 (p : Preset) : Enc p 125 op125 := by cases p <;> decide
theorem enc127 (p : Preset) : Enc p 127 op127 := by cases p <;> decide
theorem enc129 (p : Preset) : Enc p 129 op129 := by cases p <;> decide
theorem enc131 (p : Preset) : Enc p 131 op131 := by cases p <;> decide
theorem enc136 (p : Preset) : Enc p 136 op136 := by cases p <;> decide
theorem enc139 (p : Preset) : Enc p 139 op139 := by cases p <;> decide
theorem enc141 (p : Preset) : Enc p 141 op141 := by cases p <;> decide

end Lantern.X86_64.SeenFindKey
