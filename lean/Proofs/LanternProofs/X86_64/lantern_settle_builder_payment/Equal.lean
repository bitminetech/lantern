import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.SettleBuilderPayment
import LanternModels.X86_64.lantern_settle_builder_paymentImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_settle_builder_payment

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SettleBuilderPayment Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def imageBytes (p : Preset) := if p = .mainnet then lantern_settle_builder_payment.bytes0 else lantern_settle_builder_payment.bytes1
def lengthOf (_ : Preset) := 154
abbrev stepBound (_ : Memory) (_ : Args) : Nat := 48

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def i0 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 0}), 3⟩
private def i3 (p : Preset) : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm (addr (limit p))), 4⟩
private def i7 : Instr := ⟨.jcc .ae 129, 6⟩
private def i13 : Instr := ⟨.imulr .q .rax (.reg .rax) (some (addr 56)), 4⟩
private def i17 (p : Preset) : Instr := ⟨.lea .q .rsi {base := some .rdi, index := some .rax, disp := addr (payments p)}, 8⟩
private def i25 : Instr := ⟨.bin .cmp .q (.mem {base := some .rsi, disp := addr 32}) (.imm 0), 5⟩
private def i30 : Instr := ⟨.jcc .e 80, 2⟩
private def i32 (p : Preset) : Instr := ⟨.lea .q .rcx {base := some .rdi, disp := addr (queue p)}, 7⟩
private def i39 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := addr 8}), 4⟩
private def i43 : Instr := ⟨.imulr .q .rax (.reg .rdx) (some (addr 40)), 4⟩
private def i47 : Instr := ⟨.bin .add .q (.reg .rax) (.mem {base := some .rcx}), 3⟩
private def i50 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rcx, disp := addr 16}), 4⟩
private def i54 : Instr := ⟨.bin .sub .q (.reg .r8) (.reg .rax), 3⟩
private def i57 : Instr := ⟨.bin .cmp .q (.reg .r8) (.imm 40), 4⟩
private def i61 : Instr := ⟨.jcc .b 85, 2⟩
private def i63 : Instr := ⟨.un .inc .q (.reg .rdx), 3⟩
private def i66 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 8}) (.reg .rdx), 4⟩
private def i70 : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rax), 3⟩
private def i73 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 8}), 4⟩
private def i77 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 0}) (.reg .rax), 3⟩
private def i80 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 16}), 4⟩
private def i84 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 8}) (.reg .rax), 4⟩
private def i88 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 24}), 4⟩
private def i92 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 16}) (.reg .rax), 4⟩
private def i96 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 32}), 4⟩
private def i100 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 24}) (.reg .rax), 4⟩
private def i104 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := addr 40}), 4⟩
private def i108 : Instr := ⟨.mov .q (.mem {base := some .rdi, disp := addr 32}) (.reg .rax), 4⟩
private def i114 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := addr 0}) (.reg .rax), 3⟩
private def i117 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := addr 8}) (.reg .rax), 4⟩
private def i121 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := addr 16}) (.reg .rax), 4⟩
private def i125 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := addr 24}) (.reg .rax), 4⟩
private def i129 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := addr 32}) (.reg .rax), 4⟩
private def i133 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := addr 40}) (.reg .rax), 4⟩
private def i137 : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := addr 48}) (.reg .rax), 4⟩
private def i142 : Instr := ⟨.mov .d (.reg .rax) (.imm 70), 5⟩
private def i148 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩

def program (p : Preset) : List (Nat × Instr × List UInt8) := match p with
  | .mainnet =>
    [(0, i0, [0x48, 0x8b, 0x06]),
     (3, (i3 p), [0x48, 0x83, 0xf8, 0x40]),
     (7, i7, [0x0f, 0x83, 0x81, 0x00, 0x00, 0x00]),
     (13, i13, [0x48, 0x6b, 0xc0, 0x38]),
     (17, (i17 p), [0x48, 0x8d, 0xb4, 0x07, 0x10, 0xc9, 0x29, 0x00]),
     (25, i25, [0x48, 0x83, 0x7e, 0x20, 0x00]),
     (30, i30, [0x74, 0x50]),
     (32, (i32 p), [0x48, 0x8d, 0x8f, 0x10, 0xd7, 0x29, 0x00]),
     (39, i39, [0x48, 0x8b, 0x51, 0x08]),
     (43, i43, [0x48, 0x6b, 0xc2, 0x28]),
     (47, i47, [0x48, 0x03, 0x01]),
     (50, i50, [0x4c, 0x8b, 0x41, 0x10]),
     (54, i54, [0x49, 0x29, 0xc0]),
     (57, i57, [0x49, 0x83, 0xf8, 0x28]),
     (61, i61, [0x72, 0x55]),
     (63, i63, [0x48, 0xff, 0xc2]),
     (66, i66, [0x48, 0x89, 0x51, 0x08]),
     (70, i70, [0x48, 0x01, 0xc7]),
     (73, i73, [0x48, 0x8b, 0x46, 0x08]),
     (77, i77, [0x48, 0x89, 0x07]),
     (80, i80, [0x48, 0x8b, 0x46, 0x10]),
     (84, i84, [0x48, 0x89, 0x47, 0x08]),
     (88, i88, [0x48, 0x8b, 0x46, 0x18]),
     (92, i92, [0x48, 0x89, 0x47, 0x10]),
     (96, i96, [0x48, 0x8b, 0x46, 0x20]),
     (100, i100, [0x48, 0x89, 0x47, 0x18]),
     (104, i104, [0x48, 0x8b, 0x46, 0x28]),
     (108, i108, [0x48, 0x89, 0x47, 0x20]),
     (112, zeroStatus, [0x31, 0xc0]),
     (114, i114, [0x48, 0x89, 0x06]),
     (117, i117, [0x48, 0x89, 0x46, 0x08]),
     (121, i121, [0x48, 0x89, 0x46, 0x10]),
     (125, i125, [0x48, 0x89, 0x46, 0x18]),
     (129, i129, [0x48, 0x89, 0x46, 0x20]),
     (133, i133, [0x48, 0x89, 0x46, 0x28]),
     (137, i137, [0x48, 0x89, 0x46, 0x30]),
     (141, returnInstr, [0xc3]),
     (142, i142, [0xb8, 0x46, 0x00, 0x00, 0x00]),
     (147, returnInstr, [0xc3]),
     (148, i148, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (153, returnInstr, [0xc3])]
  | .minimal =>
    [(0, i0, [0x48, 0x8b, 0x06]),
     (3, (i3 p), [0x48, 0x83, 0xf8, 0x10]),
     (7, i7, [0x0f, 0x83, 0x81, 0x00, 0x00, 0x00]),
     (13, i13, [0x48, 0x6b, 0xc0, 0x38]),
     (17, (i17 p), [0x48, 0x8d, 0xb4, 0x07, 0x98, 0x29, 0x00, 0x00]),
     (25, i25, [0x48, 0x83, 0x7e, 0x20, 0x00]),
     (30, i30, [0x74, 0x50]),
     (32, (i32 p), [0x48, 0x8d, 0x8f, 0x18, 0x2d, 0x00, 0x00]),
     (39, i39, [0x48, 0x8b, 0x51, 0x08]),
     (43, i43, [0x48, 0x6b, 0xc2, 0x28]),
     (47, i47, [0x48, 0x03, 0x01]),
     (50, i50, [0x4c, 0x8b, 0x41, 0x10]),
     (54, i54, [0x49, 0x29, 0xc0]),
     (57, i57, [0x49, 0x83, 0xf8, 0x28]),
     (61, i61, [0x72, 0x55]),
     (63, i63, [0x48, 0xff, 0xc2]),
     (66, i66, [0x48, 0x89, 0x51, 0x08]),
     (70, i70, [0x48, 0x01, 0xc7]),
     (73, i73, [0x48, 0x8b, 0x46, 0x08]),
     (77, i77, [0x48, 0x89, 0x07]),
     (80, i80, [0x48, 0x8b, 0x46, 0x10]),
     (84, i84, [0x48, 0x89, 0x47, 0x08]),
     (88, i88, [0x48, 0x8b, 0x46, 0x18]),
     (92, i92, [0x48, 0x89, 0x47, 0x10]),
     (96, i96, [0x48, 0x8b, 0x46, 0x20]),
     (100, i100, [0x48, 0x89, 0x47, 0x18]),
     (104, i104, [0x48, 0x8b, 0x46, 0x28]),
     (108, i108, [0x48, 0x89, 0x47, 0x20]),
     (112, zeroStatus, [0x31, 0xc0]),
     (114, i114, [0x48, 0x89, 0x06]),
     (117, i117, [0x48, 0x89, 0x46, 0x08]),
     (121, i121, [0x48, 0x89, 0x46, 0x10]),
     (125, i125, [0x48, 0x89, 0x46, 0x18]),
     (129, i129, [0x48, 0x89, 0x46, 0x20]),
     (133, i133, [0x48, 0x89, 0x46, 0x28]),
     (137, i137, [0x48, 0x89, 0x46, 0x30]),
     (141, returnInstr, [0xc3]),
     (142, i142, [0xb8, 0x46, 0x00, 0x00, 0x00]),
     (147, returnInstr, [0xc3]),
     (148, i148, [0xb8, 0x01, 0x00, 0x00, 0x00]),
     (153, returnInstr, [0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Preset) : (imageBytes p).size = lengthOf p := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e (a.preset) ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rsi → g ≠ .rcx → g ≠ .rdx → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hj hk h11 => (regs g hg hc hd he8 h10 hs hj hk h11).trans (h.regs g hg hc hd he8 h10 hs hj hk h11),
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
    {p : Preset} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p;unfold lengthOf at *;omega)

private theorem codeRetAddr (e : Env) {p : Preset} (h : Image e p) (j : Nat) (hj : j < 8) :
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
    (machine.returned e f ∧ f.ms = none) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem loaded {e : Env} {s : Cpu} {m : Memory} {a : Args} {i : Nat}
    (ha : admitted e m a) (h : At e s i e.cpu.mem) :
    bytesLoaded (imageBytes (a.preset)) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes (a.preset)) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes (a.preset)) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes (a.preset)).size := j.isLt; have := bodySize (a.preset);unfold lengthOf at *;omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes (a.preset)) e.base s.mem)
    {op : Instr} (found : instrAt (a.preset) i = some op)
    (fits : i + op.len ≤ lengthOf (a.preset)) (ht : t = step op s)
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

private theorem done {e : Env} {m : Memory} {a : Args} (_he : Entry m a) (ha : admitted e m a)
    (i : Nat) (op : instrAt (a.preset) i = some returnInstr) (bound : i+1 ≤ lengthOf (a.preset))
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes (a.preset)) e.base mem)
    (ok : Post m a (s.regs.get .rax).toNat mem.read) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have mem : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.2 _ (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2,ha.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := mem.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨live,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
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
  refine ⟨f,?_,rfl,post,⟨⟨preserved,(returnFP p.live can).trans p.fp⟩,live⟩,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ bytes) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 0)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i39Step {s : Cpu} (h : s.ms = none) :
    X86.step i39 s = (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rcx + addr 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i39,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i39Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i39 s) :
    At e b (i+4) mem ∧ b.regs.get .rdx = (s.mem.readSize .q (s.regs.get .rcx + addr 8)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i39Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i50Step {s : Cpu} (h : s.ms = none) :
    X86.step i50 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rcx + addr 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i50,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i50Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i50 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rcx + addr 16)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i50Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i73Step {s : Cpu} (h : s.ms = none) :
    X86.step i73 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i73,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i73Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i73 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 8)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i73Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i80Step {s : Cpu} (h : s.ms = none) :
    X86.step i80 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i80,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i80Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i80 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 16)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i80Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i88Step {s : Cpu} (h : s.ms = none) :
    X86.step i88 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 24))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i88,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i88Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i88 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 24)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i88Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i96Step {s : Cpu} (h : s.ms = none) :
    X86.step i96 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 32))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i96,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i96Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i96 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 32)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i96Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i104Step {s : Cpu} (h : s.ms = none) :
    X86.step i104 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsi + addr 40))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i104,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i104Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i104 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rsi + addr 40)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i104Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i54Step {s : Cpu} (h : s.ms = none) :
    X86.step i54 s = ((s.setFlags (Flags.sub .q (s.regs.get .r8) (s.regs.get .rax) s.flags)).setReg .q .r8 (s.regs.get .r8 - s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i54,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i54Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i54 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.regs.get .r8 - s.regs.get .rax) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i54Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i70Step {s : Cpu} (h : s.ms = none) :
    X86.step i70 s = ((s.setFlags (Flags.add .q (s.regs.get .rdi) (s.regs.get .rax) s.flags)).setReg .q .rdi (s.regs.get .rdi + s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i70,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i70Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i70 s) :
    At e b (i+3) mem ∧ b.regs.get .rdi = (s.regs.get .rdi + s.regs.get .rax) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i70Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i17Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i17 p) s = (s.setReg .q .rsi (s.regs.get .rdi + s.regs.get .rax + addr (payments p))).setRip (s.rip + 8) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i17Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i17 p) s) :
    At e b (i+8) mem ∧ b.regs.get .rsi = (s.regs.get .rdi + s.regs.get .rax + addr (payments p)) ∧
      ∀ g, g ≠ .rsi → b.regs.get g = s.regs.get g := by
  rw [hb,i17Step p h.live]
  refine ⟨h.same (len := 8) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i32Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i32 p) s = (s.setReg .q .rcx (s.regs.get .rdi + addr (queue p))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i32,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i32Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i32 p) s) :
    At e b (i+7) mem ∧ b.regs.get .rcx = (s.regs.get .rdi + addr (queue p)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i32Step p h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i47Step {s : Cpu} (h : s.ms = none) :
    X86.step i47 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rcx + addr 0)) s.flags)).setReg .q .rax (s.regs.get .rax + s.mem.readSize .q (s.regs.get .rcx + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i47,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i47Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i47 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax + s.mem.readSize .q (s.regs.get .rcx + addr 0)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i47Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i63Step {s : Cpu} (h : s.ms = none) :
    X86.step i63 s = ((s.setFlags (Flags.inc .q (s.regs.get .rdx) s.flags)).setReg .q .rdx (s.regs.get .rdx + 1)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i63,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i63Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i63 s) :
    At e b (i+3) mem ∧ b.regs.get .rdx = (s.regs.get .rdx + 1) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i63Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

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
private theorem i13Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i13 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rax * addr 56 ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i13,step_imulr .q .rax _ (some (addr 56)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i43Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i43 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = s.regs.get .rdx * addr 40 ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i43,step_imulr .q .rax _ (some (addr 40)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i3Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i3 p) s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (addr (limit p)) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i3Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i3 p) s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (addr (limit p)) s.flags)).flags := by
  rw [hb,i3Step p h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i25Step {s : Cpu} (h : s.ms = none) :
    X86.step i25 s = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rsi + addr 32)) (0) s.flags)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i25,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i25Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i25 s) :
    At e b (i+5) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.get .rsi + addr 32)) (0) s.flags)).flags := by
  rw [hb,i25Step h.live]
  exact ⟨h.same (len := 5) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i57Step {s : Cpu} (h : s.ms = none) :
    X86.step i57 s = (s.setFlags (Flags.sub .q (s.regs.get .r8) (40) s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i57,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i57Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i57 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r8) (40) s.flags)).flags := by
  rw [hb,i57Step h.live]
  exact ⟨h.same (len := 4) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem jump7 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 7 e.cpu.mem) (ht : t = step i7 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 142 else 13) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 13 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (129) = e.base + addr 142 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (129)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨142,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 142 else e.base+addr 13} := by
    rw [ht,i7,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump30 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 30 e.cpu.mem) (ht : t = step i30 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 112 else 32) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 32 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (80) = e.base + addr 112 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (80)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨112,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 112 else e.base+addr 32} := by
    rw [ht,i30,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump61 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 61 e.cpu.mem) (ht : t = step i61 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 148 else 63) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 2 = e.base + addr 63 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 2 + (85) = e.base + addr 148 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 2 + (85)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨148,by rw [bodySize];cases a.preset <;> decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 148 else e.base+addr 63} := by
    rw [ht,i61,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 2 = addr 2 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp

private theorem i66Step {s : Cpu} (h : s.ms = none) :
    X86.step i66 s = (s.writeMem .q (s.regs.get .rcx + addr 8) (s.regs.get .rdx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i66,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i77Step {s : Cpu} (h : s.ms = none) :
    X86.step i77 s = (s.writeMem .q (s.regs.get .rdi + addr 0) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i77,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i84Step {s : Cpu} (h : s.ms = none) :
    X86.step i84 s = (s.writeMem .q (s.regs.get .rdi + addr 8) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i84,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i92Step {s : Cpu} (h : s.ms = none) :
    X86.step i92 s = (s.writeMem .q (s.regs.get .rdi + addr 16) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i92,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i100Step {s : Cpu} (h : s.ms = none) :
    X86.step i100 s = (s.writeMem .q (s.regs.get .rdi + addr 24) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i100,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i108Step {s : Cpu} (h : s.ms = none) :
    X86.step i108 s = (s.writeMem .q (s.regs.get .rdi + addr 32) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i108,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i114Step {s : Cpu} (h : s.ms = none) :
    X86.step i114 s = (s.writeMem .q (s.regs.get .rsi + addr 0) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i114,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i117Step {s : Cpu} (h : s.ms = none) :
    X86.step i117 s = (s.writeMem .q (s.regs.get .rsi + addr 8) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i117,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i121Step {s : Cpu} (h : s.ms = none) :
    X86.step i121 s = (s.writeMem .q (s.regs.get .rsi + addr 16) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i121,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i125Step {s : Cpu} (h : s.ms = none) :
    X86.step i125 s = (s.writeMem .q (s.regs.get .rsi + addr 24) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i125,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i129Step {s : Cpu} (h : s.ms = none) :
    X86.step i129 s = (s.writeMem .q (s.regs.get .rsi + addr 32) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i129,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i133Step {s : Cpu} (h : s.ms = none) :
    X86.step i133 s = (s.writeMem .q (s.regs.get .rsi + addr 40) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i133,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i137Step {s : Cpu} (h : s.ms = none) :
    X86.step i137 s = (s.writeMem .q (s.regs.get .rsi + addr 48) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i137,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i142Step {s : Cpu} (h : s.ms = none) :
    X86.step i142 s =
      (s.setReg .d .rax (70#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i142,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i142Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i142 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (70#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i142Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i148Step {s : Cpu} (h : s.ms = none) :
    X86.step i148 s =
      (s.setReg .d .rax (1#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i148,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i148Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i148 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i148Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i112Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i112Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i112Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | contradiction | rfl
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
def clearLog (e : Env) : Log := (e.base+addr 112,zeroStatus) :: (e.base+addr 114,i114) :: (e.base+addr 117,i117) :: (e.base+addr 121,i121) :: (e.base+addr 125,i125) :: (e.base+addr 129,i129) :: (e.base+addr 133,i133) :: (e.base+addr 137,i137) :: (e.base+addr 141,returnInstr) :: []
def invalidLog (e : Env) : Log := (e.base+addr 142,i142) :: (e.base+addr 147,returnInstr) :: []
def shortLog (e : Env) : Log := (e.base+addr 148,i148) :: (e.base+addr 153,returnInstr) :: []
def addLog (e : Env) : Log := (e.base+addr 63,i63) :: (e.base+addr 66,i66) :: (e.base+addr 70,i70) :: (e.base+addr 73,i73) :: (e.base+addr 77,i77) :: (e.base+addr 80,i80) :: (e.base+addr 84,i84) :: (e.base+addr 88,i88) :: (e.base+addr 92,i92) :: (e.base+addr 96,i96) :: (e.base+addr 100,i100) :: (e.base+addr 104,i104) :: (e.base+addr 108,i108) :: clearLog e
def roomLog (e : Env) (a : Args) : Log :=
  (e.base+addr 32,(i32 (a.preset))) :: (e.base+addr 39,i39) :: (e.base+addr 43,i43) :: (e.base+addr 47,i47) :: (e.base+addr 50,i50) :: (e.base+addr 54,i54) :: (e.base+addr 57,i57) :: (e.base+addr 61,i61) ::
    (if room a < 40 then shortLog e else addLog e)
def validLog (e : Env) (a : Args) : Log :=
  (e.base+addr 13,i13) :: (e.base+addr 17,(i17 (a.preset))) :: (e.base+addr 25,i25) :: (e.base+addr 30,i30) ::
    (if a.amount = 0 then clearLog e else roomLog e a)
def trace (e : Env) (_ : Memory) (a : Args) : Log :=
  (e.base+addr 0,i0) :: (e.base+addr 3,(i3 (a.preset))) :: (e.base+addr 7,i7) ::
    (if limit a.preset ≤ a.pos then invalidLog e else validLog e a)
def clearData (e : Env) (a : Args) : List DataAccess :=
  ⟨true,addr (payment a+8*0),8⟩ :: ⟨true,addr (payment a+8*1),8⟩ :: ⟨true,addr (payment a+8*2),8⟩ :: ⟨true,addr (payment a+8*3),8⟩ :: ⟨true,addr (payment a+8*4),8⟩ :: ⟨true,addr (payment a+8*5),8⟩ :: ⟨true,addr (payment a+8*6),8⟩ :: returnData e
def addData (e : Env) (a : Args) : List DataAccess :=
  ⟨true,addr (header a+8),8⟩ ::
  ⟨false,addr (src a+8*0),8⟩ :: ⟨true,addr (dst a+8*0),8⟩ :: ⟨false,addr (src a+8*1),8⟩ :: ⟨true,addr (dst a+8*1),8⟩ :: ⟨false,addr (src a+8*2),8⟩ :: ⟨true,addr (dst a+8*2),8⟩ :: ⟨false,addr (src a+8*3),8⟩ :: ⟨true,addr (dst a+8*3),8⟩ :: ⟨false,addr (src a+8*4),8⟩ :: ⟨true,addr (dst a+8*4),8⟩ :: clearData e a
def roomData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (header a+8),8⟩ :: ⟨false,addr (header a),8⟩ :: ⟨false,addr (header a+16),8⟩ ::
    (if room a < 40 then returnData e else addData e a)
def validData (e : Env) (a : Args) : List DataAccess :=
  ⟨false,addr (payment a+32),8⟩ :: (if a.amount = 0 then clearData e a else roomData e a)
def accesses (e : Env) (_ : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr a.index,8⟩ :: (if limit a.preset ≤ a.pos then returnData e else validData e a)

private theorem clear {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s112 : Cpu) (H112 : At e s112 112 s112.mem)
    (pay : s112.regs.get .rsi = addr (payment a))
    (ok : Good a) (img112 : bytesLoaded (imageBytes a.preset) e.base s112.mem)
    (pref : Clearing m a 0 s112.mem.read)
    : Runs e m a s112 (clearLog e) (clearData e a) := by
  have hb := he.bounds
  have hp := he.valid ok.valid
  obtain ⟨s114,eq112⟩ : ∃ t, t = step zeroStatus s112 := ⟨_,rfl⟩
  obtain ⟨H114,set112,keep112⟩ := i112Write H112 eq112
  have img114 : bytesLoaded (imageBytes a.preset) e.base s114.mem := by rw [H114.memory];exact img112
  obtain ⟨s117,eq114⟩ : ∃ t, t = step i114 s114 := ⟨_,rfl⟩
  have loc114 : s114.regs.get .rsi + addr (0) = addr (payment a+8*0) := by rw [keep112 .rsi (by decide),pay,← BitVec.ofNat_add] <;> rfl
  have obs114 : accessOf i114 s114 = [⟨true,addr (payment a+8*0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i114,Ea.addr,Ea.offset] <;> simpa [addr] using loc114
  have val114 : s114.regs.get .rax = addr (0) := by rw [set112] <;> rfl
  have regs114 : s117.regs = s114.regs := by rw [eq114,i114Step H114.live];rfl
  have H117 : At e s117 117 s117.mem := by
    rw [eq114,i114Step H114.live]
    exact ⟨H114.live,by rw [Cpu.setRip_rip,H114.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H114.regs,H114.direction,H114.fp⟩
  have mem114 : s117.mem = s114.mem.writeSize .q (addr (payment a+8*0)) (addr (0)) := by
    rw [eq114,i114Step H114.live,loc114,val114];rfl
  obtain ⟨img117,w114⟩ := write ha img114 (payment a+8*0) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.zero (i := 0) (by decide) h)
  rw [← mem114] at img117 w114
  rw [H114.memory] at w114
  have c1 := pref.next he ok (by decide) w114
  obtain ⟨s121,eq117⟩ : ∃ t, t = step i117 s117 := ⟨_,rfl⟩
  have loc117 : s117.regs.get .rsi + addr (8) = addr (payment a+8*1) := by rw [regs114,keep112 .rsi (by decide),pay,← BitVec.ofNat_add] <;> rfl
  have obs117 : accessOf i117 s117 = [⟨true,addr (payment a+8*1),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i117,Ea.addr,Ea.offset] <;> simpa [addr] using loc117
  have val117 : s117.regs.get .rax = addr (0) := by rw [regs114,set112] <;> rfl
  have regs117 : s121.regs = s117.regs := by rw [eq117,i117Step H117.live];rfl
  have H121 : At e s121 121 s121.mem := by
    rw [eq117,i117Step H117.live]
    exact ⟨H117.live,by rw [Cpu.setRip_rip,H117.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H117.regs,H117.direction,H117.fp⟩
  have mem117 : s121.mem = s117.mem.writeSize .q (addr (payment a+8*1)) (addr (0)) := by
    rw [eq117,i117Step H117.live,loc117,val117];rfl
  obtain ⟨img121,w117⟩ := write ha img117 (payment a+8*1) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.zero (i := 1) (by decide) h)
  rw [← mem117] at img121 w117
  have c2 := c1.next he ok (by decide) w117
  obtain ⟨s125,eq121⟩ : ∃ t, t = step i121 s121 := ⟨_,rfl⟩
  have loc121 : s121.regs.get .rsi + addr (16) = addr (payment a+8*2) := by rw [regs117,regs114,keep112 .rsi (by decide),pay,← BitVec.ofNat_add] <;> rfl
  have obs121 : accessOf i121 s121 = [⟨true,addr (payment a+8*2),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i121,Ea.addr,Ea.offset] <;> simpa [addr] using loc121
  have val121 : s121.regs.get .rax = addr (0) := by rw [regs117,regs114,set112] <;> rfl
  have regs121 : s125.regs = s121.regs := by rw [eq121,i121Step H121.live];rfl
  have H125 : At e s125 125 s125.mem := by
    rw [eq121,i121Step H121.live]
    exact ⟨H121.live,by rw [Cpu.setRip_rip,H121.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H121.regs,H121.direction,H121.fp⟩
  have mem121 : s125.mem = s121.mem.writeSize .q (addr (payment a+8*2)) (addr (0)) := by
    rw [eq121,i121Step H121.live,loc121,val121];rfl
  obtain ⟨img125,w121⟩ := write ha img121 (payment a+8*2) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.zero (i := 2) (by decide) h)
  rw [← mem121] at img125 w121
  have c3 := c2.next he ok (by decide) w121
  obtain ⟨s129,eq125⟩ : ∃ t, t = step i125 s125 := ⟨_,rfl⟩
  have loc125 : s125.regs.get .rsi + addr (24) = addr (payment a+8*3) := by rw [regs121,regs117,regs114,keep112 .rsi (by decide),pay,← BitVec.ofNat_add] <;> rfl
  have obs125 : accessOf i125 s125 = [⟨true,addr (payment a+8*3),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i125,Ea.addr,Ea.offset] <;> simpa [addr] using loc125
  have val125 : s125.regs.get .rax = addr (0) := by rw [regs121,regs117,regs114,set112] <;> rfl
  have regs125 : s129.regs = s125.regs := by rw [eq125,i125Step H125.live];rfl
  have H129 : At e s129 129 s129.mem := by
    rw [eq125,i125Step H125.live]
    exact ⟨H125.live,by rw [Cpu.setRip_rip,H125.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H125.regs,H125.direction,H125.fp⟩
  have mem125 : s129.mem = s125.mem.writeSize .q (addr (payment a+8*3)) (addr (0)) := by
    rw [eq125,i125Step H125.live,loc125,val125];rfl
  obtain ⟨img129,w125⟩ := write ha img125 (payment a+8*3) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.zero (i := 3) (by decide) h)
  rw [← mem125] at img129 w125
  have c4 := c3.next he ok (by decide) w125
  obtain ⟨s133,eq129⟩ : ∃ t, t = step i129 s129 := ⟨_,rfl⟩
  have loc129 : s129.regs.get .rsi + addr (32) = addr (payment a+8*4) := by rw [regs125,regs121,regs117,regs114,keep112 .rsi (by decide),pay,← BitVec.ofNat_add] <;> rfl
  have obs129 : accessOf i129 s129 = [⟨true,addr (payment a+8*4),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i129,Ea.addr,Ea.offset] <;> simpa [addr] using loc129
  have val129 : s129.regs.get .rax = addr (0) := by rw [regs125,regs121,regs117,regs114,set112] <;> rfl
  have regs129 : s133.regs = s129.regs := by rw [eq129,i129Step H129.live];rfl
  have H133 : At e s133 133 s133.mem := by
    rw [eq129,i129Step H129.live]
    exact ⟨H129.live,by rw [Cpu.setRip_rip,H129.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H129.regs,H129.direction,H129.fp⟩
  have mem129 : s133.mem = s129.mem.writeSize .q (addr (payment a+8*4)) (addr (0)) := by
    rw [eq129,i129Step H129.live,loc129,val129];rfl
  obtain ⟨img133,w129⟩ := write ha img129 (payment a+8*4) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.zero (i := 4) (by decide) h)
  rw [← mem129] at img133 w129
  have c5 := c4.next he ok (by decide) w129
  obtain ⟨s137,eq133⟩ : ∃ t, t = step i133 s133 := ⟨_,rfl⟩
  have loc133 : s133.regs.get .rsi + addr (40) = addr (payment a+8*5) := by rw [regs129,regs125,regs121,regs117,regs114,keep112 .rsi (by decide),pay,← BitVec.ofNat_add] <;> rfl
  have obs133 : accessOf i133 s133 = [⟨true,addr (payment a+8*5),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i133,Ea.addr,Ea.offset] <;> simpa [addr] using loc133
  have val133 : s133.regs.get .rax = addr (0) := by rw [regs129,regs125,regs121,regs117,regs114,set112] <;> rfl
  have regs133 : s137.regs = s133.regs := by rw [eq133,i133Step H133.live];rfl
  have H137 : At e s137 137 s137.mem := by
    rw [eq133,i133Step H133.live]
    exact ⟨H133.live,by rw [Cpu.setRip_rip,H133.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H133.regs,H133.direction,H133.fp⟩
  have mem133 : s137.mem = s133.mem.writeSize .q (addr (payment a+8*5)) (addr (0)) := by
    rw [eq133,i133Step H133.live,loc133,val133];rfl
  obtain ⟨img137,w133⟩ := write ha img133 (payment a+8*5) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.zero (i := 5) (by decide) h)
  rw [← mem133] at img137 w133
  have c6 := c5.next he ok (by decide) w133
  obtain ⟨s141,eq137⟩ : ∃ t, t = step i137 s137 := ⟨_,rfl⟩
  have loc137 : s137.regs.get .rsi + addr (48) = addr (payment a+8*6) := by rw [regs133,regs129,regs125,regs121,regs117,regs114,keep112 .rsi (by decide),pay,← BitVec.ofNat_add] <;> rfl
  have obs137 : accessOf i137 s137 = [⟨true,addr (payment a+8*6),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i137,Ea.addr,Ea.offset] <;> simpa [addr] using loc137
  have val137 : s137.regs.get .rax = addr (0) := by rw [regs133,regs129,regs125,regs121,regs117,regs114,set112] <;> rfl
  have regs137 : s141.regs = s137.regs := by rw [eq137,i137Step H137.live];rfl
  have H141 : At e s141 141 s141.mem := by
    rw [eq137,i137Step H137.live]
    exact ⟨H137.live,by rw [Cpu.setRip_rip,H137.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H137.regs,H137.direction,H137.fp⟩
  have mem137 : s141.mem = s137.mem.writeSize .q (addr (payment a+8*6)) (addr (0)) := by
    rw [eq137,i137Step H137.live,loc137,val137];rfl
  obtain ⟨img141,w137⟩ := write ha img137 (payment a+8*6) (0) (by unfold Fits;omega)
    (by decide) (fun _ h => ok.zero (i := 6) (by decide) h)
  rw [← mem137] at img141 w137
  have c7 := c6.next he ok (by decide) w137
  have post : Post m a (s141.regs.get .rax).toNat s141.mem.read := by
    rw [regs137,regs133,regs129,regs125,regs121,regs117,regs114,set112]
    exact c7.finish he ok
  have rest := done he ha 141 (by cases a.preset <;> rfl) (by cases a.preset <;> decide) s141 H141 img141 post
  have run137 := prepend ha H137 img137 (op := i137) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq137 rfl rfl rfl obs137 rest
  have run133 := prepend ha H133 img133 (op := i133) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq133 rfl rfl rfl obs133 run137
  have run129 := prepend ha H129 img129 (op := i129) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq129 rfl rfl rfl obs129 run133
  have run125 := prepend ha H125 img125 (op := i125) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq125 rfl rfl rfl obs125 run129
  have run121 := prepend ha H121 img121 (op := i121) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq121 rfl rfl rfl obs121 run125
  have run117 := prepend ha H117 img117 (op := i117) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq117 rfl rfl rfl obs117 run121
  have run114 := prepend ha H114 img114 (op := i114) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq114 rfl rfl rfl obs114 run117
  have run112 := prepend ha H112 img112 (op := zeroStatus) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq112 rfl rfl rfl (items := []) rfl run114
  exact run112

private theorem failinvalid {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s142 : Cpu) (H142 : At e s142 142 e.cpu.mem)
    (bad : ¬a.pos < limit a.preset)
    : Runs e m a s142 (invalidLog e) (returnData e) := by
  obtain ⟨s147,eq142⟩ : ∃ t, t = step i142 s142 := ⟨_,rfl⟩
  obtain ⟨H147,set142,keep142⟩ := i142Write H142 eq142
  have post : Post m a (s147.regs.get .rax).toNat e.cpu.mem.read := by
    rw [set142]
    exact SettleBuilderPayment.failure he 70 (fun h => bad h.valid) (by rw [ite_eq_right bad]) (funext ha.2.memory)
  have rest := done he ha 147 (by cases a.preset <;> rfl) (by cases a.preset <;> decide) s147 H147 (by rw [← ha.1.loaded];exact ha.2.loaded) post
  have run142 := prepend ha H142 (loaded ha H142) (op := i142) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq142 rfl rfl rfl (items := []) rfl rest
  exact run142

private theorem failshort {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s148 : Cpu) (H148 : At e s148 148 e.cpu.mem)
    (v : a.pos < limit a.preset) (no : ¬sufficient a)
    : Runs e m a s148 (shortLog e) (returnData e) := by
  obtain ⟨s153,eq148⟩ : ∃ t, t = step i148 s148 := ⟨_,rfl⟩
  obtain ⟨H153,set148,keep148⟩ := i148Write H148 eq148
  have post : Post m a (s153.regs.get .rax).toNat e.cpu.mem.read := by
    rw [set148]
    exact SettleBuilderPayment.failure he 1 (fun h => no h.fits) (by rw [ite_eq_left v]) (funext ha.2.memory)
  have rest := done he ha 153 (by cases a.preset <;> rfl) (by cases a.preset <;> decide) s153 H153 (by rw [← ha.1.loaded];exact ha.2.loaded) post
  have run148 := prepend ha H148 (loaded ha H148) (op := i148) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq148 rfl rfl rfl (items := []) rfl rest
  exact run148

private theorem add {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s63 : Cpu) (H63 : At e s63 63 e.cpu.mem)
    (pay : s63.regs.get .rsi = addr (payment a))
    (state : s63.regs.get .rdi = addr (a.state))
    (hdr : s63.regs.get .rcx = addr (header a))
    (cnt : s63.regs.get .rdx = addr (a.count))
    (off : s63.regs.get .rax = addr (offset a))
    (ok : Good a) (nz : a.amount ≠ 0)
    : Runs e m a s63 (addLog e) (addData e a) := by
  have hb := he.bounds
  have hp := he.valid ok.valid
  have hd := he.space ok nz
  obtain ⟨s66,eq63⟩ : ∃ t, t = step i63 s63 := ⟨_,rfl⟩
  obtain ⟨H66,set63,keep63⟩ := i63Write H63 eq63
  have img66 := loaded ha H66
  obtain ⟨s70,eq66⟩ : ∃ t, t = step i66 s66 := ⟨_,rfl⟩
  have loc66 : s66.regs.get .rcx + addr (8) = addr (header a+8) := by rw [keep63 _ (by decide),hdr,← BitVec.ofNat_add]
  have obs66 : accessOf i66 s66 = [⟨true,addr (header a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i66,Ea.addr,Ea.offset] <;> simpa [addr] using loc66
  have val66 : s66.regs.get .rdx = addr (a.count+1) := by rw [set63,cnt];unfold addr;rw [BitVec.ofNat_add] <;> rfl
  have regs66 : s70.regs = s66.regs := by rw [eq66,i66Step H66.live];rfl
  have H70 : At e s70 70 s70.mem := by
    rw [eq66,i66Step H66.live]
    exact ⟨H66.live,by rw [Cpu.setRip_rip,H66.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H66.regs,H66.direction,H66.fp⟩
  have mem66 : s70.mem = s66.mem.writeSize .q (addr (header a+8)) (addr (a.count+1)) := by
    rw [eq66,i66Step H66.live,loc66,val66];rfl
  obtain ⟨img70,w66⟩ := write ha img66 (header a+8) (a.count+1) (by unfold Fits;omega)
    (by omega) (fun _ h => ok.count nz h)
  rw [← mem66] at img70 w66
  rw [H66.memory,show e.cpu.mem.read = m from funext ha.2.memory] at w66
  have a0 := startAdd ok nz w66
  obtain ⟨s73,eq70⟩ : ∃ t, t = step i70 s70 := ⟨_,rfl⟩
  obtain ⟨H73,set70,keep70⟩ := i70Write H70 eq70
  have img73 : bytesLoaded (imageBytes a.preset) e.base s73.mem := by rw [H73.memory];exact img70
  have dest : s73.regs.get .rdi = addr (dst a) := by
    rw [set70,regs66,keep63 _ (by decide),state,keep63 _ (by decide),off,← BitVec.ofNat_add];rfl
  obtain ⟨s77,eq73⟩ : ∃ t, t = step i73 s73 := ⟨_,rfl⟩
  obtain ⟨H77,set73,keep73⟩ := i73Write H73 eq73
  have img77 : bytesLoaded (imageBytes a.preset) e.base s77.mem := by rw [H77.memory];exact img70
  have loc73 : s73.regs.get .rsi + addr 8 = addr (src a+8*0) := by
    rw [keep70 .rsi (by decide),regs66,keep63 .rsi (by decide),pay,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs73 : accessOf i73 s73 = [⟨false,addr (src a+8*0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i73,Ea.addr,Ea.offset] <;> simpa [addr] using loc73
  obtain ⟨s80,eq77⟩ : ∃ t, t = step i77 s77 := ⟨_,rfl⟩
  have loc77 : s77.regs.get .rdi + addr (0) = addr (dst a+8*0) := by rw [keep73 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs77 : accessOf i77 s77 = [⟨true,addr (dst a+8*0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i77,Ea.addr,Ea.offset] <;> simpa [addr] using loc77
  have val77 : s77.regs.get .rax = addr (u64At s70.mem.read (src a+8*0)) := by rw [set73,loc73,H73.memory,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits src;omega)]
  have regs77 : s80.regs = s77.regs := by rw [eq77,i77Step H77.live];rfl
  have H80 : At e s80 80 s80.mem := by
    rw [eq77,i77Step H77.live]
    exact ⟨H77.live,by rw [Cpu.setRip_rip,H77.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H77.regs,H77.direction,H77.fp⟩
  have mem77 : s80.mem = s77.mem.writeSize .q (addr (dst a+8*0)) (addr (u64At s70.mem.read (src a+8*0))) := by
    rw [eq77,i77Step H77.live,loc77,val77];rfl
  obtain ⟨img80,w77⟩ := write ha img77 (dst a+8*0) (u64At s70.mem.read (src a+8*0)) (by unfold Fits;omega)
    (SettleBuilderPayment.u64At_lt ..) (fun _ h => ok.data nz (i := 0) (by decide) h)
  rw [← mem77] at img80 w77
  rw [H77.memory] at w77
  have a1 := a0.next he ok nz (by decide) w77
  obtain ⟨s84,eq80⟩ : ∃ t, t = step i80 s80 := ⟨_,rfl⟩
  obtain ⟨H84,set80,keep80⟩ := i80Write H80 eq80
  have img84 : bytesLoaded (imageBytes a.preset) e.base s84.mem := by rw [H84.memory];exact img80
  have loc80 : s80.regs.get .rsi + addr 16 = addr (src a+8*1) := by
    rw [regs77,keep73 .rsi (by decide),keep70 .rsi (by decide),regs66,keep63 .rsi (by decide),pay,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs80 : accessOf i80 s80 = [⟨false,addr (src a+8*1),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i80,Ea.addr,Ea.offset] <;> simpa [addr] using loc80
  obtain ⟨s88,eq84⟩ : ∃ t, t = step i84 s84 := ⟨_,rfl⟩
  have loc84 : s84.regs.get .rdi + addr (8) = addr (dst a+8*1) := by rw [keep80 .rdi (by decide),regs77,keep73 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs84 : accessOf i84 s84 = [⟨true,addr (dst a+8*1),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i84,Ea.addr,Ea.offset] <;> simpa [addr] using loc84
  have val84 : s84.regs.get .rax = addr (u64At s80.mem.read (src a+8*1)) := by rw [set80,loc80,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits src;omega)]
  have regs84 : s88.regs = s84.regs := by rw [eq84,i84Step H84.live];rfl
  have H88 : At e s88 88 s88.mem := by
    rw [eq84,i84Step H84.live]
    exact ⟨H84.live,by rw [Cpu.setRip_rip,H84.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H84.regs,H84.direction,H84.fp⟩
  have mem84 : s88.mem = s84.mem.writeSize .q (addr (dst a+8*1)) (addr (u64At s80.mem.read (src a+8*1))) := by
    rw [eq84,i84Step H84.live,loc84,val84];rfl
  obtain ⟨img88,w84⟩ := write ha img84 (dst a+8*1) (u64At s80.mem.read (src a+8*1)) (by unfold Fits;omega)
    (SettleBuilderPayment.u64At_lt ..) (fun _ h => ok.data nz (i := 1) (by decide) h)
  rw [← mem84] at img88 w84
  rw [H84.memory] at w84
  have a2 := a1.next he ok nz (by decide) w84
  obtain ⟨s92,eq88⟩ : ∃ t, t = step i88 s88 := ⟨_,rfl⟩
  obtain ⟨H92,set88,keep88⟩ := i88Write H88 eq88
  have img92 : bytesLoaded (imageBytes a.preset) e.base s92.mem := by rw [H92.memory];exact img88
  have loc88 : s88.regs.get .rsi + addr 24 = addr (src a+8*2) := by
    rw [regs84,keep80 .rsi (by decide),regs77,keep73 .rsi (by decide),keep70 .rsi (by decide),regs66,keep63 .rsi (by decide),pay,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs88 : accessOf i88 s88 = [⟨false,addr (src a+8*2),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i88,Ea.addr,Ea.offset] <;> simpa [addr] using loc88
  obtain ⟨s96,eq92⟩ : ∃ t, t = step i92 s92 := ⟨_,rfl⟩
  have loc92 : s92.regs.get .rdi + addr (16) = addr (dst a+8*2) := by rw [keep88 .rdi (by decide),regs84,keep80 .rdi (by decide),regs77,keep73 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs92 : accessOf i92 s92 = [⟨true,addr (dst a+8*2),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i92,Ea.addr,Ea.offset] <;> simpa [addr] using loc92
  have val92 : s92.regs.get .rax = addr (u64At s88.mem.read (src a+8*2)) := by rw [set88,loc88,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits src;omega)]
  have regs92 : s96.regs = s92.regs := by rw [eq92,i92Step H92.live];rfl
  have H96 : At e s96 96 s96.mem := by
    rw [eq92,i92Step H92.live]
    exact ⟨H92.live,by rw [Cpu.setRip_rip,H92.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H92.regs,H92.direction,H92.fp⟩
  have mem92 : s96.mem = s92.mem.writeSize .q (addr (dst a+8*2)) (addr (u64At s88.mem.read (src a+8*2))) := by
    rw [eq92,i92Step H92.live,loc92,val92];rfl
  obtain ⟨img96,w92⟩ := write ha img92 (dst a+8*2) (u64At s88.mem.read (src a+8*2)) (by unfold Fits;omega)
    (SettleBuilderPayment.u64At_lt ..) (fun _ h => ok.data nz (i := 2) (by decide) h)
  rw [← mem92] at img96 w92
  rw [H92.memory] at w92
  have a3 := a2.next he ok nz (by decide) w92
  obtain ⟨s100,eq96⟩ : ∃ t, t = step i96 s96 := ⟨_,rfl⟩
  obtain ⟨H100,set96,keep96⟩ := i96Write H96 eq96
  have img100 : bytesLoaded (imageBytes a.preset) e.base s100.mem := by rw [H100.memory];exact img96
  have loc96 : s96.regs.get .rsi + addr 32 = addr (src a+8*3) := by
    rw [regs92,keep88 .rsi (by decide),regs84,keep80 .rsi (by decide),regs77,keep73 .rsi (by decide),keep70 .rsi (by decide),regs66,keep63 .rsi (by decide),pay,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs96 : accessOf i96 s96 = [⟨false,addr (src a+8*3),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i96,Ea.addr,Ea.offset] <;> simpa [addr] using loc96
  obtain ⟨s104,eq100⟩ : ∃ t, t = step i100 s100 := ⟨_,rfl⟩
  have loc100 : s100.regs.get .rdi + addr (24) = addr (dst a+8*3) := by rw [keep96 .rdi (by decide),regs92,keep88 .rdi (by decide),regs84,keep80 .rdi (by decide),regs77,keep73 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs100 : accessOf i100 s100 = [⟨true,addr (dst a+8*3),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i100,Ea.addr,Ea.offset] <;> simpa [addr] using loc100
  have val100 : s100.regs.get .rax = addr (u64At s96.mem.read (src a+8*3)) := by rw [set96,loc96,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits src;omega)]
  have regs100 : s104.regs = s100.regs := by rw [eq100,i100Step H100.live];rfl
  have H104 : At e s104 104 s104.mem := by
    rw [eq100,i100Step H100.live]
    exact ⟨H100.live,by rw [Cpu.setRip_rip,H100.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H100.regs,H100.direction,H100.fp⟩
  have mem100 : s104.mem = s100.mem.writeSize .q (addr (dst a+8*3)) (addr (u64At s96.mem.read (src a+8*3))) := by
    rw [eq100,i100Step H100.live,loc100,val100];rfl
  obtain ⟨img104,w100⟩ := write ha img100 (dst a+8*3) (u64At s96.mem.read (src a+8*3)) (by unfold Fits;omega)
    (SettleBuilderPayment.u64At_lt ..) (fun _ h => ok.data nz (i := 3) (by decide) h)
  rw [← mem100] at img104 w100
  rw [H100.memory] at w100
  have a4 := a3.next he ok nz (by decide) w100
  obtain ⟨s108,eq104⟩ : ∃ t, t = step i104 s104 := ⟨_,rfl⟩
  obtain ⟨H108,set104,keep104⟩ := i104Write H104 eq104
  have img108 : bytesLoaded (imageBytes a.preset) e.base s108.mem := by rw [H108.memory];exact img104
  have loc104 : s104.regs.get .rsi + addr 40 = addr (src a+8*4) := by
    rw [regs100,keep96 .rsi (by decide),regs92,keep88 .rsi (by decide),regs84,keep80 .rsi (by decide),regs77,keep73 .rsi (by decide),keep70 .rsi (by decide),regs66,keep63 .rsi (by decide),pay,← BitVec.ofNat_add];unfold src;rw [Nat.add_assoc]
  have obs104 : accessOf i104 s104 = [⟨false,addr (src a+8*4),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i104,Ea.addr,Ea.offset] <;> simpa [addr] using loc104
  obtain ⟨s112,eq108⟩ : ∃ t, t = step i108 s108 := ⟨_,rfl⟩
  have loc108 : s108.regs.get .rdi + addr (32) = addr (dst a+8*4) := by rw [keep104 .rdi (by decide),regs100,keep96 .rdi (by decide),regs92,keep88 .rdi (by decide),regs84,keep80 .rdi (by decide),regs77,keep73 .rdi (by decide),dest,← BitVec.ofNat_add] <;> rfl
  have obs108 : accessOf i108 s108 = [⟨true,addr (dst a+8*4),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i108,Ea.addr,Ea.offset] <;> simpa [addr] using loc108
  have val108 : s108.regs.get .rax = addr (u64At s104.mem.read (src a+8*4)) := by rw [set104,loc104,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits src;omega)]
  have regs108 : s112.regs = s108.regs := by rw [eq108,i108Step H108.live];rfl
  have H112 : At e s112 112 s112.mem := by
    rw [eq108,i108Step H108.live]
    exact ⟨H108.live,by rw [Cpu.setRip_rip,H108.pc,BitVec.add_assoc];cases a.preset <;> rfl,rfl,H108.regs,H108.direction,H108.fp⟩
  have mem108 : s112.mem = s108.mem.writeSize .q (addr (dst a+8*4)) (addr (u64At s104.mem.read (src a+8*4))) := by
    rw [eq108,i108Step H108.live,loc108,val108];rfl
  obtain ⟨img112,w108⟩ := write ha img108 (dst a+8*4) (u64At s104.mem.read (src a+8*4)) (by unfold Fits;omega)
    (SettleBuilderPayment.u64At_lt ..) (fun _ h => ok.data nz (i := 4) (by decide) h)
  rw [← mem108] at img112 w108
  rw [H108.memory] at w108
  have a5 := a4.next he ok nz (by decide) w108
  have tail : Runs e m a s112 (clearLog e) (clearData e a) := by
    apply clear he ha _ H112 _ ok img112 a5.ready
    rw [regs108,keep104 .rsi (by decide),regs100,keep96 .rsi (by decide),regs92,keep88 .rsi (by decide),regs84,keep80 .rsi (by decide),regs77,keep73 .rsi (by decide),keep70 .rsi (by decide),regs66,keep63 .rsi (by decide),pay]
  have rest := tail
  have run108 := prepend ha H108 img108 (op := i108) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq108 rfl rfl rfl obs108 rest
  have run104 := prepend ha H104 img104 (op := i104) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq104 rfl rfl rfl obs104 run108
  have run100 := prepend ha H100 img100 (op := i100) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq100 rfl rfl rfl obs100 run104
  have run96 := prepend ha H96 img96 (op := i96) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq96 rfl rfl rfl obs96 run100
  have run92 := prepend ha H92 img92 (op := i92) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq92 rfl rfl rfl obs92 run96
  have run88 := prepend ha H88 img88 (op := i88) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq88 rfl rfl rfl obs88 run92
  have run84 := prepend ha H84 img84 (op := i84) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq84 rfl rfl rfl obs84 run88
  have run80 := prepend ha H80 img80 (op := i80) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq80 rfl rfl rfl obs80 run84
  have run77 := prepend ha H77 img77 (op := i77) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq77 rfl rfl rfl obs77 run80
  have run73 := prepend ha H73 img73 (op := i73) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq73 rfl rfl rfl obs73 run77
  have run70 := prepend ha H70 img70 (op := i70) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq70 rfl rfl rfl (items := []) rfl run73
  have run66 := prepend ha H66 (loaded ha H66) (op := i66) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq66 rfl rfl rfl obs66 run70
  have run63 := prepend ha H63 (loaded ha H63) (op := i63) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq63 rfl rfl rfl (items := []) rfl run66
  exact run63

private theorem space {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s32 : Cpu) (H32 : At e s32 32 e.cpu.mem)
    (pay : s32.regs.get .rsi = addr (payment a))
    (state : s32.regs.get .rdi = addr (a.state))
    (v : a.pos < limit a.preset) (nz : a.amount ≠ 0)
    : Runs e m a s32 (roomLog e a) (roomData e a) := by
  have hb := he.bounds
  unfold roomLog roomData
  obtain ⟨s39,eq32⟩ : ∃ t, t = step (i32 (a.preset)) s32 := ⟨_,rfl⟩
  obtain ⟨H39,set32,keep32⟩ := i32Write a.preset H32 eq32
  have hdr : s39.regs.get .rcx = addr (header a) := by rw [set32,state,← BitVec.ofNat_add];rfl
  obtain ⟨s43,eq39⟩ : ∃ t, t = step i39 s39 := ⟨_,rfl⟩
  obtain ⟨H43,set39,keep39⟩ := i39Write H39 eq39
  have loc39 : s39.regs.get .rcx + addr 8 = addr (header a+8) := by rw [hdr,← BitVec.ofNat_add] <;> rfl
  have obs39 : accessOf i39 s39 = [⟨false,addr (header a+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i39,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc39
  have rd39 : s43.regs.get .rdx = addr (a.count) := by
    rw [set39,loc39,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [H39.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.countEq)
  obtain ⟨s47,eq43⟩ : ∃ t, t = step i43 s43 := ⟨_,rfl⟩
  obtain ⟨H47,set43,keep43⟩ := i43Write H43 eq43
  obtain ⟨s50,eq47⟩ : ∃ t, t = step i47 s47 := ⟨_,rfl⟩
  obtain ⟨H50,set47,keep47⟩ := i47Write H47 eq47
  have loc47 : s47.regs.get .rcx + addr 0 = addr (header a) := by
    rw [keep43 _ (by decide),keep39 _ (by decide),hdr,← BitVec.ofNat_add];rfl
  have obs47 : accessOf i47 s47 = [⟨false,addr (header a),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i47,Ea.addr,Ea.offset] <;> simpa [addr] using loc47
  have off : s50.regs.get .rax = addr (offset a) := by
    rw [set47,loc47,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),
      H47.memory,show e.cpu.mem.read = m from funext ha.2.memory,he.startEq,set43,rd39,
      ← BitVec.ofNat_mul,BitVec.add_comm,← BitVec.ofNat_add];rfl
  obtain ⟨s54,eq50⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
  obtain ⟨H54,set50,keep50⟩ := i50Write H50 eq50
  have loc50 : s50.regs.get .rcx + addr 16 = addr (header a+16) := by rw [keep47 .rcx (by decide),keep43 .rcx (by decide),keep39 .rcx (by decide),hdr,← BitVec.ofNat_add] <;> rfl
  have obs50 : accessOf i50 s50 = [⟨false,addr (header a+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i50,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc50
  have rd50 : s54.regs.get .r8 = addr (a.stop) := by
    rw [set50,loc50,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega)]
    exact congrArg addr (by rw [H50.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.stopEq)
  obtain ⟨s57,eq54⟩ : ∃ t, t = step i54 s54 := ⟨_,rfl⟩
  obtain ⟨H57,set54,keep54⟩ := i54Write H54 eq54
  obtain ⟨s61,eq57⟩ : ∃ t, t = step i57 s57 := ⟨_,rfl⟩
  obtain ⟨H61,regs57,flags57⟩ := i57Write H57 eq57
  obtain ⟨s63,eq61⟩ : ∃ t, t = step i61 s61 := ⟨_,rfl⟩
  have left : s57.regs.get .r8 = addr (room a) := by
    rw [set54,rd50,keep50 _ (by decide),off,he.roomEq]
  have test : Cc.eval .b s61.flags = decide (room a < 40) := by
    rw [flags57]
    have hz : room a < 2^64 := by unfold room;omega
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,left,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt hz]
    rfl
  obtain ⟨H63,regs61⟩ := jump61 ha H61 eq61 _ test
  have tail : Runs e m a s63 (if room a < 40 then shortLog e else addLog e)
      (if room a < 40 then returnData e else addData e a) := by
    by_cases lack : room a < 40
    · rw [ite_eq_left lack] at H63 ⊢
      rw [ite_eq_left lack]
      exact failshort he ha _ H63 v (fun h => (Nat.not_le.mpr lack) (h v nz))
    rw [ite_eq_right lack] at H63 ⊢
    rw [ite_eq_right lack]
    apply add he ha _ H63
    · rw [regs61,regs57,keep54 .rsi (by decide),keep50 .rsi (by decide),keep47 .rsi (by decide),keep43 .rsi (by decide),keep39 .rsi (by decide),keep32 .rsi (by decide),pay]
    · rw [regs61,regs57,keep54 .rdi (by decide),keep50 .rdi (by decide),keep47 .rdi (by decide),keep43 .rdi (by decide),keep39 .rdi (by decide),keep32 .rdi (by decide),state]
    · rw [regs61,regs57,keep54 .rcx (by decide),keep50 .rcx (by decide),keep47 .rcx (by decide),keep43 .rcx (by decide),keep39 .rcx (by decide),hdr]
    · rw [regs61,regs57,keep54 .rdx (by decide),keep50 .rdx (by decide),keep47 .rdx (by decide),keep43 .rdx (by decide),rd39]
    · rw [regs61,regs57,keep54 .rax (by decide),keep50 .rax (by decide),off]
    · exact ⟨v,fun _ _ => by omega⟩
    · exact nz
  have rest := tail
  have run61 := prepend ha H61 (loaded ha H61) (op := i61) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq61 rfl rfl rfl (items := []) rfl rest
  have run57 := prepend ha H57 (loaded ha H57) (op := i57) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq57 rfl rfl rfl (items := []) rfl run61
  have run54 := prepend ha H54 (loaded ha H54) (op := i54) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq54 rfl rfl rfl (items := []) rfl run57
  have run50 := prepend ha H50 (loaded ha H50) (op := i50) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq50 rfl rfl rfl obs50 run54
  have run47 := prepend ha H47 (loaded ha H47) (op := i47) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq47 rfl rfl rfl obs47 run50
  have run43 := prepend ha H43 (loaded ha H43) (op := i43) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq43 rfl rfl rfl (items := []) rfl run47
  have run39 := prepend ha H39 (loaded ha H39) (op := i39) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq39 rfl rfl rfl obs39 run43
  have run32 := prepend ha H32 (loaded ha H32) (op := (i32 (a.preset))) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq32 rfl rfl rfl (items := []) rfl run39
  exact run32
private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

private theorem selectedPayment {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s13 : Cpu) (H13 : At e s13 13 e.cpu.mem)
    (state : s13.regs.get .rdi = addr (a.state))
    (pos : s13.regs.get .rax = addr (a.pos))
    (v : a.pos < limit a.preset)
    : Runs e m a s13 (validLog e a) (validData e a) := by
  have hb := he.bounds
  have hp := he.valid v
  unfold validLog validData
  obtain ⟨s17,eq13⟩ : ∃ t, t = step i13 s13 := ⟨_,rfl⟩
  obtain ⟨H17,set13,keep13⟩ := i13Write H13 eq13
  obtain ⟨s25,eq17⟩ : ∃ t, t = step (i17 (a.preset)) s17 := ⟨_,rfl⟩
  obtain ⟨H25,set17,keep17⟩ := i17Write a.preset H17 eq17
  obtain ⟨s30,eq25⟩ : ∃ t, t = step i25 s25 := ⟨_,rfl⟩
  obtain ⟨H30,regs25,flags25⟩ := i25Write H25 eq25
  obtain ⟨s32,eq30⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
  have pay : s25.regs.get .rsi = addr (payment a) := by
    rw [set17,set13,pos,keep13 _ (by decide),state,← BitVec.ofNat_mul,← BitVec.ofNat_add,
      ← BitVec.ofNat_add,Nat.add_right_comm];rfl
  have loc25 : s25.regs.get .rsi + addr 32 = addr (payment a+32) := by
    rw [pay,← BitVec.ofNat_add]
  have obs25 : accessOf i25 s25 = [⟨false,addr (payment a+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i25,Ea.addr,Ea.offset] <;> simpa [addr] using loc25
  have test : Cc.eval .e s30.flags = decide (a.amount = 0) := by
    rw [flags25]
    change Cc.eval .e (Flags.sub .q _ _ _) = _
    rw [cc_eq,loc25,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (by unfold Fits;omega),
      H25.memory,show e.cpu.mem.read = m from funext ha.2.memory,he.amountEq v]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hp.2.2.2];rfl
  obtain ⟨H32,regs30⟩ := jump30 ha H30 eq30 _ test
  have tail : Runs e m a s32 (if a.amount = 0 then clearLog e else roomLog e a)
      (if a.amount = 0 then clearData e a else roomData e a) := by
    by_cases zero : a.amount = 0
    · rw [ite_eq_left zero] at H32 ⊢
      rw [ite_eq_left zero]
      apply clear he ha _ (by rw [H32.memory];exact H32)
      · rw [regs30,regs25,pay]
      · exact ⟨v,fun _ nz => (nz zero).elim⟩
      · exact loaded ha H32
      · rw [H32.memory,show e.cpu.mem.read = m from funext ha.2.memory]
        exact noBid zero
    rw [ite_eq_right zero] at H32 ⊢
    rw [ite_eq_right zero]
    apply space he ha _ H32 _ _ v zero
    · rw [regs30,regs25,pay]
    · rw [regs30,regs25,keep17 _ (by decide),keep13 _ (by decide),state]
  have rest := tail
  have run30 := prepend ha H30 (loaded ha H30) (op := i30) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq30 rfl rfl rfl (items := []) rfl rest
  have run25 := prepend ha H25 (loaded ha H25) (op := i25) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq25 rfl rfl rfl obs25 run30
  have run17 := prepend ha H17 (loaded ha H17) (op := (i17 (a.preset))) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq17 rfl rfl rfl (items := []) rfl run25
  have run13 := prepend ha H13 (loaded ha H13) (op := i13) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq13 rfl rfl rfl (items := []) rfl run17
  exact run13
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have state : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have idx : s0.regs.get .rsi = addr a.index := ha.2.argValues 1 (by simp [argsList])
  unfold trace accesses
  obtain ⟨s3,eq0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,set0,keep0⟩ := i0Write H0 eq0
  have loc0 : s0.regs.get .rsi + addr 0 = addr (a.index) := by rw [idx,← BitVec.ofNat_add] <;> rfl
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.index),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,show Scale.s1.toVal = 1 from rfl] <;> simpa [addr] using loc0
  have rd0 : s3.regs.get .rax = addr (a.pos) := by
    rw [set0,loc0,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (he.indexFit)]
    exact congrArg addr (by rw [H0.memory,show e.cpu.mem.read = m from funext ha.2.memory];exact he.indexEq)
  obtain ⟨s7,eq3⟩ : ∃ t, t = step (i3 (a.preset)) s3 := ⟨_,rfl⟩
  obtain ⟨H7,regs3,flags3⟩ := i3Write a.preset H3 eq3
  obtain ⟨s13,eq7⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  have test : Cc.eval .ae s7.flags = decide (limit a.preset ≤ a.pos) := by
    rw [flags3]
    have hp := he.bounds.2.1
    have hb : limit a.preset < 2^64 := by cases a.preset <;> decide
    simp only [Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,rd0,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hb]
    by_cases h : limit a.preset ≤ a.pos
    · simp [h,Nat.not_lt.mpr h]
    · simp [h,Nat.lt_of_not_ge h]
  obtain ⟨H13,regs7⟩ := jump7 ha H7 eq7 _ test
  have tail : Runs e m a s13 (if limit a.preset ≤ a.pos then invalidLog e else validLog e a)
      (if limit a.preset ≤ a.pos then returnData e else validData e a) := by
    by_cases bad : limit a.preset ≤ a.pos
    · rw [ite_eq_left bad] at H13 ⊢
      rw [ite_eq_left bad]
      exact failinvalid he ha _ H13 (by omega)
    rw [ite_eq_right bad] at H13 ⊢
    rw [ite_eq_right bad]
    apply selectedPayment he ha _ H13
    · rw [regs7,regs3,keep0 _ (by decide),state]
    · rw [regs7,regs3,rd0]
    · omega
  have rest := tail
  have run7 := prepend ha H7 (loaded ha H7) (op := i7) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq7 rfl rfl rfl (items := []) rfl rest
  have run3 := prepend ha H3 (loaded ha H3) (op := (i3 (a.preset))) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq3 rfl rfl rfl (items := []) rfl run7
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) (by cases a.preset <;> rfl) (by cases a.preset <;> decide) eq0 rfl rfl rfl obs0 run3
  exact run0
def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Readable a q) ∧ x = ⟨false,addr p,n⟩) ∨
  (∃ p n, Fits p n ∧ (∀ q, Within p n q → Writable a q) ∧ x = ⟨true,addr p,n⟩)

private def Allowed (e : Env) (a : Args) (xs : List DataAccess) := ∀ x ∈ xs, okAccess e a x

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    Allowed e a (accesses e m a) := by
  have hb := he.bounds
  have ret : Allowed e a (returnData e) := fun _ h => .inl (List.mem_singleton.mp h)
  have state (p : Nat) (lo : a.state ≤ p) (hi : p+8 ≤ a.state+a.extent) :
      okAccess e a ⟨false,addr p,8⟩ :=
    .inr (.inl ⟨_,_,by unfold Fits;omega,fun _ h => .inl (by unfold Within at *;omega),rfl⟩)
  have cleared (ok : Good a) : Allowed e a (clearData e a) := by
    have hp := he.valid ok.valid
    have word (i : Nat) (h : i < 7) : okAccess e a ⟨true,addr (payment a+8*i),8⟩ :=
      .inr (.inr ⟨_,_,by unfold Fits;omega,fun _ hq => ok.zero h hq,rfl⟩)
    simp only [Allowed,clearData,List.forall_mem_cons]
    exact ⟨word 0 (by decide),word 1 (by decide),word 2 (by decide),word 3 (by decide),
      word 4 (by decide),word 5 (by decide),word 6 (by decide),ret⟩
  simp only [Allowed,accesses,List.forall_mem_cons]
  refine ⟨.inr (.inl ⟨_,_,he.indexFit,fun _ h => .inr h,rfl⟩),?_⟩
  by_cases v : a.pos < limit a.preset
  · have hp := he.valid v
    rw [ite_eq_right (Nat.not_le.mpr v)]
    simp only [validData,List.forall_mem_cons]
    refine ⟨state _ (by omega) (by omega),?_⟩
    by_cases zero : a.amount = 0
    · rw [ite_eq_left zero]
      exact cleared ⟨v,fun _ nz => (nz zero).elim⟩
    rw [ite_eq_right zero]
    simp only [roomData,List.forall_mem_cons]
    refine ⟨state _ (by omega) (by omega),state _ (by omega) (by omega),state _ (by omega) (by omega),?_⟩
    split
    · exact ret
    · next space =>
      have ok : Good a := ⟨v,fun _ _ => by omega⟩
      have hd := he.space ok zero
      have wd (i : Nat) (h : i < 5) : okAccess e a ⟨true,addr (dst a+8*i),8⟩ :=
        .inr (.inr ⟨_,_,by unfold Fits;omega,fun _ hq => ok.data zero h hq,rfl⟩)
      have rd (i : Nat) (h : i < 5) : okAccess e a ⟨false,addr (src a+8*i),8⟩ :=
        state _ (by unfold src;omega) (by unfold src;omega)
      simp only [addData,List.forall_mem_cons]
      exact ⟨.inr (.inr ⟨_,_,by unfold Fits;omega,fun _ h => ok.count zero h,rfl⟩),
        rd 0 (by decide),wd 0 (by decide),rd 1 (by decide),wd 1 (by decide),
        rd 2 (by decide),wd 2 (by decide),rd 3 (by decide),wd 3 (by decide),
        rd 4 (by decide),wd 4 (by decide),cleared ok⟩
  · rw [ite_eq_left (Nat.le_of_not_lt v)]
    exact ret
private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e (a.preset)) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  rcases allowed e m a he x hraw with rfl | ⟨d,n,fit,perm,rfl⟩ | ⟨d,n,fit,perm,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  all_goals
    rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have h : j < n := List.mem_range.mp hj
    apply perm
    unfold Fits at fit
    unfold Within
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn

theorem short (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a ∧ observe e.cpu ((trace e m a).map Prod.snd) ≠ [] := by
  constructor
  · simp only [trace,validLog,roomLog,clearLog,addLog,invalidLog,shortLog,stepBound]
    repeat' split
    all_goals simp only [List.length_cons,List.length_nil] <;> decide
  · simp only [trace,List.map_cons,observe,ne_eq,List.cons_ne_nil,not_false_eq_true]
attribute [local irreducible] result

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
    fun q hq _ _ => hs.2 q hq, rollback hs, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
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
  simp only [trace,accesses,roomLog,clearLog,validLog,invalidLog,shortLog,addLog,roomData,
    validData,clearData,addData,returnData,hp.1,hp.2.2.2.2.2.1] <;> constructor <;> first | rfl | trivial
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

abbrev ControlTrace : Prop := Lantern.Reference.SettleBuilderPayment.ControlTrace machine controlExecution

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
  let args : Args := ⟨0x20000,0x30000,.minimal,0x8000,0x4000,0,0x8000,0,0⟩
  let mem : Mem := (((mkCodeMem base (imageBytes .minimal)).write 0x20001 128).write
    0x22d19 64).write 0x22d29 128
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.state)).set .rsi (addr args.index)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes .minimal).size, fetchAt (imageBytes .minimal) (instrAt .minimal) base, bytesLoaded (imageBytes .minimal) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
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
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize,show lengthOf .minimal = 154 by decide]; bv_omega
      · change ¬(Within 0x20000 0x8000 p ∨ Within 0x30000 8 p)
        unfold Within
        omega
      · intro w;have hw := ent.written w; change Within 0x20000 0x8000 p at hw;unfold Within at hw;omega
    · intro p hp
      have hw := ent.written hp
      change Within 0x20000 0x8000 p at hw
      unfold Within at hw
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize,show lengthOf .minimal = 154 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_settle_builder_payment

namespace Lantern.X86_64.lantern_settle_builder_payment

abbrev machine := Lantern.Proofs.X86_64.lantern_settle_builder_payment.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_settle_builder_payment.stepBound

theorem equal : Lantern.Reference.SettleBuilderPayment.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_settle_builder_payment.equal

theorem publicTrace : Lantern.Reference.SettleBuilderPayment.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_settle_builder_payment.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SettleBuilderPayment.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_settle_builder_payment.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_settle_builder_payment.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_settle_builder_payment.controlTrace

end Lantern.X86_64.lantern_settle_builder_payment
