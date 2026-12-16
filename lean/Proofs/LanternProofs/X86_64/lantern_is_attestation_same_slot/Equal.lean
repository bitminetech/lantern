import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.AttestationSameSlot
import LanternModels.X86_64.lantern_is_attestation_same_slotImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_is_attestation_same_slot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AttestationSameSlot Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000


def imageBytes (p : Preset) := match p with
  | .mainnet => lantern_is_attestation_same_slot.bytes0
  | .minimal => lantern_is_attestation_same_slot.bytes1


abbrev stepBound (_m : Memory) (_a : Args) : Nat := 55

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def i0 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rsi, disp := 0 }), 3⟩
private def i3 : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
private def i8 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩
private def i11 : Instr := ⟨.jcc .e 192, 6⟩
private def i17 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 48 }), 4⟩
private def i21 : Instr := ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩
private def i24 : Instr := ⟨.jcc .ae 185, 6⟩
private def i30 : Instr := ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩
private def i33 (p : Preset) : Instr := ⟨.mov .d (.reg .rcx) (.imm (addr (slotsPerHistoricalRoot p))), 5⟩
private def i38 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rcx), 3⟩
private def i41 : Instr := ⟨.jcc .b 174, 6⟩
private def i47 : Instr := ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩
private def i50 : Instr := ⟨.jcc .be 159, 6⟩
private def i56 : Instr := ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩
private def i59 : Instr := ⟨.bin .sub .q (.reg .r10) (.imm 1), 4⟩
private def i63 (p : Preset) : Instr := ⟨.mov .d (.reg .rcx) (.imm (addr (slotsPerHistoricalRoot p - 1))), 5⟩
private def i68 : Instr := ⟨.bin .and .q (.reg .r9) (.reg .rcx), 3⟩
private def i71 : Instr := ⟨.bin .and .q (.reg .r10) (.reg .rcx), 3⟩
private def i74 : Instr := ⟨.shift .shl .q (.reg .r9) (.imm8 (BitVec.ofNat 8 5)), 4⟩
private def i78 : Instr := ⟨.shift .shl .q (.reg .r10) (.imm8 (BitVec.ofNat 8 5)), 4⟩
private def i82 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private def i85 : Instr := ⟨.bin .add .q (.reg .r10) (.reg .rdi), 3⟩
private def i90 : Instr := ⟨.bin .xor .d (.reg .r11) (.reg .r11), 3⟩
private def i93 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .r9, disp := 184 }), 7⟩
private def i100 : Instr := ⟨.bin .xor .q (.reg .rcx) (.mem { base := some .rsi, disp := 16 }), 4⟩
private def i104 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r9, disp := 192 }), 7⟩
private def i111 : Instr := ⟨.bin .xor .q (.reg .rdi) (.mem { base := some .rsi, disp := 24 }), 4⟩
private def i115 : Instr := ⟨.bin .or .q (.reg .rcx) (.reg .rdi), 3⟩
private def i118 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r9, disp := 200 }), 7⟩
private def i125 : Instr := ⟨.bin .xor .q (.reg .rdi) (.mem { base := some .rsi, disp := 32 }), 4⟩
private def i129 : Instr := ⟨.bin .or .q (.reg .rcx) (.reg .rdi), 3⟩
private def i132 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r9, disp := 208 }), 7⟩
private def i139 : Instr := ⟨.bin .xor .q (.reg .rdi) (.mem { base := some .rsi, disp := 40 }), 4⟩
private def i143 : Instr := ⟨.bin .or .q (.reg .rcx) (.reg .rdi), 3⟩
private def i146 : Instr := ⟨.setcc .e (.reg .rax), 3⟩
private def i149 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .r10, disp := 184 }), 7⟩
private def i156 : Instr := ⟨.bin .xor .q (.reg .rcx) (.mem { base := some .rsi, disp := 16 }), 4⟩
private def i160 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r10, disp := 192 }), 7⟩
private def i167 : Instr := ⟨.bin .xor .q (.reg .rdi) (.mem { base := some .rsi, disp := 24 }), 4⟩
private def i171 : Instr := ⟨.bin .or .q (.reg .rcx) (.reg .rdi), 3⟩
private def i174 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r10, disp := 200 }), 7⟩
private def i181 : Instr := ⟨.bin .xor .q (.reg .rdi) (.mem { base := some .rsi, disp := 32 }), 4⟩
private def i185 : Instr := ⟨.bin .or .q (.reg .rcx) (.reg .rdi), 3⟩
private def i188 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .r10, disp := 208 }), 7⟩
private def i195 : Instr := ⟨.bin .xor .q (.reg .rdi) (.mem { base := some .rsi, disp := 40 }), 4⟩
private def i199 : Instr := ⟨.bin .or .q (.reg .rcx) (.reg .rdi), 3⟩
private def i202 : Instr := ⟨.setcc .ne (.reg .r11), 4⟩
private def i206 : Instr := ⟨.bin .and .q (.reg .rax) (.reg .r11), 3⟩
private def i209 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private def i215 : Instr := ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
private def i221 : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x4c, 0x8b, 0x0e]),
   (3, i3, [0xb8, 0x01, 0x00, 0x00, 0x00]),
   (8, i8, [0x4d, 0x85, 0xc9]),
   (11, i11, [0x0f, 0x84, 0xc0, 0x00, 0x00, 0x00]),
   (17, i17, [0x4c, 0x8b, 0x47, 0x30]),
   (21, i21, [0x4d, 0x39, 0xc1]),
   (24, i24, [0x0f, 0x83, 0xb9, 0x00, 0x00, 0x00]),
   (30, i30, [0x4d, 0x89, 0xca]),
   (33, (i33 p), if p = .mainnet then [0xb9, 0x00, 0x20, 0x00, 0x00] else [0xb9, 0x40, 0x00, 0x00, 0x00]),
   (38, i38, [0x49, 0x01, 0xca]),
   (41, i41, [0x0f, 0x82, 0xae, 0x00, 0x00, 0x00]),
   (47, i47, [0x4d, 0x39, 0xc2]),
   (50, i50, [0x0f, 0x86, 0x9f, 0x00, 0x00, 0x00]),
   (56, i56, [0x4d, 0x89, 0xca]),
   (59, i59, [0x49, 0x83, 0xea, 0x01]),
   (63, (i63 p), if p = .mainnet then [0xb9, 0xff, 0x1f, 0x00, 0x00] else [0xb9, 0x3f, 0x00, 0x00, 0x00]),
   (68, i68, [0x49, 0x21, 0xc9]),
   (71, i71, [0x49, 0x21, 0xca]),
   (74, i74, [0x49, 0xc1, 0xe1, 0x05]),
   (78, i78, [0x49, 0xc1, 0xe2, 0x05]),
   (82, i82, [0x49, 0x01, 0xf9]),
   (85, i85, [0x49, 0x01, 0xfa]),
   (88, zeroStatus, [0x31, 0xc0]),
   (90, i90, [0x45, 0x31, 0xdb]),
   (93, i93, [0x49, 0x8b, 0x89, 0xb8, 0x00, 0x00, 0x00]),
   (100, i100, [0x48, 0x33, 0x4e, 0x10]),
   (104, i104, [0x49, 0x8b, 0xb9, 0xc0, 0x00, 0x00, 0x00]),
   (111, i111, [0x48, 0x33, 0x7e, 0x18]),
   (115, i115, [0x48, 0x09, 0xf9]),
   (118, i118, [0x49, 0x8b, 0xb9, 0xc8, 0x00, 0x00, 0x00]),
   (125, i125, [0x48, 0x33, 0x7e, 0x20]),
   (129, i129, [0x48, 0x09, 0xf9]),
   (132, i132, [0x49, 0x8b, 0xb9, 0xd0, 0x00, 0x00, 0x00]),
   (139, i139, [0x48, 0x33, 0x7e, 0x28]),
   (143, i143, [0x48, 0x09, 0xf9]),
   (146, i146, [0x0f, 0x94, 0xc0]),
   (149, i149, [0x49, 0x8b, 0x8a, 0xb8, 0x00, 0x00, 0x00]),
   (156, i156, [0x48, 0x33, 0x4e, 0x10]),
   (160, i160, [0x49, 0x8b, 0xba, 0xc0, 0x00, 0x00, 0x00]),
   (167, i167, [0x48, 0x33, 0x7e, 0x18]),
   (171, i171, [0x48, 0x09, 0xf9]),
   (174, i174, [0x49, 0x8b, 0xba, 0xc8, 0x00, 0x00, 0x00]),
   (181, i181, [0x48, 0x33, 0x7e, 0x20]),
   (185, i185, [0x48, 0x09, 0xf9]),
   (188, i188, [0x49, 0x8b, 0xba, 0xd0, 0x00, 0x00, 0x00]),
   (195, i195, [0x48, 0x33, 0x7e, 0x28]),
   (199, i199, [0x48, 0x09, 0xf9]),
   (202, i202, [0x41, 0x0f, 0x95, 0xc3]),
   (206, i206, [0x4c, 0x21, 0xd8]),
   (209, i209, [0x48, 0x89, 0x02]),
   (212, zeroStatus, [0x31, 0xc0]),
   (214, returnInstr, [0xc3]),
   (215, i215, [0xb8, 0x02, 0x00, 0x00, 0x00]),
   (220, returnInstr, [0xc3]),
   (221, i221, [0xb8, 0x04, 0x00, 0x00, 0x00]),
   (226, returnInstr, [0xc3])]

theorem encodingMatches (p : Preset) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Preset) : (imageBytes p).size = 227 := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a.preset ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rcx → g ≠ .r11 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r9 → g ≠ .rdi → g ≠ .r8 → g ≠ .r10 → g ≠ .rcx → g ≠ .r11 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd he8 h10 hs hj => (regs g hg hc hd he8 h10 hs hj).trans (h.regs g hg hc hd he8 h10 hs hj),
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
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p; omega)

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
    bytesLoaded (imageBytes a.preset) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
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
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes a.preset).size := j.isLt; have := bodySize a.preset; omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base s.mem)
    {op : Instr} (found : instrAt a.preset i = some op)
    (fits : i + op.len ≤ 227) (ht : t = step op s)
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
    (i : Nat) (op : instrAt a.preset i = some returnInstr) (bound : i+1 ≤ 227)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes a.preset) e.base mem)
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

private theorem ccBelow (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def]

private theorem chooseVal (P : Prop) [Decidable P] (x y : Val) :
    (if decide P then x else y) = (if P then x else y) := by by_cases hp : P <;> simp [hp]

private theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

def returnData (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
private theorem i209Step {s : Cpu} (h : s.ms = none) :
    X86.step i209 s = (s.writeMem .q (s.regs.get .rdx) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i209,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

open lantern_db_size (put next)
def shifted (s : Cpu) (kind : ShiftKind) (reg : GPR) (count : Nat) (value : Val) : Cpu :=
  next { put s reg value with
    flags := Flags.shiftFlags kind .q (s.regs.get reg) value count
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4

private theorem setResult {e : Env} {s b : Cpu} {i : Nat} {mem : Mem} {dst : GPR}
    (h : At e s i mem) (n : Nat) (v : Val)
    (notSaved : dst = .rax ∨ dst = .r9 ∨ dst = .rdi ∨ dst = .rcx ∨ dst = .r11)
    (base : Cpu) (same : base.regs = s.regs) (live : base.ms = s.ms)
    (hm : base.mem = s.mem) (df : base.flags.df = s.flags.df) (fp : floatingState base = floatingState s)
    (hb : b = (base.setReg .q dst v).setRip (s.rip + addr n)) :
    At e b (i+n) mem ∧ b.regs.get dst = v ∧ ∀ g, g ≠ dst → b.regs.get g = s.regs.get g := by
  rw [hb]
  refine ⟨h.same (len := n) (live.trans h.live) rfl hm ?_ df fp,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    rw [← same]
    rcases notSaved with rfl|rfl|rfl|rfl|rfl <;> cases g <;> first | rfl | contradiction
  · cases dst <;> rfl
  · intro g hg
    rw [← same]
    rcases notSaved with rfl|rfl|rfl|rfl|rfl <;> cases g <;> first | rfl | contradiction


private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s = (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rsi + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.mem.readSize .q (s.regs.get .rsi + addr 0)) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i17Step {s : Cpu} (h : s.ms = none) :
    X86.step i17 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr 48))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i17,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i17Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i17 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr 48)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i17Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i93Step {s : Cpu} (h : s.ms = none) :
    X86.step i93 s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .r9 + addr 184))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i93,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i93Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i93 s) :
    At e b (i+7) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .r9 + addr 184)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i93Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i100Step {s : Cpu} (h : s.ms = none) :
    X86.step i100 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 16)) s.undefBit.1 s.flags)).setReg .q .rcx (s.regs.get .rcx ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i100,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i100Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i100 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 16)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i100Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i104Step {s : Cpu} (h : s.ms = none) :
    X86.step i104 s = (s.setReg .q .rdi (s.mem.readSize .q (s.regs.get .r9 + addr 192))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i104,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i104Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i104 s) :
    At e b (i+7) mem ∧ b.regs.get .rdi = (s.mem.readSize .q (s.regs.get .r9 + addr 192)) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i104Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i111Step {s : Cpu} (h : s.ms = none) :
    X86.step i111 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 24)) s.undefBit.1 s.flags)).setReg .q .rdi (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 24))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i111,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i111Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i111 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 24)) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i111Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i118Step {s : Cpu} (h : s.ms = none) :
    X86.step i118 s = (s.setReg .q .rdi (s.mem.readSize .q (s.regs.get .r9 + addr 200))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i118,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i118Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i118 s) :
    At e b (i+7) mem ∧ b.regs.get .rdi = (s.mem.readSize .q (s.regs.get .r9 + addr 200)) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i118Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i125Step {s : Cpu} (h : s.ms = none) :
    X86.step i125 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 32)) s.undefBit.1 s.flags)).setReg .q .rdi (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 32))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i125,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i125Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i125 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 32)) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i125Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i132Step {s : Cpu} (h : s.ms = none) :
    X86.step i132 s = (s.setReg .q .rdi (s.mem.readSize .q (s.regs.get .r9 + addr 208))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i132,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i132Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i132 s) :
    At e b (i+7) mem ∧ b.regs.get .rdi = (s.mem.readSize .q (s.regs.get .r9 + addr 208)) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i132Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i139Step {s : Cpu} (h : s.ms = none) :
    X86.step i139 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 40)) s.undefBit.1 s.flags)).setReg .q .rdi (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 40))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i139,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i139Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i139 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 40)) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i139Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i149Step {s : Cpu} (h : s.ms = none) :
    X86.step i149 s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .r10 + addr 184))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i149,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i149Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i149 s) :
    At e b (i+7) mem ∧ b.regs.get .rcx = (s.mem.readSize .q (s.regs.get .r10 + addr 184)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i149Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i156Step {s : Cpu} (h : s.ms = none) :
    X86.step i156 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 16)) s.undefBit.1 s.flags)).setReg .q .rcx (s.regs.get .rcx ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i156,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i156Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i156 s) :
    At e b (i+4) mem ∧ b.regs.get .rcx = (s.regs.get .rcx ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 16)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i156Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i160Step {s : Cpu} (h : s.ms = none) :
    X86.step i160 s = (s.setReg .q .rdi (s.mem.readSize .q (s.regs.get .r10 + addr 192))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i160,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i160Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i160 s) :
    At e b (i+7) mem ∧ b.regs.get .rdi = (s.mem.readSize .q (s.regs.get .r10 + addr 192)) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i160Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i167Step {s : Cpu} (h : s.ms = none) :
    X86.step i167 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 24)) s.undefBit.1 s.flags)).setReg .q .rdi (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 24))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i167,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i167Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i167 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 24)) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i167Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i174Step {s : Cpu} (h : s.ms = none) :
    X86.step i174 s = (s.setReg .q .rdi (s.mem.readSize .q (s.regs.get .r10 + addr 200))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i174,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i174Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i174 s) :
    At e b (i+7) mem ∧ b.regs.get .rdi = (s.mem.readSize .q (s.regs.get .r10 + addr 200)) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i174Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i181Step {s : Cpu} (h : s.ms = none) :
    X86.step i181 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 32)) s.undefBit.1 s.flags)).setReg .q .rdi (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 32))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i181,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i181Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i181 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 32)) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i181Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i188Step {s : Cpu} (h : s.ms = none) :
    X86.step i188 s = (s.setReg .q .rdi (s.mem.readSize .q (s.regs.get .r10 + addr 208))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i188,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i188Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i188 s) :
    At e b (i+7) mem ∧ b.regs.get .rdi = (s.mem.readSize .q (s.regs.get .r10 + addr 208)) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i188Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i195Step {s : Cpu} (h : s.ms = none) :
    X86.step i195 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 40)) s.undefBit.1 s.flags)).setReg .q .rdi (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 40))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i195,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i195Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i195 s) :
    At e b (i+4) mem ∧ b.regs.get .rdi = (s.regs.get .rdi ^^^ s.mem.readSize .q (s.regs.get .rsi + addr 40)) ∧
      ∀ g, g ≠ .rdi → b.regs.get g = s.regs.get g := by
  rw [hb,i195Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrdi rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i30Step {s : Cpu} (h : s.ms = none) :
    X86.step i30 s = (s.setReg .q .r10 (s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i30,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i30Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i30 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r9) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i30Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i56Step {s : Cpu} (h : s.ms = none) :
    X86.step i56 s = (s.setReg .q .r10 (s.regs.get .r9)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i56,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i56Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i56 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r9) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i56Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i38Step {s : Cpu} (h : s.ms = none) :
    X86.step i38 s = ((s.setFlags (Flags.add .q (s.regs.get .r10) (s.regs.get .rcx) s.flags)).setReg .q .r10 (s.regs.get .r10 + s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i38,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i38Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i38 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r10 + s.regs.get .rcx) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i38Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i82Step {s : Cpu} (h : s.ms = none) :
    X86.step i82 s = ((s.setFlags (Flags.add .q (s.regs.get .r9) (s.regs.get .rdi) s.flags)).setReg .q .r9 (s.regs.get .r9 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i82,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i82Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i82 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i82Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i85Step {s : Cpu} (h : s.ms = none) :
    X86.step i85 s = ((s.setFlags (Flags.add .q (s.regs.get .r10) (s.regs.get .rdi) s.flags)).setReg .q .r10 (s.regs.get .r10 + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i85,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i85Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i85 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r10 + s.regs.get .rdi) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i85Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i59Step {s : Cpu} (h : s.ms = none) :
    X86.step i59 s = ((s.setFlags (Flags.sub .q (s.regs.get .r10) 1 s.flags)).setReg .q .r10 (s.regs.get .r10 - 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i59,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i59Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i59 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = (s.regs.get .r10 - 1) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i59Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i68Step {s : Cpu} (h : s.ms = none) :
    X86.step i68 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 &&& s.regs.get .rcx) s.undefBit.1 s.flags)).setReg .q .r9 (s.regs.get .r9 &&& s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i68,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i68Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i68 s) :
    At e b (i+3) mem ∧ b.regs.get .r9 = (s.regs.get .r9 &&& s.regs.get .rcx) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i68Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i71Step {s : Cpu} (h : s.ms = none) :
    X86.step i71 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r10 &&& s.regs.get .rcx) s.undefBit.1 s.flags)).setReg .q .r10 (s.regs.get .r10 &&& s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i71,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i71Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i71 s) :
    At e b (i+3) mem ∧ b.regs.get .r10 = (s.regs.get .r10 &&& s.regs.get .rcx) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i71Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hr10 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i206Step {s : Cpu} (h : s.ms = none) :
    X86.step i206 s = ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax &&& s.regs.get .r11) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.get .rax &&& s.regs.get .r11)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i206,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i206Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i206 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax &&& s.regs.get .r11) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i206Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i90Step {s : Cpu} (h : s.ms = none) :
    X86.step i90 s = ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.regs.get .r11) ^^^ Value.trunc .d (s.regs.get .r11)) s.undefBit.1 s.flags)).setReg .q .r11 (0)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i90,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i90Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i90 s) :
    At e b (i+3) mem ∧ b.regs.get .r11 = (0) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  rw [hb,i90Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hj rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i3Step {s : Cpu} (h : s.ms = none) :
    X86.step i3 s =
      (s.setReg .d .rax (1#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i3Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (1#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i3Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i215Step {s : Cpu} (h : s.ms = none) :
    X86.step i215 s =
      (s.setReg .d .rax (2#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i215,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i215Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i215 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (2#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i215Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i221Step {s : Cpu} (h : s.ms = none) :
    X86.step i221 s =
      (s.setReg .d .rax (4#64)).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i221,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i221Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i221 s) :
    At e b (i+5) mem ∧ b.regs.get .rax = (4#64) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i221Step h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i33Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i33 p) s =
      (s.setReg .d .rcx (addr (slotsPerHistoricalRoot p))).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i33,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> cases p <;> rfl

private theorem i33Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i33 p) s) :
    At e b (i+5) mem ∧ b.regs.get .rcx = (addr (slotsPerHistoricalRoot p)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i33Step p h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · cases p <;> rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i63Step (p : Preset) {s : Cpu} (h : s.ms = none) :
    X86.step (i63 p) s =
      (s.setReg .d .rcx (addr (slotsPerHistoricalRoot p - 1))).setRip (s.rip + 5) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i63,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> cases p <;> rfl

private theorem i63Write (p : Preset) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i63 p) s) :
    At e b (i+5) mem ∧ b.regs.get .rcx = (addr (slotsPerHistoricalRoot p - 1)) ∧
      ∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g := by
  rw [hb,i63Step p h.live]
  refine ⟨h.same (len := 5) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrsi rfl).elim
  · cases p <;> rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i8Step {s : Cpu} (h : s.ms = none) :
    X86.step i8 s = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 &&& s.regs.get .r9) s.undefBit.1 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i8Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i8 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .r9 &&& s.regs.get .r9) s.undefBit.1 s.flags)).flags := by
  rw [hb,i8Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i21Step {s : Cpu} (h : s.ms = none) :
    X86.step i21 s = (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .r8) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i21,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i21Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i21 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .r8) s.flags)).flags := by
  rw [hb,i21Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i47Step {s : Cpu} (h : s.ms = none) :
    X86.step i47 s = (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.regs.get .r8) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i47,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i47Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i47 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.regs.get .r8) s.flags)).flags := by
  rw [hb,i47Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem jump11 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 11 e.cpu.mem) (ht : t = step i11 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .e s.flags = decide P) :
    At e t (if P then 209 else 17) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 17 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (192) = e.base + addr 209 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (192)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨209,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 209 else e.base+addr 17} := by
    rw [ht,i11,step_jcc .e _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump24 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 24 e.cpu.mem) (ht : t = step i24 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .ae s.flags = decide P) :
    At e t (if P then 215 else 30) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 30 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (185) = e.base + addr 215 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (185)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨215,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 215 else e.base+addr 30} := by
    rw [ht,i24,step_jcc .ae _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump41 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 41 e.cpu.mem) (ht : t = step i41 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .b s.flags = decide P) :
    At e t (if P then 221 else 47) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 47 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (174) = e.base + addr 221 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (174)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨221,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 221 else e.base+addr 47} := by
    rw [ht,i41,step_jcc .b _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
private theorem jump50 {e : Env} {s t : Cpu} {m : Memory} {a : Args}
    (ha : admitted e m a) (h : At e s 50 e.cpu.mem) (ht : t = step i50 s)
    (P : Prop) [Decidable P] (flag : Cc.eval .be s.flags = decide P) :
    At e t (if P then 215 else 56) e.cpu.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr 56 := by rw [h.pc,BitVec.add_assoc]; rfl
  have jump : s.rip + addr 6 + (159) = e.base + addr 215 := by rw [fall,BitVec.add_assoc]; rfl
  have canon : canonical (s.rip + addr 6 + (159)) = true := by
    rw [jump]
    exact ((loaded ha h).2 ⟨215,by rw [bodySize]; decide⟩).1
  have eq : t = {s with rip := if P then e.base+addr 215 else e.base+addr 56} := by
    rw [ht,i50,step_jcc .be _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [jump,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp
theorem scaleStep74 (s : Cpu) (h : Live s) :
    step i74 s = shifted s .shl .r9 5 (s.regs.get .r9 <<< 5) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 5) = 5 := by decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 5) ≠ 0 := by decide
  rw [i74, step_shift_reg_nonzero .shl .q .r9 _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

private theorem i74Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i74 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = s.regs.get .r9 <<< 5 ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,scaleStep74 _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | contradiction
  · intro g hg; cases g <;> first | rfl | contradiction
theorem scaleStep78 (s : Cpu) (h : Live s) :
    step i78 s = shifted s .shl .r10 5 (s.regs.get .r10 <<< 5) := by
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 5) = 5 := by decide
  have hn : Flags.shiftCount .q (BitVec.ofNat 8 5) ≠ 0 := by decide
  rw [i78, step_shift_reg_nonzero .shl .q .r10 _ h hn]
  simp only [hc, getReg_q, trunc_q, Value.writeView]
  rfl

private theorem i78Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i78 s) :
    At e b (i+4) mem ∧ b.regs.get .r10 = s.regs.get .r10 <<< 5 ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,scaleStep78 _ h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | contradiction
  · intro g hg; cases g <;> first | rfl | contradiction
private theorem i115Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i115 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = s.regs.get .rcx ||| s.regs.get .rdi ∧
      (∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g) ∧ Cc.eval .e b.flags = (s.regs.get .rcx ||| s.regs.get .rdi == 0) := by
  have fact := setResult (b := b) (dst := .rcx) h 3 (s.regs.get .rcx ||| s.regs.get .rdi) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx ||| s.regs.get .rdi) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i115,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)
  refine ⟨fact.1,fact.2.1,fact.2.2,?_⟩
  rw [hb]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  simp [X86.step,i115,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cc.eval,Flags.logic,
    Flags.fromResult,Value.isZero, trunc_q]
private theorem i129Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i129 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = s.regs.get .rcx ||| s.regs.get .rdi ∧
      (∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g) ∧ Cc.eval .e b.flags = (s.regs.get .rcx ||| s.regs.get .rdi == 0) := by
  have fact := setResult (b := b) (dst := .rcx) h 3 (s.regs.get .rcx ||| s.regs.get .rdi) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx ||| s.regs.get .rdi) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i129,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)
  refine ⟨fact.1,fact.2.1,fact.2.2,?_⟩
  rw [hb]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  simp [X86.step,i129,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cc.eval,Flags.logic,
    Flags.fromResult,Value.isZero, trunc_q]
private theorem i143Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i143 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = s.regs.get .rcx ||| s.regs.get .rdi ∧
      (∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g) ∧ Cc.eval .e b.flags = (s.regs.get .rcx ||| s.regs.get .rdi == 0) := by
  have fact := setResult (b := b) (dst := .rcx) h 3 (s.regs.get .rcx ||| s.regs.get .rdi) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx ||| s.regs.get .rdi) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i143,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)
  refine ⟨fact.1,fact.2.1,fact.2.2,?_⟩
  rw [hb]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  simp [X86.step,i143,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cc.eval,Flags.logic,
    Flags.fromResult,Value.isZero, trunc_q]
private theorem i171Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i171 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = s.regs.get .rcx ||| s.regs.get .rdi ∧
      (∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g) ∧ Cc.eval .e b.flags = (s.regs.get .rcx ||| s.regs.get .rdi == 0) := by
  have fact := setResult (b := b) (dst := .rcx) h 3 (s.regs.get .rcx ||| s.regs.get .rdi) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx ||| s.regs.get .rdi) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i171,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)
  refine ⟨fact.1,fact.2.1,fact.2.2,?_⟩
  rw [hb]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  simp [X86.step,i171,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cc.eval,Flags.logic,
    Flags.fromResult,Value.isZero, trunc_q]
private theorem i185Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i185 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = s.regs.get .rcx ||| s.regs.get .rdi ∧
      (∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g) ∧ Cc.eval .e b.flags = (s.regs.get .rcx ||| s.regs.get .rdi == 0) := by
  have fact := setResult (b := b) (dst := .rcx) h 3 (s.regs.get .rcx ||| s.regs.get .rdi) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx ||| s.regs.get .rdi) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i185,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)
  refine ⟨fact.1,fact.2.1,fact.2.2,?_⟩
  rw [hb]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  simp [X86.step,i185,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cc.eval,Flags.logic,
    Flags.fromResult,Value.isZero, trunc_q]
private theorem i199Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i199 s) :
    At e b (i+3) mem ∧ b.regs.get .rcx = s.regs.get .rcx ||| s.regs.get .rdi ∧
      (∀ g, g ≠ .rcx → b.regs.get g = s.regs.get g) ∧ Cc.eval .e b.flags = (s.regs.get .rcx ||| s.regs.get .rdi == 0) := by
  have fact := setResult (b := b) (dst := .rcx) h 3 (s.regs.get .rcx ||| s.regs.get .rdi) (by decide) (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rcx ||| s.regs.get .rdi) s.undefBit.1 s.flags))
    rfl rfl rfl rfl rfl (by
      rw [hb]
      have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
      simp [X86.step,i199,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
        Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl)
  refine ⟨fact.1,fact.2.1,fact.2.2,?_⟩
  rw [hb]
  have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
  simp [X86.step,i199,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Cc.eval,Flags.logic,
    Flags.fromResult,Value.isZero, trunc_q]
private theorem mark146 {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i146 s) (zero : s.regs.get .rax = 0) :
    At e b (i+3) mem ∧ b.regs.get .rax = (if Cc.e.eval s.flags then 1 else 0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  apply setResult (dst := .rax) h 3 _ (by decide) s rfl rfl rfl rfl rfl
  rw [hb,i146,step_setcc_reg .e .rax h.live,zero]
  cases Cc.e.eval s.flags <;> rfl
private theorem mark202 {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i202 s) (zero : s.regs.get .r11 = 0) :
    At e b (i+4) mem ∧ b.regs.get .r11 = (if Cc.ne.eval s.flags then 1 else 0) ∧
      ∀ g, g ≠ .r11 → b.regs.get g = s.regs.get g := by
  apply setResult (dst := .r11) h 4 _ (by decide) s rfl rfl rfl rfl rfl
  rw [hb,i202,step_setcc_reg .ne .r11 h.live,zero]
  cases Cc.ne.eval s.flags <;> rfl
private theorem i113Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i113Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i113Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
def errLog2 (e : Env) : Log := [(e.base+addr 215,i215),(e.base+addr 220,returnInstr)]

private theorem err2 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) {b : Cpu} (B : At e b 215 e.cpu.mem) (h : ref m a = (2,none)) :
    Runs e m a b (errLog2 e) (returnData e) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i215 b := ⟨_,rfl⟩
  obtain ⟨C,v,_⟩ := i215Write B hc
  have last := done he ha 220 rfl (by decide) c C (ha.1.loaded ▸ ha.2.loaded) (by
    rw [v,show e.cpu.mem.read = m from funext ha.2.memory]
    exact postError h)
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl last

def errLog4 (e : Env) : Log := [(e.base+addr 221,i221),(e.base+addr 226,returnInstr)]

private theorem err4 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a) {b : Cpu} (B : At e b 221 e.cpu.mem) (h : ref m a = (4,none)) :
    Runs e m a b (errLog4 e) (returnData e) := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i221 b := ⟨_,rfl⟩
  obtain ⟨C,v,_⟩ := i221Write B hc
  have last := done he ha 226 rfl (by decide) c C (ha.1.loaded ▸ ha.2.loaded) (by
    rw [v,show e.cpu.mem.read = m from funext ha.2.memory]
    exact postError h)
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl last
private theorem writeFlag {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {b : Cpu} (B : At e b 209 e.cpu.mem) (n : Nat) (bnd : n ≤ 1)
    (value : b.regs.get .rax = addr n)
    (hit : ref m a = (0,some n)) :
    Runs e m a b [(e.base+addr 209,i209),(e.base+addr 212,zeroStatus),(e.base+addr 214,returnInstr)]
      [⟨true,addr a.out,8⟩,⟨false,e.cpu.regs.get .rsp,8⟩] := by
  obtain ⟨c,hc⟩ : ∃ c, c = step i209 b := ⟨_,rfl⟩
  obtain ⟨f,hf⟩ : ∃ f, f = step zeroStatus c := ⟨_,rfl⟩
  have out : b.regs.get .rdx = addr a.out :=
    (B.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (ha.2.argValues 2 (by simp [argsList]))
  let first := e.cpu.mem.writeSize .q (addr a.out) (addr n)
  have C : At e c 212 first := by
    rw [hc,i209Step B.live,out,value]
    exact ⟨B.live,by rw [Cpu.setRip_rip,B.pc,BitVec.add_assoc];rfl,
      by change b.mem.writeSize _ _ _ = _;rw [B.memory] <;> rfl,B.regs,B.direction,B.fp⟩
  obtain ⟨img,w⟩ := write ha (old := e.cpu.mem) (ha.1.loaded ▸ ha.2.loaded) a.out n
    he.outFits (by have := bnd;omega) (fun _ h => h)
  obtain ⟨F,v,_⟩ := i113Write C hf
  have last := done he ha 214 rfl (by decide) f F img (by
    rw [v]
    rw [show e.cpu.mem.read = m from funext ha.2.memory] at w
    exact postHit hit bnd w)
  have clear := prepend ha C (C.memory.symm ▸ img) rfl (by decide) hf rfl rfl rfl (items := []) rfl last
  have w1 : accessOf i209 b = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i209,Ea.addr,Ea.offset,out]
  exact prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl w1 clear

def outputLog (e : Env) : Log := [(e.base+addr 209,i209),(e.base+addr 212,zeroStatus),(e.base+addr 214,returnInstr)]
def outputData (e : Env) (a : Args) := ⟨true,addr a.out,8⟩ :: returnData e

def finishLog (e : Env) : Log :=
  (e.base+addr 93,i93) :: (e.base+addr 100,i100) :: (e.base+addr 104,i104) :: (e.base+addr 111,i111) :: (e.base+addr 115,i115) :: (e.base+addr 118,i118) :: (e.base+addr 125,i125) :: (e.base+addr 129,i129) :: (e.base+addr 132,i132) :: (e.base+addr 139,i139) :: (e.base+addr 143,i143) :: (e.base+addr 146,i146) ::
  (e.base+addr 149,i149) :: (e.base+addr 156,i156) :: (e.base+addr 160,i160) :: (e.base+addr 167,i167) :: (e.base+addr 171,i171) :: (e.base+addr 174,i174) :: (e.base+addr 181,i181) :: (e.base+addr 185,i185) :: (e.base+addr 188,i188) :: (e.base+addr 195,i195) :: (e.base+addr 199,i199) :: (e.base+addr 202,i202) :: (e.base+addr 206,i206) :: outputLog e

def exitData (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr (row a (slot m a)+184),8⟩ ::
  ⟨false,addr (a.vote+16),8⟩ ::
  ⟨false,addr (row a (slot m a)+192),8⟩ ::
  ⟨false,addr (a.vote+24),8⟩ ::
  ⟨false,addr (row a (slot m a)+200),8⟩ ::
  ⟨false,addr (a.vote+32),8⟩ ::
  ⟨false,addr (row a (slot m a)+208),8⟩ ::
  ⟨false,addr (a.vote+40),8⟩ ::
  ⟨false,addr (row a (slot m a-1)+184),8⟩ ::
  ⟨false,addr (a.vote+16),8⟩ ::
  ⟨false,addr (row a (slot m a-1)+192),8⟩ ::
  ⟨false,addr (a.vote+24),8⟩ ::
  ⟨false,addr (row a (slot m a-1)+200),8⟩ ::
  ⟨false,addr (a.vote+32),8⟩ ::
  ⟨false,addr (row a (slot m a-1)+208),8⟩ ::
  ⟨false,addr (a.vote+40),8⟩ :: outputData e a

def trace (e : Env) (m : Memory) (a : Args) : Log :=
  (e.base+addr 0,i0) :: (e.base+addr 3,i3) :: (e.base+addr 8,i8) :: (e.base+addr 11,i11) ::
  (if slot m a = 0 then outputLog e else
    (e.base+addr 17,i17) :: (e.base+addr 21,i21) :: (e.base+addr 24,i24) ::
    (if current m a ≤ slot m a then errLog2 e else
      (e.base+addr 30,i30) :: (e.base+addr 33,(i33 a.preset)) :: (e.base+addr 38,i38) :: (e.base+addr 41,i41) ::
      (if ¬ slot m a + period a < 2^64 then errLog4 e else
        (e.base+addr 47,i47) :: (e.base+addr 50,i50) ::
        (if slot m a + period a ≤ current m a then errLog2 e else
          (e.base+addr 56,i56) :: (e.base+addr 59,i59) :: (e.base+addr 63,(i63 a.preset)) :: (e.base+addr 68,i68) :: (e.base+addr 71,i71) :: (e.base+addr 74,i74) :: (e.base+addr 78,i78) :: (e.base+addr 82,i82) :: (e.base+addr 85,i85) :: (e.base+addr 88,zeroStatus) :: (e.base+addr 90,i90) :: finishLog e))))

def accesses (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  ⟨false,addr a.vote,8⟩ ::
  (if slot m a = 0 then outputData e a else
    ⟨false,addr (a.state+48),8⟩ ::
    (if current m a ≤ slot m a then returnData e else
      (if ¬ slot m a + period a < 2^64 then returnData e else
        (if slot m a + period a ≤ current m a then returnData e else exitData e m a))))

private theorem finishExit {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s93 : Cpu} (H93 : At e s93 93 e.cpu.mem)
    (p0 : s93.regs.get .r9 = addr (row a (slot m a))) (p1 : s93.regs.get .r10 = addr (row a (slot m a-1)))
    (zero : s93.regs.get .rax = 0) (zz : s93.regs.get .r11 = 0)
    (hit : ref m a = (0,some (answer m a))) : Runs e m a s93 (finishLog e) (exitData e m a) := by
  have b0 := bounds a (slot m a)
  have b1 := bounds a (slot m a-1)
  obtain ⟨s100,eq93⟩ : ∃ t, t = step i93 s93 := ⟨_,rfl⟩
  obtain ⟨H100,set93,keep93⟩ := i93Write H93 eq93
  have loc93 : s93.regs.get .r9 + addr 184 = addr (row a (slot m a)+184) := by
    rw [p0,← BitVec.ofNat_add] <;> rfl
  have load93 : s93.mem.readSize .q (s93.regs.get .r9 + addr 184) = addr (u64At m (row a (slot m a)+184)) := by
    rw [loc93,H93.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a (slot m a)+184) 8 by
      have hf := he.stateFits;unfold Fits at hf ⊢;unfold row;omega)
  have obs93 : accessOf i93 s93 = [⟨false,addr (row a (slot m a)+184),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i93,Ea.addr,Ea.offset] <;> simpa [addr] using loc93
  have cp100 : s100.regs.get .rsi = addr a.vote := (H100.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))
  obtain ⟨s104,eq100⟩ : ∃ t, t = step i100 s100 := ⟨_,rfl⟩
  obtain ⟨H104,set100,keep100⟩ := i100Write H100 eq100
  have loc100 : s100.regs.get .rsi + addr 16 = addr (a.vote+16) := by
    rw [cp100,← BitVec.ofNat_add] <;> rfl
  have load100 : s100.mem.readSize .q (s100.regs.get .rsi + addr 16) = addr (u64At m (a.vote+16)) := by
    rw [loc100,H100.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.vote+16) 8 by
      have hf := he.voteFits;unfold Fits at hf ⊢;omega)
  have obs100 : accessOf i100 s100 = [⟨false,addr (a.vote+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i100,Ea.addr,Ea.offset] <;> simpa [addr] using loc100
  have v100 : s104.regs.get .rcx = diff m a (slot m a) 0 := by
    rw [set100,set93,load93,load100]; rfl
  obtain ⟨s111,eq104⟩ : ∃ t, t = step i104 s104 := ⟨_,rfl⟩
  obtain ⟨H111,set104,keep104⟩ := i104Write H104 eq104
  have loc104 : s104.regs.get .r9 + addr 192 = addr (row a (slot m a)+192) := by
    rw [keep100 .r9 (by decide), keep93 .r9 (by decide), p0,← BitVec.ofNat_add] <;> rfl
  have load104 : s104.mem.readSize .q (s104.regs.get .r9 + addr 192) = addr (u64At m (row a (slot m a)+192)) := by
    rw [loc104,H104.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a (slot m a)+192) 8 by
      have hf := he.stateFits;unfold Fits at hf ⊢;unfold row;omega)
  have obs104 : accessOf i104 s104 = [⟨false,addr (row a (slot m a)+192),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i104,Ea.addr,Ea.offset] <;> simpa [addr] using loc104
  have cp111 : s111.regs.get .rsi = addr a.vote := (H111.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))
  obtain ⟨s115,eq111⟩ : ∃ t, t = step i111 s111 := ⟨_,rfl⟩
  obtain ⟨H115,set111,keep111⟩ := i111Write H111 eq111
  have loc111 : s111.regs.get .rsi + addr 24 = addr (a.vote+24) := by
    rw [cp111,← BitVec.ofNat_add] <;> rfl
  have load111 : s111.mem.readSize .q (s111.regs.get .rsi + addr 24) = addr (u64At m (a.vote+24)) := by
    rw [loc111,H111.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.vote+24) 8 by
      have hf := he.voteFits;unfold Fits at hf ⊢;omega)
  have obs111 : accessOf i111 s111 = [⟨false,addr (a.vote+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i111,Ea.addr,Ea.offset] <;> simpa [addr] using loc111
  have v111 : s115.regs.get .rdi = diff m a (slot m a) 8 := by
    rw [set111,set104,load104,load111]; rfl
  obtain ⟨s118,eq115⟩ : ∃ t, t = step i115 s115 := ⟨_,rfl⟩
  obtain ⟨H118,set115,keep115,flag115⟩ := i115Write H115 eq115
  have v115 : s118.regs.get .rcx = diff m a (slot m a) 0 ||| diff m a (slot m a) 8 := by
    rw [set115,keep111 .rcx (by decide),keep104 .rcx (by decide),v100,v111]
  obtain ⟨s125,eq118⟩ : ∃ t, t = step i118 s118 := ⟨_,rfl⟩
  obtain ⟨H125,set118,keep118⟩ := i118Write H118 eq118
  have loc118 : s118.regs.get .r9 + addr 200 = addr (row a (slot m a)+200) := by
    rw [keep115 .r9 (by decide), keep111 .r9 (by decide), keep104 .r9 (by decide), keep100 .r9 (by decide), keep93 .r9 (by decide), p0,← BitVec.ofNat_add] <;> rfl
  have load118 : s118.mem.readSize .q (s118.regs.get .r9 + addr 200) = addr (u64At m (row a (slot m a)+200)) := by
    rw [loc118,H118.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a (slot m a)+200) 8 by
      have hf := he.stateFits;unfold Fits at hf ⊢;unfold row;omega)
  have obs118 : accessOf i118 s118 = [⟨false,addr (row a (slot m a)+200),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i118,Ea.addr,Ea.offset] <;> simpa [addr] using loc118
  have cp125 : s125.regs.get .rsi = addr a.vote := (H125.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))
  obtain ⟨s129,eq125⟩ : ∃ t, t = step i125 s125 := ⟨_,rfl⟩
  obtain ⟨H129,set125,keep125⟩ := i125Write H125 eq125
  have loc125 : s125.regs.get .rsi + addr 32 = addr (a.vote+32) := by
    rw [cp125,← BitVec.ofNat_add] <;> rfl
  have load125 : s125.mem.readSize .q (s125.regs.get .rsi + addr 32) = addr (u64At m (a.vote+32)) := by
    rw [loc125,H125.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.vote+32) 8 by
      have hf := he.voteFits;unfold Fits at hf ⊢;omega)
  have obs125 : accessOf i125 s125 = [⟨false,addr (a.vote+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i125,Ea.addr,Ea.offset] <;> simpa [addr] using loc125
  have v125 : s129.regs.get .rdi = diff m a (slot m a) 16 := by
    rw [set125,set118,load118,load125]; rfl
  obtain ⟨s132,eq129⟩ : ∃ t, t = step i129 s129 := ⟨_,rfl⟩
  obtain ⟨H132,set129,keep129,flag129⟩ := i129Write H129 eq129
  have v129 : s132.regs.get .rcx = diff m a (slot m a) 0 ||| diff m a (slot m a) 8 ||| diff m a (slot m a) 16 := by
    rw [set129,keep125 .rcx (by decide),keep118 .rcx (by decide),v115,v125]
  obtain ⟨s139,eq132⟩ : ∃ t, t = step i132 s132 := ⟨_,rfl⟩
  obtain ⟨H139,set132,keep132⟩ := i132Write H132 eq132
  have loc132 : s132.regs.get .r9 + addr 208 = addr (row a (slot m a)+208) := by
    rw [keep129 .r9 (by decide), keep125 .r9 (by decide), keep118 .r9 (by decide), keep115 .r9 (by decide), keep111 .r9 (by decide), keep104 .r9 (by decide), keep100 .r9 (by decide), keep93 .r9 (by decide), p0,← BitVec.ofNat_add] <;> rfl
  have load132 : s132.mem.readSize .q (s132.regs.get .r9 + addr 208) = addr (u64At m (row a (slot m a)+208)) := by
    rw [loc132,H132.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a (slot m a)+208) 8 by
      have hf := he.stateFits;unfold Fits at hf ⊢;unfold row;omega)
  have obs132 : accessOf i132 s132 = [⟨false,addr (row a (slot m a)+208),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i132,Ea.addr,Ea.offset] <;> simpa [addr] using loc132
  have cp139 : s139.regs.get .rsi = addr a.vote := (H139.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))
  obtain ⟨s143,eq139⟩ : ∃ t, t = step i139 s139 := ⟨_,rfl⟩
  obtain ⟨H143,set139,keep139⟩ := i139Write H139 eq139
  have loc139 : s139.regs.get .rsi + addr 40 = addr (a.vote+40) := by
    rw [cp139,← BitVec.ofNat_add] <;> rfl
  have load139 : s139.mem.readSize .q (s139.regs.get .rsi + addr 40) = addr (u64At m (a.vote+40)) := by
    rw [loc139,H139.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.vote+40) 8 by
      have hf := he.voteFits;unfold Fits at hf ⊢;omega)
  have obs139 : accessOf i139 s139 = [⟨false,addr (a.vote+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i139,Ea.addr,Ea.offset] <;> simpa [addr] using loc139
  have v139 : s143.regs.get .rdi = diff m a (slot m a) 24 := by
    rw [set139,set132,load132,load139]; rfl
  obtain ⟨s146,eq143⟩ : ∃ t, t = step i143 s143 := ⟨_,rfl⟩
  obtain ⟨H146,set143,keep143,flag143⟩ := i143Write H143 eq143
  have v143 : s146.regs.get .rcx = diff m a (slot m a) 0 ||| diff m a (slot m a) 8 ||| diff m a (slot m a) 16 ||| diff m a (slot m a) 24 := by
    rw [set143,keep139 .rcx (by decide),keep132 .rcx (by decide),v129,v139]
  have z146 : s146.regs.get .rax = 0 := by rw [keep143 .rax (by decide), keep139 .rax (by decide), keep132 .rax (by decide), keep129 .rax (by decide), keep125 .rax (by decide), keep118 .rax (by decide), keep115 .rax (by decide), keep111 .rax (by decide), keep104 .rax (by decide), keep100 .rax (by decide), keep93 .rax (by decide), zero]
  obtain ⟨s149,eq146⟩ : ∃ t, t = step i146 s146 := ⟨_,rfl⟩
  obtain ⟨H149,set146,keep146⟩ := mark146 H146 eq146 z146
  have flag146 : Cc.eval .e s146.flags = (mask m a (slot m a) == 0) := by
    rw [flag143,← set143,v143];rfl
  obtain ⟨s156,eq149⟩ : ∃ t, t = step i149 s149 := ⟨_,rfl⟩
  obtain ⟨H156,set149,keep149⟩ := i149Write H149 eq149
  have loc149 : s149.regs.get .r10 + addr 184 = addr (row a (slot m a-1)+184) := by
    rw [keep146 .r10 (by decide), keep143 .r10 (by decide), keep139 .r10 (by decide), keep132 .r10 (by decide), keep129 .r10 (by decide), keep125 .r10 (by decide), keep118 .r10 (by decide), keep115 .r10 (by decide), keep111 .r10 (by decide), keep104 .r10 (by decide), keep100 .r10 (by decide), keep93 .r10 (by decide), p1,← BitVec.ofNat_add] <;> rfl
  have load149 : s149.mem.readSize .q (s149.regs.get .r10 + addr 184) = addr (u64At m (row a (slot m a-1)+184)) := by
    rw [loc149,H149.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a (slot m a-1)+184) 8 by
      have hf := he.stateFits;unfold Fits at hf ⊢;unfold row;omega)
  have obs149 : accessOf i149 s149 = [⟨false,addr (row a (slot m a-1)+184),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i149,Ea.addr,Ea.offset] <;> simpa [addr] using loc149
  have cp156 : s156.regs.get .rsi = addr a.vote := (H156.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))
  obtain ⟨s160,eq156⟩ : ∃ t, t = step i156 s156 := ⟨_,rfl⟩
  obtain ⟨H160,set156,keep156⟩ := i156Write H156 eq156
  have loc156 : s156.regs.get .rsi + addr 16 = addr (a.vote+16) := by
    rw [cp156,← BitVec.ofNat_add] <;> rfl
  have load156 : s156.mem.readSize .q (s156.regs.get .rsi + addr 16) = addr (u64At m (a.vote+16)) := by
    rw [loc156,H156.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.vote+16) 8 by
      have hf := he.voteFits;unfold Fits at hf ⊢;omega)
  have obs156 : accessOf i156 s156 = [⟨false,addr (a.vote+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i156,Ea.addr,Ea.offset] <;> simpa [addr] using loc156
  have v156 : s160.regs.get .rcx = diff m a (slot m a-1) 0 := by
    rw [set156,set149,load149,load156]; rfl
  obtain ⟨s167,eq160⟩ : ∃ t, t = step i160 s160 := ⟨_,rfl⟩
  obtain ⟨H167,set160,keep160⟩ := i160Write H160 eq160
  have loc160 : s160.regs.get .r10 + addr 192 = addr (row a (slot m a-1)+192) := by
    rw [keep156 .r10 (by decide), keep149 .r10 (by decide), keep146 .r10 (by decide), keep143 .r10 (by decide), keep139 .r10 (by decide), keep132 .r10 (by decide), keep129 .r10 (by decide), keep125 .r10 (by decide), keep118 .r10 (by decide), keep115 .r10 (by decide), keep111 .r10 (by decide), keep104 .r10 (by decide), keep100 .r10 (by decide), keep93 .r10 (by decide), p1,← BitVec.ofNat_add] <;> rfl
  have load160 : s160.mem.readSize .q (s160.regs.get .r10 + addr 192) = addr (u64At m (row a (slot m a-1)+192)) := by
    rw [loc160,H160.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a (slot m a-1)+192) 8 by
      have hf := he.stateFits;unfold Fits at hf ⊢;unfold row;omega)
  have obs160 : accessOf i160 s160 = [⟨false,addr (row a (slot m a-1)+192),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i160,Ea.addr,Ea.offset] <;> simpa [addr] using loc160
  have cp167 : s167.regs.get .rsi = addr a.vote := (H167.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))
  obtain ⟨s171,eq167⟩ : ∃ t, t = step i167 s167 := ⟨_,rfl⟩
  obtain ⟨H171,set167,keep167⟩ := i167Write H167 eq167
  have loc167 : s167.regs.get .rsi + addr 24 = addr (a.vote+24) := by
    rw [cp167,← BitVec.ofNat_add] <;> rfl
  have load167 : s167.mem.readSize .q (s167.regs.get .rsi + addr 24) = addr (u64At m (a.vote+24)) := by
    rw [loc167,H167.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.vote+24) 8 by
      have hf := he.voteFits;unfold Fits at hf ⊢;omega)
  have obs167 : accessOf i167 s167 = [⟨false,addr (a.vote+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i167,Ea.addr,Ea.offset] <;> simpa [addr] using loc167
  have v167 : s171.regs.get .rdi = diff m a (slot m a-1) 8 := by
    rw [set167,set160,load160,load167]; rfl
  obtain ⟨s174,eq171⟩ : ∃ t, t = step i171 s171 := ⟨_,rfl⟩
  obtain ⟨H174,set171,keep171,flag171⟩ := i171Write H171 eq171
  have v171 : s174.regs.get .rcx = diff m a (slot m a-1) 0 ||| diff m a (slot m a-1) 8 := by
    rw [set171,keep167 .rcx (by decide),keep160 .rcx (by decide),v156,v167]
  obtain ⟨s181,eq174⟩ : ∃ t, t = step i174 s174 := ⟨_,rfl⟩
  obtain ⟨H181,set174,keep174⟩ := i174Write H174 eq174
  have loc174 : s174.regs.get .r10 + addr 200 = addr (row a (slot m a-1)+200) := by
    rw [keep171 .r10 (by decide), keep167 .r10 (by decide), keep160 .r10 (by decide), keep156 .r10 (by decide), keep149 .r10 (by decide), keep146 .r10 (by decide), keep143 .r10 (by decide), keep139 .r10 (by decide), keep132 .r10 (by decide), keep129 .r10 (by decide), keep125 .r10 (by decide), keep118 .r10 (by decide), keep115 .r10 (by decide), keep111 .r10 (by decide), keep104 .r10 (by decide), keep100 .r10 (by decide), keep93 .r10 (by decide), p1,← BitVec.ofNat_add] <;> rfl
  have load174 : s174.mem.readSize .q (s174.regs.get .r10 + addr 200) = addr (u64At m (row a (slot m a-1)+200)) := by
    rw [loc174,H174.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a (slot m a-1)+200) 8 by
      have hf := he.stateFits;unfold Fits at hf ⊢;unfold row;omega)
  have obs174 : accessOf i174 s174 = [⟨false,addr (row a (slot m a-1)+200),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i174,Ea.addr,Ea.offset] <;> simpa [addr] using loc174
  have cp181 : s181.regs.get .rsi = addr a.vote := (H181.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))
  obtain ⟨s185,eq181⟩ : ∃ t, t = step i181 s181 := ⟨_,rfl⟩
  obtain ⟨H185,set181,keep181⟩ := i181Write H181 eq181
  have loc181 : s181.regs.get .rsi + addr 32 = addr (a.vote+32) := by
    rw [cp181,← BitVec.ofNat_add] <;> rfl
  have load181 : s181.mem.readSize .q (s181.regs.get .rsi + addr 32) = addr (u64At m (a.vote+32)) := by
    rw [loc181,H181.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.vote+32) 8 by
      have hf := he.voteFits;unfold Fits at hf ⊢;omega)
  have obs181 : accessOf i181 s181 = [⟨false,addr (a.vote+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i181,Ea.addr,Ea.offset] <;> simpa [addr] using loc181
  have v181 : s185.regs.get .rdi = diff m a (slot m a-1) 16 := by
    rw [set181,set174,load174,load181]; rfl
  obtain ⟨s188,eq185⟩ : ∃ t, t = step i185 s185 := ⟨_,rfl⟩
  obtain ⟨H188,set185,keep185,flag185⟩ := i185Write H185 eq185
  have v185 : s188.regs.get .rcx = diff m a (slot m a-1) 0 ||| diff m a (slot m a-1) 8 ||| diff m a (slot m a-1) 16 := by
    rw [set185,keep181 .rcx (by decide),keep174 .rcx (by decide),v171,v181]
  obtain ⟨s195,eq188⟩ : ∃ t, t = step i188 s188 := ⟨_,rfl⟩
  obtain ⟨H195,set188,keep188⟩ := i188Write H188 eq188
  have loc188 : s188.regs.get .r10 + addr 208 = addr (row a (slot m a-1)+208) := by
    rw [keep185 .r10 (by decide), keep181 .r10 (by decide), keep174 .r10 (by decide), keep171 .r10 (by decide), keep167 .r10 (by decide), keep160 .r10 (by decide), keep156 .r10 (by decide), keep149 .r10 (by decide), keep146 .r10 (by decide), keep143 .r10 (by decide), keep139 .r10 (by decide), keep132 .r10 (by decide), keep129 .r10 (by decide), keep125 .r10 (by decide), keep118 .r10 (by decide), keep115 .r10 (by decide), keep111 .r10 (by decide), keep104 .r10 (by decide), keep100 .r10 (by decide), keep93 .r10 (by decide), p1,← BitVec.ofNat_add] <;> rfl
  have load188 : s188.mem.readSize .q (s188.regs.get .r10 + addr 208) = addr (u64At m (row a (slot m a-1)+208)) := by
    rw [loc188,H188.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (row a (slot m a-1)+208) 8 by
      have hf := he.stateFits;unfold Fits at hf ⊢;unfold row;omega)
  have obs188 : accessOf i188 s188 = [⟨false,addr (row a (slot m a-1)+208),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i188,Ea.addr,Ea.offset] <;> simpa [addr] using loc188
  have cp195 : s195.regs.get .rsi = addr a.vote := (H195.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ha.2.argValues 1 (by simp [argsList]))
  obtain ⟨s199,eq195⟩ : ∃ t, t = step i195 s195 := ⟨_,rfl⟩
  obtain ⟨H199,set195,keep195⟩ := i195Write H195 eq195
  have loc195 : s195.regs.get .rsi + addr 40 = addr (a.vote+40) := by
    rw [cp195,← BitVec.ofNat_add] <;> rfl
  have load195 : s195.mem.readSize .q (s195.regs.get .rsi + addr 40) = addr (u64At m (a.vote+40)) := by
    rw [loc195,H195.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.vote+40) 8 by
      have hf := he.voteFits;unfold Fits at hf ⊢;omega)
  have obs195 : accessOf i195 s195 = [⟨false,addr (a.vote+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i195,Ea.addr,Ea.offset] <;> simpa [addr] using loc195
  have v195 : s199.regs.get .rdi = diff m a (slot m a-1) 24 := by
    rw [set195,set188,load188,load195]; rfl
  obtain ⟨s202,eq199⟩ : ∃ t, t = step i199 s199 := ⟨_,rfl⟩
  obtain ⟨H202,set199,keep199,flag199⟩ := i199Write H199 eq199
  have v199 : s202.regs.get .rcx = diff m a (slot m a-1) 0 ||| diff m a (slot m a-1) 8 ||| diff m a (slot m a-1) 16 ||| diff m a (slot m a-1) 24 := by
    rw [set199,keep195 .rcx (by decide),keep188 .rcx (by decide),v185,v195]
  have z202 : s202.regs.get .r11 = 0 := by rw [keep199 .r11 (by decide), keep195 .r11 (by decide), keep188 .r11 (by decide), keep185 .r11 (by decide), keep181 .r11 (by decide), keep174 .r11 (by decide), keep171 .r11 (by decide), keep167 .r11 (by decide), keep160 .r11 (by decide), keep156 .r11 (by decide), keep149 .r11 (by decide), keep146 .r11 (by decide), keep143 .r11 (by decide), keep139 .r11 (by decide), keep132 .r11 (by decide), keep129 .r11 (by decide), keep125 .r11 (by decide), keep118 .r11 (by decide), keep115 .r11 (by decide), keep111 .r11 (by decide), keep104 .r11 (by decide), keep100 .r11 (by decide), keep93 .r11 (by decide), zz]
  obtain ⟨s206,eq202⟩ : ∃ t, t = step i202 s202 := ⟨_,rfl⟩
  obtain ⟨H206,set202,keep202⟩ := mark202 H202 eq202 z202
  have flag202 : Cc.eval .e s202.flags = (mask m a (slot m a-1) == 0) := by
    rw [flag199,← set199,v199];rfl
  have ne : Cc.eval .ne s202.flags = !(mask m a (slot m a-1) == 0) := by rw [← flag202];rfl
  obtain ⟨s209,eq206⟩ : ∃ t, t = step i206 s206 := ⟨_,rfl⟩
  obtain ⟨H209,set206,keep206⟩ := i206Write H206 eq206
  have val : s209.regs.get .rax = addr (answer m a) := by
    rw [set206,set202,ne,keep202 .rax (by decide), keep199 .rax (by decide), keep195 .rax (by decide), keep188 .rax (by decide), keep185 .rax (by decide), keep181 .rax (by decide), keep174 .rax (by decide), keep171 .rax (by decide), keep167 .rax (by decide), keep160 .rax (by decide), keep156 .rax (by decide), keep149 .rax (by decide), set146,flag146]
    have inv (x : Val) : (if !(x == 0) then (1 : Val) else 0) = if x = 0 then 0 else 1 := by
      by_cases h : x = 0 <;> simp [h]
    simp only [inv,beq_iff_eq]
    exact flag m a
  have rest := writeFlag he ha H209 (answer m a) (flagBound ..) val hit
  have run206 := prepend ha H206 (loaded ha H206) (op := i206) rfl (by change 206 + 3 ≤ 227;decide) eq206 rfl rfl rfl (items := []) rfl rest
  have run202 := prepend ha H202 (loaded ha H202) (op := i202) rfl (by change 202 + 4 ≤ 227;decide) eq202 rfl rfl rfl (items := []) rfl run206
  have run199 := prepend ha H199 (loaded ha H199) (op := i199) rfl (by change 199 + 3 ≤ 227;decide) eq199 rfl rfl rfl (items := []) rfl run202
  have run195 := prepend ha H195 (loaded ha H195) (op := i195) rfl (by change 195 + 4 ≤ 227;decide) eq195 rfl rfl rfl obs195 run199
  have run188 := prepend ha H188 (loaded ha H188) (op := i188) rfl (by change 188 + 7 ≤ 227;decide) eq188 rfl rfl rfl obs188 run195
  have run185 := prepend ha H185 (loaded ha H185) (op := i185) rfl (by change 185 + 3 ≤ 227;decide) eq185 rfl rfl rfl (items := []) rfl run188
  have run181 := prepend ha H181 (loaded ha H181) (op := i181) rfl (by change 181 + 4 ≤ 227;decide) eq181 rfl rfl rfl obs181 run185
  have run174 := prepend ha H174 (loaded ha H174) (op := i174) rfl (by change 174 + 7 ≤ 227;decide) eq174 rfl rfl rfl obs174 run181
  have run171 := prepend ha H171 (loaded ha H171) (op := i171) rfl (by change 171 + 3 ≤ 227;decide) eq171 rfl rfl rfl (items := []) rfl run174
  have run167 := prepend ha H167 (loaded ha H167) (op := i167) rfl (by change 167 + 4 ≤ 227;decide) eq167 rfl rfl rfl obs167 run171
  have run160 := prepend ha H160 (loaded ha H160) (op := i160) rfl (by change 160 + 7 ≤ 227;decide) eq160 rfl rfl rfl obs160 run167
  have run156 := prepend ha H156 (loaded ha H156) (op := i156) rfl (by change 156 + 4 ≤ 227;decide) eq156 rfl rfl rfl obs156 run160
  have run149 := prepend ha H149 (loaded ha H149) (op := i149) rfl (by change 149 + 7 ≤ 227;decide) eq149 rfl rfl rfl obs149 run156
  have run146 := prepend ha H146 (loaded ha H146) (op := i146) rfl (by change 146 + 3 ≤ 227;decide) eq146 rfl rfl rfl (items := []) rfl run149
  have run143 := prepend ha H143 (loaded ha H143) (op := i143) rfl (by change 143 + 3 ≤ 227;decide) eq143 rfl rfl rfl (items := []) rfl run146
  have run139 := prepend ha H139 (loaded ha H139) (op := i139) rfl (by change 139 + 4 ≤ 227;decide) eq139 rfl rfl rfl obs139 run143
  have run132 := prepend ha H132 (loaded ha H132) (op := i132) rfl (by change 132 + 7 ≤ 227;decide) eq132 rfl rfl rfl obs132 run139
  have run129 := prepend ha H129 (loaded ha H129) (op := i129) rfl (by change 129 + 3 ≤ 227;decide) eq129 rfl rfl rfl (items := []) rfl run132
  have run125 := prepend ha H125 (loaded ha H125) (op := i125) rfl (by change 125 + 4 ≤ 227;decide) eq125 rfl rfl rfl obs125 run129
  have run118 := prepend ha H118 (loaded ha H118) (op := i118) rfl (by change 118 + 7 ≤ 227;decide) eq118 rfl rfl rfl obs118 run125
  have run115 := prepend ha H115 (loaded ha H115) (op := i115) rfl (by change 115 + 3 ≤ 227;decide) eq115 rfl rfl rfl (items := []) rfl run118
  have run111 := prepend ha H111 (loaded ha H111) (op := i111) rfl (by change 111 + 4 ≤ 227;decide) eq111 rfl rfl rfl obs111 run115
  have run104 := prepend ha H104 (loaded ha H104) (op := i104) rfl (by change 104 + 7 ≤ 227;decide) eq104 rfl rfl rfl obs104 run111
  have run100 := prepend ha H100 (loaded ha H100) (op := i100) rfl (by change 100 + 4 ≤ 227;decide) eq100 rfl rfl rfl obs100 run104
  have run93 := prepend ha H93 (loaded ha H93) (op := i93) rfl (by change 93 + 7 ≤ 227;decide) eq93 rfl rfl rfl obs93 run100
  exact run93
private theorem cc_ae (a b : Val) (f : X86.Flags) :
    Cc.eval .ae (X86.Flags.sub .q a b f) = decide (¬ a < b) := by
  change (!Cc.eval .b (X86.Flags.sub .q a b f)) = _
  rw [ccBelow];by_cases h : a < b <;> simp only [h,decide_true,decide_false,not_true_eq_false,not_false_eq_true] <;> rfl
private theorem cc_test (s : Cpu) :
    Cc.eval .e (s.undefBit.2.setFlags (X86.Flags.logic .q (s.regs.get .r9 &&& s.regs.get .r9)
      s.undefBit.1 s.flags)).flags = decide (s.regs.get .r9 = 0) := by
  simp [Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  <;> try rfl

private theorem cc_carry (x y : Val) (f : Flags) :
    Cc.eval .b (Flags.add .q x y f) = decide (¬ x.toNat + y.toNat < 2^64) := by
  simp only [Cc.eval,Flags.add,Flags.addCF,uval_q,Nat.not_lt];rfl

private theorem cc_be (x y : Val) (f : Flags) :
    Cc.eval .be (Flags.sub .q x y f) = decide (x.toNat ≤ y.toNat) := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have arg0 : s0.regs.get .rdi = addr a.state := ha.2.argValues 0 (by simp [argsList])
  have arg1 : s0.regs.get .rsi = addr a.vote := ha.2.argValues 1 (by simp [argsList])
  unfold trace accesses
  obtain ⟨s3,eq0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,set0,keep0⟩ := i0Write H0 eq0
  have loc0 : s0.regs.get .rsi + addr 0 = addr (a.vote) := by
    rw [arg1,← BitVec.ofNat_add] <;> rfl
  have load0 : s0.mem.readSize .q (s0.regs.get .rsi + addr 0) = addr (u64At m (a.vote)) := by
    rw [loc0,H0.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.vote) 8 by
      have hf := he.voteFits;unfold Fits at hf ⊢;omega)
  have obs0 : accessOf i0 s0 = [⟨false,addr (a.vote),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset] <;> simpa [addr] using loc0
  obtain ⟨s8,eq3⟩ : ∃ t, t = step i3 s3 := ⟨_,rfl⟩
  obtain ⟨H8,set3,keep3⟩ := i3Write H3 eq3
  obtain ⟨s11,eq8⟩ : ∃ t, t = step i8 s8 := ⟨_,rfl⟩
  obtain ⟨H11,regs8,flags8⟩ := i8Write H8 eq8
  have sl : s8.regs.get .r9 = addr (slot m a) := by rw [keep3 .r9 (by decide),set0,load0];rfl
  obtain ⟨s17,eq11⟩ : ∃ t, t = step i11 s11 := ⟨_,rfl⟩
  obtain ⟨H17,regs11⟩ := jump11 ha H11 eq11 (slot m a = 0) (by
    rw [flags8,cc_test,sl];simp only [← BitVec.toNat_inj,wordNat (slotLt ..)] <;> rfl)
  by_cases h11 : slot m a = 0
  case pos =>
    simp only [ite_eq_left h11] at H17 ⊢
    have rest := writeFlag he ha H17 1 (by decide) (by rw [regs11,regs8,set3]) (by rw [ref,ite_eq_left h11];rfl)
    have run11 := prepend ha H11 (loaded ha H11) (op := i11) rfl (by change 11 + 6 ≤ 227;decide) eq11 rfl rfl rfl (items := []) rfl rest
    have run8 := prepend ha H8 (loaded ha H8) (op := i8) rfl (by change 8 + 3 ≤ 227;decide) eq8 rfl rfl rfl (items := []) rfl run11
    have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by change 3 + 5 ≤ 227;decide) eq3 rfl rfl rfl (items := []) rfl run8
    have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 227;decide) eq0 rfl rfl rfl obs0 run3
    exact run0
  simp only [ite_eq_right h11] at H17 ⊢
  obtain ⟨s21,eq17⟩ : ∃ t, t = step i17 s17 := ⟨_,rfl⟩
  obtain ⟨H21,set17,keep17⟩ := i17Write H17 eq17
  have loc17 : s17.regs.get .rdi + addr 48 = addr (a.state+48) := by
    rw [regs11, regs8, keep3 .rdi (by decide), keep0 .rdi (by decide), arg0,← BitVec.ofNat_add] <;> rfl
  have load17 : s17.mem.readSize .q (s17.regs.get .rdi + addr 48) = addr (u64At m (a.state+48)) := by
    rw [loc17,H17.memory]
    exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (show Fits (a.state+48) 8 by
      have hf := he.stateFits;have hl : 56 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
      unfold Fits at hf ⊢;omega)
  have obs17 : accessOf i17 s17 = [⟨false,addr (a.state+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i17,Ea.addr,Ea.offset] <;> simpa [addr] using loc17
  obtain ⟨s24,eq21⟩ : ∃ t, t = step i21 s21 := ⟨_,rfl⟩
  obtain ⟨H24,regs21,flags21⟩ := i21Write H21 eq21
  have now : s21.regs.get .r8 = addr (current m a) := set17.trans load17
  have here : s21.regs.get .r9 = addr (slot m a) := by rw [keep17 .r9 (by decide),regs11,regs8,sl]
  obtain ⟨s30,eq24⟩ : ∃ t, t = step i24 s24 := ⟨_,rfl⟩
  obtain ⟨H30,regs24⟩ := jump24 ha H24 eq24 (current m a ≤ slot m a) (by
    rw [flags21];simp only [Cpu.setFlags,cc_ae,here,now,BitVec.lt_def,wordNat (slotLt ..),wordNat (currentLt ..),Nat.not_lt])
  by_cases h24 : current m a ≤ slot m a
  case pos =>
    simp only [ite_eq_left h24] at H30 ⊢
    have rest := err2 he ha H30 (by rw [ref,ite_eq_right h11,ite_eq_left h24];rfl)
    have run24 := prepend ha H24 (loaded ha H24) (op := i24) rfl (by change 24 + 6 ≤ 227;decide) eq24 rfl rfl rfl (items := []) rfl rest
    have run21 := prepend ha H21 (loaded ha H21) (op := i21) rfl (by change 21 + 3 ≤ 227;decide) eq21 rfl rfl rfl (items := []) rfl run24
    have run17 := prepend ha H17 (loaded ha H17) (op := i17) rfl (by change 17 + 4 ≤ 227;decide) eq17 rfl rfl rfl obs17 run21
    have run11 := prepend ha H11 (loaded ha H11) (op := i11) rfl (by change 11 + 6 ≤ 227;decide) eq11 rfl rfl rfl (items := []) rfl run17
    have run8 := prepend ha H8 (loaded ha H8) (op := i8) rfl (by change 8 + 3 ≤ 227;decide) eq8 rfl rfl rfl (items := []) rfl run11
    have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by change 3 + 5 ≤ 227;decide) eq3 rfl rfl rfl (items := []) rfl run8
    have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 227;decide) eq0 rfl rfl rfl obs0 run3
    exact run0
  simp only [ite_eq_right h24] at H30 ⊢
  obtain ⟨s33,eq30⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
  obtain ⟨H33,set30,keep30⟩ := i30Write H30 eq30
  obtain ⟨s38,eq33⟩ : ∃ t, t = step (i33 a.preset) s33 := ⟨_,rfl⟩
  obtain ⟨H38,set33,keep33⟩ := i33Write a.preset H33 eq33
  obtain ⟨s41,eq38⟩ : ∃ t, t = step i38 s38 := ⟨_,rfl⟩
  obtain ⟨H41,set38,keep38⟩ := i38Write H38 eq38
  have low : s38.regs.get .r10 = addr (slot m a) := by rw [keep33 .r10 (by decide),set30,regs24,regs21,here]
  have span : s38.regs.get .rcx = addr (period a) := set33
  obtain ⟨s47,eq41⟩ : ∃ t, t = step i41 s41 := ⟨_,rfl⟩
  obtain ⟨H47,regs41⟩ := jump41 ha H41 eq41 (¬ slot m a + period a < 2^64) (by
    rw [eq38,i38Step H38.live];change Cc.eval .b (Flags.add .q (s38.regs.get .r10) (s38.regs.get .rcx) s38.flags) = _
    rw [cc_carry,low,span,wordNat (slotLt ..),wordNat (periodLt ..)])
  by_cases h41 : ¬ slot m a + period a < 2^64
  case pos =>
    simp only [ite_eq_left h41] at H47 ⊢
    have rest := err4 he ha H47 (by rw [ref,ite_eq_right h11,ite_eq_right h24,ite_eq_left h41];rfl)
    have run41 := prepend ha H41 (loaded ha H41) (op := i41) rfl (by change 41 + 6 ≤ 227;decide) eq41 rfl rfl rfl (items := []) rfl rest
    have run38 := prepend ha H38 (loaded ha H38) (op := i38) rfl (by change 38 + 3 ≤ 227;decide) eq38 rfl rfl rfl (items := []) rfl run41
    have run33 := prepend ha H33 (loaded ha H33) (op := (i33 a.preset)) rfl (by change 33 + 5 ≤ 227;decide) eq33 rfl rfl rfl (items := []) rfl run38
    have run30 := prepend ha H30 (loaded ha H30) (op := i30) rfl (by change 30 + 3 ≤ 227;decide) eq30 rfl rfl rfl (items := []) rfl run33
    have run24 := prepend ha H24 (loaded ha H24) (op := i24) rfl (by change 24 + 6 ≤ 227;decide) eq24 rfl rfl rfl (items := []) rfl run30
    have run21 := prepend ha H21 (loaded ha H21) (op := i21) rfl (by change 21 + 3 ≤ 227;decide) eq21 rfl rfl rfl (items := []) rfl run24
    have run17 := prepend ha H17 (loaded ha H17) (op := i17) rfl (by change 17 + 4 ≤ 227;decide) eq17 rfl rfl rfl obs17 run21
    have run11 := prepend ha H11 (loaded ha H11) (op := i11) rfl (by change 11 + 6 ≤ 227;decide) eq11 rfl rfl rfl (items := []) rfl run17
    have run8 := prepend ha H8 (loaded ha H8) (op := i8) rfl (by change 8 + 3 ≤ 227;decide) eq8 rfl rfl rfl (items := []) rfl run11
    have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by change 3 + 5 ≤ 227;decide) eq3 rfl rfl rfl (items := []) rfl run8
    have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 227;decide) eq0 rfl rfl rfl obs0 run3
    exact run0
  simp only [ite_eq_right h41] at H47 ⊢
  obtain ⟨s50,eq47⟩ : ∃ t, t = step i47 s47 := ⟨_,rfl⟩
  obtain ⟨H50,regs47,flags47⟩ := i47Write H47 eq47
  have sum : s47.regs.get .r10 = addr (slot m a + period a) := by rw [regs41,set38,low,span,← BitVec.ofNat_add]
  have cur : s47.regs.get .r8 = addr (current m a) := by rw [regs41, keep38 .r8 (by decide), keep33 .r8 (by decide), keep30 .r8 (by decide), regs24, regs21, now]
  obtain ⟨s56,eq50⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
  obtain ⟨H56,regs50⟩ := jump50 ha H50 eq50 (slot m a + period a ≤ current m a) (by
    rw [flags47];simp only [Cpu.setFlags,cc_be,sum,cur,wordNat (by omega : slot m a + period a < 2^64),wordNat (currentLt ..)])
  by_cases h50 : slot m a + period a ≤ current m a
  case pos =>
    simp only [ite_eq_left h50] at H56 ⊢
    have rest := err2 he ha H56 (by rw [ref,ite_eq_right h11,ite_eq_right h24,ite_eq_right h41,ite_eq_left h50];rfl)
    have run50 := prepend ha H50 (loaded ha H50) (op := i50) rfl (by change 50 + 6 ≤ 227;decide) eq50 rfl rfl rfl (items := []) rfl rest
    have run47 := prepend ha H47 (loaded ha H47) (op := i47) rfl (by change 47 + 3 ≤ 227;decide) eq47 rfl rfl rfl (items := []) rfl run50
    have run41 := prepend ha H41 (loaded ha H41) (op := i41) rfl (by change 41 + 6 ≤ 227;decide) eq41 rfl rfl rfl (items := []) rfl run47
    have run38 := prepend ha H38 (loaded ha H38) (op := i38) rfl (by change 38 + 3 ≤ 227;decide) eq38 rfl rfl rfl (items := []) rfl run41
    have run33 := prepend ha H33 (loaded ha H33) (op := (i33 a.preset)) rfl (by change 33 + 5 ≤ 227;decide) eq33 rfl rfl rfl (items := []) rfl run38
    have run30 := prepend ha H30 (loaded ha H30) (op := i30) rfl (by change 30 + 3 ≤ 227;decide) eq30 rfl rfl rfl (items := []) rfl run33
    have run24 := prepend ha H24 (loaded ha H24) (op := i24) rfl (by change 24 + 6 ≤ 227;decide) eq24 rfl rfl rfl (items := []) rfl run30
    have run21 := prepend ha H21 (loaded ha H21) (op := i21) rfl (by change 21 + 3 ≤ 227;decide) eq21 rfl rfl rfl (items := []) rfl run24
    have run17 := prepend ha H17 (loaded ha H17) (op := i17) rfl (by change 17 + 4 ≤ 227;decide) eq17 rfl rfl rfl obs17 run21
    have run11 := prepend ha H11 (loaded ha H11) (op := i11) rfl (by change 11 + 6 ≤ 227;decide) eq11 rfl rfl rfl (items := []) rfl run17
    have run8 := prepend ha H8 (loaded ha H8) (op := i8) rfl (by change 8 + 3 ≤ 227;decide) eq8 rfl rfl rfl (items := []) rfl run11
    have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by change 3 + 5 ≤ 227;decide) eq3 rfl rfl rfl (items := []) rfl run8
    have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 227;decide) eq0 rfl rfl rfl obs0 run3
    exact run0
  simp only [ite_eq_right h50] at H56 ⊢
  obtain ⟨s59,eq56⟩ : ∃ t, t = step i56 s56 := ⟨_,rfl⟩
  obtain ⟨H59,set56,keep56⟩ := i56Write H56 eq56
  obtain ⟨s63,eq59⟩ : ∃ t, t = step i59 s59 := ⟨_,rfl⟩
  obtain ⟨H63,set59,keep59⟩ := i59Write H59 eq59
  obtain ⟨s68,eq63⟩ : ∃ t, t = step (i63 a.preset) s63 := ⟨_,rfl⟩
  obtain ⟨H68,set63,keep63⟩ := i63Write a.preset H63 eq63
  obtain ⟨s71,eq68⟩ : ∃ t, t = step i68 s68 := ⟨_,rfl⟩
  obtain ⟨H71,set68,keep68⟩ := i68Write H68 eq68
  obtain ⟨s74,eq71⟩ : ∃ t, t = step i71 s71 := ⟨_,rfl⟩
  obtain ⟨H74,set71,keep71⟩ := i71Write H71 eq71
  obtain ⟨s78,eq74⟩ : ∃ t, t = step i74 s74 := ⟨_,rfl⟩
  obtain ⟨H78,set74,keep74⟩ := i74Write H74 eq74
  obtain ⟨s82,eq78⟩ : ∃ t, t = step i78 s78 := ⟨_,rfl⟩
  obtain ⟨H82,set78,keep78⟩ := i78Write H78 eq78
  obtain ⟨s85,eq82⟩ : ∃ t, t = step i82 s82 := ⟨_,rfl⟩
  obtain ⟨H85,set82,keep82⟩ := i82Write H82 eq82
  obtain ⟨s88,eq85⟩ : ∃ t, t = step i85 s85 := ⟨_,rfl⟩
  obtain ⟨H88,set85,keep85⟩ := i85Write H85 eq85
  obtain ⟨s90,eq88⟩ : ∃ t, t = step zeroStatus s88 := ⟨_,rfl⟩
  obtain ⟨H90,set88,keep88⟩ := i113Write H88 eq88
  obtain ⟨s93,eq90⟩ : ∃ t, t = step i90 s90 := ⟨_,rfl⟩
  obtain ⟨H93,set90,keep90⟩ := i90Write H90 eq90
  have sl56 : s56.regs.get .r9 = addr (slot m a) := by rw [regs50, regs47, regs41, keep38 .r9 (by decide), keep33 .r9 (by decide), keep30 .r9 (by decide), regs24, regs21, here]
  have base : s82.regs.get .rdi = addr a.state := by rw [keep78 .rdi (by decide), keep74 .rdi (by decide), keep71 .rdi (by decide), keep68 .rdi (by decide), keep63 .rdi (by decide), keep59 .rdi (by decide), keep56 .rdi (by decide), regs50, regs47, regs41, keep38 .rdi (by decide), keep33 .rdi (by decide), keep30 .rdi (by decide), regs24, regs21, keep17 .rdi (by decide), regs11, regs8, keep3 .rdi (by decide), keep0 .rdi (by decide), arg0]
  have mx : s68.regs.get .rcx = addr (period a - 1) := set63
  have p0 : s93.regs.get .r9 = addr (row a (slot m a)) := by
    rw [keep90 .r9 (by decide),keep88 .r9 (by decide),keep85 .r9 (by decide),set82,base,
      keep78 .r9 (by decide),set74,keep71 .r9 (by decide),set68,mx,
      keep63 .r9 (by decide),keep59 .r9 (by decide),keep56 .r9 (by decide),sl56,
      masked,AttestationSameSlot.shifted,BitVec.add_comm,rowAddr]
  have p1 : s93.regs.get .r10 = addr (row a (slot m a-1)) := by
    rw [keep90 .r10 (by decide),keep88 .r10 (by decide),set85,keep82 .rdi (by decide),base,
      keep82 .r10 (by decide),set78,keep74 .r10 (by decide),set71,keep68 .rcx (by decide),mx,
      keep68 .r10 (by decide),keep63 .r10 (by decide),set59,set56,sl56,pred h11,
      masked,AttestationSameSlot.shifted,BitVec.add_comm,rowAddr]
  have rest := finishExit he ha H93 p0 p1 (by rw [keep90 .rax (by decide),set88]) set90
    (by rw [ref,ite_eq_right h11,ite_eq_right h24,ite_eq_right h41,ite_eq_right h50];rfl)
  have run90 := prepend ha H90 (loaded ha H90) (op := i90) rfl (by change 90 + 3 ≤ 227;decide) eq90 rfl rfl rfl (items := []) rfl rest
  have run88 := prepend ha H88 (loaded ha H88) (op := zeroStatus) rfl (by change 88 + 2 ≤ 227;decide) eq88 rfl rfl rfl (items := []) rfl run90
  have run85 := prepend ha H85 (loaded ha H85) (op := i85) rfl (by change 85 + 3 ≤ 227;decide) eq85 rfl rfl rfl (items := []) rfl run88
  have run82 := prepend ha H82 (loaded ha H82) (op := i82) rfl (by change 82 + 3 ≤ 227;decide) eq82 rfl rfl rfl (items := []) rfl run85
  have run78 := prepend ha H78 (loaded ha H78) (op := i78) rfl (by change 78 + 4 ≤ 227;decide) eq78 rfl rfl rfl (items := []) rfl run82
  have run74 := prepend ha H74 (loaded ha H74) (op := i74) rfl (by change 74 + 4 ≤ 227;decide) eq74 rfl rfl rfl (items := []) rfl run78
  have run71 := prepend ha H71 (loaded ha H71) (op := i71) rfl (by change 71 + 3 ≤ 227;decide) eq71 rfl rfl rfl (items := []) rfl run74
  have run68 := prepend ha H68 (loaded ha H68) (op := i68) rfl (by change 68 + 3 ≤ 227;decide) eq68 rfl rfl rfl (items := []) rfl run71
  have run63 := prepend ha H63 (loaded ha H63) (op := (i63 a.preset)) rfl (by change 63 + 5 ≤ 227;decide) eq63 rfl rfl rfl (items := []) rfl run68
  have run59 := prepend ha H59 (loaded ha H59) (op := i59) rfl (by change 59 + 4 ≤ 227;decide) eq59 rfl rfl rfl (items := []) rfl run63
  have run56 := prepend ha H56 (loaded ha H56) (op := i56) rfl (by change 56 + 3 ≤ 227;decide) eq56 rfl rfl rfl (items := []) rfl run59
  have run50 := prepend ha H50 (loaded ha H50) (op := i50) rfl (by change 50 + 6 ≤ 227;decide) eq50 rfl rfl rfl (items := []) rfl run56
  have run47 := prepend ha H47 (loaded ha H47) (op := i47) rfl (by change 47 + 3 ≤ 227;decide) eq47 rfl rfl rfl (items := []) rfl run50
  have run41 := prepend ha H41 (loaded ha H41) (op := i41) rfl (by change 41 + 6 ≤ 227;decide) eq41 rfl rfl rfl (items := []) rfl run47
  have run38 := prepend ha H38 (loaded ha H38) (op := i38) rfl (by change 38 + 3 ≤ 227;decide) eq38 rfl rfl rfl (items := []) rfl run41
  have run33 := prepend ha H33 (loaded ha H33) (op := (i33 a.preset)) rfl (by change 33 + 5 ≤ 227;decide) eq33 rfl rfl rfl (items := []) rfl run38
  have run30 := prepend ha H30 (loaded ha H30) (op := i30) rfl (by change 30 + 3 ≤ 227;decide) eq30 rfl rfl rfl (items := []) rfl run33
  have run24 := prepend ha H24 (loaded ha H24) (op := i24) rfl (by change 24 + 6 ≤ 227;decide) eq24 rfl rfl rfl (items := []) rfl run30
  have run21 := prepend ha H21 (loaded ha H21) (op := i21) rfl (by change 21 + 3 ≤ 227;decide) eq21 rfl rfl rfl (items := []) rfl run24
  have run17 := prepend ha H17 (loaded ha H17) (op := i17) rfl (by change 17 + 4 ≤ 227;decide) eq17 rfl rfl rfl obs17 run21
  have run11 := prepend ha H11 (loaded ha H11) (op := i11) rfl (by change 11 + 6 ≤ 227;decide) eq11 rfl rfl rfl (items := []) rfl run17
  have run8 := prepend ha H8 (loaded ha H8) (op := i8) rfl (by change 8 + 3 ≤ 227;decide) eq8 rfl rfl rfl (items := []) rfl run11
  have run3 := prepend ha H3 (loaded ha H3) (op := i3) rfl (by change 3 + 5 ≤ 227;decide) eq3 rfl rfl rfl (items := []) rfl run8
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) rfl (by change 0 + 3 ≤ 227;decide) eq0 rfl rfl rfl obs0 run3
  exact run0

private theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  have hin : off + i < n := by omega
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add hf hin

def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨ (∃ d, d+8 ≤ 8 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ beaconStateMinBytes a.preset ∧ x = ⟨false,addr (a.state+d),8⟩) ∨
      (∃ d, d+8 ≤ 128 ∧ x = ⟨false,addr (a.vote+d),8⟩)

theorem allowed (e : Env) (m : Memory) (a : Args) (_he : Entry m a) (x : DataAccess)
    (h : x ∈ accesses e m a) : okAccess e a x := by
  have ret (hx : x ∈ returnData e) : okAccess e a x := Or.inl (by simpa [returnData] using hx)
  have output (hx : x ∈ outputData e a) : okAccess e a x := by
    rcases List.mem_cons.mp hx with h | h
    · exact Or.inr (Or.inl ⟨0,by decide,h⟩)
    · exact ret h
  have input : x = ⟨false,addr a.vote,8⟩ → okAccess e a x :=
    fun h => Or.inr (Or.inr (Or.inr ⟨0,by decide,h⟩))
  have state : x = ⟨false,addr (a.state+48),8⟩ → okAccess e a x :=
    fun h => Or.inr (Or.inr (Or.inl ⟨48,by cases a.preset <;> decide,h⟩))
  unfold accesses at h
  rcases List.mem_cons.mp h with t|h
  · exact input t
  split at h
  · exact output h
  rcases List.mem_cons.mp h with t|h
  · exact state t
  split at h
  · exact ret h
  split at h
  · exact ret h
  split at h
  · exact ret h
  have b0 := bounds a (slot m a)
  have b1 := bounds a (slot m a-1)
  simp only [exitData,List.mem_cons,row,Nat.add_assoc] at h
  rcases h with t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t|t
  · exact Or.inr (Or.inr (Or.inl ⟨offset a (slot m a)+184,by omega,t⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨16,by decide,t⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨offset a (slot m a)+192,by omega,t⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨24,by decide,t⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨offset a (slot m a)+200,by omega,t⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨32,by decide,t⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨offset a (slot m a)+208,by omega,t⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨40,by decide,t⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨offset a (slot m a-1)+184,by omega,t⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨16,by decide,t⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨offset a (slot m a-1)+192,by omega,t⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨24,by decide,t⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨offset a (slot m a-1)+200,by omega,t⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨32,by decide,t⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨offset a (slot m a-1)+208,by omega,t⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨40,by decide,t⟩))
  · exact output t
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


  rcases allowed e m a he x hraw with rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact (fieldWithin he.outFits fit (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inl (fieldWithin he.stateFits fit (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (fieldWithin he.voteFits fit (List.mem_range.mp hj))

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
  · unfold trace
    split
    · simp only [finishLog,outputLog,errLog2,errLog4,List.length_cons,List.length_nil,stepBound] <;> decide
    split
    · simp only [finishLog,outputLog,errLog2,errLog4,List.length_cons,List.length_nil,stepBound] <;> decide
    split
    · simp only [finishLog,outputLog,errLog2,errLog4,List.length_cons,List.length_nil,stepBound] <;> decide
    split <;> simp only [finishLog,outputLog,errLog2,errLog4,List.length_cons,List.length_nil,stepBound] <;> decide
  · simp only [trace, List.cons_append, List.map_cons, observe, ne_eq, List.cons_ne_nil, not_false_eq_true]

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
    fun q hq _ _ => hs.2 q hq, fun _ _ hh => hh.elim, fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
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
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  have st (d : Nat) (hd : d+8 ≤ beaconStateMinBytes a.preset) :
      u64At m₁ (a.state+d) = u64At m₂ (a.state+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.state+d+j) = addr (a.state+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (by simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add he.stateFits (by omega : d+j < beaconStateMinBytes a.preset))
  have sl (d : Nat) (hd : d+8 ≤ 128) :
      u64At m₁ (a.vote+d) = u64At m₂ (a.vote+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.vote+d+j) = addr (a.vote+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (fieldWithin he.voteFits hd hj)
  have cur : current m₁ a = current m₂ a := st 48 (by cases a.preset <;> decide)
  have v : slot m₁ a = slot m₂ a := sl 0 (by decide)
  simp only [trace,finishLog,accesses,exitData,outputLog,outputData,errLog2,errLog4,returnData,
    hp.1,hp.2.2.2.2.2.1,cur,v,and_self]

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

abbrev ControlTrace : Prop := Lantern.Reference.AttestationSameSlot.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal, 0x20038, 0x28000, 0x30000⟩
  let mem : Mem := mkCodeMem base (imageBytes .minimal)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.state)).set .rsi (addr args.vote)).set .rdx
      (addr args.out)).set .rsp 0x10008 }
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
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 0x1be8 p ∨ Within 0x28000 128 p)
        unfold Within
        omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes .minimal).size)
      rw [bodySize]; bv_omega

end Lantern.Proofs.X86_64.lantern_is_attestation_same_slot

namespace Lantern.X86_64.lantern_is_attestation_same_slot

abbrev machine := Lantern.Proofs.X86_64.lantern_is_attestation_same_slot.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_is_attestation_same_slot.stepBound

theorem equal : Lantern.Reference.AttestationSameSlot.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_is_attestation_same_slot.equal

theorem publicTrace : Lantern.Reference.AttestationSameSlot.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_is_attestation_same_slot.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AttestationSameSlot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_is_attestation_same_slot.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_is_attestation_same_slot.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_is_attestation_same_slot.controlTrace

end Lantern.X86_64.lantern_is_attestation_same_slot
