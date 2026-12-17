import LanternProofs.X86_64.lantern_db_size.Execution
import LanternProofs.GetValidatorFromDeposit
import LanternModels.X86_64.lantern_get_validator_from_depositImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.Proofs.X86_64.lantern_get_validator_from_deposit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.GetValidatorFromDeposit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def imageBytes (p : Bool) := if p then lantern_get_validator_from_deposit.bytes1 else lantern_get_validator_from_deposit.bytes0

def lengthOf (_ : Bool) := 158
abbrev stepBound (_ : Memory) (_ : Args) : Nat := 40

private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

private abbrev contract := spec

private def i0 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩
private def i3 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i5 : Instr := ⟨.mov .d (.reg .r8) (.imm 1000000000), 6⟩
private def i11 : Instr := ⟨.muldiv .div .q (.reg .r8), 3⟩
private def i14 : Instr := ⟨.mov .d (.reg .r9) (.imm 32), 6⟩
private def i20 (p : Bool) : Instr := ⟨.mov .d (.reg .r10) (.imm (addr (cap p))), 6⟩
private def i26 : Instr := ⟨.bin .cmp .b (.mem {base := some .rsi}) (.imm 2), 3⟩
private def i29 : Instr := ⟨.cmov .e .q .r9 (.reg .r10), 4⟩
private def i33 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩
private def i36 : Instr := ⟨.cmov .ae .q .rax (.reg .r9), 4⟩
private def i40 : Instr := ⟨.imulr .q .rax (.reg .rax) (some (addr 1000000000)), 7⟩
private def i47 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr 0}), 3⟩
private def i50 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 0}) (.reg .r8), 3⟩
private def i53 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr 8}), 4⟩
private def i57 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 8}) (.reg .r8), 4⟩
private def i61 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr 16}), 4⟩
private def i65 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 16}) (.reg .r8), 4⟩
private def i69 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr 24}), 4⟩
private def i73 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 24}) (.reg .r8), 4⟩
private def i77 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr 32}), 4⟩
private def i81 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 32}) (.reg .r8), 4⟩
private def i85 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := addr 40}), 4⟩
private def i89 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 40}) (.reg .r8), 4⟩
private def i93 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := addr 0}), 3⟩
private def i96 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 48}) (.reg .r8), 4⟩
private def i100 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := addr 8}), 4⟩
private def i104 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 56}) (.reg .r8), 4⟩
private abbrev i108 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := addr 16}), 4⟩
private def i112 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 64}) (.reg .r8), 4⟩
private def i116 : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := addr 24}), 4⟩
private def i120 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 72}) (.reg .r8), 4⟩
private def i124 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 80}) (.reg .rax), 4⟩
private def i130 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 88}) (.reg .rax), 4⟩
private def i134 : Instr := ⟨.mov .q (.reg .rdx) (.imm (addr (2^64-1))), 7⟩
private def i141 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 96}) (.reg .rdx), 4⟩
private def i145 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 104}) (.reg .rdx), 4⟩
private def i149 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 112}) (.reg .rdx), 4⟩
private def i153 : Instr := ⟨.mov .q (.mem {base := some .rcx, disp := addr 120}) (.reg .rdx), 4⟩

def program (p : Bool) : List (Nat × Instr × List UInt8) := match p with
  | false =>
    [(0, i0, [0x48, 0x8b, 0x02]),
     (3, i3, [0x31, 0xd2]),
     (5, i5, [0x41, 0xb8, 0x00, 0xca, 0x9a, 0x3b]),
     (11, i11, [0x49, 0xf7, 0xf0]),
     (14, i14, [0x41, 0xb9, 0x20, 0x00, 0x00, 0x00]),
     (20, (i20 p), [0x41, 0xba, 0x20, 0x00, 0x00, 0x00]),
     (26, i26, [0x80, 0x3e, 0x02]),
     (29, i29, [0x4d, 0x0f, 0x44, 0xca]),
     (33, i33, [0x4c, 0x39, 0xc8]),
     (36, i36, [0x49, 0x0f, 0x43, 0xc1]),
     (40, i40, [0x48, 0x69, 0xc0, 0x00, 0xca, 0x9a, 0x3b]),
     (47, i47, [0x4c, 0x8b, 0x07]),
     (50, i50, [0x4c, 0x89, 0x01]),
     (53, i53, [0x4c, 0x8b, 0x47, 0x08]),
     (57, i57, [0x4c, 0x89, 0x41, 0x08]),
     (61, i61, [0x4c, 0x8b, 0x47, 0x10]),
     (65, i65, [0x4c, 0x89, 0x41, 0x10]),
     (69, i69, [0x4c, 0x8b, 0x47, 0x18]),
     (73, i73, [0x4c, 0x89, 0x41, 0x18]),
     (77, i77, [0x4c, 0x8b, 0x47, 0x20]),
     (81, i81, [0x4c, 0x89, 0x41, 0x20]),
     (85, i85, [0x4c, 0x8b, 0x47, 0x28]),
     (89, i89, [0x4c, 0x89, 0x41, 0x28]),
     (93, i93, [0x4c, 0x8b, 0x06]),
     (96, i96, [0x4c, 0x89, 0x41, 0x30]),
     (100, i100, [0x4c, 0x8b, 0x46, 0x08]),
     (104, i104, [0x4c, 0x89, 0x41, 0x38]),
     (108, i108, [0x4c, 0x8b, 0x46, 0x10]),
     (112, i112, [0x4c, 0x89, 0x41, 0x40]),
     (116, i116, [0x4c, 0x8b, 0x46, 0x18]),
     (120, i120, [0x4c, 0x89, 0x41, 0x48]),
     (124, i124, [0x48, 0x89, 0x41, 0x50]),
     (128, zeroStatus, [0x31, 0xc0]),
     (130, i130, [0x48, 0x89, 0x41, 0x58]),
     (134, i134, [0x48, 0xc7, 0xc2, 0xff, 0xff, 0xff, 0xff]),
     (141, i141, [0x48, 0x89, 0x51, 0x60]),
     (145, i145, [0x48, 0x89, 0x51, 0x68]),
     (149, i149, [0x48, 0x89, 0x51, 0x70]),
     (153, i153, [0x48, 0x89, 0x51, 0x78]),
     (157, returnInstr, [0xc3])]
  | true =>
    [(0, i0, [0x48, 0x8b, 0x02]),
     (3, i3, [0x31, 0xd2]),
     (5, i5, [0x41, 0xb8, 0x00, 0xca, 0x9a, 0x3b]),
     (11, i11, [0x49, 0xf7, 0xf0]),
     (14, i14, [0x41, 0xb9, 0x20, 0x00, 0x00, 0x00]),
     (20, (i20 p), [0x41, 0xba, 0x00, 0x08, 0x00, 0x00]),
     (26, i26, [0x80, 0x3e, 0x02]),
     (29, i29, [0x4d, 0x0f, 0x44, 0xca]),
     (33, i33, [0x4c, 0x39, 0xc8]),
     (36, i36, [0x49, 0x0f, 0x43, 0xc1]),
     (40, i40, [0x48, 0x69, 0xc0, 0x00, 0xca, 0x9a, 0x3b]),
     (47, i47, [0x4c, 0x8b, 0x07]),
     (50, i50, [0x4c, 0x89, 0x01]),
     (53, i53, [0x4c, 0x8b, 0x47, 0x08]),
     (57, i57, [0x4c, 0x89, 0x41, 0x08]),
     (61, i61, [0x4c, 0x8b, 0x47, 0x10]),
     (65, i65, [0x4c, 0x89, 0x41, 0x10]),
     (69, i69, [0x4c, 0x8b, 0x47, 0x18]),
     (73, i73, [0x4c, 0x89, 0x41, 0x18]),
     (77, i77, [0x4c, 0x8b, 0x47, 0x20]),
     (81, i81, [0x4c, 0x89, 0x41, 0x20]),
     (85, i85, [0x4c, 0x8b, 0x47, 0x28]),
     (89, i89, [0x4c, 0x89, 0x41, 0x28]),
     (93, i93, [0x4c, 0x8b, 0x06]),
     (96, i96, [0x4c, 0x89, 0x41, 0x30]),
     (100, i100, [0x4c, 0x8b, 0x46, 0x08]),
     (104, i104, [0x4c, 0x89, 0x41, 0x38]),
     (108, i108, [0x4c, 0x8b, 0x46, 0x10]),
     (112, i112, [0x4c, 0x89, 0x41, 0x40]),
     (116, i116, [0x4c, 0x8b, 0x46, 0x18]),
     (120, i120, [0x4c, 0x89, 0x41, 0x48]),
     (124, i124, [0x48, 0x89, 0x41, 0x50]),
     (128, zeroStatus, [0x31, 0xc0]),
     (130, i130, [0x48, 0x89, 0x41, 0x58]),
     (134, i134, [0x48, 0xc7, 0xc2, 0xff, 0xff, 0xff, 0xff]),
     (141, i141, [0x48, 0x89, 0x51, 0x60]),
     (145, i145, [0x48, 0x89, 0x51, 0x68]),
     (149, i149, [0x48, 0x89, 0x51, 0x70]),
     (153, i153, [0x48, 0x89, 0x51, 0x78]),
     (157, returnInstr, [0xc3])]

theorem encodingMatches (p : Bool) : (program p).flatMap (·.2.2) = (imageBytes p).data.toList := by cases p <;> decide

def instrAt (p : Bool) (offset : Nat) : Option Instr :=
  ((program p).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize (p : Bool) : (imageBytes p).size = lengthOf p := by cases p <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) (p : Bool) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes p).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes p) (instrAt p) e.base
  loaded : e.loaded = bytesLoaded (imageBytes p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e (modern a) ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
    {p : Bool} (h : Image e p) (hl : bytesLoaded (imageBytes p) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt p) off = some i)
    (fits : off + i.len ≤ (imageBytes p).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes p) (instrAt p) e.base s off i hl pc hi fits (by have := bodySize p;unfold lengthOf at *;omega)

private theorem codeRetAddr (e : Env) {p : Bool} (h : Image e p) (j : Nat) (hj : j < 8) :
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
    bytesLoaded (imageBytes (modern a)) e.base s.mem := by
  rw [h.memory, ← ha.1.loaded]
  exact ha.2.loaded

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem write {a : Args} {e : Env} {m : Memory} (ha : admitted e m a)
    {old : Mem} (codeOK : bytesLoaded (imageBytes (modern a)) e.base old) (p v : Nat) (hf : Fits p 8) (hv : v < 2^64)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let post := old.writeSize .q (addr p) (addr v)
    bytesLoaded (imageBytes (modern a)) e.base post ∧ Write old.read p v post.read := by
  intro post
  have outside : ∀ q, ¬Within p 8 q → post.read q = old.read q :=
    writeSize_q_unchanged _ _ _ hf
  refine ⟨⟨codeOK.1,fun j => ⟨(codeOK.2 j).1,?_⟩⟩,
    ⟨⟨hv,(readLE_write8 old p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,outside⟩⟩
  have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
    unfold Lantern.Proofs.X86_64.Contract.code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < (imageBytes (modern a)).size := j.isLt; have := bodySize (modern a);unfold lengthOf at *;omega)]
    exact j.isLt
  rw [outside _ (fun hw => ha.2.dataApart _ (allow _ hw) inCode)]
  exact (codeOK.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded (imageBytes (modern a)) e.base s.mem)
    {op : Instr} (found : instrAt (modern a) i = some op)
    (fits : i + op.len ≤ lengthOf (modern a)) (ht : t = step op s)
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
    (i : Nat) (op : instrAt (modern a) i = some returnInstr) (bound : i+1 ≤ lengthOf (modern a))
    (s : Cpu) {mem : Mem} (p : At e s i mem) (bytes : bytesLoaded (imageBytes (modern a)) e.base mem)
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
    X86.step i0 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdx + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i0,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i0Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i0 s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.mem.readSize .q (s.regs.get .rdx + addr 0)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i0Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i47Step {s : Cpu} (h : s.ms = none) :
    X86.step i47 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i47,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i47Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i47 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr 0)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i47Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i53Step {s : Cpu} (h : s.ms = none) :
    X86.step i53 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i53,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i53Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i53 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr 8)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i53Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i61Step {s : Cpu} (h : s.ms = none) :
    X86.step i61 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i61,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i61Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i61 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr 16)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i61Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i69Step {s : Cpu} (h : s.ms = none) :
    X86.step i69 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr 24))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i69,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i69Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i69 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr 24)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i69Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i77Step {s : Cpu} (h : s.ms = none) :
    X86.step i77 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr 32))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i77,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i77Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i77 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr 32)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i77Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i85Step {s : Cpu} (h : s.ms = none) :
    X86.step i85 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + addr 40))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i85,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i85Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i85 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rdi + addr 40)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i85Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i93Step {s : Cpu} (h : s.ms = none) :
    X86.step i93 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rsi + addr 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i93,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i93Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i93 s) :
    At e b (i+3) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rsi + addr 0)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i93Step h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i100Step {s : Cpu} (h : s.ms = none) :
    X86.step i100 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rsi + addr 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i100,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i100Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i100 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rsi + addr 8)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i100Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i108Step {s : Cpu} (h : s.ms = none) :
    X86.step i108 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rsi + addr 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i108,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i108Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i108 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rsi + addr 16)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i108Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i116Step {s : Cpu} (h : s.ms = none) :
    X86.step i116 s = (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rsi + addr 24))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i116,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i116Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i116 s) :
    At e b (i+4) mem ∧ b.regs.get .r8 = (s.mem.readSize .q (s.regs.get .rsi + addr 24)) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i116Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr8 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i50Step {s : Cpu} (h : s.ms = none) :
    X86.step i50 s = (s.writeMem .q (s.regs.get .rcx + addr (0)) (s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i50,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i57Step {s : Cpu} (h : s.ms = none) :
    X86.step i57 s = (s.writeMem .q (s.regs.get .rcx + addr (8)) (s.regs.get .r8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i57,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i65Step {s : Cpu} (h : s.ms = none) :
    X86.step i65 s = (s.writeMem .q (s.regs.get .rcx + addr (16)) (s.regs.get .r8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i65,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i73Step {s : Cpu} (h : s.ms = none) :
    X86.step i73 s = (s.writeMem .q (s.regs.get .rcx + addr (24)) (s.regs.get .r8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i73,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i81Step {s : Cpu} (h : s.ms = none) :
    X86.step i81 s = (s.writeMem .q (s.regs.get .rcx + addr (32)) (s.regs.get .r8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i81,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i89Step {s : Cpu} (h : s.ms = none) :
    X86.step i89 s = (s.writeMem .q (s.regs.get .rcx + addr (40)) (s.regs.get .r8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i89,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i96Step {s : Cpu} (h : s.ms = none) :
    X86.step i96 s = (s.writeMem .q (s.regs.get .rcx + addr (48)) (s.regs.get .r8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i96,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i104Step {s : Cpu} (h : s.ms = none) :
    X86.step i104 s = (s.writeMem .q (s.regs.get .rcx + addr (56)) (s.regs.get .r8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i104,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i112Step {s : Cpu} (h : s.ms = none) :
    X86.step i112 s = (s.writeMem .q (s.regs.get .rcx + addr (64)) (s.regs.get .r8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i112,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i120Step {s : Cpu} (h : s.ms = none) :
    X86.step i120 s = (s.writeMem .q (s.regs.get .rcx + addr (72)) (s.regs.get .r8)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i120,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i124Step {s : Cpu} (h : s.ms = none) :
    X86.step i124 s = (s.writeMem .q (s.regs.get .rcx + addr (80)) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i124,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i130Step {s : Cpu} (h : s.ms = none) :
    X86.step i130 s = (s.writeMem .q (s.regs.get .rcx + addr (88)) (s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i130,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i141Step {s : Cpu} (h : s.ms = none) :
    X86.step i141 s = (s.writeMem .q (s.regs.get .rcx + addr (96)) (s.regs.get .rdx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i141,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i145Step {s : Cpu} (h : s.ms = none) :
    X86.step i145 s = (s.writeMem .q (s.regs.get .rcx + addr (104)) (s.regs.get .rdx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i145,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i149Step {s : Cpu} (h : s.ms = none) :
    X86.step i149 s = (s.writeMem .q (s.regs.get .rcx + addr (112)) (s.regs.get .rdx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i149,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i153Step {s : Cpu} (h : s.ms = none) :
    X86.step i153 s = (s.writeMem .q (s.regs.get .rcx + addr (120)) (s.regs.get .rdx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i153,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i134Step {s : Cpu} (h : s.ms = none) :
    X86.step i134 s = (s.setReg .q .rdx (addr (2^64-1))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i134,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i134Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i134 s) :
    At e b (i+7) mem ∧ b.regs.get .rdx = (addr (2^64-1)) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i134Step h.live]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hk rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i128Step {s : Cpu} (h : s.ms = none) :
    X86.step zeroStatus s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,zeroStatus,Lantern.Proofs.X86_64.lantern_app_fork.i34,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i128Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = (0) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i128Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | contradiction
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i5Step {s : Cpu} (h : s.ms = none) :
    X86.step i5 s =
      (s.setReg .d .r8 (1000000000#64)).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i5,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i5Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i5 s) :
    At e b (i+6) mem ∧ b.regs.get .r8 = (1000000000#64) ∧
      ∀ g, g ≠ .r8 → b.regs.get g = s.regs.get g := by
  rw [hb,i5Step h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | contradiction
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i14Step {s : Cpu} (h : s.ms = none) :
    X86.step i14 s =
      (s.setReg .d .r9 (32#64)).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i14,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i14Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i14 s) :
    At e b (i+6) mem ∧ b.regs.get .r9 = (32#64) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i14Step h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | contradiction
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i20Step (p : Bool) {s : Cpu} (h : s.ms = none) :
    X86.step (i20 p) s =
      (s.setReg .d .r10 (addr (cap p))).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i20,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> cases p <;> rfl

private theorem i20Write (p : Bool) {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step (i20 p) s) :
    At e b (i+6) mem ∧ b.regs.get .r10 = (addr (cap p)) ∧
      ∀ g, g ≠ .r10 → b.regs.get g = s.regs.get g := by
  rw [hb,i20Step p h.live]
  refine ⟨h.same (len := 6) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdx hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | contradiction
  · cases p <;> rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
private theorem i26Step {s : Cpu} (h : s.ms = none) :
    X86.step i26 s = (s.setFlags (Flags.sub .b (s.mem.readSize .b (s.regs.get .rsi)) 2 s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i26,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i26Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i26 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .b (s.mem.readSize .b (s.regs.get .rsi)) 2 s.flags)).flags := by
  rw [hb,i26Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩
private theorem i33Step {s : Cpu} (h : s.ms = none) :
    X86.step i33 s = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r9) s.flags)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i33,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl

private theorem i33Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i33 s) :
    At e b (i+3) mem ∧ b.regs = s.regs ∧ b.flags = (s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .r9) s.flags)).flags := by
  rw [hb,i33Step h.live]
  exact ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,rfl⟩

private theorem i29Step {s : Cpu} (h : s.ms = none) :
    X86.step i29 s = (s.setReg .q .r9 (if Cc.eval .e s.flags then s.regs.get .r10 else s.regs.get .r9)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i29,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i29Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i29 s) :
    At e b (i+4) mem ∧ b.regs.get .r9 = (if Cc.eval .e s.flags then s.regs.get .r10 else s.regs.get .r9) ∧
      ∀ g, g ≠ .r9 → b.regs.get g = s.regs.get g := by
  rw [hb,i29Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hr9 rfl).elim
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem i36Step {s : Cpu} (h : s.ms = none) :
    X86.step i36 s = (s.setReg .q .rax (if Cc.eval .ae s.flags then s.regs.get .r9 else s.regs.get .rax)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i36,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult,show Scale.s1.toVal = 1 from rfl,show Scale.s8.toVal = 8 from rfl] <;> rfl
private theorem i36Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i36 s) :
    At e b (i+4) mem ∧ b.regs.get .rax = (if Cc.eval .ae s.flags then s.regs.get .r9 else s.regs.get .rax) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i36Step h.live]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | exact (hrax rfl).elim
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
private theorem i40Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i40 s) :
    At e b (i+7) mem ∧ b.regs.get .rax = s.regs.get .rax * addr 1000000000 ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  rw [hb,i40,step_imulr .q .rax _ (some (addr 1000000000)) (show Live s from h.live) rfl rfl]
  refine ⟨h.same (len := 7) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hg _ _ _ _ _ _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Cpu.readOperand,getReg_q,Value.writeView,Regs.get_set_same,mulExact,trunc_q]
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim
theorem step_div_r8 (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hr8 : s.regs.get .r8 ≠ 0#64) :
    let s' := X86.step i11 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ floatingState s' = floatingState s ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .r8).toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 3#64) (.reg .r8) = s.regs.get .r8 := by
    simp [Cpu.readOperand, getReg_q]
  have hcnz : (s.regs.get .r8).toNat ≠ 0 := by
    intro h0; apply hr8; apply BitVec.eq_of_toNat_eq; simpa using h0
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .r8)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .r8).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .r8).toNat)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .r8).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.regs.get .r8).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step i11 s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .r8)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 3#64)) := by
    simp [X86.step, i11, hstop, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx .rax _ (by decide), setReg_q_same]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]
private theorem i3Step {s : Cpu} (h : s.ms = none) :
    X86.step i3 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rdx (0)).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i3,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s8.toVal = 8 from rfl,show Scale.s1.toVal = 1 from rfl,trunc_q,Flags.addResult,Flags.subResult]
  <;> rfl

private theorem i3Write {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step i3 s) :
    At e b (i+2) mem ∧ b.regs.get .rdx = (0) ∧
      ∀ g, g ≠ .rdx → b.regs.get g = s.regs.get g := by
  rw [hb,i3Step h.live]
  refine ⟨h.same (len := 2) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g hrax hr9 hrdi hr8 hr10 hrsi hj hk h11
    cases g <;> first | rfl | contradiction
  · rfl

  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim

private theorem cmpTag (m : Mem) (p : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .b (m.readSize .b p) 2 f) = decide (m.read p = 2) := by
  simp [Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,
    Mem.readSize, Mem.readN, Value.trunc, Size.bits,Size.bytes]
  generalize m.read p = x
  revert x
  decide

private theorem chooseMin (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) (f : Flags) :
    (if Cc.eval .ae (Flags.sub .q (addr x) (addr y) f) then addr y else addr x)
      = addr (min x y) := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  by_cases lt : x < y
  · simp [lt,Nat.min_eq_left (Nat.le_of_lt lt)]
  · simp [lt,Nat.min_eq_right (Nat.le_of_not_lt lt)]

def trace (e : Env) (_ : Memory) (a : Args) : Log :=
  [
    (e.base+addr 0,i0),
    (e.base+addr 3,i3),
    (e.base+addr 5,i5),
    (e.base+addr 11,i11),
    (e.base+addr 14,i14),
    (e.base+addr 20,(i20 (modern a))),
    (e.base+addr 26,i26),
    (e.base+addr 29,i29),
    (e.base+addr 33,i33),
    (e.base+addr 36,i36),
    (e.base+addr 40,i40),
    (e.base+addr 47,i47),
    (e.base+addr 50,i50),
    (e.base+addr 53,i53),
    (e.base+addr 57,i57),
    (e.base+addr 61,i61),
    (e.base+addr 65,i65),
    (e.base+addr 69,i69),
    (e.base+addr 73,i73),
    (e.base+addr 77,i77),
    (e.base+addr 81,i81),
    (e.base+addr 85,i85),
    (e.base+addr 89,i89),
    (e.base+addr 93,i93),
    (e.base+addr 96,i96),
    (e.base+addr 100,i100),
    (e.base+addr 104,i104),
    (e.base+addr 108,i108),
    (e.base+addr 112,i112),
    (e.base+addr 116,i116),
    (e.base+addr 120,i120),
    (e.base+addr 124,i124),
    (e.base+addr 128,zeroStatus),
    (e.base+addr 130,i130),
    (e.base+addr 134,i134),
    (e.base+addr 141,i141),
    (e.base+addr 145,i145),
    (e.base+addr 149,i149),
    (e.base+addr 153,i153),
    (e.base+addr 157,returnInstr)]

def accesses (e : Env) (_ : Memory) (a : Args) : List DataAccess :=
  [
    ⟨false,addr (a.amount),8⟩,
    ⟨false,addr (a.credentials),1⟩,
    ⟨false,addr (source a 0),8⟩,
    ⟨true,addr (a.out+0),8⟩,
    ⟨false,addr (source a 1),8⟩,
    ⟨true,addr (a.out+8),8⟩,
    ⟨false,addr (source a 2),8⟩,
    ⟨true,addr (a.out+16),8⟩,
    ⟨false,addr (source a 3),8⟩,
    ⟨true,addr (a.out+24),8⟩,
    ⟨false,addr (source a 4),8⟩,
    ⟨true,addr (a.out+32),8⟩,
    ⟨false,addr (source a 5),8⟩,
    ⟨true,addr (a.out+40),8⟩,
    ⟨false,addr (source a 6),8⟩,
    ⟨true,addr (a.out+48),8⟩,
    ⟨false,addr (source a 7),8⟩,
    ⟨true,addr (a.out+56),8⟩,
    ⟨false,addr (source a 8),8⟩,
    ⟨true,addr (a.out+64),8⟩,
    ⟨false,addr (source a 9),8⟩,
    ⟨true,addr (a.out+72),8⟩,
    ⟨true,addr (a.out+80),8⟩,
    ⟨true,addr (a.out+88),8⟩,
    ⟨true,addr (a.out+96),8⟩,
    ⟨true,addr (a.out+104),8⟩,
    ⟨true,addr (a.out+112),8⟩,
    ⟨true,addr (a.out+120),8⟩,
    ⟨false,e.cpu.regs.get .rsp,8⟩]

private theorem copy10 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s124 : Cpu) (H124 : At e s124 124 s124.mem)
    (img124 : bytesLoaded (imageBytes (modern a)) e.base s124.mem)
    (p10 : Prefix m a 10 s124.mem.read)
    (out : s124.regs.get .rcx = addr a.out) (bal : s124.regs.get .rax = addr (balance m a))
    : Runs e m a s124 [
    (e.base+addr 124,i124),
    (e.base+addr 128,zeroStatus),
    (e.base+addr 130,i130),
    (e.base+addr 134,i134),
    (e.base+addr 141,i141),
    (e.base+addr 145,i145),
    (e.base+addr 149,i149),
    (e.base+addr 153,i153),
    (e.base+addr 157,returnInstr)] [
    ⟨true,addr (a.out+80),8⟩,
    ⟨true,addr (a.out+88),8⟩,
    ⟨true,addr (a.out+96),8⟩,
    ⟨true,addr (a.out+104),8⟩,
    ⟨true,addr (a.out+112),8⟩,
    ⟨true,addr (a.out+120),8⟩,
    ⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have dst10 := outInside a (i := 10) (by decide)
  have out124 : s124.regs.get .rcx = addr a.out := by exact out
  obtain ⟨s128,eq124⟩ : ∃ t, t = step i124 s124 := ⟨_,rfl⟩
  have loc124 : s124.regs.get .rcx + addr (80) = addr (a.out+80) := by rw [out124,← BitVec.ofNat_add]
  have obs124 : accessOf i124 s124 = [⟨true,addr (a.out+80),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i124,Ea.addr,Ea.offset] <;> simpa [addr] using loc124
  have val124 : s124.regs.get .rax = addr (value m a 10) := by exact bal
  have regs124 : s128.regs = s124.regs := by rw [eq124,i124Step H124.live];rfl
  have H128 : At e s128 128 s128.mem := by
    rw [eq124,i124Step H124.live]
    exact ⟨H124.live,by rw [Cpu.setRip_rip,H124.pc,BitVec.add_assoc];cases modern a <;> rfl,rfl,H124.regs,H124.direction,H124.fp⟩
  have mem124 : s128.mem = s124.mem.writeSize .q (addr (a.out+80)) (addr (value m a 10)) := by
    rw [eq124,i124Step H124.live,loc124,val124];rfl
  obtain ⟨img128,w124⟩ := write ha img124 (a.out+80) (value m a 10) (dst10.fits he)
    (value_lt ..) (dst10.wr)
  rw [← mem124] at img128 w124
  have p11 : Prefix m a 11 s128.mem.read := p10.next he (by decide) w124
  obtain ⟨s130,eq128⟩ : ∃ t, t = step zeroStatus s128 := ⟨_,rfl⟩
  obtain ⟨H130,set128,keep128⟩ := i128Write H128 eq128
  have img130 : bytesLoaded (imageBytes (modern a)) e.base s130.mem := by rw [H130.memory];exact img128
  have dst11 := outInside a (i := 11) (by decide)
  have out130 : s130.regs.get .rcx = addr a.out := by rw [keep128 .rcx (by decide), regs124, out124]
  obtain ⟨s134,eq130⟩ : ∃ t, t = step i130 s130 := ⟨_,rfl⟩
  have loc130 : s130.regs.get .rcx + addr (88) = addr (a.out+88) := by rw [out130,← BitVec.ofNat_add]
  have obs130 : accessOf i130 s130 = [⟨true,addr (a.out+88),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i130,Ea.addr,Ea.offset] <;> simpa [addr] using loc130
  have val130 : s130.regs.get .rax = addr (value m a 11) := by exact set128
  have regs130 : s134.regs = s130.regs := by rw [eq130,i130Step H130.live];rfl
  have H134 : At e s134 134 s134.mem := by
    rw [eq130,i130Step H130.live]
    exact ⟨H130.live,by rw [Cpu.setRip_rip,H130.pc,BitVec.add_assoc];cases modern a <;> rfl,rfl,H130.regs,H130.direction,H130.fp⟩
  have mem130 : s134.mem = s130.mem.writeSize .q (addr (a.out+88)) (addr (value m a 11)) := by
    rw [eq130,i130Step H130.live,loc130,val130];rfl
  obtain ⟨img134,w130⟩ := write ha img130 (a.out+88) (value m a 11) (dst11.fits he)
    (value_lt ..) (dst11.wr)
  rw [← mem130] at img134 w130
  rw [H130.memory] at w130
  have p12 : Prefix m a 12 s134.mem.read := p11.next he (by decide) w130
  obtain ⟨s141,eq134⟩ : ∃ t, t = step i134 s134 := ⟨_,rfl⟩
  obtain ⟨H141,set134,keep134⟩ := i134Write H134 eq134
  have img141 : bytesLoaded (imageBytes (modern a)) e.base s141.mem := by rw [H141.memory];exact img134
  have dst12 := outInside a (i := 12) (by decide)
  have out141 : s141.regs.get .rcx = addr a.out := by rw [keep134 .rcx (by decide), regs130, out130]
  obtain ⟨s145,eq141⟩ : ∃ t, t = step i141 s141 := ⟨_,rfl⟩
  have loc141 : s141.regs.get .rcx + addr (96) = addr (a.out+96) := by rw [out141,← BitVec.ofNat_add]
  have obs141 : accessOf i141 s141 = [⟨true,addr (a.out+96),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i141,Ea.addr,Ea.offset] <;> simpa [addr] using loc141
  have val141 : s141.regs.get .rdx = addr (value m a 12) := by exact set134
  have regs141 : s145.regs = s141.regs := by rw [eq141,i141Step H141.live];rfl
  have H145 : At e s145 145 s145.mem := by
    rw [eq141,i141Step H141.live]
    exact ⟨H141.live,by rw [Cpu.setRip_rip,H141.pc,BitVec.add_assoc];cases modern a <;> rfl,rfl,H141.regs,H141.direction,H141.fp⟩
  have mem141 : s145.mem = s141.mem.writeSize .q (addr (a.out+96)) (addr (value m a 12)) := by
    rw [eq141,i141Step H141.live,loc141,val141];rfl
  obtain ⟨img145,w141⟩ := write ha img141 (a.out+96) (value m a 12) (dst12.fits he)
    (value_lt ..) (dst12.wr)
  rw [← mem141] at img145 w141
  rw [H141.memory] at w141
  have p13 : Prefix m a 13 s145.mem.read := p12.next he (by decide) w141
  have dst13 := outInside a (i := 13) (by decide)
  have out145 : s145.regs.get .rcx = addr a.out := by rw [regs141, out141]
  obtain ⟨s149,eq145⟩ : ∃ t, t = step i145 s145 := ⟨_,rfl⟩
  have loc145 : s145.regs.get .rcx + addr (104) = addr (a.out+104) := by rw [out145,← BitVec.ofNat_add]
  have obs145 : accessOf i145 s145 = [⟨true,addr (a.out+104),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i145,Ea.addr,Ea.offset] <;> simpa [addr] using loc145
  have val145 : s145.regs.get .rdx = addr (value m a 13) := by rw [regs141, set134];rfl
  have regs145 : s149.regs = s145.regs := by rw [eq145,i145Step H145.live];rfl
  have H149 : At e s149 149 s149.mem := by
    rw [eq145,i145Step H145.live]
    exact ⟨H145.live,by rw [Cpu.setRip_rip,H145.pc,BitVec.add_assoc];cases modern a <;> rfl,rfl,H145.regs,H145.direction,H145.fp⟩
  have mem145 : s149.mem = s145.mem.writeSize .q (addr (a.out+104)) (addr (value m a 13)) := by
    rw [eq145,i145Step H145.live,loc145,val145];rfl
  obtain ⟨img149,w145⟩ := write ha img145 (a.out+104) (value m a 13) (dst13.fits he)
    (value_lt ..) (dst13.wr)
  rw [← mem145] at img149 w145
  have p14 : Prefix m a 14 s149.mem.read := p13.next he (by decide) w145
  have dst14 := outInside a (i := 14) (by decide)
  have out149 : s149.regs.get .rcx = addr a.out := by rw [regs145, out145]
  obtain ⟨s153,eq149⟩ : ∃ t, t = step i149 s149 := ⟨_,rfl⟩
  have loc149 : s149.regs.get .rcx + addr (112) = addr (a.out+112) := by rw [out149,← BitVec.ofNat_add]
  have obs149 : accessOf i149 s149 = [⟨true,addr (a.out+112),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i149,Ea.addr,Ea.offset] <;> simpa [addr] using loc149
  have val149 : s149.regs.get .rdx = addr (value m a 14) := by rw [regs145, regs141, set134];rfl
  have regs149 : s153.regs = s149.regs := by rw [eq149,i149Step H149.live];rfl
  have H153 : At e s153 153 s153.mem := by
    rw [eq149,i149Step H149.live]
    exact ⟨H149.live,by rw [Cpu.setRip_rip,H149.pc,BitVec.add_assoc];cases modern a <;> rfl,rfl,H149.regs,H149.direction,H149.fp⟩
  have mem149 : s153.mem = s149.mem.writeSize .q (addr (a.out+112)) (addr (value m a 14)) := by
    rw [eq149,i149Step H149.live,loc149,val149];rfl
  obtain ⟨img153,w149⟩ := write ha img149 (a.out+112) (value m a 14) (dst14.fits he)
    (value_lt ..) (dst14.wr)
  rw [← mem149] at img153 w149
  have p15 : Prefix m a 15 s153.mem.read := p14.next he (by decide) w149
  have dst15 := outInside a (i := 15) (by decide)
  have out153 : s153.regs.get .rcx = addr a.out := by rw [regs149, out149]
  obtain ⟨s157,eq153⟩ : ∃ t, t = step i153 s153 := ⟨_,rfl⟩
  have loc153 : s153.regs.get .rcx + addr (120) = addr (a.out+120) := by rw [out153,← BitVec.ofNat_add]
  have obs153 : accessOf i153 s153 = [⟨true,addr (a.out+120),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i153,Ea.addr,Ea.offset] <;> simpa [addr] using loc153
  have val153 : s153.regs.get .rdx = addr (value m a 15) := by rw [regs149, regs145, regs141, set134];rfl
  have regs153 : s157.regs = s153.regs := by rw [eq153,i153Step H153.live];rfl
  have H157 : At e s157 157 s157.mem := by
    rw [eq153,i153Step H153.live]
    exact ⟨H153.live,by rw [Cpu.setRip_rip,H153.pc,BitVec.add_assoc];cases modern a <;> rfl,rfl,H153.regs,H153.direction,H153.fp⟩
  have mem153 : s157.mem = s153.mem.writeSize .q (addr (a.out+120)) (addr (value m a 15)) := by
    rw [eq153,i153Step H153.live,loc153,val153];rfl
  obtain ⟨img157,w153⟩ := write ha img153 (a.out+120) (value m a 15) (dst15.fits he)
    (value_lt ..) (dst15.wr)
  rw [← mem153] at img157 w153
  have p16 : Prefix m a 16 s157.mem.read := p15.next he (by decide) w153
  have status : s157.regs.get .rax = 0 := by rw [regs153, regs149, regs145, regs141, keep134 .rax (by decide), regs130, set128]
  have rest := done he ha 157 (by cases modern a <;> rfl) (by cases modern a <;> decide) s157 H157 img157 (by rw [status];exact p16.finish)
  have run153 := prepend ha H153 img153 (op := i153) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq153 rfl rfl rfl obs153 rest
  have run149 := prepend ha H149 img149 (op := i149) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq149 rfl rfl rfl obs149 run153
  have run145 := prepend ha H145 img145 (op := i145) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq145 rfl rfl rfl obs145 run149
  have run141 := prepend ha H141 img141 (op := i141) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq141 rfl rfl rfl obs141 run145
  have run134 := prepend ha H134 img134 (op := i134) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq134 rfl rfl rfl (items := []) rfl run141
  have run130 := prepend ha H130 img130 (op := i130) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq130 rfl rfl rfl obs130 run134
  have run128 := prepend ha H128 img128 (op := zeroStatus) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq128 rfl rfl rfl (items := []) rfl run130
  have run124 := prepend ha H124 img124 (op := i124) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq124 rfl rfl rfl obs124 run128
  exact run124

private theorem copy6 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s93 : Cpu) (H93 : At e s93 93 s93.mem)
    (img93 : bytesLoaded (imageBytes (modern a)) e.base s93.mem)
    (p6 : Prefix m a 6 s93.mem.read)
    (out : s93.regs.get .rcx = addr a.out) (bal : s93.regs.get .rax = addr (balance m a))
    (cred : s93.regs.get .rsi = addr a.credentials)
    : Runs e m a s93 [
    (e.base+addr 93,i93),
    (e.base+addr 96,i96),
    (e.base+addr 100,i100),
    (e.base+addr 104,i104),
    (e.base+addr 108,i108),
    (e.base+addr 112,i112),
    (e.base+addr 116,i116),
    (e.base+addr 120,i120),
    (e.base+addr 124,i124),
    (e.base+addr 128,zeroStatus),
    (e.base+addr 130,i130),
    (e.base+addr 134,i134),
    (e.base+addr 141,i141),
    (e.base+addr 145,i145),
    (e.base+addr 149,i149),
    (e.base+addr 153,i153),
    (e.base+addr 157,returnInstr)] [
    ⟨false,addr (source a 6),8⟩,
    ⟨true,addr (a.out+48),8⟩,
    ⟨false,addr (source a 7),8⟩,
    ⟨true,addr (a.out+56),8⟩,
    ⟨false,addr (source a 8),8⟩,
    ⟨true,addr (a.out+64),8⟩,
    ⟨false,addr (source a 9),8⟩,
    ⟨true,addr (a.out+72),8⟩,
    ⟨true,addr (a.out+80),8⟩,
    ⟨true,addr (a.out+88),8⟩,
    ⟨true,addr (a.out+96),8⟩,
    ⟨true,addr (a.out+104),8⟩,
    ⟨true,addr (a.out+112),8⟩,
    ⟨true,addr (a.out+120),8⟩,
    ⟨false,e.cpu.regs.get .rsp,8⟩] := by
  obtain ⟨s96,eq93⟩ : ∃ t, t = step i93 s93 := ⟨_,rfl⟩
  obtain ⟨H96,set93,keep93⟩ := i93Write H93 eq93
  have src6 : s93.regs.get .rsi = addr a.credentials := by exact cred
  have loc93 : s93.regs.get .rsi + addr 0 = addr (source a 6) := by rw [src6,← BitVec.ofNat_add];rfl
  have obs93 : accessOf i93 s93 = [⟨false,addr (source a 6),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i93,Ea.addr,Ea.offset] <;> simpa [addr] using loc93
  have v6 : s96.regs.get .r8 = addr (value m a 6) := by
    rw [set93,loc93,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) ((srcInside a (i := 6) (by decide)).fits he)]
    rw [p6.input he (srcInside a (i := 6) (by decide))];rfl
  have img96 : bytesLoaded (imageBytes (modern a)) e.base s96.mem := by rw [H96.memory];exact img93
  have dst6 := outInside a (i := 6) (by decide)
  have out96 : s96.regs.get .rcx = addr a.out := by rw [keep93 .rcx (by decide), out]
  obtain ⟨s100,eq96⟩ : ∃ t, t = step i96 s96 := ⟨_,rfl⟩
  have loc96 : s96.regs.get .rcx + addr (48) = addr (a.out+48) := by rw [out96,← BitVec.ofNat_add]
  have obs96 : accessOf i96 s96 = [⟨true,addr (a.out+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i96,Ea.addr,Ea.offset] <;> simpa [addr] using loc96
  have val96 : s96.regs.get .r8 = addr (value m a 6) := by exact v6
  have regs96 : s100.regs = s96.regs := by rw [eq96,i96Step H96.live];rfl
  have H100 : At e s100 100 s100.mem := by
    rw [eq96,i96Step H96.live]
    exact ⟨H96.live,by rw [Cpu.setRip_rip,H96.pc,BitVec.add_assoc];cases modern a <;> rfl,rfl,H96.regs,H96.direction,H96.fp⟩
  have mem96 : s100.mem = s96.mem.writeSize .q (addr (a.out+48)) (addr (value m a 6)) := by
    rw [eq96,i96Step H96.live,loc96,val96];rfl
  obtain ⟨img100,w96⟩ := write ha img96 (a.out+48) (value m a 6) (dst6.fits he)
    (value_lt ..) (dst6.wr)
  rw [← mem96] at img100 w96
  rw [H96.memory] at w96
  have p7 : Prefix m a 7 s100.mem.read := p6.next he (by decide) w96
  obtain ⟨s104,eq100⟩ : ∃ t, t = step i100 s100 := ⟨_,rfl⟩
  obtain ⟨H104,set100,keep100⟩ := i100Write H100 eq100
  have src7 : s100.regs.get .rsi = addr a.credentials := by rw [regs96, keep93 .rsi (by decide), src6]
  have loc100 : s100.regs.get .rsi + addr 8 = addr (source a 7) := by rw [src7,← BitVec.ofNat_add];rfl
  have obs100 : accessOf i100 s100 = [⟨false,addr (source a 7),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i100,Ea.addr,Ea.offset] <;> simpa [addr] using loc100
  have v7 : s104.regs.get .r8 = addr (value m a 7) := by
    rw [set100,loc100,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) ((srcInside a (i := 7) (by decide)).fits he)]
    rw [p7.input he (srcInside a (i := 7) (by decide))];rfl
  have img104 : bytesLoaded (imageBytes (modern a)) e.base s104.mem := by rw [H104.memory];exact img100
  have dst7 := outInside a (i := 7) (by decide)
  have out104 : s104.regs.get .rcx = addr a.out := by rw [keep100 .rcx (by decide), regs96, out96]
  obtain ⟨s108,eq104⟩ : ∃ t, t = step i104 s104 := ⟨_,rfl⟩
  have loc104 : s104.regs.get .rcx + addr (56) = addr (a.out+56) := by rw [out104,← BitVec.ofNat_add]
  have obs104 : accessOf i104 s104 = [⟨true,addr (a.out+56),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i104,Ea.addr,Ea.offset] <;> simpa [addr] using loc104
  have val104 : s104.regs.get .r8 = addr (value m a 7) := by exact v7
  have regs104 : s108.regs = s104.regs := by rw [eq104,i104Step H104.live];rfl
  have H108 : At e s108 108 s108.mem := by
    rw [eq104,i104Step H104.live]
    exact ⟨H104.live,by rw [Cpu.setRip_rip,H104.pc,BitVec.add_assoc];cases modern a <;> rfl,rfl,H104.regs,H104.direction,H104.fp⟩
  have mem104 : s108.mem = s104.mem.writeSize .q (addr (a.out+56)) (addr (value m a 7)) := by
    rw [eq104,i104Step H104.live,loc104,val104];rfl
  obtain ⟨img108,w104⟩ := write ha img104 (a.out+56) (value m a 7) (dst7.fits he)
    (value_lt ..) (dst7.wr)
  rw [← mem104] at img108 w104
  rw [H104.memory] at w104
  have p8 : Prefix m a 8 s108.mem.read := p7.next he (by decide) w104
  obtain ⟨s112,eq108⟩ : ∃ t, t = step i108 s108 := ⟨_,rfl⟩
  obtain ⟨H112,set108,keep108⟩ := i108Write H108 eq108
  have src8 : s108.regs.get .rsi = addr a.credentials := by rw [regs104, keep100 .rsi (by decide), src7]
  have loc108 : s108.regs.get .rsi + addr 16 = addr (source a 8) := by rw [src8,← BitVec.ofNat_add];rfl
  have obs108 : accessOf i108 s108 = [⟨false,addr (source a 8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i108,Ea.addr,Ea.offset] <;> simpa [addr] using loc108
  have v8 : s112.regs.get .r8 = addr (value m a 8) := by
    rw [set108,loc108,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) ((srcInside a (i := 8) (by decide)).fits he)]
    rw [p8.input he (srcInside a (i := 8) (by decide))];rfl
  have img112 : bytesLoaded (imageBytes (modern a)) e.base s112.mem := by rw [H112.memory];exact img108
  have dst8 := outInside a (i := 8) (by decide)
  have out112 : s112.regs.get .rcx = addr a.out := by rw [keep108 .rcx (by decide), regs104, out104]
  obtain ⟨s116,eq112⟩ : ∃ t, t = step i112 s112 := ⟨_,rfl⟩
  have loc112 : s112.regs.get .rcx + addr (64) = addr (a.out+64) := by rw [out112,← BitVec.ofNat_add]
  have obs112 : accessOf i112 s112 = [⟨true,addr (a.out+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i112,Ea.addr,Ea.offset] <;> simpa [addr] using loc112
  have val112 : s112.regs.get .r8 = addr (value m a 8) := by exact v8
  have regs112 : s116.regs = s112.regs := by rw [eq112,i112Step H112.live];rfl
  have H116 : At e s116 116 s116.mem := by
    rw [eq112,i112Step H112.live]
    exact ⟨H112.live,by rw [Cpu.setRip_rip,H112.pc,BitVec.add_assoc];cases modern a <;> rfl,rfl,H112.regs,H112.direction,H112.fp⟩
  have mem112 : s116.mem = s112.mem.writeSize .q (addr (a.out+64)) (addr (value m a 8)) := by
    rw [eq112,i112Step H112.live,loc112,val112];rfl
  obtain ⟨img116,w112⟩ := write ha img112 (a.out+64) (value m a 8) (dst8.fits he)
    (value_lt ..) (dst8.wr)
  rw [← mem112] at img116 w112
  rw [H112.memory] at w112
  have p9 : Prefix m a 9 s116.mem.read := p8.next he (by decide) w112
  obtain ⟨s120,eq116⟩ : ∃ t, t = step i116 s116 := ⟨_,rfl⟩
  obtain ⟨H120,set116,keep116⟩ := i116Write H116 eq116
  have src9 : s116.regs.get .rsi = addr a.credentials := by rw [regs112, keep108 .rsi (by decide), src8]
  have loc116 : s116.regs.get .rsi + addr 24 = addr (source a 9) := by rw [src9,← BitVec.ofNat_add];rfl
  have obs116 : accessOf i116 s116 = [⟨false,addr (source a 9),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i116,Ea.addr,Ea.offset] <;> simpa [addr] using loc116
  have v9 : s120.regs.get .r8 = addr (value m a 9) := by
    rw [set116,loc116,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) ((srcInside a (i := 9) (by decide)).fits he)]
    rw [p9.input he (srcInside a (i := 9) (by decide))];rfl
  have img120 : bytesLoaded (imageBytes (modern a)) e.base s120.mem := by rw [H120.memory];exact img116
  have dst9 := outInside a (i := 9) (by decide)
  have out120 : s120.regs.get .rcx = addr a.out := by rw [keep116 .rcx (by decide), regs112, out112]
  obtain ⟨s124,eq120⟩ : ∃ t, t = step i120 s120 := ⟨_,rfl⟩
  have loc120 : s120.regs.get .rcx + addr (72) = addr (a.out+72) := by rw [out120,← BitVec.ofNat_add]
  have obs120 : accessOf i120 s120 = [⟨true,addr (a.out+72),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i120,Ea.addr,Ea.offset] <;> simpa [addr] using loc120
  have val120 : s120.regs.get .r8 = addr (value m a 9) := by exact v9
  have regs120 : s124.regs = s120.regs := by rw [eq120,i120Step H120.live];rfl
  have H124 : At e s124 124 s124.mem := by
    rw [eq120,i120Step H120.live]
    exact ⟨H120.live,by rw [Cpu.setRip_rip,H120.pc,BitVec.add_assoc];cases modern a <;> rfl,rfl,H120.regs,H120.direction,H120.fp⟩
  have mem120 : s124.mem = s120.mem.writeSize .q (addr (a.out+72)) (addr (value m a 9)) := by
    rw [eq120,i120Step H120.live,loc120,val120];rfl
  obtain ⟨img124,w120⟩ := write ha img120 (a.out+72) (value m a 9) (dst9.fits he)
    (value_lt ..) (dst9.wr)
  rw [← mem120] at img124 w120
  rw [H120.memory] at w120
  have p10 : Prefix m a 10 s124.mem.read := p9.next he (by decide) w120
  have rest := copy10 he ha s124 H124 img124 p10 (by rw [regs120, out120]) (by rw [regs120, keep116 .rax (by decide), regs112, keep108 .rax (by decide), regs104, keep100 .rax (by decide), regs96, keep93 .rax (by decide), bal])
  have run120 := prepend ha H120 img120 (op := i120) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq120 rfl rfl rfl obs120 rest
  have run116 := prepend ha H116 img116 (op := i116) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq116 rfl rfl rfl obs116 run120
  have run112 := prepend ha H112 img112 (op := i112) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq112 rfl rfl rfl obs112 run116
  have run108 := prepend ha H108 img108 (op := i108) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq108 rfl rfl rfl obs108 run112
  have run104 := prepend ha H104 img104 (op := i104) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq104 rfl rfl rfl obs104 run108
  have run100 := prepend ha H100 img100 (op := i100) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq100 rfl rfl rfl obs100 run104
  have run96 := prepend ha H96 img96 (op := i96) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq96 rfl rfl rfl obs96 run100
  have run93 := prepend ha H93 img93 (op := i93) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq93 rfl rfl rfl obs93 run96
  exact run93

private theorem copy0 {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (s47 : Cpu) (H47 : At e s47 47 s47.mem)
    (img47 : bytesLoaded (imageBytes (modern a)) e.base s47.mem)
    (p0 : Prefix m a 0 s47.mem.read)
    (out : s47.regs.get .rcx = addr a.out) (bal : s47.regs.get .rax = addr (balance m a))
    (cred : s47.regs.get .rsi = addr a.credentials)
    (key : s47.regs.get .rdi = addr a.key)
    : Runs e m a s47 [
    (e.base+addr 47,i47),
    (e.base+addr 50,i50),
    (e.base+addr 53,i53),
    (e.base+addr 57,i57),
    (e.base+addr 61,i61),
    (e.base+addr 65,i65),
    (e.base+addr 69,i69),
    (e.base+addr 73,i73),
    (e.base+addr 77,i77),
    (e.base+addr 81,i81),
    (e.base+addr 85,i85),
    (e.base+addr 89,i89),
    (e.base+addr 93,i93),
    (e.base+addr 96,i96),
    (e.base+addr 100,i100),
    (e.base+addr 104,i104),
    (e.base+addr 108,i108),
    (e.base+addr 112,i112),
    (e.base+addr 116,i116),
    (e.base+addr 120,i120),
    (e.base+addr 124,i124),
    (e.base+addr 128,zeroStatus),
    (e.base+addr 130,i130),
    (e.base+addr 134,i134),
    (e.base+addr 141,i141),
    (e.base+addr 145,i145),
    (e.base+addr 149,i149),
    (e.base+addr 153,i153),
    (e.base+addr 157,returnInstr)] [
    ⟨false,addr (source a 0),8⟩,
    ⟨true,addr (a.out+0),8⟩,
    ⟨false,addr (source a 1),8⟩,
    ⟨true,addr (a.out+8),8⟩,
    ⟨false,addr (source a 2),8⟩,
    ⟨true,addr (a.out+16),8⟩,
    ⟨false,addr (source a 3),8⟩,
    ⟨true,addr (a.out+24),8⟩,
    ⟨false,addr (source a 4),8⟩,
    ⟨true,addr (a.out+32),8⟩,
    ⟨false,addr (source a 5),8⟩,
    ⟨true,addr (a.out+40),8⟩,
    ⟨false,addr (source a 6),8⟩,
    ⟨true,addr (a.out+48),8⟩,
    ⟨false,addr (source a 7),8⟩,
    ⟨true,addr (a.out+56),8⟩,
    ⟨false,addr (source a 8),8⟩,
    ⟨true,addr (a.out+64),8⟩,
    ⟨false,addr (source a 9),8⟩,
    ⟨true,addr (a.out+72),8⟩,
    ⟨true,addr (a.out+80),8⟩,
    ⟨true,addr (a.out+88),8⟩,
    ⟨true,addr (a.out+96),8⟩,
    ⟨true,addr (a.out+104),8⟩,
    ⟨true,addr (a.out+112),8⟩,
    ⟨true,addr (a.out+120),8⟩,
    ⟨false,e.cpu.regs.get .rsp,8⟩] := by
  obtain ⟨s50,eq47⟩ : ∃ t, t = step i47 s47 := ⟨_,rfl⟩
  obtain ⟨H50,set47,keep47⟩ := i47Write H47 eq47
  have src0 : s47.regs.get .rdi = addr a.key := by exact key
  have loc47 : s47.regs.get .rdi + addr 0 = addr (source a 0) := by rw [src0,← BitVec.ofNat_add];rfl
  have obs47 : accessOf i47 s47 = [⟨false,addr (source a 0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i47,Ea.addr,Ea.offset] <;> simpa [addr] using loc47
  have v0 : s50.regs.get .r8 = addr (value m a 0) := by
    rw [set47,loc47,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) ((srcInside a (i := 0) (by decide)).fits he)]
    rw [p0.input he (srcInside a (i := 0) (by decide))];rfl
  have img50 : bytesLoaded (imageBytes (modern a)) e.base s50.mem := by rw [H50.memory];exact img47
  have dst0 := outInside a (i := 0) (by decide)
  have out50 : s50.regs.get .rcx = addr a.out := by rw [keep47 .rcx (by decide), out]
  obtain ⟨s53,eq50⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
  have loc50 : s50.regs.get .rcx + addr (0) = addr (a.out+0) := by rw [out50,← BitVec.ofNat_add]
  have obs50 : accessOf i50 s50 = [⟨true,addr (a.out+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i50,Ea.addr,Ea.offset] <;> simpa [addr] using loc50
  have val50 : s50.regs.get .r8 = addr (value m a 0) := by exact v0
  have regs50 : s53.regs = s50.regs := by rw [eq50,i50Step H50.live];rfl
  have H53 : At e s53 53 s53.mem := by
    rw [eq50,i50Step H50.live]
    exact ⟨H50.live,by rw [Cpu.setRip_rip,H50.pc,BitVec.add_assoc];cases modern a <;> rfl,rfl,H50.regs,H50.direction,H50.fp⟩
  have mem50 : s53.mem = s50.mem.writeSize .q (addr (a.out+0)) (addr (value m a 0)) := by
    rw [eq50,i50Step H50.live,loc50,val50];rfl
  obtain ⟨img53,w50⟩ := write ha img50 (a.out+0) (value m a 0) (dst0.fits he)
    (value_lt ..) (dst0.wr)
  rw [← mem50] at img53 w50
  rw [H50.memory] at w50
  have p1 : Prefix m a 1 s53.mem.read := p0.next he (by decide) w50
  obtain ⟨s57,eq53⟩ : ∃ t, t = step i53 s53 := ⟨_,rfl⟩
  obtain ⟨H57,set53,keep53⟩ := i53Write H53 eq53
  have src1 : s53.regs.get .rdi = addr a.key := by rw [regs50, keep47 .rdi (by decide), src0]
  have loc53 : s53.regs.get .rdi + addr 8 = addr (source a 1) := by rw [src1,← BitVec.ofNat_add];rfl
  have obs53 : accessOf i53 s53 = [⟨false,addr (source a 1),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i53,Ea.addr,Ea.offset] <;> simpa [addr] using loc53
  have v1 : s57.regs.get .r8 = addr (value m a 1) := by
    rw [set53,loc53,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) ((srcInside a (i := 1) (by decide)).fits he)]
    rw [p1.input he (srcInside a (i := 1) (by decide))];rfl
  have img57 : bytesLoaded (imageBytes (modern a)) e.base s57.mem := by rw [H57.memory];exact img53
  have dst1 := outInside a (i := 1) (by decide)
  have out57 : s57.regs.get .rcx = addr a.out := by rw [keep53 .rcx (by decide), regs50, out50]
  obtain ⟨s61,eq57⟩ : ∃ t, t = step i57 s57 := ⟨_,rfl⟩
  have loc57 : s57.regs.get .rcx + addr (8) = addr (a.out+8) := by rw [out57,← BitVec.ofNat_add]
  have obs57 : accessOf i57 s57 = [⟨true,addr (a.out+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i57,Ea.addr,Ea.offset] <;> simpa [addr] using loc57
  have val57 : s57.regs.get .r8 = addr (value m a 1) := by exact v1
  have regs57 : s61.regs = s57.regs := by rw [eq57,i57Step H57.live];rfl
  have H61 : At e s61 61 s61.mem := by
    rw [eq57,i57Step H57.live]
    exact ⟨H57.live,by rw [Cpu.setRip_rip,H57.pc,BitVec.add_assoc];cases modern a <;> rfl,rfl,H57.regs,H57.direction,H57.fp⟩
  have mem57 : s61.mem = s57.mem.writeSize .q (addr (a.out+8)) (addr (value m a 1)) := by
    rw [eq57,i57Step H57.live,loc57,val57];rfl
  obtain ⟨img61,w57⟩ := write ha img57 (a.out+8) (value m a 1) (dst1.fits he)
    (value_lt ..) (dst1.wr)
  rw [← mem57] at img61 w57
  rw [H57.memory] at w57
  have p2 : Prefix m a 2 s61.mem.read := p1.next he (by decide) w57
  obtain ⟨s65,eq61⟩ : ∃ t, t = step i61 s61 := ⟨_,rfl⟩
  obtain ⟨H65,set61,keep61⟩ := i61Write H61 eq61
  have src2 : s61.regs.get .rdi = addr a.key := by rw [regs57, keep53 .rdi (by decide), src1]
  have loc61 : s61.regs.get .rdi + addr 16 = addr (source a 2) := by rw [src2,← BitVec.ofNat_add];rfl
  have obs61 : accessOf i61 s61 = [⟨false,addr (source a 2),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i61,Ea.addr,Ea.offset] <;> simpa [addr] using loc61
  have v2 : s65.regs.get .r8 = addr (value m a 2) := by
    rw [set61,loc61,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) ((srcInside a (i := 2) (by decide)).fits he)]
    rw [p2.input he (srcInside a (i := 2) (by decide))];rfl
  have img65 : bytesLoaded (imageBytes (modern a)) e.base s65.mem := by rw [H65.memory];exact img61
  have dst2 := outInside a (i := 2) (by decide)
  have out65 : s65.regs.get .rcx = addr a.out := by rw [keep61 .rcx (by decide), regs57, out57]
  obtain ⟨s69,eq65⟩ : ∃ t, t = step i65 s65 := ⟨_,rfl⟩
  have loc65 : s65.regs.get .rcx + addr (16) = addr (a.out+16) := by rw [out65,← BitVec.ofNat_add]
  have obs65 : accessOf i65 s65 = [⟨true,addr (a.out+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i65,Ea.addr,Ea.offset] <;> simpa [addr] using loc65
  have val65 : s65.regs.get .r8 = addr (value m a 2) := by exact v2
  have regs65 : s69.regs = s65.regs := by rw [eq65,i65Step H65.live];rfl
  have H69 : At e s69 69 s69.mem := by
    rw [eq65,i65Step H65.live]
    exact ⟨H65.live,by rw [Cpu.setRip_rip,H65.pc,BitVec.add_assoc];cases modern a <;> rfl,rfl,H65.regs,H65.direction,H65.fp⟩
  have mem65 : s69.mem = s65.mem.writeSize .q (addr (a.out+16)) (addr (value m a 2)) := by
    rw [eq65,i65Step H65.live,loc65,val65];rfl
  obtain ⟨img69,w65⟩ := write ha img65 (a.out+16) (value m a 2) (dst2.fits he)
    (value_lt ..) (dst2.wr)
  rw [← mem65] at img69 w65
  rw [H65.memory] at w65
  have p3 : Prefix m a 3 s69.mem.read := p2.next he (by decide) w65
  obtain ⟨s73,eq69⟩ : ∃ t, t = step i69 s69 := ⟨_,rfl⟩
  obtain ⟨H73,set69,keep69⟩ := i69Write H69 eq69
  have src3 : s69.regs.get .rdi = addr a.key := by rw [regs65, keep61 .rdi (by decide), src2]
  have loc69 : s69.regs.get .rdi + addr 24 = addr (source a 3) := by rw [src3,← BitVec.ofNat_add];rfl
  have obs69 : accessOf i69 s69 = [⟨false,addr (source a 3),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i69,Ea.addr,Ea.offset] <;> simpa [addr] using loc69
  have v3 : s73.regs.get .r8 = addr (value m a 3) := by
    rw [set69,loc69,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) ((srcInside a (i := 3) (by decide)).fits he)]
    rw [p3.input he (srcInside a (i := 3) (by decide))];rfl
  have img73 : bytesLoaded (imageBytes (modern a)) e.base s73.mem := by rw [H73.memory];exact img69
  have dst3 := outInside a (i := 3) (by decide)
  have out73 : s73.regs.get .rcx = addr a.out := by rw [keep69 .rcx (by decide), regs65, out65]
  obtain ⟨s77,eq73⟩ : ∃ t, t = step i73 s73 := ⟨_,rfl⟩
  have loc73 : s73.regs.get .rcx + addr (24) = addr (a.out+24) := by rw [out73,← BitVec.ofNat_add]
  have obs73 : accessOf i73 s73 = [⟨true,addr (a.out+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i73,Ea.addr,Ea.offset] <;> simpa [addr] using loc73
  have val73 : s73.regs.get .r8 = addr (value m a 3) := by exact v3
  have regs73 : s77.regs = s73.regs := by rw [eq73,i73Step H73.live];rfl
  have H77 : At e s77 77 s77.mem := by
    rw [eq73,i73Step H73.live]
    exact ⟨H73.live,by rw [Cpu.setRip_rip,H73.pc,BitVec.add_assoc];cases modern a <;> rfl,rfl,H73.regs,H73.direction,H73.fp⟩
  have mem73 : s77.mem = s73.mem.writeSize .q (addr (a.out+24)) (addr (value m a 3)) := by
    rw [eq73,i73Step H73.live,loc73,val73];rfl
  obtain ⟨img77,w73⟩ := write ha img73 (a.out+24) (value m a 3) (dst3.fits he)
    (value_lt ..) (dst3.wr)
  rw [← mem73] at img77 w73
  rw [H73.memory] at w73
  have p4 : Prefix m a 4 s77.mem.read := p3.next he (by decide) w73
  obtain ⟨s81,eq77⟩ : ∃ t, t = step i77 s77 := ⟨_,rfl⟩
  obtain ⟨H81,set77,keep77⟩ := i77Write H77 eq77
  have src4 : s77.regs.get .rdi = addr a.key := by rw [regs73, keep69 .rdi (by decide), src3]
  have loc77 : s77.regs.get .rdi + addr 32 = addr (source a 4) := by rw [src4,← BitVec.ofNat_add];rfl
  have obs77 : accessOf i77 s77 = [⟨false,addr (source a 4),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i77,Ea.addr,Ea.offset] <;> simpa [addr] using loc77
  have v4 : s81.regs.get .r8 = addr (value m a 4) := by
    rw [set77,loc77,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) ((srcInside a (i := 4) (by decide)).fits he)]
    rw [p4.input he (srcInside a (i := 4) (by decide))];rfl
  have img81 : bytesLoaded (imageBytes (modern a)) e.base s81.mem := by rw [H81.memory];exact img77
  have dst4 := outInside a (i := 4) (by decide)
  have out81 : s81.regs.get .rcx = addr a.out := by rw [keep77 .rcx (by decide), regs73, out73]
  obtain ⟨s85,eq81⟩ : ∃ t, t = step i81 s81 := ⟨_,rfl⟩
  have loc81 : s81.regs.get .rcx + addr (32) = addr (a.out+32) := by rw [out81,← BitVec.ofNat_add]
  have obs81 : accessOf i81 s81 = [⟨true,addr (a.out+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i81,Ea.addr,Ea.offset] <;> simpa [addr] using loc81
  have val81 : s81.regs.get .r8 = addr (value m a 4) := by exact v4
  have regs81 : s85.regs = s81.regs := by rw [eq81,i81Step H81.live];rfl
  have H85 : At e s85 85 s85.mem := by
    rw [eq81,i81Step H81.live]
    exact ⟨H81.live,by rw [Cpu.setRip_rip,H81.pc,BitVec.add_assoc];cases modern a <;> rfl,rfl,H81.regs,H81.direction,H81.fp⟩
  have mem81 : s85.mem = s81.mem.writeSize .q (addr (a.out+32)) (addr (value m a 4)) := by
    rw [eq81,i81Step H81.live,loc81,val81];rfl
  obtain ⟨img85,w81⟩ := write ha img81 (a.out+32) (value m a 4) (dst4.fits he)
    (value_lt ..) (dst4.wr)
  rw [← mem81] at img85 w81
  rw [H81.memory] at w81
  have p5 : Prefix m a 5 s85.mem.read := p4.next he (by decide) w81
  obtain ⟨s89,eq85⟩ : ∃ t, t = step i85 s85 := ⟨_,rfl⟩
  obtain ⟨H89,set85,keep85⟩ := i85Write H85 eq85
  have src5 : s85.regs.get .rdi = addr a.key := by rw [regs81, keep77 .rdi (by decide), src4]
  have loc85 : s85.regs.get .rdi + addr 40 = addr (source a 5) := by rw [src5,← BitVec.ofNat_add];rfl
  have obs85 : accessOf i85 s85 = [⟨false,addr (source a 5),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i85,Ea.addr,Ea.offset] <;> simpa [addr] using loc85
  have v5 : s89.regs.get .r8 = addr (value m a 5) := by
    rw [set85,loc85,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) ((srcInside a (i := 5) (by decide)).fits he)]
    rw [p5.input he (srcInside a (i := 5) (by decide))];rfl
  have img89 : bytesLoaded (imageBytes (modern a)) e.base s89.mem := by rw [H89.memory];exact img85
  have dst5 := outInside a (i := 5) (by decide)
  have out89 : s89.regs.get .rcx = addr a.out := by rw [keep85 .rcx (by decide), regs81, out81]
  obtain ⟨s93,eq89⟩ : ∃ t, t = step i89 s89 := ⟨_,rfl⟩
  have loc89 : s89.regs.get .rcx + addr (40) = addr (a.out+40) := by rw [out89,← BitVec.ofNat_add]
  have obs89 : accessOf i89 s89 = [⟨true,addr (a.out+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i89,Ea.addr,Ea.offset] <;> simpa [addr] using loc89
  have val89 : s89.regs.get .r8 = addr (value m a 5) := by exact v5
  have regs89 : s93.regs = s89.regs := by rw [eq89,i89Step H89.live];rfl
  have H93 : At e s93 93 s93.mem := by
    rw [eq89,i89Step H89.live]
    exact ⟨H89.live,by rw [Cpu.setRip_rip,H89.pc,BitVec.add_assoc];cases modern a <;> rfl,rfl,H89.regs,H89.direction,H89.fp⟩
  have mem89 : s93.mem = s89.mem.writeSize .q (addr (a.out+40)) (addr (value m a 5)) := by
    rw [eq89,i89Step H89.live,loc89,val89];rfl
  obtain ⟨img93,w89⟩ := write ha img89 (a.out+40) (value m a 5) (dst5.fits he)
    (value_lt ..) (dst5.wr)
  rw [← mem89] at img93 w89
  rw [H89.memory] at w89
  have p6 : Prefix m a 6 s93.mem.read := p5.next he (by decide) w89
  have rest := copy6 he ha s93 H93 img93 p6 (by rw [regs89, out89]) (by rw [regs89, keep85 .rax (by decide), regs81, keep77 .rax (by decide), regs73, keep69 .rax (by decide), regs65, keep61 .rax (by decide), regs57, keep53 .rax (by decide), regs50, keep47 .rax (by decide), bal]) (by rw [regs89, keep85 .rsi (by decide), regs81, keep77 .rsi (by decide), regs73, keep69 .rsi (by decide), regs65, keep61 .rsi (by decide), regs57, keep53 .rsi (by decide), regs50, keep47 .rsi (by decide), cred])
  have run89 := prepend ha H89 img89 (op := i89) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq89 rfl rfl rfl obs89 rest
  have run85 := prepend ha H85 img85 (op := i85) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq85 rfl rfl rfl obs85 run89
  have run81 := prepend ha H81 img81 (op := i81) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq81 rfl rfl rfl obs81 run85
  have run77 := prepend ha H77 img77 (op := i77) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq77 rfl rfl rfl obs77 run81
  have run73 := prepend ha H73 img73 (op := i73) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq73 rfl rfl rfl obs73 run77
  have run69 := prepend ha H69 img69 (op := i69) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq69 rfl rfl rfl obs69 run73
  have run65 := prepend ha H65 img65 (op := i65) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq65 rfl rfl rfl obs65 run69
  have run61 := prepend ha H61 img61 (op := i61) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq61 rfl rfl rfl obs61 run65
  have run57 := prepend ha H57 img57 (op := i57) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq57 rfl rfl rfl obs57 run61
  have run53 := prepend ha H53 img53 (op := i53) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq53 rfl rfl rfl obs53 run57
  have run50 := prepend ha H50 img50 (op := i50) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq50 rfl rfl rfl obs50 run53
  have run47 := prepend ha H47 img47 (op := i47) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq47 rfl rfl rfl obs47 run50
  exact run47
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.cpu (trace e m a) (accesses e m a) := by
  have H0 : At e e.cpu 0 e.cpu.mem :=
    ⟨ha.2.live, by rw [← ha.1.offset]; exact ha.2.pc, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, ha.2.direction, rfl⟩
  let s0 := e.cpu
  have key : s0.regs.get .rdi = addr a.key := ha.2.argValues 0 (by simp [argsList])
  have cred : s0.regs.get .rsi = addr a.credentials := ha.2.argValues 1 (by simp [argsList])
  have amt : s0.regs.get .rdx = addr a.amount := ha.2.argValues 2 (by simp [argsList])
  have out : s0.regs.get .rcx = addr a.out := ha.2.argValues 3 (by simp [argsList])
  obtain ⟨s3,eq0⟩ : ∃ t, t = step i0 s0 := ⟨_,rfl⟩
  obtain ⟨H3,set0,keep0⟩ := i0Write H0 eq0
  have obs0 : accessOf i0 s0 = [⟨false,addr a.amount,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,amt]
  have ax : s3.regs.get .rax = addr (amount m a) := by
    rw [set0,amt,← BitVec.ofNat_add,Nat.add_zero,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) he.amountFit]
    rw [H0.memory,show e.cpu.mem.read = m from funext ha.2.memory];rfl
  obtain ⟨s5,eq3⟩ : ∃ t, t = step i3 s3 := ⟨_,rfl⟩
  obtain ⟨H5,set3,keep3⟩ := i3Write H3 eq3
  obtain ⟨s11,eq5⟩ : ∃ t, t = step i5 s5 := ⟨_,rfl⟩
  obtain ⟨H11,set5,keep5⟩ := i5Write H5 eq5
  obtain ⟨s14,eq11⟩ : ∃ t, t = step i11 s11 := ⟨_,rfl⟩
  have f := step_div_r8 s11 H11.live (by rw [keep5 .rdx (by decide),set3];rfl) (by rw [set5];decide)
  rw [← eq11] at f
  obtain ⟨live,mem,pc,df,fp,set11,keep11⟩ := f
  have H14 := H11.same (len := 3) live pc mem
    (fun g h _ _ _ _ _ _ h' _ => keep11 g h h') df fp
  have quotient : s14.regs.get .rax = addr (units m a) := by
    rw [set11,set5,keep5 .rax (by decide),keep3 .rax (by decide),ax,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show amount m a < 2^64 from GetValidatorFromDeposit.u64At_lt m a.amount)];rfl
  obtain ⟨s20,eq14⟩ : ∃ t, t = step i14 s14 := ⟨_,rfl⟩
  obtain ⟨H20,set14,keep14⟩ := i14Write H14 eq14
  obtain ⟨s26,eq20⟩ : ∃ t, t = step (i20 (modern a)) s20 := ⟨_,rfl⟩
  obtain ⟨H26,set20,keep20⟩ := i20Write (modern a) H20 eq20
  obtain ⟨s29,eq26⟩ : ∃ t, t = step i26 s26 := ⟨_,rfl⟩
  obtain ⟨H29,regs26,flags26⟩ := i26Write H26 eq26
  obtain ⟨s33,eq29⟩ : ∃ t, t = step i29 s29 := ⟨_,rfl⟩
  obtain ⟨H33,set29,keep29⟩ := i29Write H29 eq29
  obtain ⟨s36,eq33⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
  obtain ⟨H36,regs33,flags33⟩ := i33Write H33 eq33
  obtain ⟨s40,eq36⟩ : ∃ t, t = step i36 s36 := ⟨_,rfl⟩
  obtain ⟨H40,set36,keep36⟩ := i36Write H36 eq36
  obtain ⟨s47,eq40⟩ : ∃ t, t = step i40 s40 := ⟨_,rfl⟩
  obtain ⟨H47,set40,keep40⟩ := i40Write H40 eq40
  have cloc : s26.regs.get .rsi = addr a.credentials := by rw [keep20 .rsi (by decide), keep14 .rsi (by decide), keep11 .rsi (by decide) (by decide), keep5 .rsi (by decide), keep3 .rsi (by decide), keep0 .rsi (by decide), cred]
  have obs26 : accessOf i26 s26 = [⟨false,addr a.credentials,1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i26,Ea.addr,Ea.offset,cloc]
  have capped : s33.regs.get .r9 = addr (limit m a) := by
    rw [set29,regs26,set20,keep20 .r9 (by decide),set14,flags26]
    change (if Cc.eval .e (Flags.sub .b (s26.mem.readSize .b (s26.regs.get .rsi)) 2 s26.flags) then _ else _) = _
    rw [cmpTag,cloc,H26.memory,ha.2.memory]
    unfold limit tag
    simp only [decide_eq_true_eq]; split <;> rfl
  have uq : s33.regs.get .rax = addr (units m a) := by rw [keep29 .rax (by decide), regs26, keep20 .rax (by decide), keep14 .rax (by decide), quotient]
  have val : s40.regs.get .rax = addr (min (units m a) (limit m a)) := by
    rw [set36,regs33,flags33]
    change (if Cc.eval .ae (Flags.sub .q (s33.regs.get .rax) (s33.regs.get .r9) s33.flags) then _ else _) = _
    rw [uq,capped]
    exact chooseMin _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (GetValidatorFromDeposit.u64At_lt m a.amount))
      (by unfold limit cap;repeat' first | split | decide) _
  have bal : s47.regs.get .rax = addr (balance m a) := by
    rw [set40,val,← BitVec.ofNat_mul];rfl
  have same : s47.mem.read = m := by rw [H47.memory];exact funext ha.2.memory
  have p0 : Prefix m a 0 s47.mem.read := same.symm ▸ start m a
  have hp : At e s47 47 s47.mem := ⟨H47.live,H47.pc,rfl,H47.regs,H47.direction,H47.fp⟩
  have rest := copy0 he ha s47 hp (loaded ha H47) p0 (by rw [keep40 .rcx (by decide), keep36 .rcx (by decide), regs33, keep29 .rcx (by decide), regs26, keep20 .rcx (by decide), keep14 .rcx (by decide), keep11 .rcx (by decide) (by decide), keep5 .rcx (by decide), keep3 .rcx (by decide), keep0 .rcx (by decide), out]) bal (by rw [keep40 .rsi (by decide), keep36 .rsi (by decide), regs33, keep29 .rsi (by decide), regs26, cloc]) (by rw [keep40 .rdi (by decide), keep36 .rdi (by decide), regs33, keep29 .rdi (by decide), regs26, keep20 .rdi (by decide), keep14 .rdi (by decide), keep11 .rdi (by decide) (by decide), keep5 .rdi (by decide), keep3 .rdi (by decide), keep0 .rdi (by decide), key])
  have run40 := prepend ha H40 (loaded ha H40) (op := i40) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq40 rfl rfl rfl (items := []) rfl rest
  have run36 := prepend ha H36 (loaded ha H36) (op := i36) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq36 rfl rfl rfl (items := []) rfl run40
  have run33 := prepend ha H33 (loaded ha H33) (op := i33) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq33 rfl rfl rfl (items := []) rfl run36
  have run29 := prepend ha H29 (loaded ha H29) (op := i29) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq29 rfl rfl rfl (items := []) rfl run33
  have run26 := prepend ha H26 (loaded ha H26) (op := i26) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq26 rfl rfl rfl obs26 run29
  have run20 := prepend ha H20 (loaded ha H20) (op := (i20 (modern a))) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq20 rfl rfl rfl (items := []) rfl run26
  have run14 := prepend ha H14 (loaded ha H14) (op := i14) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq14 rfl rfl rfl (items := []) rfl run20
  have run11 := prepend ha H11 (loaded ha H11) (op := i11) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq11 rfl rfl rfl (items := []) rfl run14
  have run5 := prepend ha H5 (loaded ha H5) (op := i5) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq5 rfl rfl rfl (items := []) rfl run11
  have run3 := prepend ha H3 (loaded ha H3) (op := i3) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq3 rfl rfl rfl (items := []) rfl run5
  have run0 := prepend ha H0 (loaded ha H0) (op := i0) (by cases modern a <;> rfl) (by cases modern a <;> decide) eq0 rfl rfl rfl obs0 run3
  exact run0

def okAccess (e : Env) (a : Args) (x : DataAccess) : Prop :=
    x = ⟨false,e.cpu.regs.get .rsp,8⟩ ∨
    (∃ q, Readable a q ∧ x = ⟨false,q,1⟩) ∨
    (∃ p, Inside a p 8 ∧ x = ⟨false,addr p,8⟩) ∨
    (∃ p, Mutable a p 8 ∧ x = ⟨true,addr p,8⟩)

theorem allowed (e : Env) (m : Memory) (a : Args) (he : Entry m a) :
    ∀ x ∈ accesses e m a, okAccess e a x := by
  have rd {p} (h : Inside a p 8) : okAccess e a ⟨false,addr p,8⟩ :=
    .inr (.inr (.inl ⟨_,h,rfl⟩))
  have wr {p} (h : Mutable a p 8) : okAccess e a ⟨true,addr p,8⟩ :=
    .inr (.inr (.inr ⟨_,h,rfl⟩))
  have tagRead : Readable a (addr a.credentials) := by
    simpa only [BitVec.add_zero,show addr 0 = 0#64 from rfl] using (tagInside a).atByte he (by decide : 0 < 8)
  simp only [accesses,List.forall_mem_cons]
  exact ⟨
    rd (amountInside a),
    .inr (.inl ⟨_,tagRead,rfl⟩),
    rd (srcInside a (i := 0) (by decide)),
    wr (outInside a (i := 0) (by decide)),
    rd (srcInside a (i := 1) (by decide)),
    wr (outInside a (i := 1) (by decide)),
    rd (srcInside a (i := 2) (by decide)),
    wr (outInside a (i := 2) (by decide)),
    rd (srcInside a (i := 3) (by decide)),
    wr (outInside a (i := 3) (by decide)),
    rd (srcInside a (i := 4) (by decide)),
    wr (outInside a (i := 4) (by decide)),
    rd (srcInside a (i := 5) (by decide)),
    wr (outInside a (i := 5) (by decide)),
    rd (srcInside a (i := 6) (by decide)),
    wr (outInside a (i := 6) (by decide)),
    rd (srcInside a (i := 7) (by decide)),
    wr (outInside a (i := 7) (by decide)),
    rd (srcInside a (i := 8) (by decide)),
    wr (outInside a (i := 8) (by decide)),
    rd (srcInside a (i := 9) (by decide)),
    wr (outInside a (i := 9) (by decide)),
    wr (outInside a (i := 10) (by decide)),
    wr (outInside a (i := 11) (by decide)),
    wr (outInside a (i := 12) (by decide)),
    wr (outInside a (i := 13) (by decide)),
    wr (outInside a (i := 14) (by decide)),
    wr (outInside a (i := 15) (by decide)),
    .inl rfl,by simp⟩

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e (modern a)) (he : Entry m a) (hacc : accessList obs = accesses e m a)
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
    have h : j < 1 := List.mem_range.mp hj
    have : j = 0 := by omega
    subst j
    simp [addr]
    exact fit
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fit.atByte he (List.mem_range.mp hj)
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact fit.atByte he (List.mem_range.mp hj)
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
  · exact Nat.le_refl 40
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
    fun q hq _ _ => hs.2 q hq, (fun _ _ h => h.elim), fun _ => rfl, ?_, Nat.le_of_eq hh, hlen,rfl⟩,habi.1⟩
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
  simp only [trace,accesses,hp.1,hp.2.2.2.2.2.1] <;> constructor <;> first | rfl | trivial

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

abbrev ControlTrace : Prop := Lantern.Reference.GetValidatorFromDeposit.ControlTrace machine controlExecution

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
  let args : Args := ⟨.minimal,.fulu,0x20038,0x30000,0x40000,0x60000⟩
  let mem : Mem := mkCodeMem base (imageBytes true)
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.key)).set .rsi (addr args.credentials)).set .rdx (addr args.amount)).set .rcx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes true).size, fetchAt (imageBytes true) (instrAt true) base, bytesLoaded (imageBytes true) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  have hload : bytesLoaded (imageBytes true) base mem := by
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
      · change ¬((p - 0x1000#64).toNat < (imageBytes true).size)
        rw [bodySize,show lengthOf true = 158 by decide]; bv_omega
      · change ¬(Within 0x20038 48 p ∨ Within 0x30000 32 p ∨ Within 0x40000 8 p)
        unfold Within
        omega
      · change ¬(Within 0x60000 128 p); unfold Within; omega
    · intro p hp
      change (Within 0x60000 128 p) at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes true).size)
      rw [bodySize,show lengthOf true = 158 by decide]; bv_omega

end Lantern.Proofs.X86_64.lantern_get_validator_from_deposit

namespace Lantern.X86_64.lantern_get_validator_from_deposit

abbrev machine := Lantern.Proofs.X86_64.lantern_get_validator_from_deposit.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_get_validator_from_deposit.stepBound

theorem equal : Lantern.Reference.GetValidatorFromDeposit.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_validator_from_deposit.equal

theorem publicTrace : Lantern.Reference.GetValidatorFromDeposit.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_validator_from_deposit.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetValidatorFromDeposit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_validator_from_deposit.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_get_validator_from_deposit.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_get_validator_from_deposit.controlTrace

end Lantern.X86_64.lantern_get_validator_from_deposit
