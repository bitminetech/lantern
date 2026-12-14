import LanternReference.SeenAddRoot
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternModels.X86_64.lantern_seen_add_rootImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.SeenAddRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenAddRoot Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


abbrev imageBytes := lantern_seen_add_root.bytes0


abbrev stepBound (_ : Memory) (_ : Args) : Nat := 42

set_option maxRecDepth 12000

private def i0 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi,disp := 104}), 4⟩
private def i4 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,disp := 96}), 4⟩
private def i8 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
private def i11 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩
private def i14 : Instr := ⟨.shift .shl .q (.reg .rdx) (.imm8 7), 4⟩
private def i18 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩
private def i21 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := 0}), 3⟩
private def i24 : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 0}) (.reg .rdx), 3⟩
private def i27 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := 8}), 4⟩
private def i31 : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 8}) (.reg .rdx), 4⟩
private def i35 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := 16}), 4⟩
private def i39 : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 16}) (.reg .rdx), 4⟩
private def i43 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := 24}), 4⟩
private def i47 : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 24}) (.reg .rdx), 4⟩
private def i51 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := 32}), 4⟩
private def i55 : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 32}) (.reg .rdx), 4⟩
private def i59 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := 40}), 4⟩
private def i63 : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 40}) (.reg .rdx), 4⟩
private def i67 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := 48}), 4⟩
private def i71 : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 48}) (.reg .rdx), 4⟩
private def i75 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := 56}), 4⟩
private def i79 : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 56}) (.reg .rdx), 4⟩
private def i83 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := 64}), 4⟩
private def i87 : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 64}) (.reg .rdx), 4⟩
private def i91 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := 72}), 4⟩
private def i95 : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 72}) (.reg .rdx), 4⟩
private def i99 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := 80}), 4⟩
private def i103 : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 80}) (.reg .rdx), 4⟩
private def i107 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := 88}), 4⟩
private def i111 : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 88}) (.reg .rdx), 4⟩
private def i115 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := 96}), 4⟩
private def i119 : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 96}) (.reg .rdx), 4⟩
private def i123 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := 104}), 4⟩
private def i127 : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 104}) (.reg .rdx), 4⟩
private def i131 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := 112}), 4⟩
private def i135 : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 112}) (.reg .rdx), 4⟩
private def i139 : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := 120}), 4⟩
private def i143 : Instr := ⟨.mov .q (.mem {base := some .rax,disp := 120}) (.reg .rdx), 4⟩
private def i147 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩
private def i151 : Instr := ⟨.mov .q (.mem {base := some .rdi,disp := 104}) (.reg .rcx), 4⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x48, 0x8b, 0x4f, 0x68]),
    (4, i4, [0x48, 0x8b, 0x47, 0x60]),
    (8, i8, [0x48, 0x1, 0xf8]),
    (11, i11, [0x48, 0x89, 0xca]),
    (14, i14, [0x48, 0xc1, 0xe2, 0x7]),
    (18, i18, [0x48, 0x1, 0xd0]),
    (21, i21, [0x48, 0x8b, 0x16]),
    (24, i24, [0x48, 0x89, 0x10]),
    (27, i27, [0x48, 0x8b, 0x56, 0x8]),
    (31, i31, [0x48, 0x89, 0x50, 0x8]),
    (35, i35, [0x48, 0x8b, 0x56, 0x10]),
    (39, i39, [0x48, 0x89, 0x50, 0x10]),
    (43, i43, [0x48, 0x8b, 0x56, 0x18]),
    (47, i47, [0x48, 0x89, 0x50, 0x18]),
    (51, i51, [0x48, 0x8b, 0x56, 0x20]),
    (55, i55, [0x48, 0x89, 0x50, 0x20]),
    (59, i59, [0x48, 0x8b, 0x56, 0x28]),
    (63, i63, [0x48, 0x89, 0x50, 0x28]),
    (67, i67, [0x48, 0x8b, 0x56, 0x30]),
    (71, i71, [0x48, 0x89, 0x50, 0x30]),
    (75, i75, [0x48, 0x8b, 0x56, 0x38]),
    (79, i79, [0x48, 0x89, 0x50, 0x38]),
    (83, i83, [0x48, 0x8b, 0x56, 0x40]),
    (87, i87, [0x48, 0x89, 0x50, 0x40]),
    (91, i91, [0x48, 0x8b, 0x56, 0x48]),
    (95, i95, [0x48, 0x89, 0x50, 0x48]),
    (99, i99, [0x48, 0x8b, 0x56, 0x50]),
    (103, i103, [0x48, 0x89, 0x50, 0x50]),
    (107, i107, [0x48, 0x8b, 0x56, 0x58]),
    (111, i111, [0x48, 0x89, 0x50, 0x58]),
    (115, i115, [0x48, 0x8b, 0x56, 0x60]),
    (119, i119, [0x48, 0x89, 0x50, 0x60]),
    (123, i123, [0x48, 0x8b, 0x56, 0x68]),
    (127, i127, [0x48, 0x89, 0x50, 0x68]),
    (131, i131, [0x48, 0x8b, 0x56, 0x70]),
    (135, i135, [0x48, 0x89, 0x50, 0x70]),
    (139, i139, [0x48, 0x8b, 0x56, 0x78]),
    (143, i143, [0x48, 0x89, 0x50, 0x78]),
    (147, i147, [0x48, 0x83, 0xc1, 0x1]),
    (151, i151, [0x48, 0x89, 0x4f, 0x68]),
    (155, zeroStatus, [0x31, 0xc0]),
    (157, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 158 := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes) (instrAt) e.base
  loaded : e.loaded = bytesLoaded (imageBytes) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .r8 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .r8 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd hi => (regs g hg hc hd hi).trans (h.regs g hg hc hd hi),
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

private theorem codeRetAddr (e : Env) (h : Image e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e) (hl : bytesLoaded (imageBytes) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt) off = some i)
    (fits : off + i.len ≤ (imageBytes).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes) (instrAt) e.base s off i hl pc hi fits (by have := bodySize; omega)

private theorem i14Step {s1 : Cpu} (hs1_live : s1.ms = none) :
    X86.step (i14) s1 =
      { s1 with
        regs := s1.regs.set .rdx (s1.regs.get .rdx <<< Flags.shiftCount .q (7#8)),
        flags := Flags.shiftFlags .shl .q (s1.getReg .q .rdx)
          (s1.regs.get .rdx <<< Flags.shiftCount .q (7#8))
          (Flags.shiftCount .q (7#8))
          (s1.oracle.bits s1.oracle.cursor)
          (s1.oracle.bits (s1.oracle.cursor + 1))
          (s1.oracle.bits (s1.oracle.cursor + 2)) s1.flags,
        oracle := { s1.oracle with cursor := s1.oracle.cursor + 3 },
        rip := s1.rip + 4#64 } := by
    have hs := step_shift_reg_nonzero (len := 4) .shl .q .rdx
      (7#8) hs1_live (by decide)
    have eq : i14 = ⟨.shift .shl .q (.reg .rdx) (.imm8 (7#8)), 4⟩ := by rfl
    rw [eq,hs]
    have hgr : s1.getReg .q .rdx = s1.regs.get .rdx := by simp [Cpu.getReg]
    simp only [Value.writeView_q, trunc_q, hgr]

def trace (e : Env) : List (Val × Instr) := (program).map fun x => (e.base + addr x.1, x.2.1)

def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨false, addr (a.seen+104), 8⟩,
    ⟨false, addr (a.seen+96), 8⟩,
    ⟨false, addr (a.row+0), 8⟩, ⟨true, addr (dst a+0), 8⟩,
    ⟨false, addr (a.row+8), 8⟩, ⟨true, addr (dst a+8), 8⟩,
    ⟨false, addr (a.row+16), 8⟩, ⟨true, addr (dst a+16), 8⟩,
    ⟨false, addr (a.row+24), 8⟩, ⟨true, addr (dst a+24), 8⟩,
    ⟨false, addr (a.row+32), 8⟩, ⟨true, addr (dst a+32), 8⟩,
    ⟨false, addr (a.row+40), 8⟩, ⟨true, addr (dst a+40), 8⟩,
    ⟨false, addr (a.row+48), 8⟩, ⟨true, addr (dst a+48), 8⟩,
    ⟨false, addr (a.row+56), 8⟩, ⟨true, addr (dst a+56), 8⟩,
    ⟨false, addr (a.row+64), 8⟩, ⟨true, addr (dst a+64), 8⟩,
    ⟨false, addr (a.row+72), 8⟩, ⟨true, addr (dst a+72), 8⟩,
    ⟨false, addr (a.row+80), 8⟩, ⟨true, addr (dst a+80), 8⟩,
    ⟨false, addr (a.row+88), 8⟩, ⟨true, addr (dst a+88), 8⟩,
    ⟨false, addr (a.row+96), 8⟩, ⟨true, addr (dst a+96), 8⟩,
    ⟨false, addr (a.row+104), 8⟩, ⟨true, addr (dst a+104), 8⟩,
    ⟨false, addr (a.row+112), 8⟩, ⟨true, addr (dst a+112), 8⟩,
    ⟨false, addr (a.row+120), 8⟩, ⟨true, addr (dst a+120), 8⟩,
    ⟨true,addr (countPtr a),8⟩,
    ⟨false,e.cpu.regs.get .rsp,8⟩]

abbrev Log := List (Val × Instr)

private def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ (f.regs.get .rax).toNat = Status.OK ∧
    machine.returned e f ∧ (spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬spec.writable m a q → f.mem.read q = m q)) ∧ accessList (observe s (tr.map Prod.snd)) = acc ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp)

private theorem At.sp {e : Env} {s : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) :
    s.regs.get .rsp = e.cpu.regs.get .rsp := h.regs _ (by decide) (by decide) (by decide) (by decide)


private theorem loaded {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    {mem : Mem} (unchanged : ∀ p, ¬Writable a p → mem.read p = m p) :
    bytesLoaded imageBytes e.base mem := by
  have hcode : bytesLoaded imageBytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  refine ⟨hcode.1,fun j => ⟨(hcode.2 j).1,?_⟩⟩
  have inCode : code e (e.base + addr j.val) := by
    unfold code
    rw [ha.1.size,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have : j.val < imageBytes.size := j.isLt; have := bodySize; omega)]
    exact j.isLt
  rw [unchanged _ (fun hw => ha.2.dataApart _ hw inCode),← ha.2.memory]
  exact (hcode.2 j).2

private theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} {mem : Mem} (h : At e s i mem) (bytes : bytesLoaded imageBytes e.base s.mem)
    {op : Instr} (found : instrAt i = some op)
    (fits : i + op.len ≤ 158) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    {rest : Log} {remaining : List DataAccess}
    (tail : Runs e m a t rest remaining) :
    Runs e m a s ((e.base+addr i,op)::rest) (items ++ remaining) := by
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


private theorem done {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (i : Nat) (op : instrAt i = some returnInstr) (bound : i+1 ≤ 158)
    (s : Cpu) {mem : Mem} (p : At e s i mem) (zero : s.regs.get .rax = 0)
    (ok : result m a Status.OK mem.read ∧ (∀ q, ¬Writable a q → mem.read q = m q)) :
    Runs e m a s [(e.base + addr i,returnInstr)] [⟨false,e.cpu.regs.get .rsp,8⟩] := by
  have returnWord : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p.memory,p.sp]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    rw [ok.2 _ (fun hw => (ha.2.stackApart _ (codeRetAddr e ha.1 j hj)).2.2 hw),ha.2.memory]
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := returnWord.symm ▸ ha.2.returnCanonical
  let f := step returnInstr s
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s p.live can
  have preserved : Returned e f := by
    refine ⟨pcf.trans returnWord,spf.trans (congrArg (· + 8) p.sp),?_,dff.trans p.direction⟩
    intro g hg
    simp [sysvCalleeSaved] at hg
    have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdx ∧ g ≠ .r8 := by
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (gf g hr.1).trans (p.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2)
  have post : (f.regs.get .rax).toNat = Status.OK :=
    congrArg BitVec.toNat ((gf .rax (by decide)).trans zero)
  refine ⟨f,?_,rfl,post,⟨preserved,(returnFP p.live can).trans p.fp⟩,?_,?_,rfl,?_⟩
  · rw [← p.pc]
    exact .step p.live (encodedFetch ha.1 (p.memory.symm ▸ loaded ha ok.2) p.pc op
      (by rw [bodySize]; exact bound)) (.nil _)
  · rw [post,show f.mem = mem from mf.trans p.memory]
    exact ok
  · rw [← p.sp]; rfl
  · intro x hx
    change x ∈ [(s,returnInstr)] at hx
    rw [List.mem_singleton.mp hx]
    exact p.sp

private theorem zeroed {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step zeroStatus s) :
    At e b (i+2) mem ∧ b.regs.get .rax = 0 := by
  obtain ⟨l,m,pc,df,v,g⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s h.live
  rw [hb]
  exact ⟨h.same (len := 2) l pc m (fun x hx _ _ _ => g x hx) df (zeroFP h.live),v⟩

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + 104))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i0, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem i4Step {s : Cpu} (h : s.ms = none) :
    X86.step i4 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + 96))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i4, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem i8Step {s : Cpu} (h : s.ms = none) :
    X86.step i8 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .rdi) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .rdi)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i8,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i18Step {s : Cpu} (h : s.ms = none) :
    X86.step i18 s = ((s.setFlags (Flags.add .q (s.regs.get .rax) (s.regs.get .rdx) s.flags)).setReg .q .rax (s.regs.get .rax + s.regs.get .rdx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i18,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i147Step {s : Cpu} (h : s.ms = none) :
    X86.step i147 s = ((s.setFlags (Flags.add .q (s.regs.get .rcx) 1 s.flags)).setReg .q .rcx (s.regs.get .rcx + 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i147,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i151Step {s : Cpu} (h : s.ms = none) :
    X86.step i151 s =
      (s.writeMem .q (s.regs.get .rdi + 104) (s.regs.get .rcx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i151, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]


private theorem i11Step {s : Cpu} (h : s.ms = none) :
    X86.step i11 s = (s.setReg .q .rdx (s.regs.get .rcx)).setRip (s.rip+3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step,i11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,getReg_q]


private def readWord (d len : Nat) : Instr :=
  ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi,disp := addr d}),len⟩

private def writeWord (d len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rax,disp := addr d}) (.reg .rdx),len⟩

private theorem readStep {s : Cpu} (h : s.ms = none) (d len : Nat) :
    step (readWord d len) s = (s.setReg .q .rdx
      (s.mem.readSize .q (s.regs.get .rsi + addr d))).setRip (s.rip + addr len) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,readWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset]
  <;> rfl

private theorem writeStep {s : Cpu} (h : s.ms = none) (d len : Nat) :
    step (writeWord d len) s = (s.writeMem .q (s.regs.get .rax + addr d)
      (s.regs.get .rdx)).setRip (s.rip + addr len) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,writeWord,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Ea.addr,Ea.offset,getReg_q]
  <;> rfl

private structure Ready (e : Env) (m : Memory) (a : Args) (n i : Nat) (s : Cpu) : Prop where
  cpu : At e s i s.mem
  dest : s.regs.get .rax = addr (dst a)
  count : s.regs.get .rcx = addr a.count
  copied : Copied m a n s.mem.read

private theorem wordStep {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    (n i len : Nat) (hn : n < 16) (fits : i+len+len ≤ 158)
    (getR : instrAt i = some (readWord (n*8) len))
    (getW : instrAt (i+len) = some (writeWord (n*8) len))
    {s : Cpu} (h : Ready e m a n i s) (tr : Log) (acc : List DataAccess)
    (next : ∀ u, Ready e m a (n+1) (i+len+len) u → Runs e m a u tr acc) :
    Runs e m a s ((e.base+addr i,readWord (n*8) len)::(e.base+addr (i+len),writeWord (n*8) len)::tr)
      (⟨false,addr (a.row+n*8),8⟩::⟨true,addr (dst a+n*8),8⟩::acc) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step (readWord (n*8) len) s := ⟨_,rfl⟩
  obtain ⟨u,hu⟩ : ∃ u, u = step (writeWord (n*8) len) b := ⟨_,rfl⟩
  have B : At e b (i+len) s.mem := by
    rw [hb,readStep h.cpu.live]
    refine h.cpu.same (len := len) h.cpu.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (hd rfl).elim
  have src : s.regs.get .rsi + addr (n*8) = addr (a.row+n*8) := by
    have row : e.cpu.regs.get .rsi = addr a.row := ha.2.argValues 1 (by simp [argsList])
    rw [h.cpu.regs _ (by decide) (by decide) (by decide) (by decide),row,← BitVec.ofNat_add]
  have dstAddr : b.regs.get .rax + addr (n*8) = addr (dst a+n*8) := by
    rw [hb,readStep h.cpu.live]
    change s.regs.get .rax + _ = _
    rw [h.dest,← BitVec.ofNat_add]
  have limit : n*8+8 ≤ 128 := by omega
  let val := addr (u64At m (a.row+n*8))
  have read : b.regs.get .rdx = val := by
    rw [hb,readStep h.cpu.live,Cpu.setRip_regs,setReg_q_same,src]
    have fit : Fits (a.row+n*8) 8 := by
      have := he.rowFit
      unfold Fits at this ⊢
      omega
    rw [readSize_q_eq_ofNat_u64At _ s.mem.read _ (fun _ => rfl) fit,h.copied.read he limit]
  have post : u.mem = s.mem.writeSize .q (addr (dst a+n*8)) val := by
    rw [hu,writeStep B.live]
    change b.mem.writeSize .q _ _ = _
    rw [B.memory,dstAddr,read]
  have last : Ready e m a (n+1) (i+len+len) u := by
    constructor
    · rw [hu,writeStep B.live]
      refine ⟨B.live,?_,rfl,B.regs,B.direction,B.fp⟩
      change b.rip + addr len = _
      rw [B.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · rw [hu,writeStep B.live,hb,readStep h.cpu.live]
      exact h.dest
    · rw [hu,writeStep B.live,hb,readStep h.cpu.live]
      exact h.count
    · rw [post]
      apply h.copied.next he hn
      · exact ⟨SeenSize.u64At_lt _ _,(readLE_write8 s.mem _ val (he.wordFits limit)).trans
          (Nat.mod_eq_of_lt (SeenSize.u64At_lt m _))⟩
      · exact writeSize_q_unchanged s.mem _ val (he.wordFits limit)
  have bytes := loaded ha h.copied.frame
  refine prepend ha h.cpu bytes getR (show i+len ≤ 158 by omega) hb rfl rfl rfl
    (items := [⟨false,addr (a.row+n*8),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,readWord,Ea.addr,Ea.offset,src]
  refine prepend ha B (B.memory.symm ▸ bytes) getW fits hu rfl rfl rfl
    (items := [⟨true,addr (dst a+n*8),8⟩]) ?_ (next u last)
  simp [accessOf,dataAccesses,operandAccess,writeWord,Ea.addr,Ea.offset,dstAddr]


private theorem finish {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : admitted e m a)
    {s : Cpu} (h : Ready e m a 16 147 s) :
    Runs e m a s [(e.base+147,i147),(e.base+151,i151),(e.base+155,zeroStatus),(e.base+157,returnInstr)]
      [⟨true,addr (countPtr a),8⟩,⟨false,e.cpu.regs.get .rsp,8⟩] := by
  obtain ⟨b,hb⟩ : ∃ b, b = step i147 s := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = step i151 b := ⟨_,rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, d = step zeroStatus c := ⟨_,rfl⟩
  let val := addr (a.count+1)
  let post := s.mem.writeSize .q (addr (countPtr a)) val
  have B : At e b 151 s.mem := by
    rw [hb,i147Step h.cpu.live]
    refine h.cpu.same (len := 4) h.cpu.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (hc rfl).elim
  have out : b.regs.get .rdi + 104 = addr (countPtr a) := by
    have seen : e.cpu.regs.get .rdi = addr a.seen := ha.2.argValues 0 (by simp [argsList])
    rw [B.regs _ (by decide) (by decide) (by decide) (by decide),seen]
    exact (BitVec.ofNat_add ..).symm
  have value : b.regs.get .rcx = val := by
    rw [hb,i147Step h.cpu.live]
    change s.regs.get .rcx + 1 = _
    rw [h.count]
    exact (BitVec.ofNat_add ..).symm
  have C : At e c 155 post := by
    rw [hc,i151Step B.live]
    refine ⟨B.live,?_,?_,B.regs,B.direction,B.fp⟩
    · change b.rip + addr 4 = _
      rw [B.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    · change b.mem.writeSize .q _ _ = _
      rw [B.memory,out,value]
  have ok := h.copied.finish (m'' := post.read) he
    ⟨he.bound,(readLE_write8 s.mem _ val he.countFits).trans (Nat.mod_eq_of_lt he.bound)⟩
    (writeSize_q_unchanged s.mem _ val he.countFits)
  obtain ⟨D,zero⟩ := zeroed C hd
  have bytes := loaded ha h.copied.frame
  refine prepend ha h.cpu bytes (op := i147) rfl (by decide) hb rfl rfl rfl (items := []) rfl ?_
  refine prepend ha B (B.memory.symm ▸ bytes) (op := i151) rfl (by decide) hc rfl rfl rfl
    (items := [⟨true,addr (countPtr a),8⟩]) ?_ ?_
  · simp [accessOf,dataAccesses,operandAccess,i151,Ea.addr,Ea.offset];exact out
  exact prepend ha C (C.memory.symm ▸ loaded ha ok.2) (op := zeroStatus) rfl (by decide) hd
    rfl rfl rfl (items := []) rfl (done ha 157 rfl (by decide) d D zero ok)

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    ∃ f, Run e.fetch e.cpu (trace e) f ∧ closes 0 (trace e) = true ∧
      (f.regs.get .rax).toNat = Status.OK ∧ (machine).returned e f ∧
      spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬spec.writable m a q → f.mem.read q = m q) ∧
      accessList (observe e.cpu ((trace e).map Prod.snd)) = accesses e a ∧
      calls e (observe e.cpu ((trace e).map Prod.snd)) = [] ∧
      (∀ s ∈ observe e.cpu ((trace e).map Prod.snd), s.1.regs.get .rsp = e.cpu.regs.get .rsp) := by
  have hi := ha.1
  have hadm := ha.2
  have init : At e e.cpu 0 e.cpu.mem :=
    ⟨hadm.live, by rw [← hi.offset]; exact hadm.pc, rfl, fun _ _ _ _ _ => rfl, hadm.direction, rfl⟩
  have hcode : bytesLoaded (imageBytes) e.base e.cpu.mem := hi.loaded ▸ hadm.loaded
  have viewArg : e.cpu.regs.get .rdi = addr a.seen := hadm.argValues 0 (by simp [argsList])
  have outArg : e.cpu.regs.get .rsi = addr a.row := hadm.argValues 1 (by simp [argsList])
  let s0 := e.cpu
  have p0 : At e s0 0 e.cpu.mem := init
  obtain ⟨s1,h1⟩ : ∃ y, y = step i0 s0 := ⟨_,rfl⟩
  have step1 := i0Step p0.live
  have p1 : At e s1 4 e.cpu.mem := by
    rw [h1,step1]
    refine p0.same (len := 4) p0.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have in0 : s0.regs.get .rdi + 104 = addr (a.seen+104) := by
    rw [p0.regs _ (by decide) (by decide) (by decide) (by decide),viewArg]
    exact (BitVec.ofNat_add ..).symm
  have v1 : s1.regs.get .rcx = addr a.count := by
    have actual : u64At m (a.seen+104) = a.count := he.countEq
    rw [h1,step1,Cpu.setRip_regs,setReg_q_same,p0.memory,in0,
      readSize_q_eq_ofNat_u64At _ _ _ hadm.memory (show Fits (a.seen+104) 8 by
        have := he.nodeFits;unfold Fits at this ⊢;omega),actual]
  obtain ⟨s2,h2⟩ : ∃ y, y = step i4 s1 := ⟨_,rfl⟩
  have step2 := i4Step p1.live
  have p2 : At e s2 8 e.cpu.mem := by
    rw [h2,step2]
    refine p1.same (len := 4) p1.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have in1 : s1.regs.get .rdi + 96 = addr (a.seen+96) := by
    rw [p1.regs _ (by decide) (by decide) (by decide) (by decide),viewArg]
    exact (BitVec.ofNat_add ..).symm
  have v2 : s2.regs.get .rax = addr a.roots := by
    have actual : u64At m (a.seen+96) = a.roots := he.rootsEq
    rw [h2,step2,Cpu.setRip_regs,setReg_q_same,p1.memory,in1,
      readSize_q_eq_ofNat_u64At _ _ _ hadm.memory (show Fits (a.seen+96) 8 by
        have := he.nodeFits;unfold Fits at this ⊢;omega),actual]
  obtain ⟨s3,h3⟩ : ∃ y, y = step i8 s2 := ⟨_,rfl⟩
  have step3 := i8Step p2.live
  have p3 : At e s3 11 e.cpu.mem := by
    rw [h3,step3]
    refine p2.same (len := 3) p2.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  obtain ⟨s4,h4⟩ : ∃ y, y = step i11 s3 := ⟨_,rfl⟩
  have step4 := i11Step p3.live
  have p4 : At e s4 14 e.cpu.mem := by
    rw [h4,step4]
    refine p3.same (len := 3) p3.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  obtain ⟨s5,h5⟩ : ∃ y, y = step i14 s4 := ⟨_,rfl⟩
  have step5 := i14Step p4.live
  have p5 : At e s5 18 e.cpu.mem := by
    rw [h5,step5]
    refine p4.same (len := 4) p4.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  obtain ⟨s6,h6⟩ : ∃ y, y = step i18 s5 := ⟨_,rfl⟩
  have step6 := i18Step p5.live
  have p6 : At e s6 21 e.cpu.mem := by
    rw [h6,step6]
    refine p5.same (len := 3) p5.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim

  have v3 : s3.regs.get .rax = addr a.seen + addr a.roots := by
    rw [h3,step3]
    change s2.regs.get .rax + s2.regs.get .rdi = _
    rw [v2,p2.regs _ (by decide) (by decide) (by decide) (by decide),viewArg,BitVec.add_comm]
  have v4 : s4.regs.get .rdx = addr a.count := by
    rw [h4,step4,h3,step3,h2,step2]
    exact v1
  have v5 : s5.regs.get .rdx = addr a.count <<< 7 := by
    rw [h5,step5]
    change s4.regs.get .rdx <<< 7 = _
    rw [v4]
  have v6 : s6.regs.get .rax = addr (dst a) := by
    rw [h6,step6]
    have base : s5.regs.get .rax = addr a.seen + addr a.roots := by
      rw [h5,step5,h4,step4]
      exact v3
    change s5.regs.get .rax + s5.regs.get .rdx = _
    rw [base,v5,dst_eq]
  have start : Ready e m a 0 21 s6 := by
    refine ⟨?_,v6,?_,initial a ?_⟩
    · exact ⟨p6.live,p6.pc,rfl,p6.regs,p6.direction,p6.fp⟩
    · rw [h6,step6,h5,step5,h4,step4,h3,step3,h2,step2]
      exact v1
    · rw [p6.memory];exact hadm.memory
  have run : Runs e m a e.cpu (trace e) (accesses e a) := by
    refine prepend ha p0 (p0.memory.symm ▸ hcode) (op := i0) rfl (by decide) h1 rfl rfl rfl
      (items := [⟨false, addr (a.seen+104), 8⟩]) ?_ ?_
    · simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset];exact in0
    refine prepend ha p1 (p1.memory.symm ▸ hcode) (op := i4) rfl (by decide) h2 rfl rfl rfl
      (items := [⟨false, addr (a.seen+96), 8⟩]) ?_ ?_
    · simp [accessOf,dataAccesses,operandAccess,i4,Ea.addr,Ea.offset];exact in1
    refine prepend ha p2 (p2.memory.symm ▸ hcode) (op := i8) rfl (by decide) h3 rfl rfl rfl
      (items := []) rfl ?_
    refine prepend ha p3 (p3.memory.symm ▸ hcode) (op := i11) rfl (by decide) h4 rfl rfl rfl
      (items := []) rfl ?_
    refine prepend ha p4 (p4.memory.symm ▸ hcode) (op := i14) rfl (by decide) h5 rfl rfl rfl
      (items := []) rfl ?_
    refine prepend ha p5 (p5.memory.symm ▸ hcode) (op := i18) rfl (by decide) h6 rfl rfl rfl
      (items := []) rfl ?_
    refine wordStep he ha 0 21 3 (by decide) (by decide) rfl rfl start _ _ ?_
    intro u1 H1
    refine wordStep he ha 1 27 4 (by decide) (by decide) rfl rfl H1 _ _ ?_
    intro u2 H2
    refine wordStep he ha 2 35 4 (by decide) (by decide) rfl rfl H2 _ _ ?_
    intro u3 H3
    refine wordStep he ha 3 43 4 (by decide) (by decide) rfl rfl H3 _ _ ?_
    intro u4 H4
    refine wordStep he ha 4 51 4 (by decide) (by decide) rfl rfl H4 _ _ ?_
    intro u5 H5
    refine wordStep he ha 5 59 4 (by decide) (by decide) rfl rfl H5 _ _ ?_
    intro u6 H6
    refine wordStep he ha 6 67 4 (by decide) (by decide) rfl rfl H6 _ _ ?_
    intro u7 H7
    refine wordStep he ha 7 75 4 (by decide) (by decide) rfl rfl H7 _ _ ?_
    intro u8 H8
    refine wordStep he ha 8 83 4 (by decide) (by decide) rfl rfl H8 _ _ ?_
    intro u9 H9
    refine wordStep he ha 9 91 4 (by decide) (by decide) rfl rfl H9 _ _ ?_
    intro u10 H10
    refine wordStep he ha 10 99 4 (by decide) (by decide) rfl rfl H10 _ _ ?_
    intro u11 H11
    refine wordStep he ha 11 107 4 (by decide) (by decide) rfl rfl H11 _ _ ?_
    intro u12 H12
    refine wordStep he ha 12 115 4 (by decide) (by decide) rfl rfl H12 _ _ ?_
    intro u13 H13
    refine wordStep he ha 13 123 4 (by decide) (by decide) rfl rfl H13 _ _ ?_
    intro u14 H14
    refine wordStep he ha 14 131 4 (by decide) (by decide) rfl rfl H14 _ _ ?_
    intro u15 H15
    refine wordStep he ha 15 139 4 (by decide) (by decide) rfl rfl H15 _ _ ?_
    intro u16 H16
    exact finish he ha H16
  obtain ⟨f,walk,closed,status,abi,⟨res,frame⟩,obs⟩ := run
  exact ⟨f,walk,closed,status,abi,res,frame,obs⟩


private theorem accessInside {p n off : Nat} {w : Bool} {q : Val}
    (fit : Fits p n) (limit : off+8 ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) 8).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hj' : j < 8 := List.mem_range.mp hj
  have hjn : off+j < n := by omega
  simpa only [← BitVec.ofNat_add,Nat.add_assoc] using within_of_add fit hjn

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then spec.writable m a q else spec.readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  simp only [accesses, List.mem_cons, List.not_mem_nil, or_false] at hraw
  have header : Fits (a.seen+96) 16 := by
    have := he.nodeFits
    unfold Fits at *
    omega
  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite]
    exact Or.inl (accessInside (off := 8) (w := false) header (by decide) hp)
  · rw [← hwrite]
    exact Or.inl (accessInside (off := 0) (w := false) header (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 0) (w := false) he.rowFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 0) (w := true) he.outFits (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 8) (w := false) he.rowFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 8) (w := true) he.outFits (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 16) (w := false) he.rowFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 16) (w := true) he.outFits (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 24) (w := false) he.rowFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 24) (w := true) he.outFits (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 32) (w := false) he.rowFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 32) (w := true) he.outFits (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 40) (w := false) he.rowFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 40) (w := true) he.outFits (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 48) (w := false) he.rowFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 48) (w := true) he.outFits (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 56) (w := false) he.rowFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 56) (w := true) he.outFits (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 64) (w := false) he.rowFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 64) (w := true) he.outFits (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 72) (w := false) he.rowFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 72) (w := true) he.outFits (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 80) (w := false) he.rowFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 80) (w := true) he.outFits (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 88) (w := false) he.rowFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 88) (w := true) he.outFits (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 96) (w := false) he.rowFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 96) (w := true) he.outFits (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 104) (w := false) he.rowFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 104) (w := true) he.outFits (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 112) (w := false) he.rowFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 112) (w := true) he.outFits (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 120) (w := false) he.rowFit (by decide) hp)
  · rw [← hwrite]
    exact Or.inr (accessInside (off := 120) (w := true) he.outFits (by decide) hp)
  · rw [← hwrite]
    exact Or.inl (accessInside (off := 0) (w := true) he.countFits (by decide) hp)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr e him j (List.mem_range.mp hj)
    simp [hstack] at outside

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn

theorem equal : spec.Equal .x86_64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨f, hr, hcl, hs, habi, hres, hframe, hacc, hc, hsp⟩ := execution e m a he ha
  refine ⟨⟨f, project e f (trace e), ⟨trace e, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  refine ⟨{ result := hres
            writes := fun q hq => Or.inl (dataAllowed ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha.1 he hacc false q hq)
            unchanged := fun q hq _ _ => hframe q hq
            rollback := fun h _ _ => (h hs).elim
            noFailedEffects := fun hn => (hn hs).elim
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp
            effects := rfl
            stack := by change stackUse e _ ≤ 8; rw [stackExact hsp (by simp [trace, program, observe])]
                        exact Nat.le_refl _
            steps := Nat.le_refl _ }, habi⟩

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl

theorem publicTrace : spec.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, _, _, hacc₁, hc₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, _, _, hacc₂, hc₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have accessesEq : accesses e₁ a = accesses e₂ a := by
    simp only [accesses, hpub.2.2.2.2.2.1]
  have heq := hacc₁.trans (accessesEq.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl, rfl⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.SeenAddRoot.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  simp only [trace, hpub.1]

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.mainnet, 0x20038, 0x30000, 248, 120, 0⟩
  let mem : Mem := ((mkCodeMem base imageBytes).writeSize .q (addr (args.seen+96)) 120).writeSize .q (addr (args.seen+56)) 248
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.seen)).set .rsi (addr args.row)).set .rsp 0x10008 }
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
      rcases hi with rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases h with rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; bv_omega
      · change ¬(Within (0x20038+96) 16 p ∨ Within 0x30000 128 p); unfold Within; omega
      · change ¬(Within (0x20038+104) 8 p ∨ Within (0x20038+120) 128 p); unfold Within; omega
    · intro p hp
      change (Within (0x20038+104) 8 p ∨ Within (0x20038+120) 128 p) at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.SeenAddRoot
