import LanternReference.NodePeerRoom
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternModels.X86_64.lantern_node_peer_roomImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodePeerRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodePeerRoom Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000


abbrev imageBytes := lantern_node_peer_room.bytes0


abbrev stepBound (_ : Memory) (_ : Args) : Nat := 18

set_option maxRecDepth 12000

private def i0 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 136 }), 7⟩
private def i7 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := 120 }), 4⟩
private def i11 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩
private def i14 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i16 : Instr := ⟨.mov .d (.reg .r8) (.imm 240), 6⟩
private def i22 : Instr := ⟨.muldiv .div .q (.reg .r8), 3⟩
private def i25 : Instr := ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
private def i28 : Instr := ⟨.shift .shr .q (.reg .r8) (.imm8 3), 4⟩
private def i32 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩
private def i35 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .r8), 3⟩
private def i38 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := 128 }), 7⟩
private def i45 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 432 }), 7⟩
private def i52 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .r8), 3⟩
private def i55 : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 0 }) (.reg .rax), 3⟩
private def i58 : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 8 }) (.reg .rdx), 4⟩
private def i62 : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 16 }) (.reg .rcx), 4⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, i0, [0x48, 0x8b, 0x87, 0x88, 0x0, 0x0, 0x0]),
   (7, i7, [0x48, 0x8b, 0x4f, 0x78]),
   (11, i11, [0x48, 0x29, 0xc8]),
   (14, i14, [0x31, 0xd2]),
   (16, i16, [0x41, 0xb8, 0xf0, 0x0, 0x0, 0x0]),
   (22, i22, [0x49, 0xf7, 0xf0]),
   (25, i25, [0x49, 0x89, 0xc0]),
   (28, i28, [0x49, 0xc1, 0xe8, 0x3]),
   (32, i32, [0x48, 0x89, 0xc2]),
   (35, i35, [0x4c, 0x29, 0xc2]),
   (38, i38, [0x48, 0x8b, 0x8f, 0x80, 0x0, 0x0, 0x0]),
   (45, i45, [0x4c, 0x8b, 0x87, 0xb0, 0x1, 0x0, 0x0]),
   (52, i52, [0x4c, 0x1, 0xc1]),
   (55, i55, [0x48, 0x89, 0x6]),
   (58, i58, [0x48, 0x89, 0x56, 0x8]),
   (62, i62, [0x48, 0x89, 0x4e, 0x10]),
   (66, zeroStatus, [0x31, 0xc0]),
   (68, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 69 := by decide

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

private theorem i0Step {s : Cpu} (h : s.ms = none) :
    X86.step i0 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + 136))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i0, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem i7Step {s : Cpu} (h : s.ms = none) :
    X86.step i7 s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + 120))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i7, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem i38Step {s : Cpu} (h : s.ms = none) :
    X86.step i38 s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + 128))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i38, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem i45Step {s : Cpu} (h : s.ms = none) :
    X86.step i45 s =
      (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + 432))).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i45, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem i55Step {s : Cpu} (h : s.ms = none) :
    X86.step i55 s =
      (s.writeMem .q (s.regs.get .rsi + 0) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i55, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

private theorem i58Step {s : Cpu} (h : s.ms = none) :
    X86.step i58 s =
      (s.writeMem .q (s.regs.get .rsi + 8) (s.regs.get .rdx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i58, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

private theorem i62Step {s : Cpu} (h : s.ms = none) :
    X86.step i62 s =
      (s.writeMem .q (s.regs.get .rsi + 16) (s.regs.get .rcx)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, i62, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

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

def trace (e : Env) : List (Val × Instr) := (program).map fun x => (e.base + addr x.1, x.2.1)

def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨false, addr (a.view+136), 8⟩, ⟨false, addr (a.view+120), 8⟩,
   ⟨false, addr (a.view+128), 8⟩, ⟨false, addr (a.view+432), 8⟩,
   ⟨true, addr a.out, 8⟩, ⟨true, addr (a.out+8), 8⟩, ⟨true, addr (a.out+16), 8⟩,
   ⟨false, e.cpu.regs.get .rsp, 8⟩]

private theorem traceCloses (e : Env) : closes 0 (trace e) = true := rfl

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e) (hl : bytesLoaded (imageBytes) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt) off = some i)
    (fits : off + i.len ≤ (imageBytes).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes) (instrAt) e.base s off i hl pc hi fits (by have := bodySize; omega)

private theorem i28Step {s1 : Cpu} (hs1_live : s1.ms = none) :
    X86.step (i28) s1 =
      { s1 with
        regs := s1.regs.set .r8 (s1.regs.get .r8 >>> Flags.shiftCount .q (3#8)),
        flags := Flags.shiftFlags .shr .q (s1.getReg .q .r8)
          (s1.regs.get .r8 >>> Flags.shiftCount .q (3#8))
          (Flags.shiftCount .q (3#8))
          (s1.oracle.bits s1.oracle.cursor)
          (s1.oracle.bits (s1.oracle.cursor + 1))
          (s1.oracle.bits (s1.oracle.cursor + 2)) s1.flags,
        oracle := { s1.oracle with cursor := s1.oracle.cursor + 3 },
        rip := s1.rip + 4#64 } := by
    have hs := step_shift_reg_nonzero (len := 4) .shr .q .r8
      (3#8) hs1_live (by decide)
    have eq : i28 = ⟨.shift .shr .q (.reg .r8) (.imm8 (3#8)), 4⟩ := by rfl
    rw [eq,hs]
    have hgr : s1.getReg .q .r8 = s1.regs.get .r8 := by simp [Cpu.getReg]
    simp only [Value.writeView_q, trunc_q, hgr]

private theorem step_div_r8 (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hr8 : s.regs.get .r8 ≠ 0#64) :
    let d := s.regs.get .r8
    let s' := X86.step i22 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ floatingState s' = floatingState s ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / d.toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have hcnz : (s.regs.get .r8).toNat ≠ 0 := by
    intro h0; apply hr8; exact BitVec.eq_of_toNat_eq (by simpa using h0)
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .r8)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .r8).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .r8).toNat)) := by
    rw [hhi]
    change Value.divPairU .q 0#64 (s.getReg .q .rax) (s.getReg .q .r8) = _
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .r8).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.regs.get .r8).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step i22 s =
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
    simp [X86.step, hstop, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, regs_set_ne _ .rdx .rax (by decide)]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]

private theorem i11Step {s : Cpu} (h : s.ms = none) :
    X86.step i11 s = ((s.setFlags (Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags)).setReg .q .rax (s.regs.get .rax - s.regs.get .rcx)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i11,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i35Step {s : Cpu} (h : s.ms = none) :
    X86.step i35 s = ((s.setFlags (Flags.sub .q (s.regs.get .rdx) (s.regs.get .r8) s.flags)).setReg .q .rdx (s.regs.get .rdx - s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i35,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i52Step {s : Cpu} (h : s.ms = none) :
    X86.step i52 s = ((s.setFlags (Flags.add .q (s.regs.get .rcx) (s.regs.get .r8) s.flags)).setReg .q .rcx (s.regs.get .rcx + s.regs.get .r8)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i52,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i16Step {s : Cpu} (h : s.ms = none) :
    X86.step i16 s = (s.setReg .d .r8 240).setRip (s.rip + 6) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i16,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl


private theorem i25Step {s : Cpu} (h : s.ms = none) :
    X86.step i25 s = (s.setReg .q .r8 (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i25,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i32Step {s : Cpu} (h : s.ms = none) :
    X86.step i32 s = (s.setReg .q .rdx (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i32,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,
    Flags.addResult,Flags.subResult] <;> rfl

private theorem i14Step {s : Cpu} (h : s.ms = none) :
    X86.step i14 s =
      let res := Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx)
      ((s.undefBit.2.setFlags (Flags.logic .d res s.undefBit.1 s.flags)).setReg .d .rdx res).setRip
        (s.rip + 2#64) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,i14,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand]

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    ∃ f, Run e.fetch e.cpu (trace e) f ∧ closes 0 (trace e) = true ∧
      (f.regs.get .rax).toNat = Status.OK ∧ (machine).returned e f ∧
      spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬spec.writable m a q → f.mem.read q = m q) ∧
      accessList (observe e.cpu ((trace e).map Prod.snd)) = accesses e a ∧
      calls e (observe e.cpu ((trace e).map Prod.snd)) = [] ∧
      (∀ s ∈ observe e.cpu ((trace e).map Prod.snd), s.1.regs.get .rsp = e.cpu.regs.get .rsp) := by
  obtain ⟨hi, hadm⟩ := ha
  have init : At e e.cpu 0 e.cpu.mem :=
    ⟨hadm.live, by rw [← hi.offset]; exact hadm.pc, rfl, fun _ _ _ _ _ => rfl, hadm.direction, rfl⟩
  have hcode : bytesLoaded (imageBytes) e.base e.cpu.mem := hi.loaded ▸ hadm.loaded
  have viewArg : e.cpu.regs.get .rdi = addr a.view := hadm.argValues 0 (by simp [argsList])
  have outArg : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  let mid := e.cpu.mem.writeSize .q (addr a.out) (slots m a)
  let mid2 := mid.writeSize .q (addr (a.out+8)) (available m a)
  let postMem := mid2.writeSize .q (addr (a.out+16)) (used m a)
  let s0 := e.cpu
  have p0 : At e s0 0 e.cpu.mem := init
  obtain ⟨s1,h1⟩ : ∃ y, y = X86.step i0 s0 := ⟨_,rfl⟩
  have step1 := i0Step p0.live
  have p1 : At e s1 7 e.cpu.mem := by
    rw [h1,step1]
    refine p0.same (len := 7) p0.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have v1 : s1.regs.get .rax = field m a 136 := by
    rw [h1,step1]
    rw [Cpu.setRip_regs,setReg_q_same,p0.memory,p0.regs .rdi (by decide) (by decide) (by decide) (by decide),viewArg,
      show addr a.view + 136 = addr (a.view+136) from (BitVec.ofNat_add ..).symm]
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory (show Fits (a.view+136) 8 by have := he.viewFit;unfold Fits at this ⊢;omega)
  obtain ⟨s2,h2⟩ : ∃ y, y = X86.step i7 s1 := ⟨_,rfl⟩
  have step2 := i7Step p1.live
  have p2 : At e s2 11 e.cpu.mem := by
    rw [h2,step2]
    refine p1.same (len := 4) p1.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have v2 : s2.regs.get .rcx = field m a 120 := by
    rw [h2,step2]
    rw [Cpu.setRip_regs,setReg_q_same,p1.memory,p1.regs .rdi (by decide) (by decide) (by decide) (by decide),viewArg,
      show addr a.view + 120 = addr (a.view+120) from (BitVec.ofNat_add ..).symm]
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory (show Fits (a.view+120) 8 by have := he.viewFit;unfold Fits at this ⊢;omega)
  obtain ⟨s3,h3⟩ : ∃ y, y = X86.step i11 s2 := ⟨_,rfl⟩
  have step3 := i11Step p2.live
  have p3 : At e s3 14 e.cpu.mem := by
    rw [h3,step3]
    refine p2.same (len := 3) p2.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have v3 : s3.regs.get .rax = span m a := by
    rw [h3,step3]
    have early : s2.regs.get .rax = field m a 136 := by rw [h2,step2];exact v1
    change s2.regs.get .rax - s2.regs.get .rcx = _
    rw [early,v2]
    <;> rfl
  obtain ⟨s4,h4⟩ : ∃ y, y = X86.step i14 s3 := ⟨_,rfl⟩
  have step4 := i14Step p3.live
  have p4 : At e s4 16 e.cpu.mem := by
    rw [h4,step4]
    refine p3.same (len := 2) p3.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have v4 : s4.regs.get .rdx = 0 := by
    rw [h4,step4]
    simp [Cpu.setReg,Value.writeView,Value.trunc]
  obtain ⟨s5,h5⟩ : ∃ y, y = X86.step i16 s4 := ⟨_,rfl⟩
  have step5 := i16Step p4.live
  have p5 : At e s5 22 e.cpu.mem := by
    rw [h5,step5]
    refine p4.same (len := 6) p4.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have v5 : s5.regs.get .r8 = 240 := by
    rw [h5,step5]
    rfl
  obtain ⟨s6,h6⟩ : ∃ y, y = X86.step i22 s5 := ⟨_,rfl⟩
  have d5 : s5.regs.get .rdx = 0 := by rw [h5,i16Step p4.live];exact v4
  have div := step_div_r8 s5 p5.live d5 (by rw [v5];decide)
  rw [← h6] at div
  obtain ⟨l6,m6,pc6,df6,fp6,d6,g6⟩ := div
  have p6 : At e s6 25 e.cpu.mem := p5.same (len := 3) l6 pc6 m6 (fun g ha _ hc _ => g6 g ha hc) df6 fp6
  have v6 : s6.regs.get .rax = slots m a := by
    have x5 : s5.regs.get .rax = span m a := by rw [h5,i16Step p4.live,h4,i14Step p3.live];exact v3
    rw [d6,x5,v5]
    exact BitVec.eq_of_toNat_eq (by rw [slots,BitVec.toNat_udiv,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (span m a).isLt)])
  obtain ⟨s7,h7⟩ : ∃ y, y = X86.step i25 s6 := ⟨_,rfl⟩
  have step7 := i25Step p6.live
  have p7 : At e s7 28 e.cpu.mem := by
    rw [h7,step7]
    refine p6.same (len := 3) p6.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have v7 : s7.regs.get .r8 = slots m a := by
    rw [h7,step7]
    exact v6
  obtain ⟨s8,h8⟩ : ∃ y, y = X86.step i28 s7 := ⟨_,rfl⟩
  have step8 := i28Step p7.live
  have p8 : At e s8 32 e.cpu.mem := by
    rw [h8,step8]
    refine p7.same (len := 4) p7.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have v8 : s8.regs.get .r8 = slots m a >>> 3 := by
    rw [h8,step8]
    change s7.regs.get .r8 >>> 3 = _
    rw [v7]
  obtain ⟨s9,h9⟩ : ∃ y, y = X86.step i32 s8 := ⟨_,rfl⟩
  have step9 := i32Step p8.live
  have p9 : At e s9 35 e.cpu.mem := by
    rw [h9,step9]
    refine p8.same (len := 3) p8.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have v9 : s9.regs.get .rdx = slots m a := by
    rw [h9,step9]
    rw [h8,step8,h7,step7];exact v6
  obtain ⟨s10,h10⟩ : ∃ y, y = X86.step i35 s9 := ⟨_,rfl⟩
  have step10 := i35Step p9.live
  have p10 : At e s10 38 e.cpu.mem := by
    rw [h10,step10]
    refine p9.same (len := 3) p9.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have v10 : s10.regs.get .rdx = available m a := by
    rw [h10,step10]
    have early : s9.regs.get .r8 = slots m a >>> 3 := by rw [h9,step9];exact v8
    change s9.regs.get .rdx - s9.regs.get .r8 = _
    rw [early,v9]
    <;> rfl
  obtain ⟨s11,h11⟩ : ∃ y, y = X86.step i38 s10 := ⟨_,rfl⟩
  have step11 := i38Step p10.live
  have p11 : At e s11 45 e.cpu.mem := by
    rw [h11,step11]
    refine p10.same (len := 7) p10.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have v11 : s11.regs.get .rcx = field m a 128 := by
    rw [h11,step11]
    rw [Cpu.setRip_regs,setReg_q_same,p10.memory,p10.regs .rdi (by decide) (by decide) (by decide) (by decide),viewArg,
      show addr a.view + 128 = addr (a.view+128) from (BitVec.ofNat_add ..).symm]
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory (show Fits (a.view+128) 8 by have := he.viewFit;unfold Fits at this ⊢;omega)
  obtain ⟨s12,h12⟩ : ∃ y, y = X86.step i45 s11 := ⟨_,rfl⟩
  have step12 := i45Step p11.live
  have p12 : At e s12 52 e.cpu.mem := by
    rw [h12,step12]
    refine p11.same (len := 7) p11.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have v12 : s12.regs.get .r8 = field m a 432 := by
    rw [h12,step12]
    rw [Cpu.setRip_regs,setReg_q_same,p11.memory,p11.regs .rdi (by decide) (by decide) (by decide) (by decide),viewArg,
      show addr a.view + 432 = addr (a.view+432) from (BitVec.ofNat_add ..).symm]
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory (show Fits (a.view+432) 8 by have := he.viewFit;unfold Fits at this ⊢;omega)
  obtain ⟨s13,h13⟩ : ∃ y, y = X86.step i52 s12 := ⟨_,rfl⟩
  have step13 := i52Step p12.live
  have p13 : At e s13 55 e.cpu.mem := by
    rw [h13,step13]
    refine p12.same (len := 3) p12.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have v13 : s13.regs.get .rcx = used m a := by
    rw [h13,step13]
    have early : s12.regs.get .rcx = field m a 128 := by rw [h12,step12];exact v11
    change s12.regs.get .rcx + s12.regs.get .r8 = _
    rw [early,v12]
    <;> rfl
  obtain ⟨s14,h14⟩ : ∃ y, y = X86.step i55 s13 := ⟨_,rfl⟩
  have step14 := i55Step p13.live
  have p14 : At e s14 58 mid := by
    rw [h14,step14]
    refine ⟨p13.live,?_,?_,p13.regs,p13.direction,p13.fp⟩
    · change s13.rip + 3#64 = e.base + 58#64
      rw [p13.pc,BitVec.add_assoc]; rfl
    · change s13.mem.writeSize .q (s13.regs.get .rsi + 0) (s13.regs.get .rax) = _
      have value : s13.regs.get .rax = slots m a := by
        rw [h13,step13, h12,step12, h11,step11, h10,step10, h9,step9, h8,step8, h7,step7]
        exact v6
      rw [p13.memory,p13.regs .rsi (by decide) (by decide) (by decide) (by decide),outArg,value,
        show addr a.out + 0 = addr (a.out+0) from (BitVec.ofNat_add ..).symm] <;> rfl
  obtain ⟨s15,h15⟩ : ∃ y, y = X86.step i58 s14 := ⟨_,rfl⟩
  have step15 := i58Step p14.live
  have p15 : At e s15 62 mid2 := by
    rw [h15,step15]
    refine ⟨p14.live,?_,?_,p14.regs,p14.direction,p14.fp⟩
    · change s14.rip + 4#64 = e.base + 62#64
      rw [p14.pc,BitVec.add_assoc]; rfl
    · change s14.mem.writeSize .q (s14.regs.get .rsi + 8) (s14.regs.get .rdx) = _
      have value : s14.regs.get .rdx = available m a := by
        rw [h14,step14, h13,step13, h12,step12, h11,step11]
        exact v10
      rw [p14.memory,p14.regs .rsi (by decide) (by decide) (by decide) (by decide),outArg,value,
        show addr a.out + 8 = addr (a.out+8) from (BitVec.ofNat_add ..).symm] <;> rfl
  obtain ⟨s16,h16⟩ : ∃ y, y = X86.step i62 s15 := ⟨_,rfl⟩
  have step16 := i62Step p15.live
  have p16 : At e s16 66 postMem := by
    rw [h16,step16]
    refine ⟨p15.live,?_,?_,p15.regs,p15.direction,p15.fp⟩
    · change s15.rip + 4#64 = e.base + 66#64
      rw [p15.pc,BitVec.add_assoc]; rfl
    · change s15.mem.writeSize .q (s15.regs.get .rsi + 16) (s15.regs.get .rcx) = _
      have value : s15.regs.get .rcx = used m a := by
        rw [h15,step15, h14,step14]
        exact v13
      rw [p15.memory,p15.regs .rsi (by decide) (by decide) (by decide) (by decide),outArg,value,
        show addr a.out + 16 = addr (a.out+16) from (BitVec.ofNat_add ..).symm] <;> rfl
  obtain ⟨s17, h17⟩ : ∃ s17, s17 = X86.step zeroStatus s16 := ⟨_, rfl⟩
  have hstep17 := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s16 p16.live
  rw [← show s17 = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i34 s16 from h17] at hstep17
  obtain ⟨l17, m17, pc17, df17, v17, g17⟩ := hstep17
  have p17 : At e s17 68 postMem := p16.same l17 pc17 m17 (fun g hr _ _ _ => g17 g hr) df17 (h17.symm ▸ zeroFP p16.live)
  have hmid (q) (hq : ¬Within a.out 24 q) : mid.read q = e.cpu.mem.read q :=
    writeSize_q_unchanged _ _ _ he.first q (fun h => hq (left (a := a) h))
  have hmid2 (q) (hq : ¬Within a.out 24 q) : mid2.read q = e.cpu.mem.read q :=
    (writeSize_q_unchanged _ _ _ he.second q (fun h => hq (right (a := a) h))).trans (hmid q hq)
  have hOut (q) (hq : ¬Within a.out 24 q) : postMem.read q = e.cpu.mem.read q :=
    (writeSize_q_unchanged _ _ _ he.third q (fun h => hq (lastWord (a := a) h))).trans (hmid2 q hq)
  have loaded (mem : Mem) (same : ∀ q, ¬Within a.out 24 q → mem.read q = e.cpu.mem.read q) :
      bytesLoaded imageBytes e.base mem := by
    refine ⟨hcode.1, fun j => ⟨(hcode.2 j).1, ?_⟩⟩
    have inCode : code e (e.base + addr j.val) := by
      unfold code
      rw [hi.size, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have : j.val < (imageBytes).size := j.isLt; have := bodySize; omega)]
      exact j.isLt
    rw [same _ (fun hw => hadm.dataApart _ hw inCode)]
    exact (hcode.2 j).2
  have hpost := loaded postMem hOut
  have hfirst := loaded mid hmid
  have hsecond := loaded mid2 hmid2
  have hreturnMem : s17.mem.readSize .q (s17.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p17.memory, p17.regs .rsp (by decide) (by decide) (by decide) (by decide)]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    exact hOut _ (fun hw => (hadm.stackApart _ (codeRetAddr e hi j hj)).2.2 hw)
  have hcan : canonical (s17.mem.readSize .q (s17.regs.get .rsp)) = true :=
    hreturnMem.symm ▸ hadm.returnCanonical
  obtain ⟨f, h18⟩ : ∃ f, f = X86.step returnInstr s17 := ⟨_, rfl⟩
  have hstep18 := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s17 p17.live hcan
  rw [← show f = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i36 s17 from h18] at hstep18
  obtain ⟨_, mf, pcf, dff, spf, gf⟩ := hstep18
  have mf' : f.mem = postMem := mf.trans p17.memory
  have haltStatus : (f.regs.get .rax).toNat = Status.OK := by
    change (f.regs.get .rax).toNat = 0
    rw [gf .rax (by decide), v17]; rfl
  have preserved : Returned e f := by
    refine ⟨pcf.trans hreturnMem, ?_, ?_, dff.trans p17.direction⟩
    · rw [spf, p17.regs .rsp (by decide) (by decide) (by decide) (by decide)]; rfl
    · intro g hg
      simp [sysvCalleeSaved] at hg
      have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdx ∧ g ≠ .r8 := by
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [gf g hr.1, p17.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2]
  have hrun : Run e.fetch e.cpu (trace e) f := by
    change Run e.fetch e.cpu
      [(e.base + addr 0, i0),
       (e.base + addr 7, i7),
       (e.base + addr 11, i11),
       (e.base + addr 14, i14),
       (e.base + addr 16, i16),
       (e.base + addr 22, i22),
       (e.base + addr 25, i25),
       (e.base + addr 28, i28),
       (e.base + addr 32, i32),
       (e.base + addr 35, i35),
       (e.base + addr 38, i38),
       (e.base + addr 45, i45),
       (e.base + addr 52, i52),
       (e.base + addr 55, i55),
       (e.base + addr 58, i58),
       (e.base + addr 62, i62),
       (e.base + addr 66, zeroStatus),
       (e.base + addr 68, returnInstr)] f
    rw [← p0.pc, ← p1.pc, ← p2.pc, ← p3.pc, ← p4.pc, ← p5.pc, ← p6.pc, ← p7.pc, ← p8.pc, ← p9.pc, ← p10.pc, ← p11.pc, ← p12.pc, ← p13.pc, ← p14.pc, ← p15.pc, ← p16.pc, ← p17.pc]
    refine .step p0.live (encodedFetch hi (p0.memory ▸ hcode) p0.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h1]
    refine .step p1.live (encodedFetch hi (p1.memory ▸ hcode) p1.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h2]
    refine .step p2.live (encodedFetch hi (p2.memory ▸ hcode) p2.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h3]
    refine .step p3.live (encodedFetch hi (p3.memory ▸ hcode) p3.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h4]
    refine .step p4.live (encodedFetch hi (p4.memory ▸ hcode) p4.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h5]
    refine .step p5.live (encodedFetch hi (p5.memory ▸ hcode) p5.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h6]
    refine .step p6.live (encodedFetch hi (p6.memory ▸ hcode) p6.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h7]
    refine .step p7.live (encodedFetch hi (p7.memory ▸ hcode) p7.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h8]
    refine .step p8.live (encodedFetch hi (p8.memory ▸ hcode) p8.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h9]
    refine .step p9.live (encodedFetch hi (p9.memory ▸ hcode) p9.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h10]
    refine .step p10.live (encodedFetch hi (p10.memory ▸ hcode) p10.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h11]
    refine .step p11.live (encodedFetch hi (p11.memory ▸ hcode) p11.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h12]
    refine .step p12.live (encodedFetch hi (p12.memory ▸ hcode) p12.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h13]
    refine .step p13.live (encodedFetch hi (p13.memory ▸ hcode) p13.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h14]
    refine .step p14.live (encodedFetch hi (p14.memory ▸ hfirst) p14.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h15]
    refine .step p15.live (encodedFetch hi (p15.memory ▸ hsecond) p15.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h16]
    refine .step p16.live (encodedFetch hi (p16.memory ▸ hpost) p16.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h17]
    rw [h18]
    exact .step p17.live (encodedFetch hi (p17.memory ▸ hpost) p17.pc rfl (by rw [bodySize]; decide)) (.nil _)
  have obs : observe e.cpu ((trace e).map Prod.snd) =
      [(s0,i0), (s1,i7), (s2,i11), (s3,i14), (s4,i16), (s5,i22), (s6,i25), (s7,i28), (s8,i32), (s9,i35), (s10,i38), (s11,i45), (s12,i52), (s13,i55), (s14,i58), (s15,i62), (s16,zeroStatus), (s17,returnInstr)] := by
    change observe s0 [i0,i7,i11,i14,i16,i22,i25,i28,i32,i35,i38,i45,i52,i55,i58,i62,zeroStatus,returnInstr] = _
    simp only [observe, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9, ← h10, ← h11, ← h12, ← h13, ← h14, ← h15, ← h16, ← h17]
  refine ⟨f, hrun, traceCloses e, haltStatus, ⟨preserved, (h18.symm ▸ returnFP p17.live hcan).trans p17.fp⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨haltStatus, ?_, ?_, ?_⟩
    · rw [ref_eq he,mf']
      exact retainLast (a := a) (d := 0) (before := mid2.read) he.outFits (by decide)
        (retained (a := a) (before := mid.read) he.first
          ⟨(slots m a).isLt,readLE_write8 e.cpu.mem a.out _ he.first⟩
          (writeSize_q_unchanged mid _ (available m a) he.second))
        (writeSize_q_unchanged mid2 _ (used m a) he.third)
    · rw [ref_eq he,mf']
      exact retainLast (a := a) (d := 8) (before := mid2.read) he.outFits (by decide)
        ⟨(available m a).isLt,readLE_write8 mid _ _ he.second⟩
        (writeSize_q_unchanged mid2 _ (used m a) he.third)
    · rw [ref_eq he,mf']
      exact ⟨(used m a).isLt,readLE_write8 mid2 _ _ he.third⟩
  · intro q hq
    rw [mf', hOut q hq, hadm.memory]
  · rw [obs]
    simp [accessList,accessOf,accesses,dataAccesses,operandAccess,i0,i7,i11,i14,i16,i22,i25,i28,i32,i35,i38,i45,i52,i55,i58,i62,zeroStatus,returnInstr,
      Lantern.Proofs.X86_64.lantern_app_store_slot.binReg,
      Lantern.Proofs.X86_64.lantern_app_fork.i34, returnInstr,
      Lantern.Proofs.X86_64.lantern_app_fork.i36, Ea.addr, Ea.offset, viewArg,
      p0.regs .rdi (by decide) (by decide) (by decide) (by decide),
      p1.regs .rdi (by decide) (by decide) (by decide) (by decide),
      p10.regs .rdi (by decide) (by decide) (by decide) (by decide),
      p11.regs .rdi (by decide) (by decide) (by decide) (by decide),
      p13.regs .rsi (by decide) (by decide) (by decide) (by decide),
      p14.regs .rsi (by decide) (by decide) (by decide) (by decide),
      p15.regs .rsi (by decide) (by decide) (by decide) (by decide),
      p17.regs .rsp (by decide) (by decide) (by decide) (by decide),outArg,addr,BitVec.ofNat_add]
  · rw [obs]; rfl
  · intro ⟨s, i⟩ hs
    rw [obs] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals cases h
    · rfl
    · exact p1.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p2.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p3.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p4.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p5.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p6.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p7.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p8.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p9.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p10.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p11.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p12.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p13.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p14.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p15.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p16.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p17.regs _ (by decide) (by decide) (by decide) (by decide)

private theorem viewAccess {a : Args} {m : Memory} (he : Entry m a)
    {off : Nat} (hoff : off + 8 ≤ 440) {q : Val}
    (hq : q ∈ (DataAccess.mk false (addr (a.view + off)) 8).addresses) :
    spec.readable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hj' : j < 8 := List.mem_range.mp hj
  have hin : off + j < 440 := by
    change off + 8 ≤ 440 at hoff
    change off + j < 440
    omega
  change Within a.view 440 _
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add he.viewFit hin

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
  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite]; exact viewAccess he (off := 136) (by decide) hp
  · rw [← hwrite]; exact viewAccess he (off := 120) (by decide) hp
  · rw [← hwrite]; exact viewAccess he (off := 128) (by decide) hp
  · rw [← hwrite]; exact viewAccess he (off := 432) (by decide) hp
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    rw [← hwrite]
    exact left (a := a) (within_of_add he.first (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    rw [← hwrite]
    exact right (a := a) (within_of_add he.second (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    rw [← hwrite]
    exact lastWord (a := a) (within_of_add he.third (List.mem_range.mp hj))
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
            noFailedEffects := fun _ => rfl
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

abbrev ControlTrace : Prop := Lantern.Reference.NodePeerRoom.ControlTrace machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x30000⟩
  let mem : Mem := (mkCodeMem base imageBytes).writeSize .q (addr args.view) 88
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.view)).set .rsi (addr args.out)).set .rsp 0x10008 }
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
      · change ¬Within 0x20038 440 p; unfold Within; omega
      · change ¬Within 0x30000 24 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 24 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.NodePeerRoom
