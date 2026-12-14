import LanternModels.X86_64.lantern_seen_bits_roomImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternReference.SeenBitsRoom

namespace Lantern.X86_64.lantern_seen_bits_room

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_seen_bits_room
open Lantern.Reference Lantern.Reference.SeenBitsRoom Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 9

private def inWord (off : Val) : Operand := .mem { base := some .rdi, disp := off }
private def loadEnd : Instr := ⟨.mov .q (.reg .rax) (inWord 16), 4⟩
private def subStart : Instr := ⟨.bin .sub .q (.reg .rax) (inWord 0), 3⟩
private abbrev clearHigh : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private abbrev divisor : Instr := ⟨.mov .d (.reg .rcx) (.imm 320#64), 5⟩
private abbrev divide : Instr := ⟨.muldiv .div .q (.reg .rcx), 3⟩
private def subCount : Instr := ⟨.bin .sub .q (.reg .rax) (inWord 8), 4⟩
private def storeRoom : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, loadEnd, [0x48, 0x8b, 0x47, 0x10]), (4, subStart, [0x48, 0x2b, 0x07]),
   (7, clearHigh, [0x31, 0xd2]), (9, divisor, [0xb9, 0x40, 0x01, 0x00, 0x00]),
   (14, divide, [0x48, 0xf7, 0xf1]), (17, subCount, [0x48, 0x2b, 0x47, 0x08]),
   (21, storeRoom, [0x48, 0x89, 0x06]), (24, zeroStatus, [0x31, 0xc0]),
   (26, returnInstr, [0xc3])]

theorem encodingMatches : program.flatMap (·.2.2) = bytes0.data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  (program.find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : bytes0.size = 27 := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = bytes0.size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt bytes0 instrAt e.base
  loaded : e.loaded = bytesLoaded bytes0 e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m ∧
  (∀ p, Within a.seen a.extent p → e.authority.readable p ∧ ¬stack e p)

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
  regs : ∀ g, (g ≠ .rax ∧ g ≠ .rdx ∧ g ≠ .rcx) → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg => (regs g hg.1).trans (h.regs g hg),
    direction.trans h.direction, fp.trans h.fp⟩

private theorem loadStep {s : Cpu} (h : s.ms = none) :
    X86.step loadEnd s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, loadEnd, inWord, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private def subWord (off : Val) (len : Nat) : Instr := ⟨.bin .sub .q (.reg .rax) (inWord off), len⟩

private theorem subStep {s : Cpu} (h : s.ms = none) (off : Val) (len : Nat) :
    X86.step (subWord off len) s =
      let x := s.regs.get .rax
      let y := s.mem.readSize .q (s.regs.get .rdi + off)
      ((s.setFlags (Flags.sub .q x y s.flags)).setReg .q .rax (x - y)).setRip (s.rip + addr len) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, subWord, inWord, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.writeOperand, Flags.subResult, getReg_q]

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step storeRoom s =
      (s.writeMem .q (s.regs.get .rsi) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, storeRoom, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

private theorem step_xor_edx (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ floatingState s' = floatingState s ∧ s'.regs.get .rdx = 0#64 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx))
        s.undefBit.1 s.flags)).setReg .d .rdx
        (Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rdx g hg.symm]

private theorem step_mov_ecx320 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .d (.reg .rcx) (.imm 320#64), 5⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ floatingState s' = floatingState s ∧ s'.regs.get .rcx = 320#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .d (.reg .rcx) (.imm 320#64), 5⟩ s =
      (s.setReg .d .rcx (Value.trunc .d 320#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc]; decide
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rcx g hg.symm]

private theorem step_div_rcx (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hrcx : s.regs.get .rcx ≠ 0#64) :
    let s' := X86.step divide s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ floatingState s' = floatingState s ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 3#64) (.reg .rcx) = s.regs.get .rcx := by
    simp [Cpu.readOperand, getReg_q]
  have hdiv_pos : 0 < (s.regs.get .rcx).toNat :=
    Nat.pos_of_ne_zero (fun hz => hrcx (BitVec.eq_of_toNat_eq hz))
  have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat ≥ 2 ^ 64) := by
    have := (s.regs.get .rax).isLt
    have hle : (s.regs.get .rax).toNat / (s.regs.get .rcx).toNat ≤ (s.regs.get .rax).toNat :=
      Nat.div_le_self _ _
    omega
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rcx).toNat)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    have hne : (s.regs.get .rcx).toNat ≠ 0 := by omega
    rw [h0, hbits]
    simp [hne, hge]
  have heq : X86.step divide s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) with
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
  · simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx .rax _ (by decide), setReg_q_same]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]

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

def trace (e : Env) : List (Val × Instr) := program.map fun x => (e.base + addr x.1, x.2.1)

def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨false, addr (a.view + 16), 8⟩, ⟨false, addr a.view, 8⟩,
   ⟨false, addr (a.view + 8), 8⟩, ⟨true, addr a.out, 8⟩,
   ⟨false, e.cpu.regs.get .rsp, 8⟩]

private theorem traceCloses (e : Env) : closes 0 (trace e) = true := rfl

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e) (hl : bytesLoaded bytes0 e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : instrAt off = some i)
    (fits : off + i.len ≤ bytes0.size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded bytes0 instrAt e.base s off i hl pc hi fits (by have := bodySize; omega)

private theorem inputWord {e : Env} {m : Memory} {a : Args} {s : Cpu} {n off : Nat}
    (he : Entry m a) (ha : admitted e m a) (h : At e s n e.cpu.mem) (hg : off + 8 ≤ viewBytes) :
    s.mem.readSize .q (s.regs.get .rdi + addr off) = addr (u64At m (a.view + off)) := by
  have harg := ha.2.1.argValues 0 (by simp [argsList])
  change e.cpu.regs.get .rdi = addr a.view at harg
  rw [h.memory, h.regs .rdi (by decide), harg, ← BitVec.ofNat_add]
  apply readSize_q_eq_ofNat_u64At _ _ _ ha.2.1.memory
  have hf := he.viewFit
  change a.view + 24 ≤ 2 ^ 64 at hf
  change off + 8 ≤ 24 at hg
  unfold Fits
  omega

private theorem roomWord {m : Memory} {a : Args} (he : Entry m a) :
    let first := addr (blocksAt m a.view)
    let start := addr (bitsAt m a.view)
    let count := addr (countAt m a.view)
    ((((first - start) / 320) - count).toNat) =
      room (bitsAt m a.view) (countAt m a.view) (blocksAt m a.view) := by
  have hf := he.bitsFit
  have h (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)
  change (((addr (blocksAt m a.view) - addr (bitsAt m a.view)) / 320) -
    addr (countAt m a.view)).toNat = _
  rw [room_bv]
  · simp only [bitsAt, countAt, blocksAt, h]
  · simpa only [bitsAt, countAt, blocksAt, h] using hf

/-- The exact closed walk, including the stack read at RET. -/
theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    ∃ f, Run e.fetch e.cpu (trace e) f ∧ closes 0 (trace e) = true ∧
      (f.regs.get .rax).toNat = Status.OK ∧ machine.returned e f ∧
      spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬spec.writable m a q → f.mem.read q = m q) ∧
      accessList (observe e.cpu ((trace e).map Prod.snd)) = accesses e a ∧
      calls e (observe e.cpu ((trace e).map Prod.snd)) = [] ∧
      (∀ s ∈ observe e.cpu ((trace e).map Prod.snd), s.1.regs.get .rsp = e.cpu.regs.get .rsp) := by
  obtain ⟨hi, hadm, hall⟩ := ha
  have init : At e e.cpu 0 e.cpu.mem :=
    ⟨hadm.live, by rw [← hi.offset]; exact hadm.pc, rfl, fun _ _ => rfl, hadm.direction, rfl⟩
  have hcode : bytesLoaded bytes0 e.base e.cpu.mem := hi.loaded ▸ hadm.loaded
  have outArg : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  have inArg : e.cpu.regs.get .rdi = addr a.view := hadm.argValues 0 (by simp [argsList])
  let k := addr (bitsAt m a.view)
  let n := addr (countAt m a.view)
  let b := addr (blocksAt m a.view)
  let value := (((b - k) / 320) - n)
  let postMem := e.cpu.mem.writeSize .q (addr a.out) value
  obtain ⟨s1, h1⟩ : ∃ s1, s1 = X86.step loadEnd e.cpu := ⟨_, rfl⟩
  have hstep1 := loadStep init.live
  have p1 : At e s1 4 e.cpu.mem := by
    rw [h1, hstep1]
    exact init.same (len := 4) init.live rfl rfl (fun _ h => setReg_q_ne _ _ _ _ h) rfl rfl
  have v1 : s1.regs.get .rax = b := by
    rw [h1, hstep1, Cpu.setRip_regs, setReg_q_same]
    exact inputWord he ⟨hi, hadm, hall⟩ init (off := 16) (by decide)
  obtain ⟨s2, h2⟩ : ∃ s2, s2 = X86.step subStart s1 := ⟨_, rfl⟩
  have hstep2 : X86.step subStart s1 = _ := subStep p1.live 0 3
  have p2 : At e s2 7 e.cpu.mem := by
    rw [h2, hstep2]
    exact p1.same (len := 3) p1.live rfl rfl (fun _ h => setReg_q_ne _ _ _ _ h) rfl rfl
  have v2 : s2.regs.get .rax = b - k := by
    rw [h2, hstep2, Cpu.setRip_regs, setReg_q_same, v1]
    change b - s1.mem.readSize .q (s1.regs.get .rdi + addr 0) = _
    rw [inputWord he ⟨hi, hadm, hall⟩ p1 (off := 0) (by decide : 0 + 8 ≤ viewBytes)]
    rfl
  obtain ⟨sx, hx⟩ : ∃ sx, sx = X86.step clearHigh s2 := ⟨_, rfl⟩
  obtain ⟨sc, hc⟩ : ∃ sc, sc = X86.step divisor sx := ⟨_, rfl⟩
  obtain ⟨s3, h3⟩ : ∃ s3, s3 = X86.step divide sc := ⟨_, rfl⟩
  have hX := step_xor_edx s2 p2.live
  unfold clearHigh at hx
  rw [← hx] at hX
  obtain ⟨lx, mx, pcx, dfx, fpx, vx, gx⟩ := hX
  have px : At e sx 9 e.cpu.mem := by
    refine ⟨lx, ?_, mx.trans p2.memory, fun g hg => (gx g hg.2.1).trans (p2.regs g hg),
      dfx.trans p2.direction, fpx.trans p2.fp⟩
    rw [pcx,p2.pc,BitVec.add_assoc]; rfl
  have hC := step_mov_ecx320 sx px.live
  unfold divisor at hc
  rw [← hc] at hC
  obtain ⟨lc, mc, pcc, dfc, fpc, vc, gc⟩ := hC
  have pc : At e sc 14 e.cpu.mem := by
    refine ⟨lc, ?_, mc.trans px.memory, fun g hg => (gc g hg.2.2).trans (px.regs g hg),
      dfc.trans px.direction, fpc.trans px.fp⟩
    rw [pcc,px.pc,BitVec.add_assoc]; rfl
  have hd := step_div_rcx sc pc.live ((gc .rdx (by decide)).trans vx) (by rw [vc]; decide)
  rw [← h3] at hd
  obtain ⟨l3, m3, pc3, df3, fp3, v3', g3⟩ := hd
  have p3 : At e s3 17 e.cpu.mem := by
    refine ⟨l3, ?_, m3.trans pc.memory, fun g hg => (g3 g hg.1 hg.2.1).trans (pc.regs g hg),
      df3.trans pc.direction, fp3.trans pc.fp⟩
    rw [pc3,pc.pc,BitVec.add_assoc]; rfl
  have v3 : s3.regs.get .rax = (b - k) / 320 := by
    rw [v3', vc, gc .rax (by decide), gx .rax (by decide), v2]
    exact BitVec.ofNat_toNat 64 ((b - k) / 320)
  change sx = X86.step clearHigh s2 at hx
  change sc = X86.step divisor sx at hc
  obtain ⟨s4, h4⟩ : ∃ s4, s4 = X86.step subCount s3 := ⟨_, rfl⟩
  have hstep4 : X86.step subCount s3 = _ := subStep p3.live 8 4
  have p4 : At e s4 21 e.cpu.mem := by
    rw [h4, hstep4]
    exact p3.same (len := 4) p3.live rfl rfl (fun _ h => setReg_q_ne _ _ _ _ h) rfl rfl
  have v4 : s4.regs.get .rax = value := by
    rw [h4, hstep4, Cpu.setRip_regs, setReg_q_same, v3]
    change ((b - k) / 320) - s3.mem.readSize .q (s3.regs.get .rdi + addr 8) = _
    rw [inputWord he ⟨hi, hadm, hall⟩ p3 (off := 8) (by decide : 8 + 8 ≤ viewBytes)]
    rfl
  obtain ⟨s5, h5⟩ : ∃ s5, s5 = X86.step storeRoom s4 := ⟨_, rfl⟩
  have hstep5 := storeStep p4.live
  have p5 : At e s5 24 postMem := by
    rw [h5, hstep5]
    refine ⟨p4.live, ?_, ?_, p4.regs, p4.direction, p4.fp⟩
    · change s4.rip + 3#64 = e.base + 24#64
      rw [p4.pc, BitVec.add_assoc]; rfl
    · change s4.mem.writeSize .q _ _ = _
      rw [p4.memory, p4.regs .rsi (by decide), outArg, v4]
  obtain ⟨s6, h6⟩ : ∃ s6, s6 = X86.step zeroStatus s5 := ⟨_, rfl⟩
  have hstep6 := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s5 p5.live
  rw [← show s6 = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i34 s5 from h6] at hstep6
  obtain ⟨l6, m6, pc6, df6, v6, g6⟩ := hstep6
  have p6 : At e s6 26 postMem := p5.same l6 pc6 m6 g6 df6 (h6.symm ▸ zeroFP p5.live)
  have hOut : ∀ q, ¬Within a.out 8 q → postMem.read q = e.cpu.mem.read q := by
    exact fun q hq => writeSize_q_unchanged _ _ _ he.outFits q hq
  have hpost : bytesLoaded bytes0 e.base postMem := by
    refine ⟨hcode.1, fun j => ⟨(hcode.2 j).1, ?_⟩⟩
    have inCode : code e (e.base + addr j.val) := by
      unfold code
      rw [hi.size, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have : j.val < bytes0.size := j.isLt; have := bodySize; omega)]
      exact j.isLt
    rw [hOut _ (fun hw => hadm.dataApart _ hw inCode)]
    exact (hcode.2 j).2
  have hreturnMem : s6.mem.readSize .q (s6.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p6.memory, p6.regs .rsp (by decide)]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    exact hOut _ (fun hw => (hadm.stackApart _ (codeRetAddr e hi j hj)).2.2 hw)
  have hcan : canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true :=
    hreturnMem.symm ▸ hadm.returnCanonical
  obtain ⟨f, h7⟩ : ∃ f, f = X86.step returnInstr s6 := ⟨_, rfl⟩
  have hstep7 := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s6 p6.live hcan
  rw [← show f = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i36 s6 from h7] at hstep7
  obtain ⟨_, mf, pcf, dff, spf, gf⟩ := hstep7
  have mf' : f.mem = postMem := mf.trans p6.memory
  have haltStatus : (f.regs.get .rax).toNat = Status.OK := by
    change (f.regs.get .rax).toNat = 0
    rw [gf .rax (by decide), v6]; rfl
  have preserved : Returned e f := by
    refine ⟨pcf.trans hreturnMem, ?_, ?_, dff.trans p6.direction⟩
    · rw [spf, p6.regs .rsp (by decide)]; rfl
    · intro g hg
      simp [sysvCalleeSaved] at hg
      have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rdx ∧ g ≠ .rcx := by
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [gf g hr.1, p6.regs g hr.2]
  have hrun : Run e.fetch e.cpu (trace e) f := by
    change Run e.fetch e.cpu
      [(e.base + addr 0, loadEnd), (e.base + addr 4, subStart), (e.base + addr 7, clearHigh),
       (e.base + addr 9, divisor), (e.base + addr 14, divide),
       (e.base + addr 17, subCount), (e.base + addr 21, storeRoom),
       (e.base + addr 24, zeroStatus), (e.base + addr 26, returnInstr)] f
    rw [← init.pc, ← p1.pc, ← p2.pc, ← px.pc, ← pc.pc, ← p3.pc, ← p4.pc, ← p5.pc, ← p6.pc]
    refine .step init.live (encodedFetch hi hcode init.pc rfl (by decide)) ?_
    rw [← h1]
    refine .step p1.live (encodedFetch hi (p1.memory ▸ hcode) p1.pc rfl (by decide)) ?_
    rw [← h2]
    refine .step p2.live (encodedFetch hi (p2.memory ▸ hcode) p2.pc rfl (by decide)) ?_
    rw [← hx]
    refine .step px.live (encodedFetch hi (px.memory ▸ hcode) px.pc rfl (by decide)) ?_
    rw [← hc]
    refine .step pc.live (encodedFetch hi (pc.memory ▸ hcode) pc.pc rfl (by decide)) ?_
    rw [← h3]
    refine .step p3.live (encodedFetch hi (p3.memory ▸ hcode) p3.pc rfl (by decide)) ?_
    rw [← h4]
    refine .step p4.live (encodedFetch hi (p4.memory ▸ hcode) p4.pc rfl (by decide)) ?_
    rw [← h5]
    refine .step p5.live (encodedFetch hi (p5.memory ▸ hpost) p5.pc rfl (by decide)) ?_
    rw [← h6]
    rw [h7]
    exact .step p6.live (encodedFetch hi (p6.memory ▸ hpost) p6.pc rfl (by decide)) (.nil _)
  have obs : observe e.cpu ((trace e).map Prod.snd) =
      [(e.cpu, loadEnd), (s1, subStart), (s2, clearHigh), (sx, divisor), (sc, divide), (s3, subCount), (s4, storeRoom),
       (s5, zeroStatus), (s6, returnInstr)] := by
    change observe e.cpu [loadEnd, subStart, clearHigh, divisor, divide, subCount, storeRoom, zeroStatus, returnInstr] = _
    simp only [observe, ← h1, ← h2, ← hx, ← hc, ← h3, ← h4, ← h5, ← h6]
  refine ⟨f, hrun, traceCloses e, haltStatus, ⟨preserved, (h7.symm ▸ returnFP p6.live hcan).trans p6.fp⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · apply (result_iff he).mpr
    refine ⟨haltStatus, ?_⟩
    have hv : value.toNat = room (bitsAt m a.view) (countAt m a.view) (blocksAt m a.view) :=
      roomWord he
    rw [← hv]
    refine ⟨value.isLt, ?_⟩
    rw [mf']
    exact readLE_write8 e.cpu.mem a.out value he.outFits
  · intro q hq
    rw [mf', hOut q hq, hadm.memory]
  · rw [obs]
    simp [accessList, accessOf, accesses, dataAccesses, operandAccess, inWord, loadEnd, subStart,
      subCount, clearHigh, divisor, divide, storeRoom, zeroStatus,
      Lantern.Proofs.X86_64.lantern_app_fork.i34, returnInstr,
      Lantern.Proofs.X86_64.lantern_app_fork.i36, Ea.addr, Ea.offset, inArg,
      p1.regs .rdi (by decide), p3.regs .rdi (by decide), p4.regs .rsi (by decide),
      outArg, p6.regs .rsp (by decide), ← BitVec.ofNat_add]
  · rw [obs]; rfl
  · intro ⟨s, i⟩ hs
    rw [obs] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h | h | h | h
    all_goals cases h
    · rfl
    · exact p1.regs _ (by decide)
    · exact p2.regs _ (by decide)
    · exact px.regs _ (by decide)
    · exact pc.regs _ (by decide)
    · exact p3.regs _ (by decide)
    · exact p4.regs _ (by decide)
    · exact p5.regs _ (by decide)
    · exact p6.regs _ (by decide)

private theorem viewAccess {a : Args} {m : Memory} (he : Entry m a)
    {off : Nat} (hoff : off + 8 ≤ viewBytes) {q : Val}
    (hq : q ∈ (DataAccess.mk false (addr (a.view + off)) 8).addresses) :
    spec.readable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hj' : j < 8 := List.mem_range.mp hj
  have hin : off + j < viewBytes := by
    change off + 8 ≤ 24 at hoff
    change off + j < 24
    omega
  change Within a.view viewBytes _
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add he.viewFit hin

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : spec.writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)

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
  rcases hraw with rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite]; exact viewAccess he (off := 16) (by decide) hp
  · rw [← hwrite]; exact viewAccess he (off := 0) (by decide) hp
  · rw [← hwrite]; exact viewAccess he (off := 8) (by decide) hp
  · rw [← hwrite]; exact writeAccess he hp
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

theorem equal : spec.Equal .x86_64 stepBound machine := by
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

theorem publicTrace : spec.PublicTrace machine := by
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

abbrev ControlTrace : Prop := SeenBitsRoom.ControlTrace machine controlExecution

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
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.mainnet, 0x20000, 120, 0x20018, 0x30000⟩
  let stored := [(0, 120), (8, 120), (24, 120), (40, 120), (56, 120), (80, 112),
                 (88, 1), (96, 120)]
  let mem : Mem :=
    { bytes := (mkCodeMem base bytes0).bytes ++ stored.map
        (fun (i, b) => (addr (args.seen + i), BitVec.ofNat 8 b)) }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.view)).set .rsi (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, bytes0.size, fetchAt bytes0 instrAt base, bytesLoaded bytes0 base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    · constructor <;> try unfold Fits
      all_goals decide +kernel
    all_goals first | rfl | (unfold Fits; decide) | (unfold Apart; decide) | decide
  have hload : bytesLoaded bytes0 base mem := by
    refine ⟨by decide, ?_⟩
    decide
  have hstack (q : Val) (h : stack e q) : 0x10008 ≤ q.toNat ∧ q.toNat < 0x10010 := by
    change (q - (0x10008#64 + 8 - 8#64)).toNat < 8 at h
    rw [show (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 from rfl] at h
    bv_omega
  refine ⟨e, mem.read, args, ent, ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_, ?_⟩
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
      · change ¬((p - 0x1000#64).toNat < bytes0.size)
        rw [bodySize]; bv_omega
      · change ¬Within 0x20018 24 p; unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < bytes0.size)
      rw [bodySize]; bv_omega
  · intro p hp
    change Within 0x20000 120 p at hp
    exact ⟨trivial, fun hs => by have := hstack p hs; unfold Within at hp; omega⟩

end Lantern.X86_64.lantern_seen_bits_room
