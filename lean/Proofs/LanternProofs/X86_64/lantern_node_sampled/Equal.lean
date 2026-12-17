import LanternReference.NodeSampled
import LanternModels.X86_64.lantern_node_sampledImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_node_sampled

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSampled Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5500000

abbrev imageBytes := lantern_node_sampled.bytes0

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 13

private def getBase : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩
private def getRel : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 8 }), 4⟩
private def getIndex : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩
private def cmpHigh : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 128), 7⟩
private def high : Instr := ⟨.cmov .b .q .rax (.reg .r9), 4⟩
private def cmpLow : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 64), 4⟩
private def low : Instr := ⟨.cmov .b .q .rax (.reg .r8), 4⟩
private def dynamicR : Instr := ⟨.shift .shr .q (.reg .rax) .cl, 3⟩
private def mask : Instr := ⟨.bin .and .q (.reg .rax) (.imm 1),4⟩
private def storeRoom : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36


def program : List (Nat × Instr × List UInt8) :=
  [(0, getBase, [0x4c, 0x8b, 0x07]),
   (3, getRel, [0x4c, 0x8b, 0x4f, 0x08]),
   (7, getIndex, [0x48, 0x8b, 0x0e]),
   (10, zeroStatus, [0x31, 0xc0]),
   (12, cmpHigh, [0x48, 0x81, 0xf9, 0x80, 0x00, 0x00, 0x00]),
   (19, high, [0x49, 0x0f, 0x42, 0xc1]),
   (23, cmpLow, [0x48, 0x83, 0xf9, 0x40]),
   (27, low, [0x49, 0x0f, 0x42, 0xc0]),
   (31, dynamicR, [0x48, 0xd3, 0xe8]),
   (34, mask, [0x48, 0x83, 0xe0, 0x01]),
   (38, storeRoom, [0x48, 0x89, 0x02]),
   (41, zeroStatus, [0x31, 0xc0]),
   (43, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 44 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r9 → g ≠ .r8 → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r9 → g ≠ .r8 → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd hi => (regs g hg hc hd hi).trans (h.regs g hg hc hd hi),
    direction.trans h.direction, fp.trans h.fp⟩


private theorem getBaseStep {s : Cpu} (h : s.ms = none) :
    X86.step getBase s =
      (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi + 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, getBase, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]


private theorem getRelStep {s : Cpu} (h : s.ms = none) :
    X86.step getRel s =
      (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdi + 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, getRel, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]


private theorem getIndexStep {s : Cpu} (h : s.ms = none) :
    X86.step getIndex s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rsi + 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, getIndex, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]


private theorem highStep (s : Cpu) (h : Live s) :
    step high s =
      (s.setReg .q .rax (if Cc.eval .b s.flags then s.regs.get .r9 else s.regs.get .rax)).setRip
        (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, high, hlive, Op.lockIllegal, Cpu.readOperand, getReg_q]


private theorem lowStep (s : Cpu) (h : Live s) :
    step low s =
      (s.setReg .q .rax (if Cc.eval .b s.flags then s.regs.get .r8 else s.regs.get .rax)).setRip
        (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, low, hlive, Op.lockIllegal, Cpu.readOperand, getReg_q]


private theorem ccBelow (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def]

private theorem chooseVal (P : Prop) [Decidable P] (x y : Val) :
    (if decide P then x else y) = (if P then x else y) := by by_cases hp : P <;> simp [hp]


private abbrev get (s : Cpu) (r : GPR) := s.regs.get r
private abbrev put (s : Cpu) (r : GPR) (v : Val) := s.setReg .q r v
private abbrev advance (s : Cpu) (n : Nat) := s.setRip (s.rip + addr n)
private def shifted (s : Cpu) (kind : ShiftKind) (reg : GPR) (count : Nat) (value : Val) (len : Nat) : Cpu :=
  advance { put s reg value with
    flags := Flags.shiftFlags kind .q (s.regs.get reg) value count
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } len


private def byCountR (s : Cpu) (n : Nat) :=
  if n = 0 then advance (put s .rax (get s .rax)) 3
  else shifted s .shr .rax n (get s .rax >>> n) 3


private theorem dynamicRStep (s : Cpu) (h : Live s) :
    step dynamicR s = byCountR s ((get s .rcx).toNat % 64) := by
  let bits := (s.getReg .b .rcx).setWidth 8
  have eq : Flags.shiftCount .q bits = (get s .rcx).toNat % 64 := by
    change ((s.getReg .b .rcx).setWidth 8).toNat % 64 = _
    simp only [Cpu.getReg, Value.trunc, BitVec.toNat_setWidth, BitVec.toNat_and, get,ite_eq_right (by decide : ¬false = true),
      show Size.b.mask.toNat = 2^8-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    omega
  have same : step dynamicR s = step ⟨.shift .shr .q (.reg .rax) (.imm8 bits),3⟩ s := by
    simp [dynamicR, step, bits, h]
  rw [same,← eq,byCountR]
  split
  next hz =>
    rw [step_shift_reg_zero _ _ _ _ h hz]
    simp only [getReg_q,trunc_q,Value.writeView,BitVec.ushiftRight_zero]
    rfl
  next hn =>
    rw [step_shift_reg_nonzero _ _ _ _ h hn]
    simp only [getReg_q,trunc_q,Value.writeView]
    rfl


private theorem dynamicRWrite {e : Env} {s b : Cpu} {i : Nat} {mem : Mem}
    (h : At e s i mem) (hb : b = step dynamicR s) :
    At e b (i+3) mem ∧ b.regs.get .rax = (s.regs.get .rax >>> ((s.regs.get .rcx).toNat % 64)) ∧
      ∀ g, g ≠ .rax → b.regs.get g = s.regs.get g := by
  have eq : step dynamicR s = byCountR s ((s.regs.get .rcx).toNat % 64) := dynamicRStep s h.live
  rw [hb,eq]
  unfold byCountR
  split
  · rename_i hz
    rw [hz]
    simp only [BitVec.shiftLeft_zero,BitVec.ushiftRight_zero]
    refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,rfl,?_⟩
    · intro g h8 _ _ _
      cases g <;> rfl
    · intro g hg
      cases g <;> rfl
  refine ⟨h.same (len := 3) h.live rfl rfl ?_ rfl rfl,?_,?_⟩
  · intro g h8 _ _ _
    cases g <;> first | rfl | exact (h8 rfl).elim
  · rfl
  · intro g hg
    cases g <;> first | rfl | exact (hg rfl).elim


private theorem maskStep {s : Cpu} (h : s.ms = none) :
    step mask s =
      ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax &&& 1) s.undefBit.1 s.flags)).setReg
        .q .rax (s.regs.get .rax &&& 1)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,mask,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
    Cpu.writeOperand,trunc_q]

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step storeRoom s =
      (s.writeMem .q (s.regs.get .rdx) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, storeRoom, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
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
  [⟨false, addr (a.view + 0), 8⟩, ⟨false, addr (a.view + 8), 8⟩, ⟨false, addr a.index, 8⟩, ⟨true, addr a.out, 8⟩,
   ⟨false, e.cpu.regs.get .rsp, 8⟩]

private theorem traceCloses (e : Env) : closes 0 (trace e) = true := rfl

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e) (hl : bytesLoaded (imageBytes) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt) off = some i)
    (fits : off + i.len ≤ (imageBytes).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes) (instrAt) e.base s off i hl pc hi fits (by have := bodySize; omega)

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

  have indexArg : e.cpu.regs.get .rsi = addr a.index := hadm.argValues 1 (by simp [argsList])
  have outArg : e.cpu.regs.get .rdx = addr a.out := hadm.argValues 2 (by simp [argsList])
  let idx := addr (u64At m a.index)
  let base := addr (u64At m a.view)
  let rel := addr (u64At m (a.view + 8))
  let value := pick m a
  let postMem := e.cpu.mem.writeSize .q (addr a.out) value

  obtain ⟨s1, h1⟩ : ∃ b, b = X86.step getBase e.cpu := ⟨_,rfl⟩
  have m1 := getBaseStep init.live
  have p1 : At e s1 3 e.cpu.mem := by
    rw [h1,m1]
    refine init.same (len := 3) init.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (hd rfl).elim
  have r8_1 : s1.regs.get .r8 = base := by
    rw [h1,m1,Cpu.setRip_regs,setReg_q_same,init.memory,viewArg,
      show addr a.view + 0 = addr (a.view + 0) by unfold addr;rw [BitVec.ofNat_add];rfl]
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory (show Fits (a.view + 0) 8 by have := he.viewFit;unfold Fits at this ⊢;omega)
  obtain ⟨s2, h2⟩ : ∃ b, b = X86.step getRel s1 := ⟨_,rfl⟩
  have m2 := getRelStep p1.live
  have p2 : At e s2 7 e.cpu.mem := by
    rw [h2,m2]
    refine p1.same (len := 4) p1.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (hc rfl).elim
  have r8_2 : s2.regs.get .r8 = base := by rw [h2,m2]; exact r8_1
  have r9_2 : s2.regs.get .r9 = rel := by
    rw [h2,m2,Cpu.setRip_regs,setReg_q_same,p1.memory,p1.regs .rdi (by decide) (by decide) (by decide) (by decide), viewArg,
      show addr a.view + 8 = addr (a.view + 8) by unfold addr;rw [BitVec.ofNat_add];rfl]
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory (show Fits (a.view + 8) 8 by have := he.viewFit;unfold Fits at this ⊢;omega)
  obtain ⟨s3, h3⟩ : ∃ b, b = X86.step getIndex s2 := ⟨_,rfl⟩
  have m3 := getIndexStep p2.live
  have p3 : At e s3 10 e.cpu.mem := by
    rw [h3,m3]
    refine p2.same (len := 3) p2.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (hb rfl).elim
  have r8_3 : s3.regs.get .r8 = base := by rw [h3,m3]; exact r8_2
  have r9_3 : s3.regs.get .r9 = rel := by rw [h3,m3]; exact r9_2
  have rcx_3 : s3.regs.get .rcx = idx := by
    rw [h3,m3,Cpu.setRip_regs,setReg_q_same,p2.memory,p2.regs .rsi (by decide) (by decide) (by decide) (by decide), indexArg,
      show addr a.index + 0 = addr (a.index + 0) by unfold addr;rw [BitVec.ofNat_add];rfl]
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory (show Fits (a.index + 0) 8 by have := he.indexFit;unfold Fits at this ⊢;omega)
  obtain ⟨s4, h4⟩ : ∃ b, b = X86.step zeroStatus s3 := ⟨_,rfl⟩
  have hstep4 := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s3 p3.live
  rw [← show s4 = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i34 s3 from h4] at hstep4
  obtain ⟨l4, m4, pc4, df4, rax_4, g4⟩ := hstep4
  have p4 : At e s4 12 e.cpu.mem := p3.same l4 pc4 m4 (fun g hr _ _ _ => g4 g hr) df4 (h4.symm ▸ zeroFP p3.live)
  have r8_4 : s4.regs.get .r8 = base := by exact (g4 .r8 (by decide)).trans r8_3
  have r9_4 : s4.regs.get .r9 = rel := by exact (g4 .r9 (by decide)).trans r9_3
  have rcx_4 : s4.regs.get .rcx = idx := by exact (g4 .rcx (by decide)).trans rcx_3
  obtain ⟨s5, h5⟩ : ∃ b, b = X86.step cmpHigh s4 := ⟨_,rfl⟩
  have m5 := X86.step_cmp_reg_imm (s := s4) (len := 7) .q .rcx 128 (by simp [X86.Live, Cpu.stopped, p4.live])
  change X86.step cmpHigh s4 = _ at m5
  have p5 : At e s5 19 e.cpu.mem := by
    rw [h5,m5]
    refine p4.same (len := 7) p4.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> rfl
  have cc5 : Cc.eval .b s5.flags = decide (idx < 128) := by
    rw [h5,m5]
    simp only [getReg_q,trunc_q]
    rw [ccBelow,rcx_4]
  have r8_5 : s5.regs.get .r8 = base := by rw [h5,m5]; exact r8_4
  have r9_5 : s5.regs.get .r9 = rel := by rw [h5,m5]; exact r9_4
  have rcx_5 : s5.regs.get .rcx = idx := by rw [h5,m5]; exact rcx_4
  have rax_5 : s5.regs.get .rax = 0 := by rw [h5,m5]; exact rax_4
  obtain ⟨s6, h6⟩ : ∃ b, b = X86.step high s5 := ⟨_,rfl⟩
  have m6 := highStep s5 p5.live
  have p6 : At e s6 23 e.cpu.mem := by
    rw [h6,m6]
    refine p5.same (len := 4) p5.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim
  have rax_6 : s6.regs.get .rax = if idx < 128 then rel else 0 := by
    rw [h6,m6,Cpu.setRip_regs,setReg_q_same,cc5,r9_5,rax_5]
    exact chooseVal _ _ _
  have r8_6 : s6.regs.get .r8 = base := by rw [h6,m6]; exact r8_5
  have rcx_6 : s6.regs.get .rcx = idx := by rw [h6,m6]; exact rcx_5
  obtain ⟨s7, h7⟩ : ∃ b, b = X86.step cmpLow s6 := ⟨_,rfl⟩
  have m7 := X86.step_cmp_reg_imm (s := s6) (len := 4) .q .rcx 64 (by simp [X86.Live, Cpu.stopped, p6.live])
  change X86.step cmpLow s6 = _ at m7
  have p7 : At e s7 27 e.cpu.mem := by
    rw [h7,m7]
    refine p6.same (len := 4) p6.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> rfl
  have cc7 : Cc.eval .b s7.flags = decide (idx < 64) := by
    rw [h7,m7]
    simp only [getReg_q,trunc_q]
    rw [ccBelow,rcx_6]
  have r8_7 : s7.regs.get .r8 = base := by rw [h7,m7]; exact r8_6
  have rcx_7 : s7.regs.get .rcx = idx := by rw [h7,m7]; exact rcx_6
  have rax_7 : s7.regs.get .rax = if idx < 128 then rel else 0 := by rw [h7,m7]; exact rax_6
  obtain ⟨s8, h8⟩ : ∃ b, b = X86.step low s7 := ⟨_,rfl⟩
  have m8 := lowStep s7 p7.live
  have p8 : At e s8 31 e.cpu.mem := by
    rw [h8,m8]
    refine p7.same (len := 4) p7.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim
  have rax_8 : s8.regs.get .rax = select base rel idx := by
    rw [h8,m8,Cpu.setRip_regs,setReg_q_same,cc7,r8_7,rax_7]
    exact chooseVal _ _ _
  have rcx_8 : s8.regs.get .rcx = idx := by rw [h8,m8]; exact rcx_7
  obtain ⟨s9, h9⟩ : ∃ b, b = X86.step dynamicR s8 := ⟨_,rfl⟩
  obtain ⟨p9,shift9,_⟩ := dynamicRWrite p8 h9
  have v9 : s9.regs.get .rax = select base rel idx >>> (idx.toNat % 64) := by
    rw [shift9,rax_8,rcx_8]
  obtain ⟨s10, h10⟩ : ∃ b, b = X86.step mask s9 := ⟨_,rfl⟩
  have m10 := maskStep p9.live
  have p10 : At e s10 38 e.cpu.mem := by
    rw [h10,m10]
    refine p9.same (len := 4) p9.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim
  have v10 : s10.regs.get .rax = value := by
    rw [h10,m10,Cpu.setRip_regs,setReg_q_same,v9]
    rfl
  obtain ⟨s11, h11⟩ : ∃ s11, s11 = X86.step storeRoom s10 := ⟨_, rfl⟩
  have hstep11 := storeStep p10.live
  have p11 : At e s11 41 postMem := by
    rw [h11, hstep11]
    refine ⟨p10.live, ?_, ?_, p10.regs, p10.direction, p10.fp⟩
    · change s10.rip + 3#64 = e.base + 41#64
      rw [p10.pc, BitVec.add_assoc]; rfl
    · change s10.mem.writeSize .q _ _ = _
      rw [p10.memory, p10.regs .rdx (by decide) (by decide) (by decide) (by decide), outArg, v10]
  obtain ⟨s12, h12⟩ : ∃ s12, s12 = X86.step zeroStatus s11 := ⟨_, rfl⟩
  have hstep12 := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s11 p11.live
  rw [← show s12 = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i34 s11 from h12] at hstep12
  obtain ⟨l12, m12, pc12, df12, v12, g12⟩ := hstep12
  have p12 : At e s12 43 postMem := p11.same l12 pc12 m12 (fun g hr _ _ _ => g12 g hr) df12 (h12.symm ▸ zeroFP p11.live)
  have hOut : ∀ q, ¬Within a.out 8 q → postMem.read q = e.cpu.mem.read q := by
    exact fun q hq => writeSize_q_unchanged _ _ _ he.outFits q hq
  have hpost : bytesLoaded (imageBytes) e.base postMem := by
    refine ⟨hcode.1, fun j => ⟨(hcode.2 j).1, ?_⟩⟩
    have inCode : Lantern.Proofs.X86_64.Contract.code e (e.base + addr j.val) := by
      unfold Lantern.Proofs.X86_64.Contract.code
      rw [hi.size, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have : j.val < (imageBytes).size := j.isLt; have := bodySize; omega)]
      exact j.isLt
    rw [hOut _ (fun hw => hadm.dataApart _ hw inCode)]
    exact (hcode.2 j).2
  have hreturnMem : s12.mem.readSize .q (s12.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p12.memory, p12.regs .rsp (by decide) (by decide) (by decide) (by decide)]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    exact hOut _ (fun hw => (hadm.stackApart _ (codeRetAddr e hi j hj)).2.2 hw)
  have hcan : canonical (s12.mem.readSize .q (s12.regs.get .rsp)) = true :=
    hreturnMem.symm ▸ hadm.returnCanonical
  obtain ⟨f, h13⟩ : ∃ f, f = X86.step returnInstr s12 := ⟨_, rfl⟩
  have hstep13 := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s12 p12.live hcan
  rw [← show f = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i36 s12 from h13] at hstep13
  obtain ⟨_, mf, pcf, dff, spf, gf⟩ := hstep13
  have mf' : f.mem = postMem := mf.trans p12.memory
  have haltStatus : (f.regs.get .rax).toNat = Status.OK := by
    change (f.regs.get .rax).toNat = 0
    rw [gf .rax (by decide), v12]; rfl
  have preserved : Returned e f := by
    refine ⟨pcf.trans hreturnMem, ?_, ?_, dff.trans p12.direction⟩
    · rw [spf, p12.regs .rsp (by decide) (by decide) (by decide) (by decide)]; rfl
    · intro g hg
      simp [sysvCalleeSaved] at hg
      have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .r9 ∧ g ≠ .r8 := by
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [gf g hr.1, p12.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2]
  have hrun : Run e.fetch e.cpu (trace e) f := by

    change Run e.fetch e.cpu
      [(e.base + addr 0, getBase),
       (e.base + addr 3, getRel),
       (e.base + addr 7, getIndex),
       (e.base + addr 10, zeroStatus),
       (e.base + addr 12, cmpHigh),
       (e.base + addr 19, high),
       (e.base + addr 23, cmpLow),
       (e.base + addr 27, low),
       (e.base + addr 31, dynamicR),
       (e.base + addr 34, mask),
       (e.base + addr 38, storeRoom),
       (e.base + addr 41, zeroStatus),
       (e.base + addr 43, returnInstr)] f
    rw [← init.pc, ← p1.pc, ← p2.pc, ← p3.pc, ← p4.pc, ← p5.pc, ← p6.pc, ← p7.pc, ← p8.pc, ← p9.pc, ← p10.pc, ← p11.pc, ← p12.pc]
    refine .step init.live (encodedFetch hi (init.memory ▸ hcode) init.pc rfl (by rw [bodySize]; decide)) ?_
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
    refine .step p11.live (encodedFetch hi (p11.memory ▸ hpost) p11.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h12]
    rw [h13]
    exact .step p12.live (encodedFetch hi (p12.memory ▸ hpost) p12.pc rfl (by rw [bodySize]; decide)) (.nil _)
  have obs : observe e.cpu ((trace e).map Prod.snd) =
      [(e.cpu, getBase), (s1, getRel), (s2, getIndex), (s3, zeroStatus), (s4, cmpHigh), (s5, high), (s6, cmpLow), (s7, low), (s8, dynamicR), (s9, mask), (s10, storeRoom), (s11, zeroStatus), (s12, returnInstr)] := by
    change observe e.cpu [getBase, getRel, getIndex, zeroStatus, cmpHigh, high, cmpLow, low, dynamicR, mask, storeRoom, zeroStatus, returnInstr] = _
    simp only [observe, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9, ← h10, ← h11, ← h12]
  refine ⟨f, hrun, traceCloses e, haltStatus, ⟨preserved, (h13.symm ▸ returnFP p12.live hcan).trans p12.fp⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · apply (result_iff he).mpr
    refine ⟨haltStatus, ?_⟩
    have hv : value.toNat = room m a := rfl
    rw [← hv]
    refine ⟨value.isLt, ?_⟩
    rw [mf']
    exact readLE_write8 e.cpu.mem a.out value he.outFits
  · intro q hq
    rw [mf', hOut q hq, hadm.memory]
  · rw [obs]
    simp [accessList, accessOf, accesses, dataAccesses, operandAccess, getBase, getRel, getIndex, cmpHigh, high, cmpLow, low, dynamicR, mask, storeRoom, zeroStatus, returnInstr,
      Lantern.Proofs.X86_64.lantern_app_fork.i34, returnInstr,
      Lantern.Proofs.X86_64.lantern_app_fork.i36, Ea.addr, Ea.offset, viewArg,
      p1.regs .rdi (by decide) (by decide) (by decide) (by decide), p2.regs .rsi (by decide) (by decide) (by decide) (by decide), indexArg, p10.regs .rdx (by decide) (by decide) (by decide) (by decide), outArg, p12.regs .rsp (by decide) (by decide) (by decide) (by decide), addr, BitVec.ofNat_add]
  · rw [obs]; rfl
  · intro ⟨s, i⟩ hs
    rw [obs] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h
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
private theorem viewAccess {a : Args} {m : Memory} (he : Entry m a)
    {off : Nat} (hoff : off + 8 ≤ 16) {q : Val}
    (hq : q ∈ (DataAccess.mk false (addr (a.view + off)) 8).addresses) :
    spec.readable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hj' : j < 8 := List.mem_range.mp hj
  have hin : off + j < 16 := by
    change off + 8 ≤ 16 at hoff
    omega
  left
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
  · rw [← hwrite]; exact viewAccess he (off := 0) (by decide) hp
  · rw [← hwrite]; exact viewAccess he (off := 8) (by decide) hp
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (within_of_add he.indexFit (List.mem_range.mp hj))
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
            steps := Nat.le_refl _ }, habi⟩

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, Lantern.Proofs.X86_64.Contract.code, base, text, bound, sp]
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

abbrev ControlTrace : Prop := Lantern.Reference.NodeSampled.ControlTrace machine controlExecution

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
  let args : Args := ⟨0x20038, 0x20048, 0x30000⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := (((Regs.set default .rdi (addr args.view)).set .rsi (addr args.index)).set .rdx (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide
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
      rcases hi with rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases h with rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 16 p ∨ Within 0x20048 8 p); unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.lantern_node_sampled
