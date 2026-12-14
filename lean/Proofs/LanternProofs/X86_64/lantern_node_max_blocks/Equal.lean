import LanternReference.NodeMaxBlocks
import LanternModels.X86_64.lantern_node_max_blocksImage
import LanternProofs.NodeForkLimit.Arithmetic
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_node_max_blocks

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeForkLimit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1500000

private abbrev k := Kind.blocks

abbrev imageBytes := lantern_node_max_blocks.bytes0

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 13

private def inWord (off : Val) : Operand := .mem { base := some .rdi, disp := off }
private def loadStride : Instr := ⟨.mov .q (.reg .rax) (inWord 0), 3⟩
private abbrev subtract := Lantern.Proofs.X86_64.lantern_app_store_slot.binImm .sub .rax 88
private def shift : Instr := Lantern.Proofs.X86_64.lantern_app_fork.shift .rax 3
private def loadFork : Instr := ⟨.mov .q (.reg .rdx) (inWord 8), 4⟩
private def getEarly : Instr := ⟨.mov .d (.reg .rcx) (.imm 1024), 5⟩
private def getLate : Instr := ⟨.mov .d (.reg .rdx) (.imm 128), 5⟩
private abbrev cmpFork := Lantern.Proofs.X86_64.lantern_api_pending_kind.cmp 4
private def selectFork : Instr := ⟨.cmov .ae .q .rcx (.reg .rdx), 4⟩
private abbrev compareLimit := Lantern.Proofs.X86_64.lantern_app_store_slot.binReg .cmp .rax .rcx
private def selectCount : Instr := ⟨.cmov .a .q .rax (.reg .rcx), 4⟩
private def storeRoom : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, loadStride, [0x48, 0x8b, 0x07]),
   (3, subtract, [0x48, 0x83, 0xe8, 0x58]),
   (7, shift, [0x48, 0xc1, 0xe8, 0x03]),
   (11, loadFork, [0x48, 0x8b, 0x57, 0x08]),
   (15, getEarly, [0xb9, 0x00, 0x04, 0x00, 0x00]),
   (20, cmpFork, [0x48, 0x83, 0xfa, 0x04]),
   (24, getLate, [0xba, 0x80, 0x00, 0x00, 0x00]),
   (29, selectFork, [0x48, 0x0f, 0x43, 0xca]),
   (33, compareLimit, [0x48, 0x39, 0xc8]),
   (36, selectCount, [0x48, 0x0f, 0x47, 0xc1]),
   (40, storeRoom, [0x48, 0x89, 0x06]),
   (43, zeroStatus, [0x31, 0xc0]),
   (45, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 46 := by decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes) (instrAt) e.base
  loaded : e.loaded = bytesLoaded (imageBytes) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) ((spec k).readable m a) ((spec k).writable m a) e m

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
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rdi → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rdi → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd hi => (regs g hg hc hd hi).trans (h.regs g hg hc hd hi),
    direction.trans h.direction, fp.trans h.fp⟩

private theorem loadStrideStep {s : Cpu} (h : s.ms = none) :
    X86.step loadStride s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, loadStride, inWord, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem loadForkStep {s : Cpu} (h : s.ms = none) :
    X86.step loadFork s =
      (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rdi + 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, loadFork, inWord, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem subtractStep (s : Cpu) (h : Live s) :
    step subtract s = Lantern.Proofs.X86_64.lantern_app_store_slot.subResult s .rax 88 4 := by
  rw [step_sub_reg_imm _ _ _ h, getReg_q]
  simp [Lantern.Proofs.X86_64.lantern_app_store_slot.subResult, Flags.subResult, Value.writeView]

private theorem getEarlyStep (s : Cpu) (live : Live s) :
    step getEarly s = (s.setReg .q .rcx 1024).setRip (s.rip + 5) := by
  unfold getEarly
  rw [step_mov_reg_imm .d .rcx _ live]
  rfl

private theorem getLateStep (s : Cpu) (live : Live s) :
    step getLate s = (s.setReg .q .rdx 128).setRip (s.rip + 5) := by
  unfold getLate
  rw [step_mov_reg_imm .d .rdx _ live]
  rfl

private theorem forkStep (s : Cpu) (h : Live s) :
    step selectFork s =
      (s.setReg .q .rcx (if Cc.eval .ae s.flags then s.regs.get .rdx else s.regs.get .rcx)).setRip
        (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, selectFork, hlive, Op.lockIllegal, Cpu.readOperand, getReg_q]

private theorem selectStep (s : Cpu) (h : Live s) :
    step selectCount s =
      (s.setReg .q .rax (if Cc.eval .a s.flags then s.regs.get .rcx else s.regs.get .rax)).setRip
        (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, selectCount, hlive, Op.lockIllegal, Cpu.readOperand, getReg_q]

private theorem cc_a_cmp_q (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q, uval_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    beq_eq_false_iff_ne]
  constructor
  · rintro ⟨hnlt, hne⟩
    have hne' : a ≠ b := fun he => hne (by rw [he, BitVec.sub_self]; rfl)
    have hne_nat : a.toNat ≠ b.toNat := fun h => hne' (BitVec.eq_of_toNat_eq h)
    omega
  · intro hgt
    refine ⟨by omega, ?_⟩
    intro h0
    have he : a = b := by
      have := congrArg (· + b) h0
      simpa [BitVec.sub_add_cancel, BitVec.zero_add] using this
    have he_nat := congrArg BitVec.toNat he
    omega
private theorem chooseVal (P : Prop) [Decidable P] (x y : Val) :
    (if decide P then x else y) = (if P then x else y) := by by_cases hp : P <;> simp [hp]

private theorem cc_ae (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b ≤ a) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.le_def]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step storeRoom s =
      (s.writeMem .q (s.regs.get .rsi) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, storeRoom, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

private theorem shiftStep (s : Cpu) (h : s.ms = none) :
    let t := X86.step shift s
    t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + 4#64 ∧
      t.flags.df = s.flags.df ∧ t.regs.get .rax = s.regs.get .rax >>> 3 ∧
      (∀ g, g ≠ .rax → t.regs.get g = s.regs.get g) := by
  have live : X86.Live s := by simp [X86.Live, Cpu.stopped, h]
  have hs := X86.step_shift_reg_nonzero .shr .q .rax 3#8 (len := 4) live (by decide)
  change X86.step shift s = _ at hs
  rw [hs]
  simp only [show Flags.shiftCount .q 3#8 = 3 from rfl, trunc_q, getReg_q]
  refine ⟨h, trivial, trivial, rfl, ?_, ?_⟩
  · simp [Value.writeView, trunc_q, Regs.get_set_same]
  · intro g hg
    exact setReg_q_ne _ _ _ _ hg

private theorem shiftFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step shift s) = floatingState s := by
  have hlive : X86.Live s := by simp [X86.Live, Cpu.stopped, h]
  have hs := X86.step_shift_reg_nonzero .shr .q .rax 3#8 (len := 4) hlive (by decide)
  change X86.step shift s = _ at hs
  rw [hs]
  rfl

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
  [⟨false, addr (a.view + 0), 8⟩, ⟨false, addr (a.view + 8), 8⟩, ⟨true, addr a.out, 8⟩,
   ⟨false, e.cpu.regs.get .rsp, 8⟩]

private theorem traceCloses (e : Env) : closes 0 (trace e) = true := rfl

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e) (hl : bytesLoaded (imageBytes) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt) off = some i)
    (fits : off + i.len ≤ (imageBytes).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes) (instrAt) e.base s off i hl pc hi fits (by have := bodySize; omega)

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry k m a) (ha : admitted e m a) :
    ∃ f, Run e.fetch e.cpu (trace e) f ∧ closes 0 (trace e) = true ∧
      (f.regs.get .rax).toNat = Status.OK ∧ (machine).returned e f ∧
      (spec k).result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬(spec k).writable m a q → f.mem.read q = m q) ∧
      accessList (observe e.cpu ((trace e).map Prod.snd)) = accesses e a ∧
      calls e (observe e.cpu ((trace e).map Prod.snd)) = [] ∧
      (∀ s ∈ observe e.cpu ((trace e).map Prod.snd), s.1.regs.get .rsp = e.cpu.regs.get .rsp) := by
  obtain ⟨hi, hadm⟩ := ha
  have init : At e e.cpu 0 e.cpu.mem :=
    ⟨hadm.live, by rw [← hi.offset]; exact hadm.pc, rfl, fun _ _ _ _ _ => rfl, hadm.direction, rfl⟩
  have hcode : bytesLoaded (imageBytes) e.base e.cpu.mem := hi.loaded ▸ hadm.loaded
  have outArg : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  have inArg : e.cpu.regs.get .rdi = addr a.view := hadm.argValues 0 (by simp [argsList])
  let stride := addr (u64At m a.view)
  let slots := (stride - 88) >>> 3
  let fno := addr (u64At m (a.view + 8))
  let lo := addr (early k m a)
  let hiVal := addr (late k m a)
  let bound := if addr (cutoff k) ≤ fno then hiVal else lo
  let value := if bound ≤ test k slots then times k bound else slots
  let postMem := e.cpu.mem.writeSize .q (addr a.out) value
  obtain ⟨s1, h1⟩ : ∃ s1, s1 = X86.step loadStride e.cpu := ⟨_, rfl⟩
  have m1 := loadStrideStep init.live
  have p1 : At e s1 3 e.cpu.mem := by
    rw [h1, m1]
    refine init.same (len := 3) init.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have rdi1 : s1.regs.get .rdi = addr a.view := by
    rw [h1, m1]; exact inArg
  have rax1 : s1.regs.get .rax = stride := by
    rw [h1, m1, Cpu.setRip_regs, setReg_q_same, init.memory, inArg,
      show addr a.view + 0 = addr (a.view + 0) by unfold addr; rw [BitVec.ofNat_add]; rfl]
    have hf : Fits (a.view + 0) 8 := by
      have hv := he.viewFit
      change Fits a.view 16 at hv
      unfold Fits at hv ⊢
      omega
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory hf
  obtain ⟨s2, h2⟩ : ∃ s2, s2 = X86.step subtract s1 := ⟨_, rfl⟩
  have m2 := subtractStep s1 p1.live
  have p2 : At e s2 7 e.cpu.mem := by
    rw [h2, m2]
    refine p1.same (len := 4) p1.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have rdi2 : s2.regs.get .rdi = addr a.view := by
    rw [h2, m2]; exact rdi1
  have rax2 : s2.regs.get .rax = stride - 88 := by
    rw [h2, m2, ← rax1]; rfl
  obtain ⟨s3, h3⟩ : ∃ s3, s3 = X86.step shift s2 := ⟨_, rfl⟩
  have m3 := shiftStep s2 p2.live
  rw [← h3] at m3
  obtain ⟨l3, mem3, pc3, df3, v3, g3⟩ := m3
  have p3 : At e s3 11 e.cpu.mem :=
    p2.same (len := 4) l3 pc3 mem3 (fun g ha hc hd hi => g3 g ha) df3 (h3.symm ▸ shiftFP p2.live)
  have rdi3 : s3.regs.get .rdi = addr a.view := by
    rw [g3 _ (by decide), rdi2]
  have rax3 : s3.regs.get .rax = slots := by
    rw [v3, rax2]
    <;> rfl
  obtain ⟨s4, h4⟩ : ∃ s4, s4 = X86.step loadFork s3 := ⟨_, rfl⟩
  have m4 := loadForkStep p3.live
  have p4 : At e s4 15 e.cpu.mem := by
    rw [h4, m4]
    refine p3.same (len := 4) p3.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have rdi4 : s4.regs.get .rdi = addr a.view := by
    rw [h4, m4]; exact rdi3
  have rax4 : s4.regs.get .rax = slots := by
    rw [h4, m4]; exact rax3
  have rdx4 : s4.regs.get .rdx = fno := by
    rw [h4, m4, Cpu.setRip_regs, setReg_q_same, p3.memory, rdi3,
      show addr a.view + 8 = addr (a.view + 8) by unfold addr; rw [BitVec.ofNat_add]; rfl]
    have hf : Fits (a.view + 8) 8 := by
      have hv := he.viewFit
      change Fits a.view 16 at hv
      unfold Fits at hv ⊢
      omega
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory hf
  obtain ⟨s5, h5⟩ : ∃ s5, s5 = X86.step getEarly s4 := ⟨_, rfl⟩
  have m5 := getEarlyStep s4 p4.live
  have p5 : At e s5 20 e.cpu.mem := by
    rw [h5, m5]
    refine p4.same (len := 5) p4.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have rdi5 : s5.regs.get .rdi = addr a.view := by
    rw [h5, m5]; exact rdi4
  have rax5 : s5.regs.get .rax = slots := by
    rw [h5, m5]; exact rax4
  have rdx5 : s5.regs.get .rdx = fno := by
    rw [h5, m5]; exact rdx4
  have rcx5 : s5.regs.get .rcx = lo := by
    rw [h5, m5]; rfl
  obtain ⟨s6, h6⟩ : ∃ s6, s6 = X86.step cmpFork s5 := ⟨_, rfl⟩
  have m6 := Lantern.Proofs.X86_64.lantern_api_pending_kind.cmpStep s5 4 p5.live
  have p6 : At e s6 24 e.cpu.mem := by
    rw [h6, m6]
    refine p5.same (len := 4) p5.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have forkFlags0 : Cc.eval .ae s6.flags = decide (addr (cutoff k) ≤ fno) := by
    rw [h6, m6]
    change Cc.eval .ae (Flags.sub .q (s5.regs.get .rdx) 4 s5.flags) = _
    rw [cc_ae, rdx5]
    <;> rfl
  have rdi6 : s6.regs.get .rdi = addr a.view := by
    rw [h6, m6]; exact rdi5
  have rax6 : s6.regs.get .rax = slots := by
    rw [h6, m6]; exact rax5
  have rdx6 : s6.regs.get .rdx = fno := by
    rw [h6, m6]; exact rdx5
  have rcx6 : s6.regs.get .rcx = lo := by
    rw [h6, m6]; exact rcx5
  obtain ⟨s7, h7⟩ : ∃ s7, s7 = X86.step getLate s6 := ⟨_, rfl⟩
  have m7 := getLateStep s6 p6.live
  have p7 : At e s7 29 e.cpu.mem := by
    rw [h7, m7]
    refine p6.same (len := 5) p6.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have forkFlags : Cc.eval .ae s7.flags = decide (addr (cutoff k) ≤ fno) := by
    rw [h7, m7]; exact forkFlags0
  have rdi7 : s7.regs.get .rdi = addr a.view := by
    rw [h7, m7]; exact rdi6
  have rax7 : s7.regs.get .rax = slots := by
    rw [h7, m7]; exact rax6
  have rdx7 : s7.regs.get .rdx = hiVal := by
    rw [h7, m7]; rfl
  have rcx7 : s7.regs.get .rcx = lo := by
    rw [h7, m7]; exact rcx6
  obtain ⟨s8, h8⟩ : ∃ s8, s8 = X86.step selectFork s7 := ⟨_, rfl⟩
  have m8 := forkStep s7 p7.live
  have p8 : At e s8 33 e.cpu.mem := by
    rw [h8, m8]
    refine p7.same (len := 4) p7.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have rax8 : s8.regs.get .rax = slots := by
    rw [h8, m8]; exact rax7
  have rcx8 : s8.regs.get .rcx = bound := by
    rw [h8, m8, Cpu.setRip_regs, setReg_q_same, forkFlags, rdx7, rcx7]
    exact chooseVal _ _ _
  obtain ⟨s9, h9⟩ : ∃ s9, s9 = X86.step compareLimit s8 := ⟨_, rfl⟩
  have m9 := Lantern.Proofs.X86_64.lantern_app_store_slot.cmpStep s8 .rax .rcx p8.live
  have p9 : At e s9 36 e.cpu.mem := by
    rw [h9, m9]
    refine p8.same (len := 3) p8.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have limitFlags : Cc.eval .a s9.flags = decide (bound.toNat < slots.toNat) := by
    rw [h9, m9]
    change Cc.eval .a (Flags.sub .q (s8.regs.get .rax) (s8.regs.get .rcx) s8.flags) = _
    rw [cc_a_cmp_q, rax8, rcx8]
  have rax9 : s9.regs.get .rax = slots := by
    rw [h9, m9]; exact rax8
  have rcx9 : s9.regs.get .rcx = bound := by
    rw [h9, m9]; exact rcx8
  obtain ⟨s10, h10⟩ : ∃ s10, s10 = X86.step selectCount s9 := ⟨_, rfl⟩
  have m10 := selectStep s9 p9.live
  have p10 : At e s10 40 e.cpu.mem := by
    rw [h10, m10]
    refine p9.same (len := 4) p9.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have v10 : s10.regs.get .rax = value := by
    rw [h10, m10, Cpu.setRip_regs, setReg_q_same, limitFlags, rcx9, rax9]
    rw [chooseVal]
    change (if bound.toNat < slots.toNat then bound else slots) = _
    unfold value
    change _ = if bound ≤ slots then bound else slots
    by_cases h : bound = slots
    · simp [h]
    have hn : bound.toNat ≠ slots.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    simp only [BitVec.le_def, show bound.toNat < slots.toNat ↔ bound.toNat ≤ slots.toNat by omega]
  obtain ⟨s11, h11⟩ : ∃ s11, s11 = X86.step storeRoom s10 := ⟨_, rfl⟩
  have hstep11 := storeStep p10.live
  have p11 : At e s11 43 postMem := by
    rw [h11, hstep11]
    refine ⟨p10.live, ?_, ?_, p10.regs, p10.direction, p10.fp⟩
    · change s10.rip + 3#64 = e.base + 43#64
      rw [p10.pc, BitVec.add_assoc]; rfl
    · change s10.mem.writeSize .q _ _ = _
      rw [p10.memory, p10.regs .rsi (by decide) (by decide) (by decide) (by decide), outArg, v10]
  obtain ⟨s12, h12⟩ : ∃ s12, s12 = X86.step zeroStatus s11 := ⟨_, rfl⟩
  have hstep12 := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s11 p11.live
  rw [← show s12 = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i34 s11 from h12] at hstep12
  obtain ⟨l12, m12, pc12, df12, v12, g12⟩ := hstep12
  have p12 : At e s12 45 postMem := p11.same l12 pc12 m12 (fun g hr _ _ _ => g12 g hr) df12 (h12.symm ▸ zeroFP p11.live)
  have hOut : ∀ q, ¬Within a.out 8 q → postMem.read q = e.cpu.mem.read q := by
    exact fun q hq => writeSize_q_unchanged _ _ _ he.outFits q hq
  have hpost : bytesLoaded (imageBytes) e.base postMem := by
    refine ⟨hcode.1, fun j => ⟨(hcode.2 j).1, ?_⟩⟩
    have inCode : code e (e.base + addr j.val) := by
      unfold code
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
      have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdx ∧ g ≠ .rdi := by
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [gf g hr.1, p12.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2]
  have hrun : Run e.fetch e.cpu (trace e) f := by
    change Run e.fetch e.cpu
      [(e.base + addr 0, loadStride),
       (e.base + addr 3, subtract),
       (e.base + addr 7, shift),
       (e.base + addr 11, loadFork),
       (e.base + addr 15, getEarly),
       (e.base + addr 20, cmpFork),
       (e.base + addr 24, getLate),
       (e.base + addr 29, selectFork),
       (e.base + addr 33, compareLimit),
       (e.base + addr 36, selectCount),
       (e.base + addr 40, storeRoom),
       (e.base + addr 43, zeroStatus),
       (e.base + addr 45, returnInstr)] f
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
      [(e.cpu, loadStride), (s1, subtract), (s2, shift), (s3, loadFork), (s4, getEarly), (s5, cmpFork), (s6, getLate), (s7, selectFork), (s8, compareLimit), (s9, selectCount), (s10, storeRoom), (s11, zeroStatus), (s12, returnInstr)] := by
    change observe e.cpu [loadStride, subtract, shift, loadFork, getEarly, cmpFork, getLate, selectFork, compareLimit, selectCount, storeRoom, zeroStatus, returnInstr] = _
    simp only [observe, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9, ← h10, ← h11, ← h12]
  refine ⟨f, hrun, traceCloses e, haltStatus, ⟨preserved, (h13.symm ▸ returnFP p12.live hcan).trans p12.fp⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · apply (result_iff k he).mpr
    refine ⟨haltStatus, ?_⟩
    have hv : value.toNat = room k m a := room_bv k he
    rw [← hv]
    refine ⟨value.isLt, ?_⟩
    rw [mf']
    exact readLE_write8 e.cpu.mem a.out value he.outFits
  · intro q hq
    rw [mf', hOut q hq, hadm.memory]
  · rw [obs]
    simp [accessList, accessOf, accesses, dataAccesses, operandAccess, inWord, loadStride, subtract, shift, loadFork, getEarly, cmpFork, getLate, selectFork, compareLimit, selectCount, storeRoom, zeroStatus, returnInstr,
      Lantern.Proofs.X86_64.lantern_api_pending_kind.cmp,
      Lantern.Proofs.X86_64.lantern_app_store_slot.binImm, Lantern.Proofs.X86_64.lantern_app_store_slot.binReg,
      compareLimit, selectCount, shift, Lantern.Proofs.X86_64.lantern_app_fork.shift, storeRoom, zeroStatus,
      Lantern.Proofs.X86_64.lantern_app_fork.i34, returnInstr,
      Lantern.Proofs.X86_64.lantern_app_fork.i36, Ea.addr, Ea.offset, inArg,
      rdi3, p10.regs .rsi (by decide) (by decide) (by decide) (by decide), outArg, p12.regs .rsp (by decide) (by decide) (by decide) (by decide), addr, BitVec.ofNat_add]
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

private theorem viewAccess {a : Args} {m : Memory} (he : Entry k m a)
    {off : Nat} (hoff : off + 8 ≤ (viewBytes k)) {q : Val}
    (hq : q ∈ (DataAccess.mk false (addr (a.view + off)) 8).addresses) :
    (spec k).readable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hj' : j < 8 := List.mem_range.mp hj
  have hin : off + j < (viewBytes k) := by
    change off + 8 ≤ 16 at hoff
    change off + j < 16
    omega
  change Within a.view (viewBytes k) _
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add he.viewFit hin

private theorem writeAccess {a : Args} {m : Memory} (he : Entry k m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : (spec k).writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry k m a) (hacc : accessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then (spec k).writable m a q else (spec k).readable m a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have hraw := (List.mem_filter.mp hx).1
  clear hx hq
  simp only [accesses, List.mem_cons, List.not_mem_nil, or_false] at hraw
  rcases hraw with rfl | rfl | rfl | rfl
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

theorem equal : (spec k).Equal .x86_64 stepBound (machine) := by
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

theorem publicTrace : (spec k).PublicTrace (machine) := by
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

abbrev ControlTrace : Prop := Lantern.Reference.NodeForkLimit.ControlTrace k machine controlExecution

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
theorem nonVacuity : ∃ e m a, (spec k).entry m a ∧ (machine).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.mainnet, 0x20038, 0x30000⟩
  let mem : Mem := { bytes := (mkCodeMem base (imageBytes)).bytes ++ [(addr args.view, 88)] }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.view)).set .rsi (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes).size, fetchAt (imageBytes) (instrAt) base, bytesLoaded (imageBytes) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry k mem.read args := by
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
      · change ¬Within 0x20038 16 p; unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.lantern_node_max_blocks
