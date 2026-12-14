import LanternReference.NodeMaxBlobs
import LanternModels.X86_64.lantern_node_max_blobsImage
import LanternProofs.NodeForkLimit.Arithmetic
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_node_max_blobs

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeForkLimit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1500000

private abbrev k := Kind.blobs

abbrev imageBytes := lantern_node_max_blobs.bytes0

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 17

private def inWord (off : Val) : Operand := .mem { base := some .rdi, disp := off }
private def loadStride : Instr := ⟨.mov .q (.reg .rax) (inWord 0), 3⟩
private abbrev subtract := Lantern.Proofs.X86_64.lantern_app_store_slot.binImm .sub .rax 88
private def shift : Instr := Lantern.Proofs.X86_64.lantern_app_fork.shift .rax 3
private def loadFork : Instr := ⟨.mov .q (.reg .rdx) (inWord 8), 4⟩
private def getEarly : Instr := ⟨.mov .q (.reg .rcx) (inWord 16), 4⟩
private def getLate : Instr := ⟨.mov .q (.reg .rdi) (inWord 24), 4⟩
private def copySlots : Instr := ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩
private def units : Instr := Lantern.Proofs.X86_64.lantern_app_fork.shift .rdx 7
private def copyBound : Instr := ⟨.mov .q (.reg .rdi) (.reg .rcx), 3⟩
private def product : Instr := ⟨.shift .shl .q (.reg .rdi) (.imm8 7), 4⟩
private abbrev cmpFork := Lantern.Proofs.X86_64.lantern_api_pending_kind.cmp 5
private def selectFork : Instr := ⟨.cmov .ae .q .rcx (.reg .rdi), 4⟩
private abbrev compareLimit := Lantern.Proofs.X86_64.lantern_app_store_slot.binReg .cmp .rdx .rcx
private def selectCount : Instr := ⟨.cmov .ae .q .rax (.reg .rdi), 4⟩
private def storeRoom : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, loadStride, [0x48, 0x8b, 0x07]),
   (3, subtract, [0x48, 0x83, 0xe8, 0x58]),
   (7, shift, [0x48, 0xc1, 0xe8, 0x03]),
   (11, loadFork, [0x48, 0x8b, 0x57, 0x08]),
   (15, getEarly, [0x48, 0x8b, 0x4f, 0x10]),
   (19, getLate, [0x48, 0x8b, 0x7f, 0x18]),
   (23, cmpFork, [0x48, 0x83, 0xfa, 0x05]),
   (27, selectFork, [0x48, 0x0f, 0x43, 0xcf]),
   (31, copySlots, [0x48, 0x89, 0xc2]),
   (34, units, [0x48, 0xc1, 0xea, 0x07]),
   (38, copyBound, [0x48, 0x89, 0xcf]),
   (41, product, [0x48, 0xc1, 0xe7, 0x07]),
   (45, compareLimit, [0x48, 0x39, 0xca]),
   (48, selectCount, [0x48, 0x0f, 0x43, 0xc7]),
   (52, storeRoom, [0x48, 0x89, 0x06]),
   (55, zeroStatus, [0x31, 0xc0]),
   (57, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 58 := by decide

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

private theorem getEarlyStep {s : Cpu} (h : s.ms = none) :
    X86.step getEarly s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + 16))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, getEarly, inWord, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem getLateStep {s : Cpu} (h : s.ms = none) :
    X86.step getLate s =
      (s.setReg .q .rdi (s.mem.readSize .q (s.regs.get .rdi + 24))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, getLate, inWord, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem subtractStep (s : Cpu) (h : Live s) :
    step subtract s = Lantern.Proofs.X86_64.lantern_app_store_slot.subResult s .rax 88 4 := by
  rw [step_sub_reg_imm _ _ _ h, getReg_q]
  simp [Lantern.Proofs.X86_64.lantern_app_store_slot.subResult, Flags.subResult, Value.writeView]

private theorem copySlotsStep (s : Cpu) (live : Live s) :
    step copySlots s = (s.setReg .q .rdx (s.regs.get .rax)).setRip (s.rip + 3) := by
  unfold copySlots
  rw [step_mov_reg_reg .q .rdx .rax live, getReg_q]
  <;> rfl

private theorem copyBoundStep (s : Cpu) (live : Live s) :
    step copyBound s = (s.setReg .q .rdi (s.regs.get .rcx)).setRip (s.rip + 3) := by
  unfold copyBound
  rw [step_mov_reg_reg .q .rdi .rcx live, getReg_q]
  <;> rfl

private theorem forkStep (s : Cpu) (h : Live s) :
    step selectFork s =
      (s.setReg .q .rcx (if Cc.eval .ae s.flags then s.regs.get .rdi else s.regs.get .rcx)).setRip
        (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, selectFork, hlive, Op.lockIllegal, Cpu.readOperand, getReg_q]

private theorem selectStep (s : Cpu) (h : Live s) :
    step selectCount s =
      (s.setReg .q .rax (if Cc.eval .ae s.flags then s.regs.get .rdi else s.regs.get .rax)).setRip
        (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, selectCount, hlive, Op.lockIllegal, Cpu.readOperand, getReg_q]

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

private theorem unitsStep (s : Cpu) (h : s.ms = none) :
    let t := X86.step units s
    t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + 4#64 ∧
      t.flags.df = s.flags.df ∧ t.regs.get .rdx = s.regs.get .rdx >>> 7 ∧
      (∀ g, g ≠ .rdx → t.regs.get g = s.regs.get g) := by
  have live : X86.Live s := by simp [X86.Live, Cpu.stopped, h]
  have hs := X86.step_shift_reg_nonzero .shr .q .rdx 7#8 (len := 4) live (by decide)
  change X86.step units s = _ at hs
  rw [hs]
  simp only [show Flags.shiftCount .q 7#8 = 7 from rfl, trunc_q, getReg_q]
  refine ⟨h, trivial, trivial, rfl, ?_, ?_⟩
  · simp [Value.writeView, trunc_q, Regs.get_set_same]
  · intro g hg
    exact setReg_q_ne _ _ _ _ hg

private theorem unitsFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step units s) = floatingState s := by
  have hlive : X86.Live s := by simp [X86.Live, Cpu.stopped, h]
  have hs := X86.step_shift_reg_nonzero .shr .q .rdx 7#8 (len := 4) hlive (by decide)
  change X86.step units s = _ at hs
  rw [hs]
  rfl

private theorem productStep (s : Cpu) (h : s.ms = none) :
    let t := X86.step product s
    t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + 4#64 ∧
      t.flags.df = s.flags.df ∧ t.regs.get .rdi = s.regs.get .rdi <<< 7 ∧
      (∀ g, g ≠ .rdi → t.regs.get g = s.regs.get g) := by
  have live : X86.Live s := by simp [X86.Live, Cpu.stopped, h]
  have hs := X86.step_shift_reg_nonzero .shl .q .rdi 7#8 (len := 4) live (by decide)
  change X86.step product s = _ at hs
  rw [hs]
  simp only [show Flags.shiftCount .q 7#8 = 7 from rfl, trunc_q, getReg_q]
  refine ⟨h, trivial, trivial, rfl, ?_, ?_⟩
  · simp [Value.writeView, trunc_q, Regs.get_set_same]
  · intro g hg
    exact setReg_q_ne _ _ _ _ hg

private theorem productFP {s : Cpu} (h : s.ms = none) :
    floatingState (X86.step product s) = floatingState s := by
  have hlive : X86.Live s := by simp [X86.Live, Cpu.stopped, h]
  have hs := X86.step_shift_reg_nonzero .shl .q .rdi 7#8 (len := 4) hlive (by decide)
  change X86.step product s = _ at hs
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
  [⟨false, addr (a.view + 0), 8⟩, ⟨false, addr (a.view + 8), 8⟩, ⟨false, addr (a.view + 16), 8⟩, ⟨false, addr (a.view + 24), 8⟩, ⟨true, addr a.out, 8⟩,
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
      change Fits a.view 32 at hv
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
      change Fits a.view 32 at hv
      unfold Fits at hv ⊢
      omega
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory hf
  obtain ⟨s5, h5⟩ : ∃ s5, s5 = X86.step getEarly s4 := ⟨_, rfl⟩
  have m5 := getEarlyStep p4.live
  have p5 : At e s5 19 e.cpu.mem := by
    rw [h5, m5]
    refine p4.same (len := 4) p4.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have rdi5 : s5.regs.get .rdi = addr a.view := by
    rw [h5, m5]; exact rdi4
  have rax5 : s5.regs.get .rax = slots := by
    rw [h5, m5]; exact rax4
  have rdx5 : s5.regs.get .rdx = fno := by
    rw [h5, m5]; exact rdx4
  have rcx5 : s5.regs.get .rcx = lo := by
    rw [h5, m5, Cpu.setRip_regs, setReg_q_same, p4.memory, rdi4,
      show addr a.view + 16 = addr (a.view + 16) by unfold addr; rw [BitVec.ofNat_add]; rfl]
    have hf : Fits (a.view + 16) 8 := by
      have hv := he.viewFit
      change Fits a.view 32 at hv
      unfold Fits at hv ⊢
      omega
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory hf
  obtain ⟨s6, h6⟩ : ∃ s6, s6 = X86.step getLate s5 := ⟨_, rfl⟩
  have m6 := getLateStep p5.live
  have p6 : At e s6 23 e.cpu.mem := by
    rw [h6, m6]
    refine p5.same (len := 4) p5.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have rdi6 : s6.regs.get .rdi = hiVal := by
    rw [h6, m6, Cpu.setRip_regs, setReg_q_same, p5.memory, rdi5,
      show addr a.view + 24 = addr (a.view + 24) by unfold addr; rw [BitVec.ofNat_add]; rfl]
    have hf : Fits (a.view + 24) 8 := by
      have hv := he.viewFit
      change Fits a.view 32 at hv
      unfold Fits at hv ⊢
      omega
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory hf
  have rax6 : s6.regs.get .rax = slots := by
    rw [h6, m6]; exact rax5
  have rdx6 : s6.regs.get .rdx = fno := by
    rw [h6, m6]; exact rdx5
  have rcx6 : s6.regs.get .rcx = lo := by
    rw [h6, m6]; exact rcx5
  obtain ⟨s7, h7⟩ : ∃ s7, s7 = X86.step cmpFork s6 := ⟨_, rfl⟩
  have m7 := Lantern.Proofs.X86_64.lantern_api_pending_kind.cmpStep s6 5 p6.live
  have p7 : At e s7 27 e.cpu.mem := by
    rw [h7, m7]
    refine p6.same (len := 4) p6.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have forkFlags0 : Cc.eval .ae s7.flags = decide (addr (cutoff k) ≤ fno) := by
    rw [h7, m7]
    change Cc.eval .ae (Flags.sub .q (s6.regs.get .rdx) 5 s6.flags) = _
    rw [cc_ae, rdx6]
    <;> rfl
  have forkFlags := forkFlags0
  have rdi7 : s7.regs.get .rdi = hiVal := by
    rw [h7, m7]; exact rdi6
  have rax7 : s7.regs.get .rax = slots := by
    rw [h7, m7]; exact rax6
  have rdx7 : s7.regs.get .rdx = fno := by
    rw [h7, m7]; exact rdx6
  have rcx7 : s7.regs.get .rcx = lo := by
    rw [h7, m7]; exact rcx6
  obtain ⟨s8, h8⟩ : ∃ s8, s8 = X86.step selectFork s7 := ⟨_, rfl⟩
  have m8 := forkStep s7 p7.live
  have p8 : At e s8 31 e.cpu.mem := by
    rw [h8, m8]
    refine p7.same (len := 4) p7.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have rax8 : s8.regs.get .rax = slots := by
    rw [h8, m8]; exact rax7
  have rcx8 : s8.regs.get .rcx = bound := by
    rw [h8, m8, Cpu.setRip_regs, setReg_q_same, forkFlags, rdi7, rcx7]
    exact chooseVal _ _ _
  obtain ⟨s9, h9⟩ : ∃ s9, s9 = X86.step copySlots s8 := ⟨_, rfl⟩
  have m9 := copySlotsStep s8 p8.live
  have p9 : At e s9 34 e.cpu.mem := by
    rw [h9, m9]
    refine p8.same (len := 3) p8.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have rax9 : s9.regs.get .rax = slots := by
    rw [h9, m9]; exact rax8
  have rcx9 : s9.regs.get .rcx = bound := by
    rw [h9, m9]; exact rcx8
  have rdx9 : s9.regs.get .rdx = slots := by
    rw [h9, m9, Cpu.setRip_regs, setReg_q_same, rax8]
  obtain ⟨s10, h10⟩ : ∃ s10, s10 = X86.step units s9 := ⟨_, rfl⟩
  have m10 := unitsStep s9 p9.live
  rw [← h10] at m10
  obtain ⟨l10, mem10, pc10, df10, v10, g10⟩ := m10
  have p10 : At e s10 38 e.cpu.mem :=
    p9.same (len := 4) l10 pc10 mem10 (fun g ha hc hd hi => g10 g hd) df10 (h10.symm ▸ unitsFP p9.live)
  have rax10 : s10.regs.get .rax = slots := by
    rw [g10 _ (by decide), rax9]
  have rcx10 : s10.regs.get .rcx = bound := by
    rw [g10 _ (by decide), rcx9]
  have rdx10 : s10.regs.get .rdx = test k slots := by
    rw [v10, rdx9]
    <;> rfl
  obtain ⟨s11, h11⟩ : ∃ s11, s11 = X86.step copyBound s10 := ⟨_, rfl⟩
  have m11 := copyBoundStep s10 p10.live
  have p11 : At e s11 41 e.cpu.mem := by
    rw [h11, m11]
    refine p10.same (len := 3) p10.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have rax11 : s11.regs.get .rax = slots := by
    rw [h11, m11]; exact rax10
  have rcx11 : s11.regs.get .rcx = bound := by
    rw [h11, m11]; exact rcx10
  have rdx11 : s11.regs.get .rdx = test k slots := by
    rw [h11, m11]; exact rdx10
  have rdi11 : s11.regs.get .rdi = bound := by
    rw [h11, m11, Cpu.setRip_regs, setReg_q_same, rcx10]
  obtain ⟨s12, h12⟩ : ∃ s12, s12 = X86.step product s11 := ⟨_, rfl⟩
  have m12 := productStep s11 p11.live
  rw [← h12] at m12
  obtain ⟨l12, mem12, pc12, df12, v12, g12⟩ := m12
  have p12 : At e s12 45 e.cpu.mem :=
    p11.same (len := 4) l12 pc12 mem12 (fun g ha hc hd hi => g12 g hi) df12 (h12.symm ▸ productFP p11.live)
  have rax12 : s12.regs.get .rax = slots := by
    rw [g12 _ (by decide), rax11]
  have rcx12 : s12.regs.get .rcx = bound := by
    rw [g12 _ (by decide), rcx11]
  have rdx12 : s12.regs.get .rdx = test k slots := by
    rw [g12 _ (by decide), rdx11]
  have rdi12 : s12.regs.get .rdi = times k bound := by
    rw [v12, rdi11]
    <;> rfl
  obtain ⟨s13, h13⟩ : ∃ s13, s13 = X86.step compareLimit s12 := ⟨_, rfl⟩
  have m13 := Lantern.Proofs.X86_64.lantern_app_store_slot.cmpStep s12 .rdx .rcx p12.live
  have p13 : At e s13 48 e.cpu.mem := by
    rw [h13, m13]
    refine p12.same (len := 3) p12.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have limitFlags : Cc.eval .ae s13.flags = decide (bound ≤ test k slots) := by
    rw [h13, m13]
    change Cc.eval .ae (Flags.sub .q (s12.regs.get .rdx) (s12.regs.get .rcx) s12.flags) = _
    rw [cc_ae, rdx12, rcx12]
  have rax13 : s13.regs.get .rax = slots := by
    rw [h13, m13]; exact rax12
  have rcx13 : s13.regs.get .rcx = bound := by
    rw [h13, m13]; exact rcx12
  have rdx13 : s13.regs.get .rdx = test k slots := by
    rw [h13, m13]; exact rdx12
  have rdi13 : s13.regs.get .rdi = times k bound := by
    rw [h13, m13]; exact rdi12
  obtain ⟨s14, h14⟩ : ∃ s14, s14 = X86.step selectCount s13 := ⟨_, rfl⟩
  have m14 := selectStep s13 p13.live
  have p14 : At e s14 52 e.cpu.mem := by
    rw [h14, m14]
    refine p13.same (len := 4) p13.live rfl rfl ?_ rfl rfl
    intro g ha hc hd hi
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim | exact (hi rfl).elim
  have v14 : s14.regs.get .rax = value := by
    rw [h14, m14, Cpu.setRip_regs, setReg_q_same, limitFlags, rdi13, rax13]
    exact chooseVal _ _ _
  obtain ⟨s15, h15⟩ : ∃ s15, s15 = X86.step storeRoom s14 := ⟨_, rfl⟩
  have hstep15 := storeStep p14.live
  have p15 : At e s15 55 postMem := by
    rw [h15, hstep15]
    refine ⟨p14.live, ?_, ?_, p14.regs, p14.direction, p14.fp⟩
    · change s14.rip + 3#64 = e.base + 55#64
      rw [p14.pc, BitVec.add_assoc]; rfl
    · change s14.mem.writeSize .q _ _ = _
      rw [p14.memory, p14.regs .rsi (by decide) (by decide) (by decide) (by decide), outArg, v14]
  obtain ⟨s16, h16⟩ : ∃ s16, s16 = X86.step zeroStatus s15 := ⟨_, rfl⟩
  have hstep16 := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s15 p15.live
  rw [← show s16 = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i34 s15 from h16] at hstep16
  obtain ⟨l16, m16, pc16, df16, v16, g16⟩ := hstep16
  have p16 : At e s16 57 postMem := p15.same l16 pc16 m16 (fun g hr _ _ _ => g16 g hr) df16 (h16.symm ▸ zeroFP p15.live)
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
  have hreturnMem : s16.mem.readSize .q (s16.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p16.memory, p16.regs .rsp (by decide) (by decide) (by decide) (by decide)]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    exact hOut _ (fun hw => (hadm.stackApart _ (codeRetAddr e hi j hj)).2.2 hw)
  have hcan : canonical (s16.mem.readSize .q (s16.regs.get .rsp)) = true :=
    hreturnMem.symm ▸ hadm.returnCanonical
  obtain ⟨f, h17⟩ : ∃ f, f = X86.step returnInstr s16 := ⟨_, rfl⟩
  have hstep17 := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s16 p16.live hcan
  rw [← show f = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i36 s16 from h17] at hstep17
  obtain ⟨_, mf, pcf, dff, spf, gf⟩ := hstep17
  have mf' : f.mem = postMem := mf.trans p16.memory
  have haltStatus : (f.regs.get .rax).toNat = Status.OK := by
    change (f.regs.get .rax).toNat = 0
    rw [gf .rax (by decide), v16]; rfl
  have preserved : Returned e f := by
    refine ⟨pcf.trans hreturnMem, ?_, ?_, dff.trans p16.direction⟩
    · rw [spf, p16.regs .rsp (by decide) (by decide) (by decide) (by decide)]; rfl
    · intro g hg
      simp [sysvCalleeSaved] at hg
      have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdx ∧ g ≠ .rdi := by
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [gf g hr.1, p16.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2]
  have hrun : Run e.fetch e.cpu (trace e) f := by
    change Run e.fetch e.cpu
      [(e.base + addr 0, loadStride),
       (e.base + addr 3, subtract),
       (e.base + addr 7, shift),
       (e.base + addr 11, loadFork),
       (e.base + addr 15, getEarly),
       (e.base + addr 19, getLate),
       (e.base + addr 23, cmpFork),
       (e.base + addr 27, selectFork),
       (e.base + addr 31, copySlots),
       (e.base + addr 34, units),
       (e.base + addr 38, copyBound),
       (e.base + addr 41, product),
       (e.base + addr 45, compareLimit),
       (e.base + addr 48, selectCount),
       (e.base + addr 52, storeRoom),
       (e.base + addr 55, zeroStatus),
       (e.base + addr 57, returnInstr)] f
    rw [← init.pc, ← p1.pc, ← p2.pc, ← p3.pc, ← p4.pc, ← p5.pc, ← p6.pc, ← p7.pc, ← p8.pc, ← p9.pc, ← p10.pc, ← p11.pc, ← p12.pc, ← p13.pc, ← p14.pc, ← p15.pc, ← p16.pc]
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
    refine .step p11.live (encodedFetch hi (p11.memory ▸ hcode) p11.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h12]
    refine .step p12.live (encodedFetch hi (p12.memory ▸ hcode) p12.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h13]
    refine .step p13.live (encodedFetch hi (p13.memory ▸ hcode) p13.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h14]
    refine .step p14.live (encodedFetch hi (p14.memory ▸ hcode) p14.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h15]
    refine .step p15.live (encodedFetch hi (p15.memory ▸ hpost) p15.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h16]
    rw [h17]
    exact .step p16.live (encodedFetch hi (p16.memory ▸ hpost) p16.pc rfl (by rw [bodySize]; decide)) (.nil _)
  have obs : observe e.cpu ((trace e).map Prod.snd) =
      [(e.cpu, loadStride), (s1, subtract), (s2, shift), (s3, loadFork), (s4, getEarly), (s5, getLate), (s6, cmpFork), (s7, selectFork), (s8, copySlots), (s9, units), (s10, copyBound), (s11, product), (s12, compareLimit), (s13, selectCount), (s14, storeRoom), (s15, zeroStatus), (s16, returnInstr)] := by
    change observe e.cpu [loadStride, subtract, shift, loadFork, getEarly, getLate, cmpFork, selectFork, copySlots, units, copyBound, product, compareLimit, selectCount, storeRoom, zeroStatus, returnInstr] = _
    simp only [observe, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9, ← h10, ← h11, ← h12, ← h13, ← h14, ← h15, ← h16]
  refine ⟨f, hrun, traceCloses e, haltStatus, ⟨preserved, (h17.symm ▸ returnFP p16.live hcan).trans p16.fp⟩,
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
    simp [accessList, accessOf, accesses, dataAccesses, operandAccess, inWord, loadStride, subtract, shift, loadFork, getEarly, getLate, cmpFork, selectFork, copySlots, units, copyBound, product, compareLimit, selectCount, storeRoom, zeroStatus, returnInstr,
      Lantern.Proofs.X86_64.lantern_api_pending_kind.cmp,
      Lantern.Proofs.X86_64.lantern_app_store_slot.binImm, Lantern.Proofs.X86_64.lantern_app_store_slot.binReg,
      compareLimit, selectCount, shift, Lantern.Proofs.X86_64.lantern_app_fork.shift, storeRoom, zeroStatus,
      Lantern.Proofs.X86_64.lantern_app_fork.i34, returnInstr,
      Lantern.Proofs.X86_64.lantern_app_fork.i36, Ea.addr, Ea.offset, inArg,
      rdi3, rdi4, rdi5, p14.regs .rsi (by decide) (by decide) (by decide) (by decide), outArg, p16.regs .rsp (by decide) (by decide) (by decide) (by decide), addr, BitVec.ofNat_add]
  · rw [obs]; rfl
  · intro ⟨s, i⟩ hs
    rw [obs] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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

private theorem viewAccess {a : Args} {m : Memory} (he : Entry k m a)
    {off : Nat} (hoff : off + 8 ≤ (viewBytes k)) {q : Val}
    (hq : q ∈ (DataAccess.mk false (addr (a.view + off)) 8).addresses) :
    (spec k).readable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hj' : j < 8 := List.mem_range.mp hj
  have hin : off + j < (viewBytes k) := by
    change off + 8 ≤ 32 at hoff
    change off + j < 32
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
  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite]; exact viewAccess he (off := 0) (by decide) hp
  · rw [← hwrite]; exact viewAccess he (off := 8) (by decide) hp
  · rw [← hwrite]; exact viewAccess he (off := 16) (by decide) hp
  · rw [← hwrite]; exact viewAccess he (off := 24) (by decide) hp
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
      · change ¬Within 0x20038 32 p; unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.lantern_node_max_blobs
