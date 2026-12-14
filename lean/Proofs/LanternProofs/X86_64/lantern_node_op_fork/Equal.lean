import LanternReference.NodeOpFork
import LanternModels.X86_64.lantern_node_op_forkImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.lantern_node_op_fork

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeOpFork Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1500000

abbrev imageBytes := lantern_node_op_fork.bytes0

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 10

private def getBase : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 0 }), 3⟩
private def getRel : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := 8 }), 4⟩
private def ins3 : Instr := ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩
private def ins4 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax), 3⟩
private def ins5 : Instr := ⟨.cmov .b .q .rdx (.reg .rax), 4⟩
private def ins6 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 17), 4⟩
private def ins7 : Instr := ⟨.cmov .e .q .rax (.reg .rdx), 4⟩
private def storeRoom : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, getBase, [0x48, 0x8b, 0x07]),
   (3, getRel, [0x48, 0x8b, 0x4f, 0x08]),
   (7, ins3, [0xba, 0x07, 0x00, 0x00, 0x00]),
   (12, ins4, [0x48, 0x39, 0xc2]),
   (15, ins5, [0x48, 0x0f, 0x42, 0xd0]),
   (19, ins6, [0x48, 0x83, 0xf9, 0x11]),
   (23, ins7, [0x48, 0x0f, 0x44, 0xc2]),
   (27, storeRoom, [0x48, 0x89, 0x06]),
   (30, zeroStatus, [0x31, 0xc0]),
   (32, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 33 := by decide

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

private theorem getBaseStep {s : Cpu} (h : s.ms = none) :
    X86.step getBase s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, getBase, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem getRelStep {s : Cpu} (h : s.ms = none) :
    X86.step getRel s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, getRel, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem ins3Step (s : Cpu) (live : Live s) :
    step ins3 s = (s.setReg .q .rdx 7).setRip (s.rip + 5) := by
  unfold ins3
  rw [step_mov_reg_imm .d .rdx _ live]
  rfl

private theorem ins5Step (s : Cpu) (h : Live s) :
    step ins5 s =
      (s.setReg .q .rdx (if Cc.eval .b s.flags then s.regs.get .rax else s.regs.get .rdx)).setRip
        (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, ins5, hlive, Op.lockIllegal, Cpu.readOperand, getReg_q]

private theorem ins7Step (s : Cpu) (h : Live s) :
    step ins7 s =
      (s.setReg .q .rax (if Cc.eval .e s.flags then s.regs.get .rdx else s.regs.get .rax)).setRip
        (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, ins7, hlive, Op.lockIllegal, Cpu.readOperand, getReg_q]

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

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step storeRoom s =
      (s.writeMem .q (s.regs.get .rsi) (s.regs.get .rax)).setRip (s.rip + 3) := by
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
  [⟨false, addr (a.view + 0), 8⟩, ⟨false, addr (a.view + 8), 8⟩, ⟨true, addr a.out, 8⟩,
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
  have outArg : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  let base := addr (u64At m a.view)
  let rel := addr (u64At m (a.view + 8))
  let value := pick m a
  let postMem := e.cpu.mem.writeSize .q (addr a.out) value
  obtain ⟨s1, h1⟩ : ∃ s1, s1 = X86.step getBase e.cpu := ⟨_, rfl⟩
  have m1 := getBaseStep init.live
  have p1 : At e s1 3 e.cpu.mem := by
    rw [h1, m1]
    refine init.same (len := 3) init.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have rax_1 : s1.regs.get .rax = base := by
    rw [h1, m1, Cpu.setRip_regs, setReg_q_same, init.memory, viewArg,
      show addr a.view + 0 = addr (a.view + 0) by unfold addr; rw [BitVec.ofNat_add]; rfl]
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory (show Fits (a.view + 0) 8 by have := he.viewFit; unfold Fits at this ⊢; omega)
  obtain ⟨s2, h2⟩ : ∃ s2, s2 = X86.step getRel s1 := ⟨_, rfl⟩
  have m2 := getRelStep p1.live
  have p2 : At e s2 7 e.cpu.mem := by
    rw [h2, m2]
    refine p1.same (len := 4) p1.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have rax_2 : s2.regs.get .rax = base := by
    rw [h2,m2]; exact rax_1
  have rcx_2 : s2.regs.get .rcx = rel := by
    rw [h2, m2, Cpu.setRip_regs, setReg_q_same, p1.memory, p1.regs .rdi (by decide) (by decide) (by decide) (by decide), viewArg,
      show addr a.view + 8 = addr (a.view + 8) by unfold addr; rw [BitVec.ofNat_add]; rfl]
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory (show Fits (a.view + 8) 8 by have := he.viewFit; unfold Fits at this ⊢; omega)
  obtain ⟨s3, h3⟩ : ∃ s3, s3 = X86.step ins3 s2 := ⟨_, rfl⟩
  have m3 := ins3Step s2 p2.live
  have p3 : At e s3 12 e.cpu.mem := by
    rw [h3, m3]
    refine p2.same (len := 5) p2.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have rax_3 : s3.regs.get .rax = base := by
    rw [h3,m3]; exact rax_2
  have rcx_3 : s3.regs.get .rcx = rel := by
    rw [h3,m3]; exact rcx_2
  have rdx_3 : s3.regs.get .rdx = 7 := by
    rw [h3, m3]; rfl
  obtain ⟨s4, h4⟩ : ∃ s4, s4 = X86.step ins4 s3 := ⟨_, rfl⟩
  have m4 := Lantern.Proofs.X86_64.lantern_app_store_slot.cmpStep s3 .rdx .rax p3.live
  change X86.step ins4 s3 = _ at m4
  have p4 : At e s4 15 e.cpu.mem := by
    rw [h4, m4]
    refine p3.same (len := 3) p3.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have cc4 : Cc.eval .b s4.flags = decide ((7 : Val)  < (base : Val)) := by
    rw [h4, m4]
    skip
    change Cc.eval .b (Flags.sub .q (s3.regs.get .rdx) (s3.regs.get .rax) s3.flags) = _
    rw [ccBelow, rdx_3, rax_3]
  have rax_4 : s4.regs.get .rax = base := by
    rw [h4,m4]; exact rax_3
  have rcx_4 : s4.regs.get .rcx = rel := by
    rw [h4,m4]; exact rcx_3
  have rdx_4 : s4.regs.get .rdx = 7 := by
    rw [h4,m4]; exact rdx_3
  obtain ⟨s5, h5⟩ : ∃ s5, s5 = X86.step ins5 s4 := ⟨_, rfl⟩
  have m5 := ins5Step s4 p4.live
  have p5 : At e s5 19 e.cpu.mem := by
    rw [h5, m5]
    refine p4.same (len := 4) p4.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have rax_5 : s5.regs.get .rax = base := by
    rw [h5,m5]; exact rax_4
  have rcx_5 : s5.regs.get .rcx = rel := by
    rw [h5,m5]; exact rcx_4
  have rdx_5 : s5.regs.get .rdx = if (7 : Val)  < (base : Val) then (base) else (7) := by
    rw [h5, m5, Cpu.setRip_regs, setReg_q_same, cc4, rax_4, rdx_4]
    exact chooseVal _ _ _
  obtain ⟨s6, h6⟩ : ∃ s6, s6 = X86.step ins6 s5 := ⟨_, rfl⟩
  have m6 := X86.step_cmp_reg_imm (s := s5) (len := 4) .q .rcx 17 (by simp [X86.Live, Cpu.stopped, p5.live])
  change X86.step ins6 s5 = _ at m6
  have p6 : At e s6 23 e.cpu.mem := by
    rw [h6, m6]
    refine p5.same (len := 4) p5.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have cc6 : Cc.eval .e s6.flags = decide ((rel : Val)  = (17 : Val)) := by
    rw [h6, m6]
    simp only [getReg_q, trunc_q]
    change Cc.eval .e (Flags.sub .q (s5.regs.get .rcx) 17 s5.flags) = _
    rw [cc_eq, rcx_5]
  have rax_6 : s6.regs.get .rax = base := by
    rw [h6,m6]; exact rax_5
  have rcx_6 : s6.regs.get .rcx = rel := by
    rw [h6,m6]; exact rcx_5
  have rdx_6 : s6.regs.get .rdx = if (7 : Val)  < (base : Val) then (base) else (7) := by
    rw [h6,m6]; exact rdx_5
  obtain ⟨s7, h7⟩ : ∃ s7, s7 = X86.step ins7 s6 := ⟨_, rfl⟩
  have m7 := ins7Step s6 p6.live
  have p7 : At e s7 27 e.cpu.mem := by
    rw [h7, m7]
    refine p6.same (len := 4) p6.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have v7 : s7.regs.get .rax = value := by
    rw [h7, m7, Cpu.setRip_regs, setReg_q_same, cc6, rdx_6, rax_6]
    exact chooseVal _ _ _
  obtain ⟨s8, h8⟩ : ∃ s8, s8 = X86.step storeRoom s7 := ⟨_, rfl⟩
  have hstep8 := storeStep p7.live
  have p8 : At e s8 30 postMem := by
    rw [h8, hstep8]
    refine ⟨p7.live, ?_, ?_, p7.regs, p7.direction, p7.fp⟩
    · change s7.rip + 3#64 = e.base + 30#64
      rw [p7.pc, BitVec.add_assoc]; rfl
    · change s7.mem.writeSize .q _ _ = _
      rw [p7.memory, p7.regs .rsi (by decide) (by decide) (by decide) (by decide), outArg, v7]
  obtain ⟨s9, h9⟩ : ∃ s9, s9 = X86.step zeroStatus s8 := ⟨_, rfl⟩
  have hstep9 := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s8 p8.live
  rw [← show s9 = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i34 s8 from h9] at hstep9
  obtain ⟨l9, m9, pc9, df9, v9, g9⟩ := hstep9
  have p9 : At e s9 32 postMem := p8.same l9 pc9 m9 (fun g hr _ _ _ => g9 g hr) df9 (h9.symm ▸ zeroFP p8.live)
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
  have hreturnMem : s9.mem.readSize .q (s9.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p9.memory, p9.regs .rsp (by decide) (by decide) (by decide) (by decide)]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    exact hOut _ (fun hw => (hadm.stackApart _ (codeRetAddr e hi j hj)).2.2 hw)
  have hcan : canonical (s9.mem.readSize .q (s9.regs.get .rsp)) = true :=
    hreturnMem.symm ▸ hadm.returnCanonical
  obtain ⟨f, h10⟩ : ∃ f, f = X86.step returnInstr s9 := ⟨_, rfl⟩
  have hstep10 := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s9 p9.live hcan
  rw [← show f = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i36 s9 from h10] at hstep10
  obtain ⟨_, mf, pcf, dff, spf, gf⟩ := hstep10
  have mf' : f.mem = postMem := mf.trans p9.memory
  have haltStatus : (f.regs.get .rax).toNat = Status.OK := by
    change (f.regs.get .rax).toNat = 0
    rw [gf .rax (by decide), v9]; rfl
  have preserved : Returned e f := by
    refine ⟨pcf.trans hreturnMem, ?_, ?_, dff.trans p9.direction⟩
    · rw [spf, p9.regs .rsp (by decide) (by decide) (by decide) (by decide)]; rfl
    · intro g hg
      simp [sysvCalleeSaved] at hg
      have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdx ∧ g ≠ .r8 := by
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [gf g hr.1, p9.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2]
  have hrun : Run e.fetch e.cpu (trace e) f := by
    change Run e.fetch e.cpu
      [(e.base + addr 0, getBase),
       (e.base + addr 3, getRel),
       (e.base + addr 7, ins3),
       (e.base + addr 12, ins4),
       (e.base + addr 15, ins5),
       (e.base + addr 19, ins6),
       (e.base + addr 23, ins7),
       (e.base + addr 27, storeRoom),
       (e.base + addr 30, zeroStatus),
       (e.base + addr 32, returnInstr)] f
    rw [← init.pc, ← p1.pc, ← p2.pc, ← p3.pc, ← p4.pc, ← p5.pc, ← p6.pc, ← p7.pc, ← p8.pc, ← p9.pc]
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
    refine .step p8.live (encodedFetch hi (p8.memory ▸ hpost) p8.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h9]
    rw [h10]
    exact .step p9.live (encodedFetch hi (p9.memory ▸ hpost) p9.pc rfl (by rw [bodySize]; decide)) (.nil _)
  have obs : observe e.cpu ((trace e).map Prod.snd) =
      [(e.cpu, getBase), (s1, getRel), (s2, ins3), (s3, ins4), (s4, ins5), (s5, ins6), (s6, ins7), (s7, storeRoom), (s8, zeroStatus), (s9, returnInstr)] := by
    change observe e.cpu [getBase, getRel, ins3, ins4, ins5, ins6, ins7, storeRoom, zeroStatus, returnInstr] = _
    simp only [observe, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9]
  refine ⟨f, hrun, traceCloses e, haltStatus, ⟨preserved, (h10.symm ▸ returnFP p9.live hcan).trans p9.fp⟩,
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
    simp [accessList, accessOf, accesses, dataAccesses, operandAccess, getBase, getRel, ins3, ins4, ins5, ins6, ins7, storeRoom, zeroStatus, returnInstr,
      Lantern.Proofs.X86_64.lantern_app_fork.i34, returnInstr,
      Lantern.Proofs.X86_64.lantern_app_fork.i36, Ea.addr, Ea.offset, viewArg,
      p1.regs .rdi (by decide) (by decide) (by decide) (by decide), p7.regs .rsi (by decide) (by decide) (by decide) (by decide), outArg, p9.regs .rsp (by decide) (by decide) (by decide) (by decide), addr, BitVec.ofNat_add]
  · rw [obs]; rfl
  · intro ⟨s, i⟩ hs
    rw [obs] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h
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

private theorem viewAccess {a : Args} {m : Memory} (he : Entry m a)
    {off : Nat} (hoff : off + 8 ≤ 16) {q : Val}
    (hq : q ∈ (DataAccess.mk false (addr (a.view + off)) 8).addresses) :
    spec.readable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hj' : j < 8 := List.mem_range.mp hj
  have hin : off + j < 16 := by
    change off + 8 ≤ 16 at hoff
    change off + j < 16
    omega
  change Within a.view 16 _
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

abbrev ControlTrace : Prop := Lantern.Reference.NodeOpFork.ControlTrace machine controlExecution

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
  let mem : Mem := mkCodeMem base imageBytes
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
      · change ¬Within 0x20038 16 p; unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.lantern_node_op_fork
