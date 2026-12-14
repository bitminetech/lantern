import LanternModels.X86_64.lantern_node_max_columnsImage
import LanternModels.X86_64.lantern_node_max_payloadsImage
import LanternReference.NodeRequestLimit
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeRequestLimit

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeRequestLimit Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 5000000

variable (k : Kind)

def imageBytes : ByteArray := match k with
  | .payloads => lantern_node_max_payloads.bytes0
  | .columns => lantern_node_max_columns.bytes0

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 9

private def inWord (off : Val) : Operand := .mem { base := some .rdi, disp := off }
private def loadStride : Instr := ⟨.mov .q (.reg .rcx) (inWord 0), 3⟩
private abbrev setLimit := Lantern.Proofs.X86_64.lantern_api_pending_kind.imm (addr (limit k))
private abbrev subtract := Lantern.Proofs.X86_64.lantern_app_store_slot.binImm .sub .rcx 88
private def shift : Instr := Lantern.Proofs.X86_64.lantern_app_fork.shift .rcx 3
private abbrev compareLimit := Lantern.Proofs.X86_64.lantern_app_store_slot.binReg .cmp .rax .rcx
private def selectCount : Instr := ⟨.cmov .a .q .rax (.reg .rcx), 4⟩
private def storeRoom : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, setLimit k, [0xb8, (limit k).toUInt8, (limit k / 256).toUInt8, 0, 0]),
   (5, loadStride, [0x48, 0x8b, 0x0f]), (8, subtract, [0x48, 0x83, 0xe9, 0x58]),
   (12, shift, [0x48, 0xc1, 0xe9, 0x03]), (16, compareLimit, [0x48, 0x39, 0xc8]),
   (19, selectCount, [0x48, 0x0f, 0x47, 0xc1]), (23, storeRoom, [0x48, 0x89, 0x06]),
   (26, zeroStatus, [0x31, 0xc0]), (28, returnInstr, [0xc3])]

theorem encodingMatches : (program k).flatMap (·.2.2) = (imageBytes k).data.toList := by cases k <;> decide

def instrAt (offset : Nat) : Option Instr :=
  ((program k).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes k).size = 29 := by cases k <;> decide

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes k).size
  bound : e.bound = 8
  valid : e.valid = True
  fetch : e.fetch = fetchAt (imageBytes k) (instrAt k) e.base
  loaded : e.loaded = bytesLoaded (imageBytes k) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image k e ∧ Admissible (argsList a) ((spec k).readable m a) ((spec k).writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted k
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

structure At (e : Env) (s : Cpu) (off : Nat) (mem : Mem) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + addr off
  memory : s.mem = mem
  regs : ∀ g, g ≠ .rax → g ≠ .rcx → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .rcx → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc => (regs g hg hc).trans (h.regs g hg hc),
    direction.trans h.direction, fp.trans h.fp⟩

private theorem loadStep {s : Cpu} (h : s.ms = none) :
    X86.step loadStride s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, loadStride, inWord, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem subtractStep (s : Cpu) (h : Live s) :
    step subtract s = Lantern.Proofs.X86_64.lantern_app_store_slot.subResult s .rcx 88 4 := by
  rw [step_sub_reg_imm _ _ _ h, getReg_q]
  simp [Lantern.Proofs.X86_64.lantern_app_store_slot.subResult, Flags.subResult, Value.writeView]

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
private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step storeRoom s =
      (s.writeMem .q (s.regs.get .rsi) (s.regs.get .rax)).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, storeRoom, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

private theorem shiftStep (s : Cpu) (h : s.ms = none) :
    let t := X86.step shift s
    t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + 4#64 ∧
      t.flags.df = s.flags.df ∧ t.regs.get .rcx = s.regs.get .rcx >>> 3 ∧
      (∀ g, g ≠ .rcx → t.regs.get g = s.regs.get g) := by
  have live : X86.Live s := by simp [X86.Live, Cpu.stopped, h]
  have hs := X86.step_shift_reg_nonzero .shr .q .rcx 3#8 (len := 4) live (by decide)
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
  have hs := X86.step_shift_reg_nonzero .shr .q .rcx 3#8 (len := 4) hlive (by decide)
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

private theorem codeRetAddr (e : Env) (h : Image k e) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp + addr j) := by
  unfold stack stackLow
  rw [h.bound]
  change ((e.cpu.regs.get .rsp + addr j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
  rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp), BitVec.add_sub_cancel]
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] using hj

def trace (e : Env) : List (Val × Instr) := (program k).map fun x => (e.base + addr x.1, x.2.1)

def accesses (e : Env) (a : Args) : List DataAccess :=
  [⟨false, addr a.view, 8⟩, ⟨true, addr a.out, 8⟩,
   ⟨false, e.cpu.regs.get .rsp, 8⟩]

private theorem traceCloses (e : Env) : closes 0 (trace k e) = true := rfl

private theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image k e) (hl : bytesLoaded (imageBytes k) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt k) off = some i)
    (fits : off + i.len ≤ (imageBytes k).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes k) (instrAt k) e.base s off i hl pc hi fits (by have := bodySize k; omega)

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted k e m a) :
    ∃ f, Run e.fetch e.cpu (trace k e) f ∧ closes 0 (trace k e) = true ∧
      (f.regs.get .rax).toNat = Status.OK ∧ (machine k).returned e f ∧
      (spec k).result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬(spec k).writable m a q → f.mem.read q = m q) ∧
      accessList (observe e.cpu ((trace k e).map Prod.snd)) = accesses e a ∧
      calls e (observe e.cpu ((trace k e).map Prod.snd)) = [] ∧
      (∀ s ∈ observe e.cpu ((trace k e).map Prod.snd), s.1.regs.get .rsp = e.cpu.regs.get .rsp) := by
  obtain ⟨hi, hadm⟩ := ha
  have init : At e e.cpu 0 e.cpu.mem :=
    ⟨hadm.live, by rw [← hi.offset]; exact hadm.pc, rfl, fun _ _ _ => rfl, hadm.direction, rfl⟩
  have hcode : bytesLoaded (imageBytes k) e.base e.cpu.mem := hi.loaded ▸ hadm.loaded
  have outArg : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  have inArg : e.cpu.regs.get .rdi = addr a.view := hadm.argValues 0 (by simp [argsList])
  let bound := addr (limit k)
  let stride := addr (u64At m a.view)
  let slots := (stride - 88) >>> 3
  let value := if bound ≤ slots then bound else slots
  let postMem := e.cpu.mem.writeSize .q (addr a.out) value
  obtain ⟨s1, h1⟩ : ∃ s1, s1 = X86.step (setLimit k) e.cpu := ⟨_, rfl⟩
  have m1 := Lantern.Proofs.X86_64.lantern_api_pending_kind.immStep e.cpu bound init.live
  have p1 : At e s1 5 e.cpu.mem := by
    rw [h1, m1]
    refine init.same (len := 5) init.live rfl rfl ?_ rfl rfl
    intro g h _
    cases g <;> first | rfl | exact (h rfl).elim
  have v1 : s1.regs.get .rax = bound := by
    rw [h1, m1]
    unfold bound
    cases k <;> rfl
  obtain ⟨s2, h2⟩ : ∃ s2, s2 = X86.step loadStride s1 := ⟨_, rfl⟩
  have m2 := loadStep p1.live
  have p2 : At e s2 8 e.cpu.mem := by
    rw [h2, m2]
    exact p1.same (len := 3) p1.live rfl rfl (fun _ _ hc => setReg_q_ne _ _ _ _ hc) rfl rfl
  have v2 : s2.regs.get .rcx = stride := by
    rw [h2, m2, Cpu.setRip_regs, setReg_q_same, p1.memory, p1.regs .rdi (by decide) (by decide),
        inArg, show addr a.view + (0 : Val) = addr a.view from BitVec.add_zero _]
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory he.viewFit
  obtain ⟨s3, h3⟩ : ∃ s3, s3 = X86.step subtract s2 := ⟨_, rfl⟩
  have m3 := subtractStep s2 p2.live
  have p3 : At e s3 12 e.cpu.mem := by
    rw [h3, m3]
    refine p2.same (len := 4) p2.live rfl rfl ?_ rfl rfl
    intro g _ hc
    cases g <;> first | rfl | exact (hc rfl).elim
  have v3 : s3.regs.get .rcx = stride - 88 := by
    rw [h3, m3, ← v2]; rfl
  obtain ⟨s4, h4⟩ : ∃ s4, s4 = X86.step shift s3 := ⟨_, rfl⟩
  have m4 := shiftStep s3 p3.live
  rw [← h4] at m4
  obtain ⟨l4, mem4, pc4, df4, v4, g4⟩ := m4
  have p4 : At e s4 16 e.cpu.mem :=
    p3.same (len := 4) l4 pc4 mem4 (fun g _ hc => g4 g hc) df4 (h4.symm ▸ shiftFP p3.live)
  have vd : s4.regs.get .rcx = slots := by rw [v4, v3]
  have vb : s4.regs.get .rax = bound := by
    rw [g4 _ (by decide), h3, m3]
    change s2.regs.get .rax = _
    rw [h2, m2, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide), v1]
  obtain ⟨s5, h5⟩ : ∃ s5, s5 = X86.step compareLimit s4 := ⟨_, rfl⟩
  have m5 := Lantern.Proofs.X86_64.lantern_app_store_slot.cmpStep s4 .rax .rcx p4.live
  have p5 : At e s5 19 e.cpu.mem := by
    rw [h5, m5]
    exact p4.same (len := 3) p4.live rfl rfl (fun _ _ _ => rfl) rfl rfl
  obtain ⟨s6, h6⟩ : ∃ s6, s6 = X86.step selectCount s5 := ⟨_, rfl⟩
  have m6 := selectStep s5 p5.live
  have p6 : At e s6 23 e.cpu.mem := by
    rw [h6, m6]
    exact p5.same (len := 4) p5.live rfl rfl (fun _ hr _ => setReg_q_ne _ _ _ _ hr) rfl rfl
  have v6 : s6.regs.get .rax = value := by
    rw [h6, m6, Cpu.setRip_regs, setReg_q_same, h5, m5]
    change (if Cc.eval .a (Flags.sub .q (s4.regs.get .rax) (s4.regs.get .rcx) s4.flags)
            then s4.regs.get .rcx else s4.regs.get .rax) = _
    rw [cc_a_cmp_q, vd, vb]
    simp only [value, decide_eq_true_eq, BitVec.le_def, ← Nat.not_le, ite_not]
  obtain ⟨s7, h7⟩ : ∃ s7, s7 = X86.step storeRoom s6 := ⟨_, rfl⟩
  have hstep7 := storeStep p6.live
  have p7 : At e s7 26 postMem := by
    rw [h7, hstep7]
    refine ⟨p6.live, ?_, ?_, p6.regs, p6.direction, p6.fp⟩
    · change s6.rip + 3#64 = e.base + 26#64
      rw [p6.pc, BitVec.add_assoc]; rfl
    · change s6.mem.writeSize .q _ _ = _
      rw [p6.memory, p6.regs .rsi (by decide) (by decide), outArg, v6]
  obtain ⟨s8, h8⟩ : ∃ s8, s8 = X86.step zeroStatus s7 := ⟨_, rfl⟩
  have hstep8 := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s7 p7.live
  rw [← show s8 = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i34 s7 from h8] at hstep8
  obtain ⟨l8, m8, pc8, df8, v8, g8⟩ := hstep8
  have p8 : At e s8 28 postMem := p7.same l8 pc8 m8 (fun g hr _ => g8 g hr) df8 (h8.symm ▸ zeroFP p7.live)
  have hOut : ∀ q, ¬Within a.out 8 q → postMem.read q = e.cpu.mem.read q := by
    exact fun q hq => writeSize_q_unchanged _ _ _ he.outFits q hq
  have hpost : bytesLoaded (imageBytes k) e.base postMem := by
    refine ⟨hcode.1, fun j => ⟨(hcode.2 j).1, ?_⟩⟩
    have inCode : code e (e.base + addr j.val) := by
      unfold code
      rw [hi.size, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have : j.val < (imageBytes k).size := j.isLt; have := bodySize k; omega)]
      exact j.isLt
    rw [hOut _ (fun hw => hadm.dataApart _ hw inCode)]
    exact (hcode.2 j).2
  have hreturnMem : s8.mem.readSize .q (s8.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p8.memory, p8.regs .rsp (by decide) (by decide)]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    exact hOut _ (fun hw => (hadm.stackApart _ (codeRetAddr k e hi j hj)).2.2 hw)
  have hcan : canonical (s8.mem.readSize .q (s8.regs.get .rsp)) = true :=
    hreturnMem.symm ▸ hadm.returnCanonical
  obtain ⟨f, h9⟩ : ∃ f, f = X86.step returnInstr s8 := ⟨_, rfl⟩
  have hstep9 := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s8 p8.live hcan
  rw [← show f = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i36 s8 from h9] at hstep9
  obtain ⟨_, mf, pcf, dff, spf, gf⟩ := hstep9
  have mf' : f.mem = postMem := mf.trans p8.memory
  have haltStatus : (f.regs.get .rax).toNat = Status.OK := by
    change (f.regs.get .rax).toNat = 0
    rw [gf .rax (by decide), v8]; rfl
  have preserved : Returned e f := by
    refine ⟨pcf.trans hreturnMem, ?_, ?_, dff.trans p8.direction⟩
    · rw [spf, p8.regs .rsp (by decide) (by decide)]; rfl
    · intro g hg
      simp [sysvCalleeSaved] at hg
      have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx := by
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [gf g hr.1, p8.regs g hr.2.1 hr.2.2]
  have hrun : Run e.fetch e.cpu (trace k e) f := by
    change Run e.fetch e.cpu
      [(e.base + addr 0, setLimit k),
       (e.base + addr 5, loadStride),
       (e.base + addr 8, subtract),
       (e.base + addr 12, shift),
       (e.base + addr 16, compareLimit),
       (e.base + addr 19, selectCount),
       (e.base + addr 23, storeRoom),
       (e.base + addr 26, zeroStatus),
       (e.base + addr 28, returnInstr)] f
    rw [← init.pc, ← p1.pc, ← p2.pc, ← p3.pc, ← p4.pc, ← p5.pc, ← p6.pc, ← p7.pc, ← p8.pc]
    refine .step init.live (encodedFetch k hi hcode init.pc rfl (by rw [bodySize]; change 0 + 5 ≤ 29; decide)) ?_
    rw [← h1]
    refine .step p1.live (encodedFetch k hi (p1.memory ▸ hcode) p1.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h2]
    refine .step p2.live (encodedFetch k hi (p2.memory ▸ hcode) p2.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h3]
    refine .step p3.live (encodedFetch k hi (p3.memory ▸ hcode) p3.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h4]
    refine .step p4.live (encodedFetch k hi (p4.memory ▸ hcode) p4.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h5]
    refine .step p5.live (encodedFetch k hi (p5.memory ▸ hcode) p5.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h6]
    refine .step p6.live (encodedFetch k hi (p6.memory ▸ hcode) p6.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h7]
    refine .step p7.live (encodedFetch k hi (p7.memory ▸ hpost) p7.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h8]
    rw [h9]
    exact .step p8.live (encodedFetch k hi (p8.memory ▸ hpost) p8.pc rfl (by rw [bodySize]; decide)) (.nil _)
  have obs : observe e.cpu ((trace k e).map Prod.snd) =
      [(e.cpu, setLimit k), (s1, loadStride), (s2, subtract), (s3, shift), (s4, compareLimit), (s5, selectCount), (s6, storeRoom), (s7, zeroStatus), (s8, returnInstr)] := by
    change observe e.cpu [setLimit k, loadStride, subtract, shift, compareLimit, selectCount, storeRoom, zeroStatus, returnInstr] = _
    simp only [observe, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8]
  refine ⟨f, hrun, traceCloses k e, haltStatus, ⟨preserved, (h9.symm ▸ returnFP p8.live hcan).trans p8.fp⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · apply (result_iff k he).mpr
    refine ⟨haltStatus, ?_⟩
    have hv : value.toNat = room k (u64At m a.view) := by
      have hs : stride.toNat = u64At m a.view :=
        Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.view)
      exact (room_bv k stride (hs.symm ▸ he.header)).trans (congrArg (room k) hs)
    rw [← hv]
    refine ⟨value.isLt, ?_⟩
    rw [mf']
    exact readLE_write8 e.cpu.mem a.out value he.outFits
  · intro q hq
    rw [mf', hOut q hq, hadm.memory]
  · rw [obs]
    simp [accessList, accessOf, accesses, dataAccesses, operandAccess, inWord, loadStride, subtract,
      setLimit, Lantern.Proofs.X86_64.lantern_api_pending_kind.imm,
      Lantern.Proofs.X86_64.lantern_app_store_slot.binImm, Lantern.Proofs.X86_64.lantern_app_store_slot.binReg,
      compareLimit, selectCount, shift, Lantern.Proofs.X86_64.lantern_app_fork.shift, storeRoom, zeroStatus,
      Lantern.Proofs.X86_64.lantern_app_fork.i34, returnInstr,
      Lantern.Proofs.X86_64.lantern_app_fork.i36, Ea.addr, Ea.offset, inArg,
      p1.regs .rdi (by decide) (by decide), p6.regs .rsi (by decide) (by decide), outArg, p8.regs .rsp (by decide) (by decide)]
  · rw [obs]; rfl
  · intro ⟨s, i⟩ hs
    rw [obs] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h | h | h | h
    all_goals cases h
    · rfl
    · exact p1.regs _ (by decide) (by decide)
    · exact p2.regs _ (by decide) (by decide)
    · exact p3.regs _ (by decide) (by decide)
    · exact p4.regs _ (by decide) (by decide)
    · exact p5.regs _ (by decide) (by decide)
    · exact p6.regs _ (by decide) (by decide)
    · exact p7.regs _ (by decide) (by decide)
    · exact p8.regs _ (by decide) (by decide)

private theorem viewAccess {a : Args} {m : Memory} (he : Entry m a)
    {off : Nat} (hoff : off + 8 ≤ viewBytes) {q : Val}
    (hq : q ∈ (DataAccess.mk false (addr (a.view + off)) 8).addresses) :
    (spec k).readable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hj' : j < 8 := List.mem_range.mp hj
  have hin : off + j < viewBytes := by
    change off + 8 ≤ 8 at hoff
    change off + j < 8
    omega
  change Within a.view viewBytes _
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add he.viewFit hin

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : (spec k).writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image k e) (he : Entry m a) (hacc : accessList obs = accesses e a)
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
  rcases hraw with rfl | rfl | rfl
  · rw [← hwrite]; exact viewAccess k he (off := 0) (by decide) hp
  · rw [← hwrite]; exact writeAccess k he hp
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hstack := codeRetAddr k e him j (List.mem_range.mp hj)
    simp [hstack] at outside

private theorem stackExact {e : Env} {obs : List (Cpu × Instr)}
    (hsp : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) (hn : obs ≠ []) :
    stackUse e obs = 8 := by
  apply stackUse_eq_of_const e obs 8
  · intro x hx
    rw [hsp x hx, BitVec.add_comm, BitVec.add_sub_cancel]
    rfl
  · exact hn

theorem equal : (spec k).Equal .x86_64 stepBound (machine k) := by
  intro e m a he ha
  obtain ⟨f, hr, hcl, hs, habi, hres, hframe, hacc, hc, hsp⟩ := execution k e m a he ha
  refine ⟨⟨f, project e f (trace k e), ⟨trace k e, hr, hcl, rfl⟩⟩, ?_⟩
  intro f' run ⟨tr', hr', hcl', hrun⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun]
  refine ⟨{ result := hres
            writes := fun q hq => Or.inl (dataAllowed k ha.1 he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed k ha.1 he hacc false q hq)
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

theorem publicTrace : (spec k).PublicTrace (machine k) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _, _, _, _, hacc₁, hc₁, _⟩ := execution k e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _, _, _, _, hacc₂, hc₂, _⟩ := execution k e₂ m₂ a he₂ ha₂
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

abbrev ControlTrace : Prop := Lantern.Reference.NodeRequestLimit.ControlTrace k (machine k) controlExecution

theorem controlTrace : ControlTrace k := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _ hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution k e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution k e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  simp only [trace, hpub.1]

set_option maxHeartbeats 7000000 in
theorem nonVacuity : ∃ e m a, (spec k).entry m a ∧ (machine k).admissible e m a := by
  let base : Val := 0x1000
  let args : Args := ⟨.mainnet, 0x20038, 0x30000⟩
  let mem : Mem := { bytes := (mkCodeMem base (imageBytes k)).bytes ++ [(addr args.view, 88)] }
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((Regs.set default .rdi (addr args.view)).set .rsi (addr args.out)).set .rsp 0x10008 }
  let e : Env := ⟨base, (imageBytes k).size, fetchAt (imageBytes k) (instrAt k) base, bytesLoaded (imageBytes k) base,
    True, fun _ => "", c, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 8, 0⟩
  have ent : Entry mem.read args := by
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | decide | (cases k <;> decide +kernel)
  have hload : bytesLoaded (imageBytes k) base mem := by
    cases k <;> exact ⟨by decide, by decide⟩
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
             aligned := by cases k <;> decide
             stackFits := by cases k <;> decide
             returnCanonical := by cases k <;> decide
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
      · change ¬((p - 0x1000#64).toNat < (imageBytes k).size)
        rw [bodySize]; bv_omega
      · change ¬Within 0x20038 8 p; unfold Within; omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes k).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.NodeRequestLimit
