import LanternReference.NodeSegmentEnd
import LanternModels.X86_64.lantern_node_seg_endImage
import LanternModels.X86_64.lantern_node_side_endImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.NodeSegmentEnd

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSegmentEnd Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1500000

private abbrev k := Kind.blocks

abbrev imageBytes := lantern_node_seg_end.bytes0

theorem sideBytes : imageBytes.data = lantern_node_side_end.bytes0.data := by decide

abbrev stepBound (_ : Memory) (_ : Args) : Nat := 13

private def getKey : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .rdi, disp := 0 }), 3⟩
private def getBack : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdx, disp := 0 }), 3⟩
private def getBackEnd : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdx, disp := 8 }), 4⟩
private def getCur : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rsi, disp := 0 }), 3⟩
private def getCurEnd : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rsi, disp := 8 }), 4⟩
private abbrev initZero := Lantern.Proofs.X86_64.lantern_api_pending_kind.imm 0
private abbrev compareKey := Lantern.Proofs.X86_64.lantern_app_store_slot.binReg .cmp .rdi .r8
private def selectEnd : Instr := ⟨.cmov .e .q .rax (.reg .r9), 4⟩
private def storeRoom : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, getKey, [0x48, 0x8b, 0x3f]),
   (3, getBack, [0x4c, 0x8b, 0x02]),
   (6, getBackEnd, [0x4c, 0x8b, 0x4a, 0x08]),
   (10, initZero, [0xb8, 0x00, 0x00, 0x00, 0x00]),
   (15, compareKey, [0x4c, 0x39, 0xc7]),
   (18, selectEnd, [0x49, 0x0f, 0x44, 0xc1]),
   (22, getCur, [0x4c, 0x8b, 0x06]),
   (25, getCurEnd, [0x4c, 0x8b, 0x4e, 0x08]),
   (29, compareKey, [0x4c, 0x39, 0xc7]),
   (32, selectEnd, [0x49, 0x0f, 0x44, 0xc1]),
   (36, storeRoom, [0x48, 0x89, 0x01]),
   (39, zeroStatus, [0x31, 0xc0]),
   (41, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 42 := by decide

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
  regs : ∀ g, g ≠ .rax → g ≠ .r8 → g ≠ .r9 → g ≠ .rdi → s.regs.get g = e.cpu.regs.get g
  direction : s.flags.df = false
  fp : floatingState s = floatingState e.cpu

private theorem At.same {e : Env} {s t : Cpu} {off len : Nat} {mem : Mem}
    (h : At e s off mem) (live : t.ms = none) (pc : t.rip = s.rip + addr len)
    (memory : t.mem = s.mem) (regs : ∀ g, g ≠ .rax → g ≠ .r8 → g ≠ .r9 → g ≠ .rdi → t.regs.get g = s.regs.get g)
    (direction : t.flags.df = s.flags.df) (fp : floatingState t = floatingState s) :
    At e t (off + len) mem := by
  exact ⟨live, by rw [pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add],
    memory.trans h.memory, fun g hg hc hd hi => (regs g hg hc hd hi).trans (h.regs g hg hc hd hi),
    direction.trans h.direction, fp.trans h.fp⟩

private theorem getKeyStep {s : Cpu} (h : s.ms = none) :
    X86.step getKey s =
      (s.setReg .q .rdi (s.mem.readSize .q (s.regs.get .rdi + 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, getKey, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem getBackStep {s : Cpu} (h : s.ms = none) :
    X86.step getBack s =
      (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdx + 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, getBack, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem getBackEndStep {s : Cpu} (h : s.ms = none) :
    X86.step getBackEnd s =
      (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rdx + 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, getBackEnd, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem getCurStep {s : Cpu} (h : s.ms = none) :
    X86.step getCur s =
      (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rsi + 0))).setRip (s.rip + 3) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, getCur, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem getCurEndStep {s : Cpu} (h : s.ms = none) :
    X86.step getCurEnd s =
      (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rsi + 8))).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, getCurEnd, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem selectStep (s : Cpu) (h : Live s) :
    step selectEnd s =
      (s.setReg .q .rax (if Cc.eval .e s.flags then s.regs.get .r9 else s.regs.get .rax)).setRip
        (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, selectEnd, hlive, Op.lockIllegal, Cpu.readOperand, getReg_q]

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
      (s.writeMem .q (s.regs.get .rcx) (s.regs.get .rax)).setRip (s.rip + 3) := by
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
  [⟨false, addr (a.query + 0), 8⟩, ⟨false, addr (a.backfill + 0), 8⟩, ⟨false, addr (a.backfill + 8), 8⟩, ⟨false, addr (a.current + 0), 8⟩, ⟨false, addr (a.current + 8), 8⟩, ⟨true, addr a.out, 8⟩,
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
      (spec k).result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬(spec k).writable m a q → f.mem.read q = m q) ∧
      accessList (observe e.cpu ((trace e).map Prod.snd)) = accesses e a ∧
      calls e (observe e.cpu ((trace e).map Prod.snd)) = [] ∧
      (∀ s ∈ observe e.cpu ((trace e).map Prod.snd), s.1.regs.get .rsp = e.cpu.regs.get .rsp) := by
  obtain ⟨hi, hadm⟩ := ha
  have init : At e e.cpu 0 e.cpu.mem :=
    ⟨hadm.live, by rw [← hi.offset]; exact hadm.pc, rfl, fun _ _ _ _ _ => rfl, hadm.direction, rfl⟩
  have hcode : bytesLoaded (imageBytes) e.base e.cpu.mem := hi.loaded ▸ hadm.loaded
  have queryArg : e.cpu.regs.get .rdi = addr a.query := hadm.argValues 0 (by simp [argsList])
  have currentArg : e.cpu.regs.get .rsi = addr a.current := hadm.argValues 1 (by simp [argsList])
  have backfillArg : e.cpu.regs.get .rdx = addr a.backfill := hadm.argValues 2 (by simp [argsList])
  have outArg : e.cpu.regs.get .rcx = addr a.out := hadm.argValues 3 (by simp [argsList])
  let key := addr (u64At m a.query)
  let alt := addr (u64At m a.backfill)
  let altEnd := addr (u64At m (a.backfill + 8))
  let cur := addr (u64At m a.current)
  let curEnd := addr (u64At m (a.current + 8))
  let fallback := if key = alt then altEnd else 0
  let value := if key = cur then curEnd else fallback
  let postMem := e.cpu.mem.writeSize .q (addr a.out) value
  obtain ⟨s1, h1⟩ : ∃ s1, s1 = X86.step getKey e.cpu := ⟨_, rfl⟩
  have m1 := getKeyStep init.live
  have p1 : At e s1 3 e.cpu.mem := by
    rw [h1, m1]
    refine init.same (len := 3) init.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have rdi_1 : s1.regs.get .rdi = key := by
    rw [h1, m1, Cpu.setRip_regs, setReg_q_same, init.memory, queryArg,
      show addr a.query + 0 = addr (a.query + 0) by unfold addr; rw [BitVec.ofNat_add]; rfl]
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory he.queryFits
  obtain ⟨s2, h2⟩ : ∃ s2, s2 = X86.step getBack s1 := ⟨_, rfl⟩
  have m2 := getBackStep p1.live
  have p2 : At e s2 6 e.cpu.mem := by
    rw [h2, m2]
    refine p1.same (len := 3) p1.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have rdi_2 : s2.regs.get .rdi = key := by
    rw [h2,m2]; exact rdi_1
  have r8_2 : s2.regs.get .r8 = alt := by
    rw [h2, m2, Cpu.setRip_regs, setReg_q_same, p1.memory, p1.regs .rdx (by decide) (by decide) (by decide) (by decide), backfillArg,
      show addr a.backfill + 0 = addr (a.backfill + 0) by unfold addr; rw [BitVec.ofNat_add]; rfl]
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory (show Fits (a.backfill + 0) 8 by have := he.backfillFits; unfold Fits at this ⊢; omega)
  obtain ⟨s3, h3⟩ : ∃ s3, s3 = X86.step getBackEnd s2 := ⟨_, rfl⟩
  have m3 := getBackEndStep p2.live
  have p3 : At e s3 10 e.cpu.mem := by
    rw [h3, m3]
    refine p2.same (len := 4) p2.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have rdi_3 : s3.regs.get .rdi = key := by
    rw [h3,m3]; exact rdi_2
  have r8_3 : s3.regs.get .r8 = alt := by
    rw [h3,m3]; exact r8_2
  have r9_3 : s3.regs.get .r9 = altEnd := by
    rw [h3, m3, Cpu.setRip_regs, setReg_q_same, p2.memory, p2.regs .rdx (by decide) (by decide) (by decide) (by decide), backfillArg,
      show addr a.backfill + 8 = addr (a.backfill + 8) by unfold addr; rw [BitVec.ofNat_add]; rfl]
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory (show Fits (a.backfill + 8) 8 by have := he.backfillFits; unfold Fits at this ⊢; omega)
  obtain ⟨s4, h4⟩ : ∃ s4, s4 = X86.step initZero s3 := ⟨_, rfl⟩
  have m4 := Lantern.Proofs.X86_64.lantern_api_pending_kind.immStep s3 0 p3.live
  have p4 : At e s4 15 e.cpu.mem := by
    rw [h4, m4]
    refine p3.same (len := 5) p3.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have rdi_4 : s4.regs.get .rdi = key := by
    rw [h4,m4]; exact rdi_3
  have r8_4 : s4.regs.get .r8 = alt := by
    rw [h4,m4]; exact r8_3
  have r9_4 : s4.regs.get .r9 = altEnd := by
    rw [h4,m4]; exact r9_3
  have rax_4 : s4.regs.get .rax = 0 := by
    rw [h4,m4]; rfl
  obtain ⟨s5, h5⟩ : ∃ s5, s5 = X86.step compareKey s4 := ⟨_, rfl⟩
  have m5 := Lantern.Proofs.X86_64.lantern_app_store_slot.cmpStep s4 .rdi .r8 p4.live
  have p5 : At e s5 18 e.cpu.mem := by
    rw [h5, m5]
    refine p4.same (len := 3) p4.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have flags5 : Cc.eval .e s5.flags = decide (key = alt) := by
    rw [h5, m5]
    change Cc.eval .e (Flags.sub .q (s4.regs.get .rdi) (s4.regs.get .r8) s4.flags) = _
    rw [cc_eq, rdi_4, r8_4]
  have rdi_5 : s5.regs.get .rdi = key := by
    rw [h5,m5]; exact rdi_4
  have r9_5 : s5.regs.get .r9 = altEnd := by
    rw [h5,m5]; exact r9_4
  have rax_5 : s5.regs.get .rax = 0 := by
    rw [h5,m5]; exact rax_4
  obtain ⟨s6, h6⟩ : ∃ s6, s6 = X86.step selectEnd s5 := ⟨_, rfl⟩
  have m6 := selectStep s5 p5.live
  have p6 : At e s6 22 e.cpu.mem := by
    rw [h6, m6]
    refine p5.same (len := 4) p5.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have rdi_6 : s6.regs.get .rdi = key := by
    rw [h6,m6]; exact rdi_5
  have rax_6 : s6.regs.get .rax = fallback := by
    rw [h6, m6, Cpu.setRip_regs, setReg_q_same, flags5, r9_5, rax_5]
    exact chooseVal _ _ _
  obtain ⟨s7, h7⟩ : ∃ s7, s7 = X86.step getCur s6 := ⟨_, rfl⟩
  have m7 := getCurStep p6.live
  have p7 : At e s7 25 e.cpu.mem := by
    rw [h7, m7]
    refine p6.same (len := 3) p6.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have rdi_7 : s7.regs.get .rdi = key := by
    rw [h7,m7]; exact rdi_6
  have rax_7 : s7.regs.get .rax = fallback := by
    rw [h7,m7]; exact rax_6
  have r8_7 : s7.regs.get .r8 = cur := by
    rw [h7, m7, Cpu.setRip_regs, setReg_q_same, p6.memory, p6.regs .rsi (by decide) (by decide) (by decide) (by decide), currentArg,
      show addr a.current + 0 = addr (a.current + 0) by unfold addr; rw [BitVec.ofNat_add]; rfl]
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory (show Fits (a.current + 0) 8 by have := he.currentFits; unfold Fits at this ⊢; omega)
  obtain ⟨s8, h8⟩ : ∃ s8, s8 = X86.step getCurEnd s7 := ⟨_, rfl⟩
  have m8 := getCurEndStep p7.live
  have p8 : At e s8 29 e.cpu.mem := by
    rw [h8, m8]
    refine p7.same (len := 4) p7.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have rdi_8 : s8.regs.get .rdi = key := by
    rw [h8,m8]; exact rdi_7
  have rax_8 : s8.regs.get .rax = fallback := by
    rw [h8,m8]; exact rax_7
  have r8_8 : s8.regs.get .r8 = cur := by
    rw [h8,m8]; exact r8_7
  have r9_8 : s8.regs.get .r9 = curEnd := by
    rw [h8, m8, Cpu.setRip_regs, setReg_q_same, p7.memory, p7.regs .rsi (by decide) (by decide) (by decide) (by decide), currentArg,
      show addr a.current + 8 = addr (a.current + 8) by unfold addr; rw [BitVec.ofNat_add]; rfl]
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory (show Fits (a.current + 8) 8 by have := he.currentFits; unfold Fits at this ⊢; omega)
  obtain ⟨s9, h9⟩ : ∃ s9, s9 = X86.step compareKey s8 := ⟨_, rfl⟩
  have m9 := Lantern.Proofs.X86_64.lantern_app_store_slot.cmpStep s8 .rdi .r8 p8.live
  have p9 : At e s9 32 e.cpu.mem := by
    rw [h9, m9]
    refine p8.same (len := 3) p8.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have flags9 : Cc.eval .e s9.flags = decide (key = cur) := by
    rw [h9, m9]
    change Cc.eval .e (Flags.sub .q (s8.regs.get .rdi) (s8.regs.get .r8) s8.flags) = _
    rw [cc_eq, rdi_8, r8_8]
  have rdi_9 : s9.regs.get .rdi = key := by
    rw [h9,m9]; exact rdi_8
  have rax_9 : s9.regs.get .rax = fallback := by
    rw [h9,m9]; exact rax_8
  have r9_9 : s9.regs.get .r9 = curEnd := by
    rw [h9,m9]; exact r9_8
  obtain ⟨s10, h10⟩ : ∃ s10, s10 = X86.step selectEnd s9 := ⟨_, rfl⟩
  have m10 := selectStep s9 p9.live
  have p10 : At e s10 36 e.cpu.mem := by
    rw [h10, m10]
    refine p9.same (len := 4) p9.live rfl rfl ?_ rfl rfl
    intro g ha hb hc hd
    cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim | exact (hc rfl).elim | exact (hd rfl).elim
  have v10 : s10.regs.get .rax = value := by
    rw [h10, m10, Cpu.setRip_regs, setReg_q_same, flags9, r9_9, rax_9]
    exact chooseVal _ _ _
  obtain ⟨s11, h11⟩ : ∃ s11, s11 = X86.step storeRoom s10 := ⟨_, rfl⟩
  have hstep11 := storeStep p10.live
  have p11 : At e s11 39 postMem := by
    rw [h11, hstep11]
    refine ⟨p10.live, ?_, ?_, p10.regs, p10.direction, p10.fp⟩
    · change s10.rip + 3#64 = e.base + 39#64
      rw [p10.pc, BitVec.add_assoc]; rfl
    · change s10.mem.writeSize .q _ _ = _
      rw [p10.memory, p10.regs .rcx (by decide) (by decide) (by decide) (by decide), outArg, v10]
  obtain ⟨s12, h12⟩ : ∃ s12, s12 = X86.step zeroStatus s11 := ⟨_, rfl⟩
  have hstep12 := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s11 p11.live
  rw [← show s12 = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i34 s11 from h12] at hstep12
  obtain ⟨l12, m12, pc12, df12, v12, g12⟩ := hstep12
  have p12 : At e s12 41 postMem := p11.same l12 pc12 m12 (fun g hr _ _ _ => g12 g hr) df12 (h12.symm ▸ zeroFP p11.live)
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
      have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .rdi := by
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [gf g hr.1, p12.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2]
  have hrun : Run e.fetch e.cpu (trace e) f := by
    change Run e.fetch e.cpu
      [(e.base + addr 0, getKey),
       (e.base + addr 3, getBack),
       (e.base + addr 6, getBackEnd),
       (e.base + addr 10, initZero),
       (e.base + addr 15, compareKey),
       (e.base + addr 18, selectEnd),
       (e.base + addr 22, getCur),
       (e.base + addr 25, getCurEnd),
       (e.base + addr 29, compareKey),
       (e.base + addr 32, selectEnd),
       (e.base + addr 36, storeRoom),
       (e.base + addr 39, zeroStatus),
       (e.base + addr 41, returnInstr)] f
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
      [(e.cpu, getKey), (s1, getBack), (s2, getBackEnd), (s3, initZero), (s4, compareKey), (s5, selectEnd), (s6, getCur), (s7, getCurEnd), (s8, compareKey), (s9, selectEnd), (s10, storeRoom), (s11, zeroStatus), (s12, returnInstr)] := by
    change observe e.cpu [getKey, getBack, getBackEnd, initZero, compareKey, selectEnd, getCur, getCurEnd, compareKey, selectEnd, storeRoom, zeroStatus, returnInstr] = _
    simp only [observe, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9, ← h10, ← h11, ← h12]
  refine ⟨f, hrun, traceCloses e, haltStatus, ⟨preserved, (h13.symm ▸ returnFP p12.live hcan).trans p12.fp⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · apply result_iff.mpr
    refine ⟨haltStatus, ?_⟩
    have hv : value.toNat = room m a := pick_nat m a
    rw [← hv]
    refine ⟨value.isLt, ?_⟩
    rw [mf']
    exact readLE_write8 e.cpu.mem a.out value he.outFits
  · intro q hq
    rw [mf', hOut q hq, hadm.memory]
  · rw [obs]
    simp [accessList, accessOf, accesses, dataAccesses, operandAccess, getKey, getBack, getBackEnd, initZero, compareKey, selectEnd, getCur, getCurEnd, storeRoom, zeroStatus, returnInstr,
      Lantern.Proofs.X86_64.lantern_api_pending_kind.imm, Lantern.Proofs.X86_64.lantern_app_store_slot.binReg,
      Lantern.Proofs.X86_64.lantern_app_fork.i34, returnInstr,
      Lantern.Proofs.X86_64.lantern_app_fork.i36, Ea.addr, Ea.offset, queryArg, currentArg, backfillArg,
      p1.regs .rdx (by decide) (by decide) (by decide) (by decide),
      p2.regs .rdx (by decide) (by decide) (by decide) (by decide),
      p6.regs .rsi (by decide) (by decide) (by decide) (by decide),
      p7.regs .rsi (by decide) (by decide) (by decide) (by decide),
      p10.regs .rcx (by decide) (by decide) (by decide) (by decide), outArg, p12.regs .rsp (by decide) (by decide) (by decide) (by decide), addr, BitVec.ofNat_add]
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

private theorem fieldWithin {p n off i : Nat} (hf : Fits p n) (ho : off + 8 ≤ n) (hi : i < 8) :
    Within p n (addr (p + off) + addr i) := by
  have hin : off + i < n := by omega
  simpa only [← BitVec.ofNat_add, Nat.add_assoc] using within_of_add hf hin

private theorem writeAccess {a : Args} {m : Memory} (he : Entry m a) {q : Val}
    (hq : q ∈ (DataAccess.mk true (addr a.out) 8).addresses) : (spec k).writable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact within_of_add he.outFits (List.mem_range.mp hj)

private theorem dataAllowed {e : Env} {m : Memory} {a : Args} {obs : List (Cpu × Instr)}
    (him : Image e) (he : Entry m a) (hacc : accessList obs = accesses e a)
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
  rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inl (fieldWithin he.queryFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (Or.inr (fieldWithin he.backfillFits (by decide : 0 + 8 ≤ 16) (List.mem_range.mp hj)))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (Or.inr (fieldWithin he.backfillFits (by decide : 8 + 8 ≤ 16) (List.mem_range.mp hj)))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (Or.inl (fieldWithin he.currentFits (by decide : 0 + 8 ≤ 16) (List.mem_range.mp hj)))
  · rw [← hwrite]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (Or.inl (fieldWithin he.currentFits (by decide : 8 + 8 ≤ 16) (List.mem_range.mp hj)))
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

theorem equal (sectionKind : Kind) : (spec sectionKind).Equal .x86_64 stepBound (machine) := by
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

abbrev ControlTrace : Prop := Lantern.Reference.NodeSegmentEnd.ControlTrace k machine controlExecution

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
  let args : Args := ⟨.mainnet, 0x20038, 0x20080, 0x200c0, 0x30000⟩
  let mem : Mem := mkCodeMem base imageBytes
  let c : Cpu := { (default : Cpu) with
    rip := base
    mem := mem
    regs := ((((Regs.set default .rdi (addr args.query)).set .rsi (addr args.current)).set .rdx
      (addr args.backfill)).set .rcx (addr args.out)).set .rsp 0x10008 }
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
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    · intro p hp; have h := hstack p hp
      refine ⟨?_, ?_, ?_⟩
      · change ¬((p - 0x1000#64).toNat < (imageBytes).size)
        rw [bodySize]; bv_omega
      · change ¬(Within 0x20038 8 p ∨ Within 0x20080 16 p ∨ Within 0x200c0 16 p)
        unfold Within
        omega
      · change ¬Within 0x30000 8 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 8 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.NodeSegmentEnd
