import LanternReference.E1Close
import LanternModels.X86_64.lantern_e1_closeImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.E1Close

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.E1Close Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1500000


abbrev imageBytes := lantern_e1_close.bytes0


abbrev stepBound (_ : Memory) (_ : Args) : Nat := 6

private def getBase : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 0 }), 3⟩
private def adjust : Instr := ⟨.bin .add .q (.reg .rax) (.imm (-24#64)), 4⟩
private def storeOffset : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.imm 24), 7⟩
private def storeRoom : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 8 }) (.reg .rax), 4⟩
private def zeroStatus : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i34
private def returnInstr : Instr := Lantern.Proofs.X86_64.lantern_app_fork.i36

def program : List (Nat × Instr × List UInt8) :=
  [(0, getBase, [0x48, 0x8b, 0x07]),
   (3, adjust, [0x48, 0x83, 0xc0, 0xe8]),
   (7, storeOffset, [0x48, 0xc7, 0x06, 0x18, 0, 0, 0]),
   (14, storeRoom, [0x48, 0x89, 0x46, 8]),
   (18, zeroStatus, [0x31, 0xc0]),
   (20, returnInstr, [0xc3])]

theorem encodingMatches : (program).flatMap (·.2.2) = (imageBytes).data.toList := by decide

def instrAt (offset : Nat) : Option Instr :=
  ((program).find? (·.1 == offset)).map (·.2.1)

private theorem bodySize : (imageBytes).size = 21 := by decide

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

private theorem addImm (v : Val) {e : Env} {s b : Cpu} (h : At e s 3 e.cpu.mem)
    (hb : b = step ⟨.bin .add .q (.reg .rax) (.imm v), 4⟩ s) :
    At e b 7 e.cpu.mem ∧ b.regs.get .rax = s.regs.get .rax + v := by
  rw [hb,step_add_reg_op .q .rax false (.imm v) (show Live s from h.live) rfl]
  refine ⟨h.same (len := 4) h.live rfl rfl ?_ ?_ rfl,?_⟩
  · intro g hg _ _ _
    cases g <;> first | rfl | exact (hg rfl).elim
  · simp [Flags.add,Flags.fromResult]
  · simp [Cpu.getReg,Cpu.readOperand,Value.writeView_q,Flags.addResult]


private theorem offsetStep {s : Cpu} (h : s.ms = none) :
    X86.step storeOffset s =
      (s.writeMem .q (s.regs.get .rsi) 24).setRip (s.rip + 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped, h]
  simp [X86.step, storeOffset, hlive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]

private theorem storeStep {s : Cpu} (h : s.ms = none) :
    X86.step storeRoom s =
      (s.writeMem .q (s.regs.get .rsi + 8) (s.regs.get .rax)).setRip (s.rip + 4) := by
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
  [⟨false, addr (a.view+0), 8⟩, ⟨true, addr a.out, 8⟩, ⟨true, addr (a.out+8), 8⟩,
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
  let value := addr (room m a)
  let mid := e.cpu.mem.writeSize .q (addr a.out) 24
  let postMem := mid.writeSize .q (addr (a.out+8)) value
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
  obtain ⟨s2,h2⟩ : ∃ s2, s2 = X86.step adjust s1 := ⟨_,rfl⟩
  obtain ⟨p2,rax2⟩ := addImm (-24#64) p1 h2
  have v2 : s2.regs.get .rax = value := by rw [rax2,rax_1]; exact lengthEq he
  obtain ⟨s3,h3⟩ : ∃ s3, s3 = X86.step storeOffset s2 := ⟨_,rfl⟩
  have p3 : At e s3 14 mid := by
    rw [h3,offsetStep p2.live]
    refine ⟨p2.live,?_,?_,p2.regs,p2.direction,p2.fp⟩
    · change s2.rip + 7#64 = e.base + 14#64
      rw [p2.pc,BitVec.add_assoc]; rfl
    · change s2.mem.writeSize .q _ _ = _
      rw [p2.memory,p2.regs .rsi (by decide) (by decide) (by decide) (by decide),outArg]
  have v3 : s3.regs.get .rax = value := by rw [h3,offsetStep p2.live]; exact v2
  obtain ⟨s4,h4⟩ : ∃ s4, s4 = X86.step storeRoom s3 := ⟨_,rfl⟩
  have p4 : At e s4 18 postMem := by
    rw [h4,storeStep p3.live]
    refine ⟨p3.live,?_,?_,p3.regs,p3.direction,p3.fp⟩
    · change s3.rip + 4#64 = e.base + 18#64
      rw [p3.pc,BitVec.add_assoc]; rfl
    · change s3.mem.writeSize .q (s3.regs.get .rsi + 8) (s3.regs.get .rax) = _
      rw [p3.memory,p3.regs .rsi (by decide) (by decide) (by decide) (by decide),outArg,v3,
        show addr a.out + 8 = addr (a.out+8) from (BitVec.ofNat_add ..).symm]
  obtain ⟨s5, h5⟩ : ∃ s5, s5 = X86.step zeroStatus s4 := ⟨_, rfl⟩
  have hstep5 := Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s4 p4.live
  rw [← show s5 = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i34 s4 from h5] at hstep5
  obtain ⟨l5, m5, pc5, df5, v5, g5⟩ := hstep5
  have p5 : At e s5 20 postMem := p4.same l5 pc5 m5 (fun g hr _ _ _ => g5 g hr) df5 (h5.symm ▸ zeroFP p4.live)
  have hmid (q) (hq : ¬Within a.out 16 q) : mid.read q = e.cpu.mem.read q :=
    writeSize_q_unchanged _ _ _ he.first q (fun h => hq (left (a := a) h))
  have hOut (q) (hq : ¬Within a.out 16 q) : postMem.read q = e.cpu.mem.read q :=
    (writeSize_q_unchanged _ _ _ he.second q (fun h => hq (right (a := a) h))).trans (hmid q hq)
  have loaded (mem : Mem) (same : ∀ q, ¬Within a.out 16 q → mem.read q = e.cpu.mem.read q) :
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
  have hreturnMem : s5.mem.readSize .q (s5.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [p5.memory, p5.regs .rsp (by decide) (by decide) (by decide) (by decide)]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    exact hOut _ (fun hw => (hadm.stackApart _ (codeRetAddr e hi j hj)).2.2 hw)
  have hcan : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true :=
    hreturnMem.symm ▸ hadm.returnCanonical
  obtain ⟨f, h6⟩ : ∃ f, f = X86.step returnInstr s5 := ⟨_, rfl⟩
  have hstep6 := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 s5 p5.live hcan
  rw [← show f = X86.step Lantern.Proofs.X86_64.lantern_app_fork.i36 s5 from h6] at hstep6
  obtain ⟨_, mf, pcf, dff, spf, gf⟩ := hstep6
  have mf' : f.mem = postMem := mf.trans p5.memory
  have haltStatus : (f.regs.get .rax).toNat = Status.OK := by
    change (f.regs.get .rax).toNat = 0
    rw [gf .rax (by decide), v5]; rfl
  have preserved : Returned e f := by
    refine ⟨pcf.trans hreturnMem, ?_, ?_, dff.trans p5.direction⟩
    · rw [spf, p5.regs .rsp (by decide) (by decide) (by decide) (by decide)]; rfl
    · intro g hg
      simp [sysvCalleeSaved] at hg
      have hr : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdx ∧ g ≠ .r8 := by
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [gf g hr.1, p5.regs g hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2]
  have hrun : Run e.fetch e.cpu (trace e) f := by
    change Run e.fetch e.cpu
      [(e.base + addr 0, getBase),
       (e.base + addr 3, adjust),
       (e.base + addr 7, storeOffset),
       (e.base + addr 14, storeRoom),
       (e.base + addr 18, zeroStatus),
       (e.base + addr 20, returnInstr)] f
    rw [← init.pc, ← p1.pc, ← p2.pc, ← p3.pc, ← p4.pc, ← p5.pc]
    refine .step init.live (encodedFetch hi (init.memory ▸ hcode) init.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h1]
    refine .step p1.live (encodedFetch hi (p1.memory ▸ hcode) p1.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h2]
    refine .step p2.live (encodedFetch hi (p2.memory ▸ hcode) p2.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h3]
    refine .step p3.live (encodedFetch hi (p3.memory ▸ hfirst) p3.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h4]
    refine .step p4.live (encodedFetch hi (p4.memory ▸ hpost) p4.pc rfl (by rw [bodySize]; decide)) ?_
    rw [← h5]
    rw [h6]
    exact .step p5.live (encodedFetch hi (p5.memory ▸ hpost) p5.pc rfl (by rw [bodySize]; decide)) (.nil _)
  have obs : observe e.cpu ((trace e).map Prod.snd) =
      [(e.cpu,getBase),(s1,adjust),(s2,storeOffset),(s3,storeRoom),(s4,zeroStatus),(s5,returnInstr)] := by
    change observe e.cpu [getBase,adjust,storeOffset,storeRoom,zeroStatus,returnInstr] = _
    simp only [observe, ← h1, ← h2, ← h3, ← h4, ← h5]
  refine ⟨f, hrun, traceCloses e, haltStatus, ⟨preserved, (h6.symm ▸ returnFP p5.live hcan).trans p5.fp⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨haltStatus, ?_, ?_⟩
    · rw [ref_eq,mf']
      exact retained (a := a) (before := mid.read) he.first
        ⟨by change 24 < 2^64; decide,readLE_write8 e.cpu.mem a.out 24 he.first⟩
        (writeSize_q_unchanged _ _ _ he.second)
    · rw [ref_eq,mf']
      change HoldsU64 postMem.read (a.out+8) (room m a)
      have hv : value.toNat = room m a := by
        rw [show value = addr (room m a) from rfl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lengthBound m a)]
      rw [← hv]
      exact ⟨value.isLt,readLE_write8 mid _ value he.second⟩
  · intro q hq
    rw [mf', hOut q hq, hadm.memory]
  · rw [obs]
    simp [accessList, accessOf, accesses, dataAccesses, operandAccess, getBase, adjust, storeOffset, storeRoom, zeroStatus, returnInstr,
      Lantern.Proofs.X86_64.lantern_app_store_slot.binReg,
      Lantern.Proofs.X86_64.lantern_app_fork.i34, returnInstr,
      Lantern.Proofs.X86_64.lantern_app_fork.i36, Ea.addr, Ea.offset, viewArg,
      p2.regs .rsi (by decide) (by decide) (by decide) (by decide), p3.regs .rsi (by decide) (by decide) (by decide) (by decide),
      outArg, p5.regs .rsp (by decide) (by decide) (by decide) (by decide), addr, BitVec.ofNat_add]
  · rw [obs]; rfl
  · intro ⟨s, i⟩ hs
    rw [obs] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h | h | h
    all_goals cases h
    · rfl
    · exact p1.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p2.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p3.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p4.regs _ (by decide) (by decide) (by decide) (by decide)
    · exact p5.regs _ (by decide) (by decide) (by decide) (by decide)

private theorem viewAccess {a : Args} {m : Memory} (he : Entry m a)
    {off : Nat} (hoff : off + 8 ≤ 8) {q : Val}
    (hq : q ∈ (DataAccess.mk false (addr (a.view + off)) 8).addresses) :
    spec.readable m a q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hj' : j < 8 := List.mem_range.mp hj
  have hin : off + j < 8 := by
    change off + 8 ≤ 8 at hoff
    change off + j < 8
    omega
  change Within a.view 8 _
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
  rcases hraw with rfl | rfl | rfl | rfl
  · rw [← hwrite]; exact viewAccess he (off := 0) (by decide) hp
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    rw [← hwrite]
    exact left (a := a) (within_of_add he.first (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    rw [← hwrite]
    exact right (a := a) (within_of_add he.second (List.mem_range.mp hj))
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

abbrev ControlTrace : Prop := Lantern.Reference.E1Close.ControlTrace machine controlExecution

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
      · change ¬Within 0x20038 8 p; unfold Within; omega
      · change ¬Within 0x30000 16 p; unfold Within; omega
    · intro p hp
      change Within 0x30000 16 p at hp
      unfold Within at hp
      change ¬((p - 0x1000#64).toNat < (imageBytes).size)
      rw [bodySize]; bv_omega

end Lantern.X86_64.E1Close
