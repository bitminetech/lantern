import LanternProofs.ARM64.StateCacheInit.Frame
namespace Lantern.ARM64.StateCacheInit

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.StateCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz setFp iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

theorem writeRegSame (s : State) (d : Nat) (hd : d < 31) (val : BitVec 64) :
    value (s.writeReg64 (r d) val) d = val := by
  exact putValue _ _ _ (by omega)

theorem writeRegOther (s : State) (d k : Nat) (val : BitVec 64) (hd : d < 32)
    (hk : k < 32) (ne : k ≠ d) : value (s.writeReg64 (r d) val) k = value s k :=
  putOther _ _ _ _ hd hk ne

theorem copyStep (p : Program) (s : State) (dst src : Nat) :
    p.evalInst (copyReg dst src) s = put s dst (value s src) := by
  simp [Program.evalInst,copyReg,execInstWithSvc,shiftVal,shift64,evalLogical,show s.readReg64 .xzr = 0#64 from rfl,State.readReg,State.writeReg]
  <;> rfl


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i : Nat}

theorem pageAdd (p : Program) (s : State) (k : BitVec 12) :
    p.evalInst (.addSubImm .W64 .ADD (r 1) (r 1) k false) s =
      put s 1 (value s 1 + k.zeroExtend 64) := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res,put,value]
  <;> rfl

structure MemoryOK (e : Env) (a : Args) (mem : Arm64.Memory) : Prop where
  permissions : MemRel e mem
  outside : ∀ q, ¬Writable a q → ¬stack e q → mem.read8 q = e.state.mem.read8 q
  saved : ∀ n k, Saved e n k → mem.read64 (slot e n) = value e.state k

theorem tempOK (ha : admitted e m a) : Slot a (stackBase e + 32) := by
  have fit : Fits (stackBase e+32) 8 := frameFits e (by decide)
  have low : (low e).toNat = stackBase e := Lantern.Reference.SrLayout.addrNat (by unfold Fits at fit;omega)
  have align := lowAligned ha
  rw [low] at align
  exact ⟨fit,by omega,fun q g => (ha.2.stackApart _ (stackByte ha (by decide) g)).2.1,
    fun q g => (ha.2.stackApart _ (stackByte ha (by decide) g)).2.2⟩

theorem ptrStep (p : Program) (s : State) :
    p.evalInst (.addSubImm .W64 .ADD (r 2) .sp 32 false) s = put s 2 (s.sp + 32) := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,
    addWithCarry64_false_res,put,value]
  <;> rfl

structure At (e : Env) (a : Args) (s : State) (i : Nat) : Prop where
  pc : s.pc = e.base + addr (4*i)
  live : s.status = .Running
  sp : s.sp = low e
  fp : floatingState s = floatingState e.state
  regs : ∀ k, 18 ≤ k → k < 29 → value s k = value e.state k
  memory : MemoryOK e a s.mem

theorem reg (ha : admitted e m a) (h : At e a s i) (hi : i < 26) (ins : Instr)
    (code : (ops e a)[i]! = ins) (nr : isReturn ins = false) (nc : isCall ins = false)
    (quiet : event ins s = frameEvent e i []) (d : Nat) (hd : d < 18) (v : BitVec 64)
    (step : e.prog.evalInst ins s = put s d v) :
    ∃ t, At e a t (i+1) ∧ Prefix e s t [frameEvent e i []] ∧ t.mem = s.mem ∧ value t d = v ∧
      ∀ k, k < 32 → k ≠ d → value t k = value s k := by
  have same := fun k hk ne => putOther s d k v (by omega) hk ne
  exact ⟨put s d v,⟨pcNext h.pc,h.live,h.sp,h.fp,fun k lo up =>
    (same _ (by omega) (by omega)).trans (h.regs k lo up),h.memory⟩,
    stepAt ha.1 h.live h.memory.permissions.loaded h.pc hi code nr nc quiet step,
    rfl,putValue s d v (by omega),same⟩

abbrev storeArgs : Instr := .stp .W64 (r 0) (r 1) (.Offset .sp 16)

theorem storePair (ha : admitted e m a) (h : FrameCursor e s 2 16) :
    ∃ t, At e a t 3 ∧ Prefix e s t [frameEvent e 2 (pairAccess e true 16)] ∧
      value t 0 = addr a.validators ∧ (∀ q, Writable a q → t.mem.read8 q = m q) := by
  let t := putMem s (pairMemory e s.mem 0 16)
  have sm := h.memory.writePair (reg:=0) ha (by decide) (by decide) .count .cache
  have fr : MemoryOK e a t.mem := ⟨sm.permissions,fun q _ => sm.outside q,
    fun n k g => sm.saved n k g (by cases g <;> decide)⟩
  have loc : s.sp + addr 16 = slot e 16 := h.sp ▸ slotLow e 16
  have nextLoc : s.sp + addr 16 + 8 = slot e 24 := by rw [loc];exact slotAdd e 16 8
  have al := armSpAligned s (h.sp.symm ▸ lowAligned ha)
  have can0 : s.mem.canWrite (s.sp + addr 16) 8 = true := by
    rw [loc];exact h.memory.permissions.stackCanWrite ha 16 (by decide)
  have can1 : s.mem.canWrite (s.sp + addr 16 + 8) 8 = true := by
    rw [nextLoc];exact h.memory.permissions.stackCanWrite ha 24 (by decide)
  have step : e.prog.evalInst storeArgs s = t := by
    change Arm64.execInstWithSvc (evalSvc e.prog.svc)
      (.stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset .sp (addr 16))) s = _
    rw [step_stp_sp_off _ _ _ _ al can0 can1,loc,show slot e 16 + 8#64 = slot e 24 from slotAdd e 16 8]
    change putMem s ((s.mem.write64 (slot e 16) (value s 0)).write64 (slot e 24) (value s 1)) = _
    rw [h.regs 0 (by decide) (by decide),h.regs 1 (by decide) (by decide)]
    rfl
  refine ⟨t,⟨pcNext h.pc,h.live,h.sp,h.fp,fun k _ up => h.regs k (by omega) (by omega),fr⟩,?_,
    (h.regs 0 (by decide) (by decide)).trans (ha.2.argRegs 0 (by simp [argsList])),?_⟩
  · refine stepAt ha.1 h.live h.memory.permissions.loaded h.pc (by decide) rfl rfl rfl ?_ step
    change Event.mk s.pc s.sp [⟨true,s.sp+addr 16,8⟩,⟨true,s.sp+addr 16+8,8⟩] none = _
    rw [nextLoc,loc,h.sp,h.pc];rfl
  · exact fun q w => (sm.outside q (fun g => (ha.2.stackApart q g).2.2 w)).trans (ha.2.memory q)

theorem joinPage (a : Args) : page (addr a.table) + (offset a).zeroExtend 64 = addr a.table := by
    unfold page offset
    generalize addr a.table = q
    rw [BitVec.add_eq_or_of_and_eq_zero]
    · apply BitVec.eq_of_getElem_eq
      intro i hi
      by_cases h : i < 12
      · simp [BitVec.getElem_setWidth,h,show (0xfffffffffffff000#64)[i] = false by
          revert hi h;revert i;decide]
        rfl
      · simp [BitVec.getElem_setWidth,h,show (0xfffffffffffff000#64)[i] = true by
          revert hi h;revert i;decide]
    · apply BitVec.eq_of_getElem_eq
      intro i hi
      by_cases h : i < 12
      · simp [BitVec.getElem_setWidth,h,show (0xfffffffffffff000#64)[i] = false by
          revert hi h;revert i;decide]
      · simp [BitVec.getElem_setWidth,h]

def beforeCall (e : Env) : List Event :=
  [⟨e.base + addr 0,e.state.sp,pairAccess e true 0,none⟩,frameEvent e 1 [],
   frameEvent e 2 (pairAccess e true 16),frameEvent e 3 [],frameEvent e 4 [],frameEvent e 5 [],frameEvent e 6 []]

theorem enter (ha : admitted e m a) :
    ∃ t, At e a t 7 ∧ Prefix e e.state t (beforeCall e) ∧
      value t 0 = addr a.validators ∧ value t 1 = addr a.table ∧ value t 2 = slot e 32 ∧ value t 3 = 0 ∧
      (∀ q, Writable a q → t.mem.read8 q = m q) := by
  obtain ⟨b,hb,w0⟩ := pushFirst ha
  obtain ⟨c,hc,w1⟩ := setFramePointer ha hb
  obtain ⟨d,hd,w2,idx,cache⟩ := storePair ha hc
  let off := (delta e a).signExtend 64 <<< 12
  obtain ⟨f,hf,w3,m3,hi,k3⟩ := reg ha hd (by decide) (.adr true (r 1) off) rfl rfl rfl
    (Event.mk.injEq .. |>.mpr ⟨hd.pc,hd.sp,rfl,rfl⟩) 1 (by decide) (page d.pc + off) rfl
  obtain ⟨g,hg,w4,m4,lo,k4⟩ := reg ha hf (by decide) _ rfl rfl rfl
    (Event.mk.injEq .. |>.mpr ⟨hf.pc,hf.sp,rfl,rfl⟩) 1 (by decide) _ (pageAdd _ _ (offset a))
  obtain ⟨u,hu,w5,m5,out,k5⟩ := reg ha hg (by decide) _ rfl rfl rfl
    (Event.mk.injEq .. |>.mpr ⟨hg.pc,hg.sp,rfl,rfl⟩) 2 (by decide) _ (ptrStep _ _)
  obtain ⟨t,ht,w6,m6,zero,k6⟩ := reg ha hu (by decide) _ rfl rfl rfl
    (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩) 3 (by decide) _ (moveZero _ _ 3 0)
  refine ⟨t,ht,(((((w0.append w1).append w2).append w3).append w4).append w5).append w6,?_,?_,?_,zero,?_⟩
  · rw [k6 _ (by decide) (by decide),k5 _ (by decide) (by decide),k4 _ (by decide) (by decide),
      k3 _ (by decide) (by decide),idx]
  · rw [k6 _ (by decide) (by decide),k5 _ (by decide) (by decide),lo,hi,hd.pc]
    change page (e.base+12) + ((delta e a).signExtend 64 <<< 12) + (offset a).zeroExtend 64 = _
    rw [ha.1.reach,BitVec.add_comm (page (e.base+12)),BitVec.sub_add_cancel,joinPage]
  · rw [k6 _ (by decide) (by decide),out,hg.sp]
    exact slotLow e 32
  · rw [m6,m5,m4,m3];exact cache

end Lantern.ARM64.StateCacheInit
