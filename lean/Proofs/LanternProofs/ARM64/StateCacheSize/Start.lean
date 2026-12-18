import LanternProofs.ARM64.StateCacheSize.Frame
namespace Lantern.ARM64.StateCacheSize

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.StateCacheSize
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

structure At (e : Env) (s : State) (i : Nat) : Prop where
  pc : s.pc = e.base + addr (4*i)
  live : s.status = .Running
  sp : s.sp = low e
  fp : floatingState s = floatingState e.state
  regs : ∀ k, 18 ≤ k → k < 29 → value s k = value e.state k
  memory : StackMem e s.mem 16

theorem reg (ha : admitted e m a) (h : At e s i) (hi : i < 9) (ins : Instr)
    (code : (ops e a)[i]! = ins) (nr : isReturn ins = false) (nc : isCall ins = false)
    (quiet : event ins s = frameEvent e i []) (d : Nat) (hd : d < 18) (v : BitVec 64)
    (step : e.prog.evalInst ins s = put s d v) :
    ∃ t, At e t (i+1) ∧ Prefix e s t [frameEvent e i []] ∧ value t d = v ∧
      ∀ k, k < 32 → k ≠ d → value t k = value s k := by
  have same := fun k hk ne => putOther s d k v (by omega) hk ne
  exact ⟨put s d v,⟨pcNext h.pc,h.live,h.sp,h.fp,fun k lo up =>
    (same _ (by omega) (by omega)).trans (h.regs k lo up),h.memory⟩,
    stepAt ha.1 h.live h.memory.permissions.loaded h.pc hi code nr nc quiet step,
    putValue s d v (by omega),same⟩

def beforeCall (e : Env) : List Event :=
  [⟨e.base + addr 0,e.state.sp,pairAccess e true 0,none⟩,frameEvent e 1 [],
   frameEvent e 2 [],frameEvent e 3 [],frameEvent e 4 [],frameEvent e 5 []]

theorem enter (ha : admitted e m a) :
    ∃ t, At e t 6 ∧ Prefix e e.state t (beforeCall e) ∧
      value t 0 = addr a.validators ∧ value t 1 = addr a.table ∧ value t 2 = addr a.size ∧ value t 3 = 0 := by
  obtain ⟨b,hb,w0⟩ := pushFirst ha
  obtain ⟨c,hc,w1⟩ := setFramePointer ha hb
  have start : At e c 2 := ⟨hc.pc,hc.live,hc.sp,hc.fp,fun k _ up => hc.regs k (by omega) (by omega),hc.memory⟩
  obtain ⟨d,hd,w2,out,k2⟩ := reg ha start (by decide) _ rfl rfl rfl
    (Event.mk.injEq .. |>.mpr ⟨hc.pc,hc.sp,rfl,rfl⟩) 2 (by decide) _ (copyStep _ _ 2 1)
  let off := (delta e a).signExtend 64 <<< 12
  obtain ⟨f,hf,w3,hi,k3⟩ := reg ha hd (by decide) (.adr true (r 1) off) rfl rfl rfl
    (Event.mk.injEq .. |>.mpr ⟨hd.pc,hd.sp,rfl,rfl⟩) 1 (by decide) (page d.pc + off) rfl
  obtain ⟨g,hg,w4,lo,k4⟩ := reg ha hf (by decide) _ rfl rfl rfl
    (Event.mk.injEq .. |>.mpr ⟨hf.pc,hf.sp,rfl,rfl⟩) 1 (by decide) _ (pageAdd _ _ (offset a))
  obtain ⟨t,ht,w5,zero,k5⟩ := reg ha hg (by decide) _ rfl rfl rfl
    (Event.mk.injEq .. |>.mpr ⟨hg.pc,hg.sp,rfl,rfl⟩) 3 (by decide) _ (moveZero _ _ 3 0)
  refine ⟨t,ht,((((w0.append w1).append w2).append w3).append w4).append w5,?_,?_,?_,zero⟩
  · rw [k5 _ (by decide) (by decide),k4 _ (by decide) (by decide),k3 _ (by decide) (by decide),
      k2 _ (by decide) (by decide),hc.regs _ (by decide) (by decide)]
    exact ha.2.argRegs 0 (by simp [argsList])
  · rw [k5 _ (by decide) (by decide),lo,hi,hd.pc]
    change page (e.base+12) + ((delta e a).signExtend 64 <<< 12) + (offset a).zeroExtend 64 = _
    rw [ha.1.reach,BitVec.add_comm (page (e.base+12)),BitVec.sub_add_cancel]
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
  · rw [k5 _ (by decide) (by decide),k4 _ (by decide) (by decide),k3 _ (by decide) (by decide),
      out,hc.regs _ (by decide) (by decide)]
    exact ha.2.argRegs 1 (by simp [argsList])

end Lantern.ARM64.StateCacheSize
