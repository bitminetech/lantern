import LanternProofs.ARM64.ValidatorReward.RootRun

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

open GetTotalActiveBalance (validatorsPartOffset validatorsOffset validatorsCountOffset)

structure Cursor (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (i : Nat) : Prop where
  run : s.status = .Running
  pc : s.pc = wrapperPC e (4*i)
  sp : s.sp = addr (frameBase e a)
  preserved : ∀ j, 18 ≤ j → j ≤ 28 → s.readReg64 (argReg j) = e.state.readReg64 (argReg j)
  kept : saved e a s.mem
  frame : FrameMemory e m s.mem
  value : s.mem.read64 (addr (opPos e a)) = addr (operand m a)
  upper : operand m a < 2^64
  pos : early a = true → 0 < operand m a

variable {i : Nat}

def atStep (e : Env) (a : Args) (i : Nat) (ac : List DataAccess := []) :=
  row e a (4*i) ac

def Decoded (k : Bool) (p : Preset) (i : Nat) (x : Instr) : Prop :=
  ∃ h : i < count k p, ∀ b c r,
    decode ((linkedArr k p b c r)[i]'(by rw [callerLinkedArr_size];exact h)) = some x

theorem Cursor.al (C : Cursor e m a s i) (v : Admit e m a) : s.spAligned = true := by
  apply stateSpAligned
  have := room v
  have := e.state.sp.isLt
  rw [C.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : frameBase e a < 2^64)]
  exact (frameAlign v).1

theorem one (v : Admit e m a) (C : Cursor e m a s i) {x : Instr} {ac : List DataAccess}
    (hd : Decoded (early a) a.preset i x) (nr : isReturn x = false) (nc : isCall x = false)
    (ev : mkEvent x s = ⟨s.pc,s.sp,ac,none⟩) :
    Prefix e s (e.prog.evalInst x s) [atStep e a i ac] := by
  obtain ⟨sz,h⟩ := hd
  have step := flatOne (i:=x) v.matching C.frame.loaded C.run C.pc (by omega)
    (by simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 4)] using sz)
    (by simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 4)];exact h) nr nc rfl
  rw [v.matching.mkEvent,ev,C.pc,C.sp] at step
  exact step

theorem tick (C : Cursor e m a s i) {d : BitVec 5}
    (small : d.toNat < 18)
    (pc : t.pc = s.pc + 4#64) (mem : t.mem = s.mem) (run : t.status = s.status) (sp : t.sp = s.sp)
    (rest : ∀ k : BitVec 5, k ≠ d → t.readReg64 (.gpr k) = s.readReg64 (.gpr k)) :
    Cursor e m a t (i+1) := by
  refine ⟨run.trans C.run,?_,sp.trans C.sp,?_,mem ▸ C.kept,mem ▸ C.frame,?_,C.upper,C.pos⟩
  · rw [pc,C.pc,advancePc,Nat.mul_succ]
  · intro j lo hi
    apply Eq.trans _ (C.preserved j lo hi)
    apply rest
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
    omega
  · rw [mem];exact C.value

theorem publicWord (v : Admit e m a) (C : Cursor e m a s i) {b : Nat} (ft : Fits b 8)
    (rd : ∀ p, Within b 8 p → readable m a p) :
    s.mem.canRead (addr b) 8 = true ∧ s.mem.read64 (addr b) = addr (u64At m b) := by
  constructor
  · apply canRead8_of_canRead1
    intro j hj
    exact C.frame.readPerm _ (v.entry.readPerm _ (rd _ (BaseReward.within_of_add ft hj)))
  · have eq : s.mem.read64 (addr b) = e.state.mem.read64 (addr b) := by
      apply readWordAgree
      intro j hj
      have read := rd _ (within_addr ft hj)
      rw [C.frame.preserved _ (fun u => (v.entry.stackApart _ u).2.1 read),v.entry.memory]
    rw [eq]
    have z : (e.state.mem.read64 (addr b)).toNat = u64At m b :=
      read64_toNat_eq_u64At _ _ v.entry.memory b
    simp only [← z,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem headerWord (v : Admit e m a) (C : Cursor e m a s i) (ent : Entry m a) (d : Nat)
    (le : d = validatorsOffset a.preset ∨ d = validatorsCountOffset a.preset) :
    s.mem.canRead (addr (a.state+d)) 8 = true ∧
      s.mem.read64 (addr (a.state+d)) = addr (u64At m (a.state+d)) := by
  have h : d + 8 ≤ GetTotalActiveBalance.beaconStateMinBytes a.preset := by
    rcases le with rfl|rfl <;> cases a.preset <;> decide
  have fit := ent.balance.2.1
  unfold Fits at fit
  apply publicWord v C (by unfold Fits;omega)
  intro p hp
  refine .inl (.inl ?_)
  unfold Within at *
  omega

theorem step_ldr_reg (prog : Arm64.Program) (s : Arm64.State)
    (rt rn rm : BitVec 5) (hrt : rt ≠ 31#5)
    (ea : BitVec 64) (hea : s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0) = (ea, none) := by
    dsimp only [evalAddrMode, extendVal]; rw [BitVec.shiftLeft_zero, hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
    hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

theorem step_add_shift (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, Bool.false_eq_true, ite_false,
      addWithCarry64_false_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

theorem step_add_scaled (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 7) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + (s.readReg64 (.gpr rm) <<< 7) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 7) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + (s.readReg64 (.gpr rm) <<< 7))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, show 7 % 64 = 7 by decide, Bool.false_eq_true, ite_false,
      addWithCarry64_false_res, Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

theorem step_ubfm_lsr (prog : Arm64.Program) (rd rn : BitVec 5) (hrd : rd ≠ 31#5)
    (immr : Nat) (him : immr = 2) (s : Arm64.State) :
    let s' := prog.evalInst (.bitfield .W64 .UBFM (.gpr rd) (.gpr rn) immr 63) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧ s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) >>> immr ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval_bf :
      evalBitfield .W64 .UBFM (s.readReg .W64 (.gpr rd)) (s.readReg .W64 (.gpr rn)) immr 63 =
        s.readReg64 (.gpr rn) >>> immr := by
    subst immr; rfl
  have hev : prog.evalInst (.bitfield .W64 .UBFM (.gpr rd) (.gpr rn) immr 63) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) >>> immr)).advancePC := by
    dsimp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execBitfield]
    rw [heval_bf]; rfl
  rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

end Lantern.Proofs.ARM64.ValidatorReward
