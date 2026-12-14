import LanternProofs.ARM64.lantern_node_eth1_snapshot_size.Execution

namespace Lantern.Proofs.ARM64.lantern_node_eth1_snapshot_size

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEth1SnapshotSize Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev kept (k : Nat) : Prop := k = 1 ∨ (18 ≤ k ∧ k ≤ 30)

structure CoreFrame (entry s : State) : Prop where
  memory : s.mem = entry.mem
  stack : s.sp = entry.sp
  running : s.status = entry.status
  float : floatingState s = floatingState entry
  regs : ∀ k, kept k → get s k = get entry k

@[simp] theorem getPutSame (s : State) (k : Nat) (v : Word)
    (h : BitVec.ofNat 5 k ≠ 31#5) : get (put s k v) k = v :=
  writeReg64_readReg64_same _ _ h _

@[simp] theorem getPutOther (s : State) (k l : Nat) (v : Word)
    (h : BitVec.ofNat 5 k ≠ BitVec.ofNat 5 l) : get (put s l v) k = get s k :=
  writeReg64_readReg64_diff _ _ _ _ h

@[simp] theorem getNext (s : State) (k : Nat) : get s.advancePC k = get s k := by
  unfold get r State.advancePC
  rfl
@[simp] theorem getPc (s : State) (k : Nat) (pc : Word) : get (s.setPC pc) k = get s k := by
  unfold get r State.setPC
  rfl
@[simp] theorem getFlags (s : State) (k : Nat) (ps : PState) :
    get (s.setPState ps) k = get s k := by
  unfold get r State.setPState
  rfl

namespace CoreFrame

theorem refl (s : State) : CoreFrame s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem put {entry s : State} (h : CoreFrame entry s) {d : Nat} (hd : d ≠ 1 ∧ d < 18) (value : Word) :
    CoreFrame entry (lantern_node_eth1_snapshot_size.put s d value) := by
  refine ⟨h.memory, h.stack, h.running, h.float, ?_⟩
  intro k saved
  rw [getPutOther, h.regs _ saved]
  intro equal
  have x := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_ofNat] at x
  rw [Nat.mod_eq_of_lt (by unfold kept at saved; omega),
    Nat.mod_eq_of_lt (by omega)] at x
  unfold kept at saved
  omega

theorem next {entry s : State} (h : CoreFrame entry s) : CoreFrame entry s.advancePC :=
  ⟨h.memory, h.stack, h.running, h.float, h.regs⟩

theorem flags {entry s : State} (h : CoreFrame entry s) (p : PState) :
    CoreFrame entry (s.setPState p) :=
  ⟨h.memory, h.stack, h.running, h.float, h.regs⟩

theorem jump {entry s : State} (h : CoreFrame entry s) (pc : Word) :
    CoreFrame entry (s.setPC pc) :=
  ⟨h.memory, h.stack, h.running, h.float, h.regs⟩

end CoreFrame

def pcAt (e : Env) (i : Nat) : Word := e.base + addr (4 * i)

def quietEvent (e : Env) (i : Nat) : Event :=
  ⟨pcAt e i, e.state.sp, [], none⟩

def Fragment (e : Env) (s t : State) (log : List Event) : Prop :=
  ∀ f tail, DWalk e.prog e.mkEvent 0 t f tail → DWalk e.prog e.mkEvent 0 s f (log ++ tail)

theorem fragmentEmpty (e : Env) (s : State) : Fragment e s s [] :=
  fun _ _ suffix => suffix

theorem fragmentAppend {e : Env} {s t u : State} {a b : List Event}
    (pre : Fragment e s t a) (post : Fragment e t u b) : Fragment e s u (a ++ b) := by
  intro f tail rest
  simpa only [List.append_assoc] using pre _ _ (post _ _ rest)

theorem fragmentStep {e : Env} {s t : State} {i : Fin 29} {ev : Event}
    {p : Preset} (hm : Match e p) (loaded : e.prog.CodeLoaded s.mem) (running : s.status = .Running)
    (pc : s.pc = pcAt e i.val) (ret : isReturn (instrs p)[i.val]! = false)
    (call : isCall (instrs p)[i.val]! = false)
    (sem : eval p e.prog i.val s = t) (observe : event (instrs p)[i.val]! s = ev) :
    Fragment e s t [ev] := by
  intro f tail rest
  have one := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := tail)
    running (fetch hm loaded pc) ret call
  change e.prog.evalInst (instrs p)[i.val]! s = t at sem
  rw [sem] at one
  have recording : e.mkEvent (instrs p)[i.val]! s = ev := by rw [hm.event, observe]
  rw [recording] at one
  exact one rest

theorem quietStep {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State} {i : Fin 29}
    (ha : admitted e m a) (frame : CoreFrame e.state s) (pc : s.pc = pcAt e i.val)
    (ret : isReturn (instrs a.preset)[i.val]! = false) (call : isCall (instrs a.preset)[i.val]! = false)
    (sem : eval a.preset e.prog i.val s = t)
    (obs : (event (instrs a.preset)[i.val]! s).accesses = [] ∧ (event (instrs a.preset)[i.val]! s).target = none) :
    Fragment e s t [quietEvent e i.val] := by
  apply fragmentStep ha.1 (frame.memory.symm ▸ ha.2.loaded)
    (frame.running.trans ha.2.running) pc ret call sem
  exact Event.mk.injEq .. |>.mpr ⟨pc, frame.stack, obs⟩

theorem advancePcAt {e : Env} {i : Nat} {s : State} (pc : s.pc = pcAt e i) :
    s.advancePC.pc = pcAt e (i + 1) := by
  simp only [State.advancePC, pc, pcAt, Nat.mul_add]
  change e.base + addr (4 * i) + addr 4 = e.base + addr (4 * i + 4)
  rw [show addr (4 * i + 4) = addr (4 * i) + addr 4 from BitVec.ofNat_add .., BitVec.add_assoc]

theorem pcForward {e : Env} {i j : Nat} {s : State}
    (hpc : s.pc = pcAt e i) (off : Word)
    (distance : addr (4*i) + off = addr (4*j)) :
    (s.setPC (s.pc + off)).pc = pcAt e j := by
  simp only [State.setPC, hpc, pcAt, BitVec.add_assoc, distance]

structure At (e : Env) (s : State) (idx : Nat) : Prop where
  frame : CoreFrame e.state s
  pc : s.pc = pcAt e idx

namespace At

theorem next {e : Env} {s : State} {i : Nat} (a : At e s i) : At e s.advancePC (i+1) :=
  ⟨a.frame.next, advancePcAt a.pc⟩

theorem write {e : Env} {s : State} {i d : Nat} (a : At e s i) (hd : d ≠ 1 ∧ d < 18) (v : Word) :
    At e (put s d v) i := ⟨a.frame.put hd v, a.pc⟩

theorem flags {e : Env} {s : State} {i : Nat} (a : At e s i) (ps : PState) :
    At e (s.setPState ps) i := ⟨a.frame.flags ps, a.pc⟩

theorem forward {e : Env} {s : State} {i j : Nat} (a : At e s i) (d : Word)
    (delta : addr (4*i) + d = addr (4*j)) :
    At e (s.setPC (s.pc + d)) j := ⟨a.frame.jump _, pcForward a.pc d delta⟩

end At

def readEvent (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, e.state.sp, [⟨false, addr p, 8⟩], none⟩

private theorem wordValue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (p : Nat) :
    e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt m p)]

theorem readPerm {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {base len off : Nat} (fits : Fits base len)
    (within : off + 8 ≤ len) (allowed : ∀ p, Within base len p → readable m a p) :
    e.state.mem.canRead (addr (base + off)) 8 = true :=
  canRead8_of_canRead1 _ _ (fun _j hj => ha.2.readPerm _ (allowed _ (addr_within_sub fits within hj)))

private theorem viewArg {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) : get e.state 0 = addr a.view :=
  ha.2.argRegs 0 (by simp [argsList])

theorem readWordStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Fin 29} {s : State} (pos : At e s i.val)
    (ptr : get s 0 = addr a.view) {reg off : Nat} (code : (instrs a.preset)[i.val]! = load reg (addr off))
    (perm : e.state.mem.canRead (addr (a.view + off)) 8 = true) :
    Fragment e s ((put s reg (addr (u64At m (a.view + off)))).advancePC)
      [readEvent e i.val (a.view + off)] := by
  have location : get s 0 + addr off = addr (a.view + off) := by
    rw [ptr]
    exact (BitVec.ofNat_add ..).symm
  have permission : s.mem.canRead (get s 0 + addr off) 8 = true := by
    rwa [pos.frame.memory, location]
  apply fragmentStep (i := i) ha.1 (by rw [pos.frame.memory]; exact ha.2.loaded)
    (pos.frame.running.trans ha.2.running) pos.pc (by rw [code]; rfl) (by rw [code]; rfl)
  · unfold eval
    rw [code, loadStep _ _ _ _ permission, location, pos.frame.memory, wordValue _ _ _ ha]
  · rw [code]
    have observation : (event (load reg (addr off)) s).accesses =
        [⟨false, get s 0 + addr off, 8⟩] := by
      simp [event, dataAccesses, evalAddrMode, argReg, MemWidth.bytes]
      rfl
    exact Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.frame.stack, observation.trans (by rw [location]), rfl⟩


theorem checkStep (p : Program) (s : State) :
    p.evalInst checkState s =
      (s.setPState (AddWithCarry64 (get s 9) (~~~1) true).2).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64]

theorem scaleStep (p : Program) (s : State) (src : Nat) :
    p.evalInst (scale src) s = (put s 0 (get s 0 + get s src * get s 9)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg]
  <;> rfl

theorem leafStep (p : Program) (s : State) :
    p.evalInst addLeaves s = (put s 0 (get s 0 + (get s 3 <<< (5:Nat)))).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,addWithCarry64_false_res]
  <;> rfl

theorem lowerStep (p : Program) (s : State) :
    p.evalInst floorZero s =
      (put s 2 (if s.pstate.c then get s 2 else 0)).advancePC := by
  unfold Program.evalInst execInstWithSvc floorZero execCondSelect
  cases h : s.pstate.c <;> simp [ConditionHolds,h,State.writeReg,State.readReg,State.readReg64] <;> rfl

theorem upperStep (p : Program) (s : State) :
    p.evalInst limitDeposits s =
      (put s 2 (if s.pstate.c && !s.pstate.z then get s 9 else get s 2)).advancePC := by
  unfold Program.evalInst execInstWithSvc limitDeposits execCondSelect
  cases c : s.pstate.c <;> cases z : s.pstate.z <;>
    simp [ConditionHolds,c,z,State.writeReg,State.readReg,State.readReg64] <;> rfl

end Lantern.Proofs.ARM64.lantern_node_eth1_snapshot_size
