import LanternProofs.ProduceBidPartsStores
import LanternProofs.ARM64.lantern_produce_bid_parts.Loop

namespace Lantern.Proofs.ARM64.lantern_produce_bid_parts

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceBidParts Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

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

theorem viewArg {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) : get e.state 0 = addr a.view :=
  ha.2.argRegs 0 (by simp [argsList,RlpHeader.argsList])

theorem readWordStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Fin 22} {s : State} (pos : At e s i.val)
    {reg off : Nat} (code : (instrs a.preset)[i.val]! = load reg (addr off))
    (perm : e.state.mem.canRead (addr (a.view + off)) 8 = true) :
    Fragment e s ((put s reg (addr (u64At m (a.view + off)))).advancePC)
      [readEvent e i.val (a.view + off)] := by
  have location : get s 0 + addr off = addr (a.view + off) := by
    rw [pos.frame.regs 0 (by decide), viewArg ha]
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


theorem regCopy (p : Program) (s : State) (d q : Nat) :
    p.evalInst (.logicalShift .W64 .ORR (r d) .xzr (r q) .LSL 0) s =
      (put s d (get s q)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg,
    State.readReg64,get]

theorem regAnd (p : Program) (s : State) (d q : Nat) :
    p.evalInst (.logicalShift .W64 .AND (r d) (r d) (r q) .LSL 0) s =
      (put s d (get s d &&& get s q)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]

theorem regOr (p : Program) (s : State) (d q : Nat) :
    p.evalInst (.logicalShift .W64 .ORR (r d) (r d) (r q) .LSL 0) s =
      (put s d (get s d ||| get s q)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]

theorem increase (p : Program) (s : State) (d : Nat) (k : BitVec 12) :
    p.evalInst (immOp .ADD d d k) s = (put s d (get s d + k.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg, State.readReg, addWithCarry64_false_res]

theorem decrease (p : Program) (s : State) (d : Nat) :
    p.evalInst (immOp .SUB d d 1) s = (put s d (get s d - 1)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg]
  have h := subResult (get s d) (1 : Word)
  change (AddWithCarry64 (get s d) 18446744073709551614#64 true).1 = _ at h
  rw [h]
  rfl

end Lantern.Proofs.ARM64.lantern_produce_bid_parts
