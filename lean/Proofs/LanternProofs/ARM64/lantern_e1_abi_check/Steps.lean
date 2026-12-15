import LanternProofs.E1AbiCheckStores
import LanternProofs.ARM64.lantern_e1_abi_check.Loop

namespace Lantern.Proofs.ARM64.lantern_e1_abi_check

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1AbiCheck Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1AbiCheck
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


theorem settingStep (p : Program) (s : State) (v : BitVec 16) :
    p.evalInst (setting v) s = (put s 10 (v.zeroExtend 64 <<< (48:Nat))).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.writeReg]

theorem minusStep (p : Program) (s : State) :
    p.evalInst (regOp .SUB (r 9) (r 9) (r 10)) s = (put s 9 (get s 9 - get s 10)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,subResult]

theorem combineStep (p : Program) (s : State) :
    p.evalInst combine s = (put s 11 (get s 11 ||| get s 9)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]

theorem zeroWord (he : Entry m a) (ha : admitted e m a)
    {i : Nat} {acc : Lantern.Reference.Address} (p0 : At e s i) (same : s.mem = e.state.mem)
    (ptr : get s 0 = addr a.view) (accum : get s 11 = acc) (d : Nat) (fit : d+8 ≤ 576)
    (bound : i+2 ≤ 123)
    (op0 : (instrs)[i]! = load 9 (addr d))
    (op1 : (instrs)[i+1]! = combine)
    : ∃ t, At e t (i+2) ∧ t.mem = e.state.mem ∧ get t 0 = addr a.view ∧ get t 11 = update m a acc (d,0) ∧
      Fragment e s t [readEvent e i (a.view+d),quietEvent e (i+1)] := by
  let s1 := (put s 9 (addr (u64At m (a.view+d)))).advancePC
  have p1 : At e s1 (i+1) := (p0.write (d := 9) (by decide) _).next
  have w0 := readWordStep (reg := 9) (off := d) (i := ⟨i,by omega⟩) ha p0 same ptr op0
    (canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (readHeader he fit hj)))
  let s2 := (put s1 11 (get s1 11 ||| get s1 9)).advancePC
  have p2 : At e s2 (i+2) := (p1.write (d := 11) (by decide) _).next
  have w1 := quietStep (i := ⟨i+1,by omega⟩) ha p1.frame p1.pc (by rw [op1];rfl) (by rw [op1];rfl)
    (show eval e.prog (i+1) s1 = s2 from by unfold eval;rw [op1,combineStep])
    (by rw [op1];exact ⟨rfl,rfl⟩)
  have all := (fragmentAppend w0 w1)
  refine ⟨s2,p2,same,ptr,?_,all⟩
  change get s 11 ||| (addr (u64At m (a.view+d))) = _
  rw [accum];simp [update,addr]

theorem fieldWord (he : Entry m a) (ha : admitted e m a)
    {i : Nat} {acc : Lantern.Reference.Address} (p0 : At e s i) (same : s.mem = e.state.mem)
    (ptr : get s 0 = addr a.view) (accum : get s 11 = acc) (d : Nat) (v : Nat) (fit : d+8 ≤ 576)
    (lit : BitVec 16) (constant : lit.zeroExtend 64 <<< (48:Nat) = addr (v*2^48))
    (bound : i+4 ≤ 123)
    (op0 : (instrs)[i]! = load 9 (addr d))
    (op1 : (instrs)[i+1]! = setting lit)
    (op2 : (instrs)[i+2]! = regOp .SUB (r 9) (r 9) (r 10))
    (op3 : (instrs)[i+3]! = combine)
    : ∃ t, At e t (i+4) ∧ t.mem = e.state.mem ∧ get t 0 = addr a.view ∧ get t 11 = update m a acc (d,v) ∧
      Fragment e s t [readEvent e i (a.view+d),quietEvent e (i+1),quietEvent e (i+2),quietEvent e (i+3)] := by
  let s1 := (put s 9 (addr (u64At m (a.view+d)))).advancePC
  have p1 : At e s1 (i+1) := (p0.write (d := 9) (by decide) _).next
  have w0 := readWordStep (reg := 9) (off := d) (i := ⟨i,by omega⟩) ha p0 same ptr op0
    (canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (readHeader he fit hj)))
  let s2 := (put s1 10 (lit.zeroExtend 64 <<< (48:Nat))).advancePC
  have p2 : At e s2 (i+2) := (p1.write (d := 10) (by decide) _).next
  have w1 := quietStep (i := ⟨i+1,by omega⟩) ha p1.frame p1.pc (by rw [op1];rfl) (by rw [op1];rfl)
    (show eval e.prog (i+1) s1 = s2 from by unfold eval;rw [op1,settingStep])
    (by rw [op1];exact ⟨rfl,rfl⟩)
  let s3 := (put s2 9 (get s2 9 - get s2 10)).advancePC
  have p3 : At e s3 (i+3) := (p2.write (d := 9) (by decide) _).next
  have w2 := quietStep (i := ⟨i+2,by omega⟩) ha p2.frame p2.pc (by rw [op2];rfl) (by rw [op2];rfl)
    (show eval e.prog (i+2) s2 = s3 from by unfold eval;rw [op2,minusStep])
    (by rw [op2];exact ⟨rfl,rfl⟩)
  let s4 := (put s3 11 (get s3 11 ||| get s3 9)).advancePC
  have p4 : At e s4 (i+4) := (p3.write (d := 11) (by decide) _).next
  have w3 := quietStep (i := ⟨i+3,by omega⟩) ha p3.frame p3.pc (by rw [op3];rfl) (by rw [op3];rfl)
    (show eval e.prog (i+3) s3 = s4 from by unfold eval;rw [op3,combineStep])
    (by rw [op3];exact ⟨rfl,rfl⟩)
  have all := (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3)
  refine ⟨s4,p4,same,ptr,?_,all⟩
  change get s 11 ||| (addr (u64At m (a.view+d)) - (lit.zeroExtend 64 <<< (48:Nat))) = _
  rw [accum,constant];rfl

end Lantern.Proofs.ARM64.lantern_e1_abi_check
