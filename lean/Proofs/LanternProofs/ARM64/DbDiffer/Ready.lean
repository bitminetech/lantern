import LanternProofs.ARM64.DbDiffer.Steps

namespace Lantern.ARM64.DbDiffer

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i : Nat}

theorem putStep (ha : admitted e m a) (h : Ready e a i s) (ins : Instr)
    (hi : i < 32) (dec : instrs[i]! = ins)
    (nr : isReturn ins = false) (nc : isCall ins = false)
    (d : Nat) (hd : d < 18) (ne : 3#5 ≠ BitVec.ofNat 5 d)
    (v : BitVec 64) (ev : Event)
    (step : e.prog.evalInst ins s = (put s d v).advancePC)
    (obs : event ins s = ev) (log : List Event)
    (next : ∀ t, Ready e a (i+1) t → get t d = v →
       (∀ k, BitVec.ofNat 5 k ≠ BitVec.ofNat 5 d → get t k = get s k) →
       Runs e m a t (ref m a) log) :
    Runs e m a s (ref m a) (ev :: log) := by
  have w : Fragment e s (put s d v).advancePC ev := by
    apply one (i := ⟨i,hi⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
    all_goals rw [dec];assumption
  exact extend w (next _ (h.update d v hd ne)
    (by rw [getNext,getPutSame _ _ _ (by intro eq;have hh := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at hh;omega)])
    (fun k hk => by rw [getNext,getPutOther _ _ _ _ hk]))

theorem conditionHs (p : Program) (st : State) (off : BitVec 64) :
    p.evalInst (.bCond .CS off) st =
      if st.pstate.c = true then st.setPC (st.pc + off) else st.advancePC := by
  simp [Program.evalInst,execInstWithSvc,ConditionHolds]
  split <;> simp_all

theorem xorStep (p : Program) (st : State) (x y : Nat) :
    p.evalInst (eor x y) st = (put st x (get st x ^^^ get st y)).advancePC := by
  simp [Program.evalInst,eor,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
  <;> rfl

theorem orStep (p : Program) (st : State) :
    p.evalInst combine st = (put st 13 (get st 13 ||| get st 14)).advancePC := by
  simp [Program.evalInst,combine,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
  <;> rfl

theorem addStep (p : Program) (st : State) (x y : Nat) (n : BitVec 12) :
    p.evalInst (immOp .ADD x y n) st =
      (put st x (get st y + n.zeroExtend 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,
    addWithCarry64_false_res]

theorem testStep (p : Program) (st : State) :
    p.evalInst testZero st = (st.setPState (AddWithCarry64 (get st 13) (~~~0) true).2).advancePC := by
  simp [Program.evalInst,testZero,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64]
  <;> rfl

theorem neStep (p : Program) (st : State) (v : BitVec 64)
    (hp : st.pstate = (AddWithCarry64 v (~~~0) true).2) :
    p.evalInst setNe st = (put st 13 (addr (flag v))).advancePC := by
  have hz : st.pstate.z = (v == 0) := by rw [hp,subZ,show v - 0 = v from BitVec.sub_zero v]
  by_cases eq : v = 0#64 <;>
    simp [Program.evalInst,setNe,execInstWithSvc,execCondSelect,ConditionHolds,State.readReg,
      State.writeReg,hz,flag,eq] <;> rfl

end Lantern.ARM64.DbDiffer
