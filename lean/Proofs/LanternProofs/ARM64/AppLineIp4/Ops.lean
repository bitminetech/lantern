import LanternProofs.ARM64.AppLineIp4.Steps

namespace Lantern.ARM64.AppLineIp4

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppLineIp4
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

theorem conditionHs (p : Program) (st : State) (off : BitVec 64) :
    p.evalInst (.bCond .CS off) st =
      if st.pstate.c = true then st.setPC (st.pc + off) else st.advancePC := by
  simp [Program.evalInst,execInstWithSvc,ConditionHolds]
  split <;> simp_all

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k : Nat}

theorem applyStep (ha : admitted e m a) (h : At e a s k) (ins : Instr)
    (dec : Enc k ins) (nr : isReturn ins = false) (nc : isCall ins = false)
    (d : Nat) (hd : d < 18) (v : BitVec 64) (ev : Event)
    (step : e.prog.evalInst ins s = (put s d v).advancePC)
    (obs : event ins s = ev) (log : List Event)
    (next : ∀ t, At e a t (k+1) → t.mem = s.mem → get t d = v →
       (∀ j, BitVec.ofNat 5 j ≠ BitVec.ofNat 5 d → get t j = get s j) →
       Runs e m a t log) :
    Runs e m a s (ev :: log) := by
  obtain ⟨f,w,rest⟩ := next _ (h.putNext d v hd) rfl
    (by rw [getNext,getPutSame _ _ _ (by intro eq;have hh := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at hh;omega)])
    (fun j hj => by rw [getNext,getPutOther _ _ _ _ hj])
  exact ⟨f,one ha.1 dec h.code h.run h.pc nr nc step obs _ _ w,rest⟩

theorem cmpStepN (p : Program) (s : State) (x : Nat) (v : BitVec 12) :
    p.evalInst (cmpN x v) s =
      (s.setPState (AddWithCarry64 (get s x) (~~~(v.zeroExtend 64)) true).2).advancePC := by
  simp [Program.evalInst,cmpN,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64]
  <;> rfl

theorem At.test (h : At e a s k) (ps : PState) :
    At e a (s.setPState ps).advancePC (k+1) :=
  ⟨advancePcAt (s := s.setPState ps) h.pc,h.code,h.run,h.sp,h.fp,h.saved,h.read,h.write⟩

theorem branchAt (ha : admitted e m a) (h : At e a s k) (op : Instr) (dec : Enc k op)
    (nr : isReturn op = false) (nc : isCall op = false) (j : Nat)
    (take : e.prog.evalInst op s = s.setPC (pcAt e j))
    (obs : event op s = quiet e k) (log : List Event)
    (next : ∀ t, At e a t j → t.mem = s.mem → (∀ i, get t i = get s i) → Runs e m a t log) :
    Runs e m a s (quiet e k :: log) := by
  obtain ⟨f,w,rest⟩ := next _ (h.jump j) rfl (fun _ => rfl)
  exact ⟨f,one ha.1 dec h.code h.run h.pc nr nc take obs _ _ w,rest⟩

end Lantern.ARM64.AppLineIp4
