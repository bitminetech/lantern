import LanternProofs.ARM64.BalanceChurn.Program
import LanternProofs.ARM64.AppMetObs.Lift
namespace Lantern.ARM64.AppMetObs

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppMetObs
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz setFp iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.ARM64.lantern_metrics_observe (path startTrace setupTrace scanTrace stopTrace finishTrace)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}

def callEvent (e : Env) (a : Args) : Event := ⟨e.base + addr 8,low e,[],some a.target⟩
def view (e : Env) (a : Args) := nested e a {e.state with sp := low e}
def nestedLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  Lantern.Proofs.ARM64.lantern_metrics_observe.path (view e a) m a.plan

theorem canReadOne {b : Arm64.Memory} (h : MemRel e a b) {q}
    (pr : e.state.mem.canRead q 1 = true) : b.canRead q 1 = true := by
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Bool.and_true, BitVec.add_zero, Bool.and_eq_true, Bool.not_eq_true'] at pr ⊢
  exact ⟨(h.perm _).symm ▸ pr.1,h.lazy _ pr.2⟩

theorem canWriteOne {b : Arm64.Memory} (h : MemRel e a b) {q}
    (pr : e.state.mem.canWrite q 1 = true) : b.canWrite q 1 = true := by
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, BitVec.add_zero] at pr ⊢
  rwa [h.perm]

structure After (e : Env) (m : Lantern.Reference.Memory) (a : Args) (t : State) : Prop where
  pc : t.pc = e.base + addr 12
  live : t.status = .Running
  sp : t.sp = low e
  fp : floatingState t = floatingState e.state
  kept : ∀ j, 18 ≤ j → j < 29 → value t j = value e.state j
  loaded : e.prog.CodeLoaded t.mem
  read : ∀ n, n + 8 ≤ 16 → t.mem.canRead (slot e n) 8 = true
  saved : ∀ n k, Saved e n k → t.mem.read64 (slot e n) = value e.state k
  frame : ∀ q, ¬Writable a q → ¬stack e q → t.mem.read8 q = m q
  result : spec.result m a (value t 0).toNat t.mem.read8

theorem invoke (ha : admitted e m a) (he : Entry m a) (h : FrameCursor e a s 2 16) :
    ∃ t, After e m a t ∧ Prefix e s t (callEvent e a :: nestedLog e m a) := by
  let u := (s.writeReg64 (r 30) (e.base + addr 12)).setPC (a.target)
  let b := nested e a u
  have same : ∀ q, Readable a q → s.mem.read8 q = m q := fun q hq =>
    (h.memory.outside q (fun hs => (ha.2.stackApart q hs).2.1 hq)).trans (ha.2.memory q)
  have ent := borrow he same
  have valid : Lantern.Proofs.ARM64.lantern_metrics_observe.admitted b s.mem.read8 a.plan := by
    have old := ha.1.child
    refine ⟨⟨fields e a,old.variant,rfl,rfl,rfl,rfl,old.descriptorTarget,old.limitsTarget,
      old.descriptorPageDecode,old.descriptorLowDecode,old.limitsPageDecode,old.limitsLowDecode,?_⟩,
      h.memory.permissions.nested,ha.1.placed,h.live,?_,fun _ => rfl,by change 3 ≤ 8;decide,
      ?_,ha.2.argFit,?_,rfl,Nat.zero_le _,?_,?_,?_,?_,?_⟩
    · intro q hq
      change s.mem.canWrite q 1 = false
      have deny : e.state.mem.canWrite q 1 = false := old.readOnlyTables q hq
      simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm, Bool.and_true,BitVec.add_zero,
        h.memory.permissions.perm] using deny
    · change a.target = a.target + 0#64;rw [BitVec.add_zero]
    · intro j hj
      change j < 3 at hj
      match j with
      | 0 => exact (writeRegOther s 30 0 _ (by decide) (by decide) (by decide)).trans ((h.regs 0 (by decide) (by decide)).trans (ha.2.argRegs 0 (by change 0 < 3;decide)))
      | 1 => exact (writeRegOther s 30 1 _ (by decide) (by decide) (by decide)).trans ((h.regs 1 (by decide) (by decide)).trans (ha.2.argRegs 1 (by change 1 < 3;decide)))
      | 2 => exact (writeRegOther s 30 2 _ (by decide) (by decide) (by decide)).trans ((h.regs 2 (by decide) (by decide)).trans (ha.2.argRegs 2 (by change 2 < 3;decide)))
    · change s.sp.toNat % 16 = 0
      rw [h.sp];exact lowAligned ha
    · intro q hs
      change s.sp.toNat - 0 ≤ q.toNat ∧ q.toNat < s.sp.toNat at hs
      omega
    · exact fun q hw hi => (ha.1.apart q hi).2 hw
    · intro q hs
      change s.sp.toNat - 0 ≤ q.toNat ∧ q.toNat < s.sp.toNat at hs
      omega
    · exact fun q hr => canReadOne h.memory.permissions (ha.2.readPerm q hr)
    · exact fun q hw => ⟨canReadOne h.memory.permissions (ha.2.writePerm q hw).1,
        canWriteOne h.memory.permissions (ha.2.writePerm q hw).2⟩
  obtain ⟨replayed⟩ := Lantern.Proofs.ARM64.lantern_metrics_observe.replay b s.mem.read8 a.plan ent valid
  let t := replayed.final
  have retOk := replayed.abi
  have frame := replayed.frame
  have res := returns he same replayed.result
  have eq : Lantern.Proofs.ARM64.lantern_metrics_observe.path b s.mem.read8 a.plan = nestedLog e m a := by
    have hk := chosenEq he same
    have spEq : b.state.sp = (view e a).state.sp := h.sp
    have baseEq : b.base = (view e a).base := rfl
    simp only [nestedLog,path,startTrace,setupTrace,scanTrace,stopTrace,finishTrace,
        Lantern.Proofs.ARM64.lantern_metrics_observe.event,spEq,baseEq,hk]
  obtain ⟨walk,perm⟩ := liftChild (u:=u) ha ent replayed.walked h.memory.permissions (fun _ h => h)
  rw [eq] at walk
  obtain ⟨⟨pc,sp,kept,x18⟩,fp⟩ := retOk
  have keep (k : Nat) (lo : 18 ≤ k) (hi : k < 29) : value t k = value e.state k := by
    have mid : value t k = value u k := by
      by_cases eq : k = 18
      · subst k;exact x18
      · exact kept k (by omega) (by omega)
    exact mid.trans ((writeRegOther s 30 k _ (by decide) (by omega) (by omega)).trans (h.regs k (by omega) (by omega)))
  refine ⟨t,⟨pc,walk.alive,sp.trans h.sp,fp.trans h.fp,keep,perm.loaded,
    fun n hn => perm.stackCanRead ha n hn,?_,?_,res⟩,?_⟩
  · intro n k hnk
    refine (read64_eq_of_read8_eq t.mem s.mem (slot e n) ?_).trans
      (h.memory.saved n k hnk (by cases hnk <;> decide))
    intro j hj
    exact frame _ (fun hw =>
      (ha.2.stackApart _ (stackWordByte ha n j (savedBound hnk) hj)).2.2 hw)
  · intro q hw hs
    exact (frame _ (fun hq => hw hq)).trans ((h.memory.outside q hs).trans (ha.2.memory q))
  · have jump : e.base + addr (4*2) + (dest e a) = a.target := ha.1.reach
    have step : e.prog.evalInst (.bl (dest e a)) s = u := by
      dsimp only [Program.evalInst,execInstWithSvc]
      rw [h.pc,jump,BitVec.add_assoc];rfl
    have fetched : e.prog.fetchMem s.mem s.pc = some (.bl (dest e a)) :=
      fetch ha.1 (s := s) h.memory.permissions.loaded ⟨2,by decide⟩ h.pc
    have ev : e.mkEvent (.bl (dest e a)) s = callEvent e a := by
      rw [ha.1.event]
      change Event.mk s.pc s.sp [] (some (s.pc+(dest e a))) = _
      rw [h.pc,h.sp,jump];rfl
    unfold Prefix
    intro f trail cont
    rw [List.cons_append,← ev]
    refine DWalk.step h.live fetched (by simp [isReturn]) ?_
    rw [step]
    change DWalk e.prog e.mkEvent 1 u f _
    rw [ha.1.program,program] at cont ⊢
    exact Lantern.Proofs.ARM64.BalanceChurn.dwalk_compose_call (Nat.le_refl 1)
      (w1 := (Lantern.Proofs.ARM64.lantern_metrics_observe.linkWords (fields e a)).toList) (base1 := a.target) (d := 0) walk cont


end Lantern.ARM64.AppMetObs
