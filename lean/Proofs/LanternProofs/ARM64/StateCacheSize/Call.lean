import LanternProofs.ARM64.BalanceChurn.Program
import LanternProofs.ARM64.StateCacheSize.Start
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

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}

def nested (e : Env) (s : State) : Env :=
  { e with state := s, prog := subprog e, base := target e, textBytes := 240, stackBytes := 0, entryOffset := 0 }

def callEvent (e : Env) : Event := ⟨e.base + addr 24,low e,[],some (target e)⟩

def nestedLog (e : Env) (a : Args) :=
  SrLayout.footprint (nested e {e.state with sp := low e}) a.plan

theorem canReadOne {b : Arm64.Memory} (h : MemRel e b) {q}
    (pr : e.state.mem.canRead q 1 = true) : b.canRead q 1 = true := by
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Bool.and_true, BitVec.add_zero, Bool.and_eq_true, Bool.not_eq_true'] at pr ⊢
  exact ⟨(h.perm _).symm ▸ pr.1,h.lazy _ pr.2⟩

theorem canWriteOne {b : Arm64.Memory} (h : MemRel e b) {q}
    (pr : e.state.mem.canWrite q 1 = true) : b.canWrite q 1 = true := by
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, BitVec.add_zero] at pr ⊢
  rwa [h.perm]

theorem targetFit (ha : admitted e m a) : (target e).toNat + 240 ≤ 2^64 := by
  have := ha.1.placed
  unfold target; bv_omega

structure After (e : Env) (m : Lantern.Reference.Memory) (a : Args) (t : State) : Prop where
  pc : t.pc = e.base + addr 28
  live : t.status = .Running
  sp : t.sp = low e
  fp : floatingState t = floatingState e.state
  kept : ∀ j, 18 ≤ j → j < 29 → value t j = value e.state j
  loaded : e.prog.CodeLoaded t.mem
  read : ∀ n, n + 8 ≤ 32 → t.mem.canRead (slot e n) 8 = true
  saved : ∀ n k, Saved e n k → t.mem.read64 (slot e n) = value e.state k
  frame : ∀ q, ¬Writable a q → ¬stack e q → t.mem.read8 q = m q
  result : spec.result m a (value t 0).toNat t.mem.read8

theorem invoke (ha : admitted e m a) (he : Entry m a) (h : At e s 6)
    (idx : value s 0 = addr a.validators) (recp : value s 1 = addr a.table)
    (out : value s 2 = addr a.size) (zero : value s 3 = 0) :
    ∃ t, After e m a t ∧ Prefix e s t (callEvent e :: nestedLog e a) := by
  let u := (s.writeReg64 (r 30) (e.base + addr 28)).setPC (target e)
  let b := nested e u
  have ent := borrow (b:=s.mem.read8) he (fun q hq =>
    (h.memory.outside q (fun hs => (ha.2.stackApart q hs).2.1 hq)).trans (ha.2.memory q))
  have valid : SrLayout.admitted b s.mem.read8 a.plan := by
    refine ⟨⟨rfl,rfl,rfl,ha.1.event⟩,h.memory.permissions.nested,targetFit ha,h.live,?_,
      fun _ => rfl,by change 4 ≤ 8;decide,?_,?_,?_,rfl,Nat.zero_le _,?_,?_,?_,?_,?_⟩
    · change target e = target e + 0#64;rw [BitVec.add_zero]
    · intro j hj
      change j < 4 at hj
      match j with
      | 0 => exact (writeRegOther s 30 0 _ (by decide) (by decide) (by decide)).trans idx
      | 1 => exact (writeRegOther s 30 1 _ (by decide) (by decide) (by decide)).trans recp
      | 2 => exact (writeRegOther s 30 2 _ (by decide) (by decide) (by decide)).trans out
      | 3 => exact (writeRegOther s 30 3 _ (by decide) (by decide) (by decide)).trans zero
    · intro n hn
      simp only [Lantern.Reference.SrLayout.argsList,List.mem_cons,List.not_mem_nil,or_false] at hn
      have i := he.countFit
      have o := he.sizeFit
      have t := he.tableFit
      have pos : 0 < Lantern.Reference.SrLayout.header a.plan.rows := by
        unfold Lantern.Reference.SrLayout.header;omega
      have z : a.plan.trees = 0 := rfl
      unfold Fits at i o t
      omega
    · change s.sp.toNat % 16 = 0
      rw [h.sp];exact lowAligned ha
    · intro q hs
      change s.sp.toNat - 0 ≤ q.toNat ∧ q.toNat < s.sp.toNat at hs
      omega
    · exact fun q hw hi => (ha.1.apart q hi).2 (writable.mp hw)
    · intro q hs
      change s.sp.toNat - 0 ≤ q.toNat ∧ q.toNat < s.sp.toNat at hs
      omega
    · exact fun q hr => canReadOne h.memory.permissions (ha.2.readPerm q hr)
    · exact fun q hw => ⟨canReadOne h.memory.permissions (ha.2.writePerm q (writable.mp hw)).1,
        canWriteOne h.memory.permissions (ha.2.writePerm q (writable.mp hw)).2⟩
  obtain ⟨t,walk,retOk,res,frame,_,_,cells⟩ := SrLayout.execution valid ent
  have eq : SrLayout.footprint b a.plan = nestedLog e a := by
    apply List.map_congr_left
    intro tick _
    exact Event.mk.injEq .. |>.mpr ⟨rfl,h.sp,rfl,rfl⟩
  rw [eq] at walk
  obtain ⟨⟨pc,sp,kept,x18⟩,fp⟩ := retOk
  have keep (k : Nat) (lo : 18 ≤ k) (hi : k < 29) : value t k = value e.state k := by
    have mid : value t k = value u k := by
      by_cases eq : k = 18
      · subst k;exact x18
      · exact kept k (by omega) (by omega)
    exact mid.trans ((writeRegOther s 30 k _ (by decide) (by omega) (by omega)).trans (h.regs k lo hi))
  have preserved (q) (hw : ¬Writable a q) : t.mem.cells q = s.mem.cells q :=
    cells q (fun hq => hw (writable.mp hq))
  refine ⟨t,⟨pc,walk.alive,sp.trans h.sp,fp.trans h.fp,keep,?_,?_,?_,?_,returns (m:=s.mem.read8) (a:=a) res⟩,?_⟩
  · have load := h.memory.permissions.loaded
    unfold Program.CodeLoaded at load ⊢
    obtain ⟨al,fit,bytes⟩ := load
    refine ⟨al,fit,fun i hi => ?_⟩
    have len : e.prog.code.length = e.textBytes := by
      rw [ha.1.program,program,ofWords_code_length,Array.length_toList,ha.1.size];rfl
    have base : e.prog.base = e.base := by rw [ha.1.program];rfl
    have inside : image e (e.prog.base + addr i) := by
      rw [len] at hi
      have := ha.2.placed
      unfold image Within
      rw [base,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
          Nat.mod_eq_of_lt (by omega)]
      omega
    have same := preserved _ (fun hw => ha.2.dataApart _ hw inside)
    simpa only [Arm64.Memory.read8,Arm64.Memory.perm,Arm64.Memory.isLazyFree,same] using bytes i hi
  · intro n hn
    apply canRead8_of_canRead1
    intro j hj
    have st := stackWordByte ha n j hn hj
    have same := preserved _ (ha.2.stackApart _ st).2.2
    have perm := canReadOne h.memory.permissions (ha.2.stackPerm _ st).1
    simpa only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      BitVec.add_zero,Arm64.Memory.perm,Arm64.Memory.isLazyFree,same] using perm
  · intro n k hnk
    refine (read64_eq_of_read8_eq t.mem s.mem (slot e n) ?_).trans
      (h.memory.saved n k hnk (by cases hnk <;> decide))
    intro j hj
    exact frame _ (fun hw =>
      (ha.2.stackApart _ (stackWordByte ha n j (savedBound hnk) hj)).2.2 (writable.mp hw))
  · intro q hw hs
    exact (frame _ (fun hq => hw (writable.mp hq))).trans ((h.memory.outside q hs).trans (ha.2.memory q))
  · have jump : e.base + addr (4*6) + (-264) = target e := by unfold target;bv_omega
    have step : e.prog.evalInst (.bl (-264)) s = u := by
      dsimp only [Program.evalInst,execInstWithSvc]
      rw [h.pc,jump,BitVec.add_assoc];rfl
    have fetched : e.prog.fetchMem s.mem s.pc = some (.bl (-264)) :=
      fetch ha.1 (s := s) h.memory.permissions.loaded ⟨6,by decide⟩ h.pc
    have ev : e.mkEvent (.bl (-264)) s = callEvent e := by
      rw [ha.1.event]
      change Event.mk s.pc s.sp [] (some (s.pc+(-264))) = _
      rw [h.pc,h.sp,jump];rfl
    unfold Prefix
    intro f trail cont
    rw [List.cons_append,← ev]
    refine DWalk.step h.live fetched (by decide) ?_
    rw [step]
    change DWalk e.prog e.mkEvent 1 u f _
    rw [ha.1.program,program] at cont ⊢
    exact Lantern.Proofs.ARM64.BalanceChurn.dwalk_compose_call (Nat.le_refl 1)
      (w1 := SrLayout.words.toList) (base1 := target e) (d := 0) walk cont


end Lantern.ARM64.StateCacheSize
