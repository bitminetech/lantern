import LanternProofs.ARM64.BalanceChurn.Program
import LanternProofs.ARM64.ProduceSlashed.Steps

namespace Lantern.ARM64.ProduceSlashed

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem stackBase low wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz saveFirst setFp savePair loadPair loadFirst iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i p : Nat}
  {z : Record} {rs : List Record}

def nested (e : Env) (s : State) : Env :=
  { e with state := s, prog := subprog e, base := target e, textBytes := 136, stackBytes := 0, entryOffset := 0 }

def callEvent (e : Env) : Event := ⟨e.base + addr 100,low e,[],some (target e)⟩

def nestedLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (p : Nat) (z : Record) :=
  ProduceInSlashing.footprint (nested e {e.state with sp := low e}) m (child a p z)

theorem canReadOne {b : Arm64.Memory} (h : MemRel e b) {q}
    (pr : e.state.mem.canRead q 1 = true) : b.canRead q 1 = true := by
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Bool.and_true, BitVec.add_zero, Bool.and_eq_true, Bool.not_eq_true'] at pr ⊢
  exact ⟨(h.perm _).symm ▸ pr.1,h.lazy _ pr.2⟩

theorem canWriteOne {b : Arm64.Memory} (h : MemRel e b) {q}
    (pr : e.state.mem.canWrite q 1 = true) : b.canWrite q 1 = true := by
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, BitVec.add_zero] at pr ⊢
  rwa [h.perm]

theorem targetFit (ha : admitted e m a) : (target e).toNat + 136 ≤ 2^64 := by
  have := ha.1.placed
  rw [target,BitVec.toNat_add]
  change (e.base.toNat + 192) % 2^64 + 136 ≤ 2^64
  omega

theorem invoke (ha : admitted e m a) (he : Entry m a)
    (cur : Cursor m a p (z::rs)) (hk : z.kind = 6)
    (h : Ready e m a s 25) (c : Core s a p (z::rs))
    (idx : value s 0 = addr a.index) (recp : value s 1 = addr p) (out : value s 2 = addr a.out) :
    ∃ t, Ready e m a t 26 ∧ Core t a p (z::rs) ∧
      t.mem.read64 (addr a.out) = addr (hit a.key z).toNat ∧
      Prefix e s t (callEvent e :: nestedLog e m a p z) := by
  let u := (s.writeReg64 (r 30) (e.base + addr 104)).setPC (target e)
  let b := nested e u
  let d := child a p z
  have input := h.memory.input ha he
  obtain ⟨ent,result⟩ := cur.invoke he input hk
  have valid : ProduceInSlashing.admitted b s.mem.read8 d := by
    refine ⟨⟨rfl,rfl,rfl,ha.1.event⟩,h.memory.ok.nested,targetFit ha,h.live,?_,
      fun _ => rfl,by change 3 ≤ 8;decide,?_,?_,?_,rfl,Nat.zero_le _,?_,?_,?_,?_,?_⟩
    · change target e = target e + 0#64;rw [BitVec.add_zero]
    · intro j hj
      change j < 3 at hj
      match j with
      | 0 => exact (writeRegOther s 30 0 _ (by decide) (by decide) (by decide)).trans idx
      | 1 => exact (writeRegOther s 30 1 _ (by decide) (by decide) (by decide)).trans recp
      | 2 => exact (writeRegOther s 30 2 _ (by decide) (by decide) (by decide)).trans out
    · intro n hn
      simp only [Lantern.Reference.ProduceInSlashing.argsList,List.mem_cons,List.not_mem_nil,or_false] at hn
      have fit := ent.recordFit
      change Fits d.record (Lantern.Reference.ProduceInSlashing.extent d) at fit
      have pos : 0 < Lantern.Reference.ProduceInSlashing.extent d := by
        unfold Lantern.Reference.ProduceInSlashing.extent;omega
      have i : Fits d.index 8 := ent.indexFit
      have o : Fits d.out 8 := ent.outFits
      unfold Fits at *
      omega
    · change s.sp.toNat % 16 = 0
      rw [h.sp];exact lowAligned ha
    · intro q hs
      change s.sp.toNat - 0 ≤ q.toNat ∧ q.toNat < s.sp.toNat at hs
      omega
    · exact fun q hw hi => (ha.1.apart q hi).2 hw
    · intro q hs
      change s.sp.toNat - 0 ≤ q.toNat ∧ q.toNat < s.sp.toNat at hs
      omega
    · exact fun q hr => canReadOne h.memory.ok (ha.2.readPerm q (cur.covers he hk hr))
    · exact fun q hw => ⟨canReadOne h.memory.ok (ha.2.writePerm q hw).1,
        canWriteOne h.memory.ok (ha.2.writePerm q hw).2⟩
  obtain ⟨t,walk,retOk,_,_,store,_⟩ := ProduceInSlashing.execution b s.mem.read8 d ent valid
  have eq : ProduceInSlashing.footprint b s.mem.read8 d = nestedLog e m a p z :=
    ProduceInSlashing.sameLogAt ent rfl h.sp (fun q hr _ => input.read q (cur.covers he hk hr))
  rw [eq] at walk
  change t.mem = s.mem.write64 (addr a.out)
    (addr (Lantern.Reference.ProduceInSlashing.ref s.mem.read8 (child a p z))) at store
  rw [result] at store
  obtain ⟨⟨pc,sp,kept,x18⟩,fp⟩ := retOk
  have keep (k : Nat) (lo : 19 ≤ k) (hi : k ≤ 29) : value t k = value s k :=
    (kept k lo hi).trans (writeRegOther s 30 k _ (by decide) (by omega) (by omega))
  refine ⟨t,⟨pc,walk.alive,sp.trans h.sp,fp.trans h.fp,
    x18.trans ((writeRegOther s 30 18 _ (by decide) (by decide) (by decide)).trans h.x18),?_⟩,
    ⟨(keep 19 (by decide) (by decide)).trans c.idx,(keep 20 (by decide) (by decide)).trans c.ptr,
     (keep 21 (by decide) (by decide)).trans c.rem,(keep 22 (by decide) (by decide)).trans c.out⟩,?_,?_⟩
  · rw [store];exact h.memory.store ha he _
  · rw [store];apply read64_write64
    have hf := he.outFit
    have small : a.out < 2^64 := by unfold Fits at hf;omega
    rwa [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  · have step : e.prog.evalInst (.bl 92) s = u := by
      dsimp only [Program.evalInst,execInstWithSvc]
      rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have fetched : e.prog.fetchMem s.mem s.pc = some (.bl 92) :=
      fetch ha.1 (s := s) h.memory.ok.loaded ⟨25,by decide⟩ h.pc
    have ev : e.mkEvent (.bl 92) s = callEvent e := by
      rw [ha.1.event]
      change Event.mk s.pc s.sp [] (some (s.pc+92)) = _
      rw [h.pc,h.sp,BitVec.add_assoc];rfl
    unfold Prefix
    intro f trail cont
    rw [List.cons_append,← ev]
    refine DWalk.step h.live fetched (by decide) ?_
    rw [step]
    change DWalk e.prog e.mkEvent 1 u f _
    rw [ha.1.program,program] at cont ⊢
    exact Lantern.Proofs.ARM64.BalanceChurn.dwalk_compose_call (Nat.le_refl 1)
      (w1 := ProduceInSlashing.words.toList) (base1 := target e) (d := 0) walk cont

end Lantern.ARM64.ProduceSlashed
