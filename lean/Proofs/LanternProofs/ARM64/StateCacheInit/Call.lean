import LanternProofs.ARM64.BalanceChurn.Program
import LanternProofs.ARM64.StateCacheInit.Start
namespace Lantern.ARM64.StateCacheInit

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.StateCacheInit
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

def plan (e : Env) (a : Args) (k : Bool) := a.plan (stackBase e + 32) k

abbrev site (k : Bool) : Nat := if k then 20 else 7
abbrev rel (k : Bool) : BitVec 64 := if k then -368 else -316
def callEvent (e : Env) (k : Bool) : Event :=
  ⟨e.base + addr (4*site k),low e,[],some (target e)⟩

def nestedLog (e : Env) (a : Args) (k : Bool) :=
  SrLayout.footprint (nested e {e.state with sp := low e}) (plan e a k)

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

def Holds (e : Env) (m : Lantern.Reference.Memory) (a : Args) (k : Bool) (s t : State) :=
  if k then Prepared m a s.mem.read8 → result m a (value t 0).toNat t.mem.read8
  else HoldsU64 t.mem.read8 (stackBase e + 32) a.need ∧
    (∀ q, Writable a q → t.mem.read8 q = s.mem.read8 q)

theorem invoke (ha : admitted e m a) (he : Entry m a) (k : Bool) (ok : Ready a k)
    (h : At e a s (site k))
    (idx : value s 0 = addr a.validators) (recp : value s 1 = addr a.table)
    (out : value s 2 = slot e 32) (zero : value s 3 = addr (plan e a k).trees) :
    ∃ t, At e a t (site k + 1) ∧ Holds e m a k s t ∧
      Prefix e s t (callEvent e k :: nestedLog e a k) := by
  let u := (s.writeReg64 (r 30) (e.base + addr (4*(site k+1)))).setPC (target e)
  let b := nested e u
  have ent := child (b:=s.mem.read8) he (tempOK ha) ok (fun q hq =>
    (h.memory.outside q (he.inputApart hq) (fun hs =>
      (ha.2.stackApart q hs).2.1 (.inl hq))).trans (ha.2.memory q))
  change Lantern.Reference.SrLayout.Entry s.mem.read8 (plan e a k) at ent
  have valid : SrLayout.admitted b s.mem.read8 (plan e a k) := by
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
      have i := ent.countFit
      have o := ent.sizeFit
      have t := ent.tableFit
      have pos : 0 < Lantern.Reference.SrLayout.header (plan e a k).rows := by
        unfold Lantern.Reference.SrLayout.header;omega
      have z : (plan e a k).trees < 2^64 := by
        by_cases h : (plan e a k).trees = 0
        · omega
        have r := ent.foot h
        have l : 24 < (plan e a k).need := (needBounds a).1
        omega
      unfold Fits at i o t
      omega
    · change s.sp.toNat % 16 = 0
      rw [h.sp];exact lowAligned ha
    · intro q hs
      change s.sp.toNat - 0 ≤ q.toNat ∧ q.toNat < s.sp.toNat at hs
      omega
    · intro q hw hi
      rcases writePlan (n:=stackBase e+32) ok hw with g|g
      · exact (ha.1.apart q hi).1 (stackByte ha (by decide) g)
      · exact (ha.1.apart q hi).2 g.2
    · intro q hs
      change s.sp.toNat - 0 ≤ q.toNat ∧ q.toNat < s.sp.toNat at hs
      omega
    · exact fun q hr => canReadOne h.memory.permissions (ha.2.readPerm q (.inl hr))
    · intro q hw
      have hp : e.state.mem.canRead q 1 = true ∧ e.state.mem.canWrite q 1 = true := by
        rcases writePlan (n:=stackBase e+32) ok hw with g|g
        · exact ha.2.stackPerm _ (stackByte ha (by decide) g)
        · exact ha.2.writePerm _ g.2
      exact ⟨canReadOne h.memory.permissions hp.1,canWriteOne h.memory.permissions hp.2⟩
  obtain ⟨t,walk,retOk,res,frame,pr,ly,cells⟩ := SrLayout.execution valid ent
  have eq : SrLayout.footprint b (plan e a k) = nestedLog e a k := by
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
  have apart (q) (hw : ¬Writable a q) (st : ¬stack e q) :
      ¬Lantern.Reference.SrLayout.Writable (plan e a k) q := by
    intro w
    rcases writePlan (n:=stackBase e+32) ok w with g|g
    · exact st (stackByte ha (by decide) g)
    · exact hw g.2
  have outside (q) (w : ¬Writable a q) (g : ¬stack e q) :=
    (frame _ (apart q w g)).trans (h.memory.outside q w g)
  have saved (n j) (g : Saved e n j) : t.mem.read64 (slot e n) = value e.state j := by
    refine (read64_eq_of_read8_eq t.mem s.mem (slot e n) ?_).trans (h.memory.saved n j g)
    intro i hi
    have st := stackWordByte ha n i (savedBound g) hi
    apply frame
    intro w
    rcases writePlan (n:=stackBase e+32) ok w with r|r
    · have inWord : Within (stackBase e+n) 8 (slot e n + addr i) := by
        unfold slot;rw [← BitVec.ofNat_add]
        exact Lantern.Reference.SrLayout.byteIn (frameFits _ (savedBound g)) hi
      have bound : n+8 ≤ 32 := by cases g <;> decide
      change Within (stackBase e + 32) 8 (slot e n + addr i) at r
      unfold Within at inWord r;omega
    · exact (ha.2.stackApart _ st).2.2 r.2
  have retain (q) (w : Writable a q) (nw : ¬Within (plan e a k).trees (plan e a k).extent q) :
      t.mem.read8 q = s.mem.read8 q := by
    apply frame
    rintro (g | g)
    · exact (tempOK ha).write _ g w
    · exact nw g
  have sameCode (p : Program) (hp : p.CodeLoaded s.mem)
      (safe : ∀ q, Within p.base.toNat p.code.length q → ¬Writable a q ∧ ¬stack e q) :
      p.CodeLoaded t.mem := by
    unfold Program.CodeLoaded at hp ⊢
    obtain ⟨al,fit,bytes⟩ := hp
    refine ⟨al,fit,fun i hi => ?_⟩
    have g : Within p.base.toNat p.code.length (p.base + addr i) := by
      unfold Within
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨w,st⟩ := safe _ g
    have eq : t.mem.cells (p.base+addr i) = s.mem.cells (p.base+addr i) := cells _ (apart _ w st)
    simpa only [Arm64.Memory.read8,Arm64.Memory.perm,Arm64.Memory.isLazyFree,eq] using bytes i hi
  have pm : MemRel e t.mem := by
    refine ⟨fun q => (pr q).trans (h.memory.permissions.perm q),
      fun q g => ly q (h.memory.permissions.lazy q g),sameCode _ h.memory.permissions.loaded ?_,
      sameCode _ h.memory.permissions.nested ?_⟩
    · intro q g
      have len : e.prog.code.length = e.textBytes := by
        rw [ha.1.program,program,ofWords_code_length,Array.length_toList,ha.1.size];rfl
      rw [len,show e.prog.base = e.base by rw [ha.1.program];rfl] at g
      exact ⟨fun w => ha.2.dataApart q w g,fun st => (ha.2.stackApart q st).1 g⟩
    · intro q g
      rw [show (subprog e).code.length = 240 by rw [subprog,ofWords_code_length];rfl] at g
      exact (ha.1.apart q g).symm
  refine ⟨t,⟨pc,walk.alive,sp.trans h.sp,fp.trans h.fp,keep,pm,outside,saved⟩,?_,?_⟩
  · cases k
    · exact ⟨res.2.1,fun q w => retain q w (fun h => Nat.not_lt_zero _ h.2)⟩
    · intro p
      apply success he (ok rfl) p res
      intro q w g
      apply retain q w
      change ¬Within (a.cache+24) (if a.cache+24 = 0 then 0 else a.need-24) q
      rw [ite_eq_right (by omega)]
      exact g
  · have jump : e.base + addr (4*site k) + (rel k) = target e := by unfold target;cases k <;> simp only [site,rel,Bool.false_eq_true,ite_false,ite_true] <;> bv_omega
    have step : e.prog.evalInst (.bl (rel k)) s = u := by
      dsimp only [Program.evalInst,execInstWithSvc]
      rw [h.pc,jump,BitVec.add_assoc];cases k <;> rfl
    have fetched : e.prog.fetchMem s.mem s.pc = some (.bl (rel k)) :=
      by
        have f := fetch ha.1 (s:=s) h.memory.permissions.loaded ⟨site k,by cases k <;> decide⟩ h.pc
        cases k <;> exact f
    have ev : e.mkEvent (.bl (rel k)) s = callEvent e k := by
      rw [ha.1.event]
      change Event.mk s.pc s.sp [] (some (s.pc+(rel k))) = _
      rw [h.pc,h.sp,jump];rfl
    unfold Prefix
    intro f trail cont
    rw [List.cons_append,← ev]
    refine DWalk.step h.live fetched (by cases k <;> decide) ?_
    rw [step]
    change DWalk e.prog e.mkEvent 1 u f _
    rw [ha.1.program,program] at cont ⊢
    exact Lantern.Proofs.ARM64.BalanceChurn.dwalk_compose_call (Nat.le_refl 1)
      (w1 := SrLayout.words.toList) (base1 := target e) (d := 0) walk cont

end Lantern.ARM64.StateCacheInit
