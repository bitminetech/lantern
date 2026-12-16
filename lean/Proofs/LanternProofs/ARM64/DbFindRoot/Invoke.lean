import LanternProofs.ARM64.DbFindRoot.Epilogue

namespace Lantern.Proofs.ARM64.DbFindRoot

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbFindRoot Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}


theorem updated (v : Admit e m a) (ent : Entry m a) {n : Lantern.Reference.Memory}
    (hm : FrameMemory e n s.mem) (kept : SavedWords e a s 2)
    (value : Lantern.Reference.Address) (mem : t.mem = s.mem.write64 (addr a.out) value) :
    FrameMemory e t.mem.read8 t.mem ∧ SavedWords e a t 2 := by
  have fit := ent.outFits
  constructor
  · rw [mem]
    refine ⟨fun _ _ => rfl,fun p h => readPerm64 _ _ _ _ (hm.readPerm p h),?_,?_,
      fun q => (perm_write64 ..).trans (hm.perm q),
      fun q h => isLazyFree_write64_false _ _ _ _ (hm.lazy q h)⟩
    · intro p h;rw [writePerm64];exact hm.writePerm p h
    · obtain ⟨x,pr⟩ := v.matching.words
      exact BaseReward.codeLoaded_write64_outside hm.loaded
        (show e.prog.base = e.base by rw [pr];rfl) v.codeSize.symm _ _ fit v.entry.dataApart
  · intro k lt
    rw [mem]
    refine Eq.trans ?_ (kept k lt)
    apply readWordAgree
    intro j hj
    exact read8_write64_outside _ _ fit _ _ (v.entry.stackApart _
      (slotInside v (k:=8*k) (by omega) _ (within_addr (slotFits v (k:=8*k) (by omega)) hj))).2.2

def model (e : Env) (a : Args) (l : Site) :=
  child e l {e.state with sp := addr (frameBase e a)}

def body (e : Env) (a : Args) (l : Site) (m : Lantern.Reference.Memory) :=
  Lantern.ARM64.DbFind.footprint (model e a l) m a

theorem invoke (h : Layout e a l) (v : Admit e m a) (ent : Entry m a) (p : Pre e m a l s) :
    ∃ t, Cursor e m a t 5 ∧ t.readReg64 (argReg 6) = addr a.table ∧
      t.readReg64 (argReg 7) = addr a.out ∧ HoldsU64 t.mem.read8 a.out (found m a) ∧
      ∀ f ev, DWalk e.prog e.mkEvent 0 t f ev →
        DWalk e.prog e.mkEvent 0 e.state f (preTrace e a l ++ body e a l m ++ ev) := by
  have inp := inputEq v ent p
  let c := child e l s
  obtain ⟨t,w,ret,_,written,outside,x6,x7,mem⟩ :=
    Lantern.ARM64.DbFind.execution c s.mem.read8 a (inp.child ent) (enter h v p)
  have tr : body e a l m = Lantern.ARM64.DbFind.footprint c s.mem.read8 a :=
    Lantern.ARM64.DbFind.sameLogAt ent.toEntry rfl p.sp.symm (fun q hq _ => inp q hq)
  obtain ⟨frame,kept⟩ := updated (s:=s) (t:=t) v ent p.frame p.kept (addr (found s.mem.read8 a)) mem
  refine ⟨t,⟨w.alive,ret.1.1.trans p.lr,ret.1.2.1.trans p.sp,?_,kept,frame,
    fun q ns nw => (outside q nw).trans (p.frame.preserved q ns)⟩,
    x6.trans p.x6,x7.trans p.x7,?_,?_⟩
  · intro j lo hi
    refine Eq.trans ?_ (p.rest j lo hi)
    by_cases eq : j = 18
    · subst j;exact ret.1.2.2.2
    exact ret.1.2.2.1 j (by omega) (by omega)
  · rw [inp.same ent];exact written
  · intro f ev tail
    rw [tr,List.append_assoc]
    apply p.lift
    rw [h.code,v.matching.mkEvent] at tail ⊢
    exact BaseReward.dwalk_compose_call (base1:=l.target) (w1:=Lantern.ARM64.DbFind.words.toList) (k:=1) (by decide) w tail

end Lantern.Proofs.ARM64.DbFindRoot
