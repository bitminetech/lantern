import LanternProofs.ARM64.NodeEntryServing.Cursor

namespace Lantern.Proofs.ARM64.NodeEntryServing

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEntryServing Lantern.Contract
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

def body (e : Env) (a : Args) (l : Site) (m : Lantern.Reference.Memory) (off : Nat) :=
  Lantern.ARM64.NodeServing.footprint (model e a l) m (query a off)

theorem invoke (h : Layout e a l) (v : Admit e m a) (ent : Entry m a)
    {off back : Nat} (key : off = 72 ∨ off = 216) (p : Ready e m a l off s)
    (lr : s.readReg64 (argReg 30) = wrapperPC e (4*back))
    (rest : ∀ i, 18 ≤ i → i ≤ 28 → s.readReg64 (argReg i) = e.state.readReg64 (argReg i))
    (saved : SavedWords e a s 2) (slots : Slots e a s) :
    ∃ t, Cursor e m a t back ∧ Slots e a t ∧ (t.readReg64 (argReg 0)).toNat = Status.OK ∧
      HoldsU64 t.mem.read8 a.out (NodeServing.ref m (query a off)) ∧
      ∀ f ev, DWalk e.prog e.mkEvent 0 t f ev →
        DWalk e.prog e.mkEvent 1 s f (body e a l m off ++ ev) := by
  have inp := inputEq v ent p
  let c := child e l s
  obtain ⟨t,w,ret,status,written,outside,mem⟩ :=
    Lantern.ARM64.NodeServing.execution c s.mem.read8 (query a off)
      ((ent.transport inp).callee key) (enter h v ent key p)
  have tr : body e a l m off = Lantern.ARM64.NodeServing.footprint c s.mem.read8 (query a off) :=
    Lantern.ARM64.NodeServing.sameLogAt (ent.callee key) rfl p.sp.symm (fun q hq _ => inp q (readable key hq))
  obtain ⟨frame,kept⟩ := updated (s:=s) (t:=t) v ent p.frame saved _ mem
  have same (k : Nat) (hk : k + 8 ≤ 48) :
      t.mem.read64 (addr (frameBase e a + k)) = s.mem.read64 (addr (frameBase e a + k)) := by
    rw [mem]
    apply readWordAgree
    intro j hj
    exact read8_write64_outside _ _ ent.outFits _ _ (v.entry.stackApart _
      (slotInside v hk _ (within_addr (slotFits v hk) hj))).2.2
  refine ⟨t,⟨w.alive,ret.1.1.trans lr,ret.1.2.1.trans p.sp,?_,kept,frame,
    fun q ns nw => (outside q nw).trans (p.outside q ns nw)⟩,
    ⟨(same 16 (by decide)).trans slots.table,(same 24 (by decide)).trans slots.layout,
     (same 32 (by decide)).trans slots.entry,(same 40 (by decide)).trans slots.out⟩,status,?_,?_⟩
  · intro j lo hi
    refine Eq.trans ?_ (rest j lo hi)
    by_cases eq : j = 18
    · subst j;exact ret.1.2.2.2
    exact ret.1.2.2.1 j (by omega) (by omega)
  · rw [queryAgree ent key inp];exact written
  · intro f ev tail
    rw [tr]
    rw [h.code,v.matching.mkEvent] at tail ⊢
    exact BaseReward.dwalk_compose_call (base1:=l.target) (w1:=Lantern.ARM64.NodeServing.words.toList) (k:=1) (by decide) w tail

end Lantern.Proofs.ARM64.NodeEntryServing
