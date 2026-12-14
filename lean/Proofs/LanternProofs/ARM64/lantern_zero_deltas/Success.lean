import LanternProofs.ARM64.lantern_zero_deltas.Return

namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

abbrev leafEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) :=
  Lantern.ARM64.lantern_zero.expectedEvents (leafEnv e m a c) (staged e m a) (leafArgs e a)

abbrev afterJoin (e : Env) (s : State) := s.setPC (pc e 21)

theorem frameMemoryCanRead (e : Env) (p : Lantern.Reference.Address)
    (hp : e.state.mem.canRead p 1 = true) : (frameMem e).canRead p 1 = true :=
  permitReadAfterWrite _ _ _ _ (permitReadAfterWrite _ _ _ _ hp)

theorem stagedCanRead (e : Env) (m : Lantern.Reference.Memory) (a : Args) (p : Lantern.Reference.Address)
    (hp : e.state.mem.canRead p 1 = true) : (callMem e m a).canRead p 1 = true :=
  permitReadAfterWrite _ _ _ _ (permitReadAfterWrite _ _ _ _
    (permitReadAfterWrite _ _ _ _ (frameMemoryCanRead e p hp)))

theorem metadataCanRead {x y : Arm64.Memory} (hm : Lantern.ARM64.lantern_zero.PreservesMetadata x y)
    (p : Lantern.Reference.Address) (hp : x.canRead p 1 = true) : y.canRead p 1 = true := by
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Bool.and_true, Bool.and_eq_true] at hp ⊢
  have hz : x.isLazyFree p = false := by
    cases hh : x.isLazyFree p
    · rfl
    · simp [hh] at hp
  exact ⟨by rw [hm.1]; exact hp.1, by rw [hm.2 p hz]; rfl⟩

theorem savedWordsPreserved (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a)
    (he : Entry m a) (hc : sufficient m a) {p : Lantern.Reference.Address}
    (hp : Within (frame e).toNat 16 p) : (callMem e m a).read8 p = (frameMem e).read8 p := by
  have hs : stack e p := by
    have hl := ha.stackRoom
    unfold stack Within at *
    rw [ha.stackBytes]
    rw [frameNat e m a ha] at hp
    omega
  have hh : ¬Within (savedLength e).toNat 8 p := by
    unfold Within at hp ⊢
    rw [stageAddress e m a ha]
    rw [frameNat e m a ha] at hp
    omega
  have heq : addr (savedLength e).toNat = savedLength e := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hr := read8_write64_outside (publish e m a) _ (stageFits e m a ha) (addr (8 * count m a)) p hh
  rw [heq] at hr
  exact hr.trans (publishSafe e m a he hc (ha.stackApart _ hs).2.2)

theorem frameSavedStack (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a)
    {p : Lantern.Reference.Address} (hp : Within (frame e).toNat 16 p) : stack e p := by
  have hl := ha.stackRoom
  unfold stack Within at *
  rw [ha.stackBytes]
  rw [frameNat e m a ha] at hp
  omega

theorem jumpStep (p : Program) (s : State) (d : BitVec 64) :
    p.evalInst (.b d) s = s.setPC (s.pc + d) := rfl

theorem leafReturnPC (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) :
    ret (leafEnv e m a c) = pc e 17 := by
  change reg (inLeaf e m a c) 30 = _
  exact regPutSame _ 30 _ (by decide)

def successEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) (f : State) : List Event :=
  countEvents e m a c ++ (capacityEvents e m a c ++ (callEvents e m a c ++
   (leafEvents e m a c ++ (e.mkEvent (inst e c 17) f :: returnEvents e c (afterJoin e f)))))

theorem finishSuccessful (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    {c : BitVec 64} (hm : Match e c) (ha : Admitted e m a)
    (hn : count m a ≤ validatorLimit) (hc : sufficient m a) {f : State}
    (hw : DWalk (leafEnv e m a c).prog mkEvent 0 (inLeaf e m a c) f (leafEvents e m a c))
    (hf : Returned (leafEnv e m a c) f)
    (hmemory : ∀ p, ¬Zero.writable (staged e m a) (leafArgs e a) p → f.mem.read8 p = (callMem e m a).read8 p)
    (hmeta : Lantern.ARM64.lantern_zero.PreservesMetadata (callMem e m a) f.mem) :
    DWalk e.prog e.mkEvent 0 e.state (returnedState e (afterJoin e f)) (successEvents e m a c f) := by
  have hfpc : f.pc = pc e 17 := hf.1.trans (leafReturnPC e m a c)
  have hfsp : f.sp = frame e := hf.2.1
  have hRun := hw.alive
  have hcl : e.prog.CodeLoaded f.mem :=
    protectedCodeLoaded e m a ha ha.loaded _ (fun p => (hmeta.1 p).trans (callPerm e m a p))
      (fun p hp => hmeta.2 p (callNoLazy e m a p hp)) (fun i hi => by
        have hi' := codeWithin e c hm ha.placed i hi
        have hnl : ¬writable m a (e.prog.base + addr i) := fun hp => ha.dataApart _ hp hi'
        have hnz : ¬Zero.writable (staged e m a) (leafArgs e a) (e.prog.base + addr i) :=
          fun hz => hnl (payloadSubset m a hc ((leafWritable e m a ha he hc hn _).mp hz))
        exact (hmemory _ hnz).trans (callSafe e m a ha he hc (fun hs => (ha.stackApart _ hs).1 hi') hnl))
  have hfKeep : ∀ p, Within (frame e).toNat 16 p → f.mem.read8 p = (frameMem e).read8 p := by
    intro p hp
    have hs := frameSavedStack e m a ha hp
    have hnz : ¬Zero.writable (staged e m a) (leafArgs e a) p :=
      fun hz => (ha.stackApart p hs).2.2 (payloadSubset m a hc ((leafWritable e m a ha he hc hn p).mp hz))
    exact (hmemory _ hnz).trans (savedWordsPreserved e m a ha he hc hp)
  have hret := returnSuffix e m a ha hm (afterJoin e f) hRun rfl hfsp hcl
    (fun p h => metadataCanRead hmeta p (stagedCanRead e m a p h)) hfKeep
  have hjump : e.prog.evalInst (inst e c 17) f = afterJoin e f := by
    change e.prog.evalInst (.b 16) f = _
    rw [jumpStep, hfpc]
    rw [show pc e 17 + 16 = pc e 21 by simp only [pc, BitVec.add_assoc]; rfl]
  have hsuf : DWalk e.prog e.mkEvent 0 f (returnedState e (afterJoin e f))
      (e.mkEvent (inst e c 17) f :: returnEvents e c (afterJoin e f)) := by
    apply DWalk.step hRun (fetch e hm hcl ⟨17, by decide⟩ hfpc) (fun h => Bool.noConfusion h.1)
    rw [hjump]
    exact hret
  exact (countPrefix e m a ha he hm) 0 _ _ ((capacityPrefix e m a ha he hm hn) 0 _ _
    (callFromCapacity e m a he ha hm hc (leafWalkLift e hm hw hsuf)))

end Lantern.Proofs.ARM64.lantern_zero_deltas
