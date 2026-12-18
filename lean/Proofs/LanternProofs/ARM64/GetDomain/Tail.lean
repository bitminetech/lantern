import LanternProofs.ARM64.GetDomain.Prepare

namespace Lantern.ARM64.GetDomain

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetDomain
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (platform field addImm byteIn)
open Lantern.Reference.ForkDataRoot (Wrote)

theorem Transfer.stackEq (h : Transfer e m a t) (q : Reference.Address) :
    stack (sub e t) q ↔ stack e q := by simp only [stack,sub,h.sp]

theorem Transfer.bytesEq (h : Transfer e m a t) (w : Bool) (l : List Event) :
    dataBytes e w l = dataBytes (sub e t) w l := by
  unfold dataBytes
  refine congrArg (fun pred => List.filter pred _) (funext fun q => ?_)
  by_cases sk : stack e q
  · simp [sk,(h.stackEq q).mpr sk]
  · simp only [sk,mt (h.stackEq q).mp sk,decide_false]
    rfl


private theorem regArgs (v : Nat) (ha : admitted e m a)
    (h : Transfer e m a t) (hv : get t 1 = addr v) :
    ∀ i (hi : i < [a.kind,v,a.state+16,a.work,a.out].length),
      t.readReg64 (argReg i) = addr [a.kind,v,a.state+16,a.work,a.out][i] := by
  intro i hi
  match i with
  | 0 => exact h.kind
  | 1 => exact hv
  | 2 => exact h.genesis
  | 3 => exact (h.saved 3 (by decide) (by decide) (by decide)).trans (ha.2.argRegs 3 (by simp [argsList]))
  | 4 => exact (h.saved 4 (by decide) (by decide) (by decide)).trans (ha.2.argRegs 4 (by simp [argsList]))
  | _+5 => change _ < 5 at hi;omega

theorem Transfer.admissible (he : Entry m a) (ha : admitted e m a) (h : Transfer e m a t) :
    ComputeDomain.admitted (sub e t) m (child m a) := by
  have c := ha.1.nested
  obtain ⟨bl,off,ev,prog,nm,sha,dec⟩ := c.nested.tail
  have same : ComputeDomain.Image (sub e t) := by
    refine ⟨rfl,c.space,?_,⟨rfl,c.nested.space,?_,bl,off,ev,prog,nm,?_,dec⟩,c.call⟩
    · change (ComputeDomain.program (sub e e.state)).CodeLoaded t.mem
      rw [h.mem];exact c.loaded
    · change (ForkDataRoot.program (ComputeDomain.sub (sub e e.state) e.state)).CodeLoaded t.mem
      rw [h.mem];exact c.nested.loaded
    · change (Crypto.ARM64.Imported.program (shaAddress e)).CodeLoaded t.mem
      rw [h.mem];exact sha
  refine ⟨same,?_,ha.2.placed,h.running,h.pc,?_,show 5 ≤ 8 by decide,?_,?_,?_,ha.2.stackBytes,?_,?_,?_,?_,?_,?_⟩
  · change e.prog.CodeLoaded t.mem
    rw [h.mem];exact ha.2.loaded
  · intro q
    change t.mem.read8 q = _
    rw [h.mem];exact ha.2.memory q
  · simp only [ComputeDomain.argsList,child,sub]
    exact regArgs (selected m a) ha h h.version
  · intro p hp
    have hb := bounds m a
    have hs := he.stateFit
    have hm := he.minSize
    have hk := he.kindFit
    have hw := he.workFit
    have hg := he.header
    have ho := he.outFit
    unfold Fits at *
    simp [ComputeDomain.argsList,child] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
  · change t.sp.toNat % 16 = 0
    rw [h.sp];exact ha.2.spAligned
  · change 496 ≤ t.sp.toNat
    rw [h.sp];exact ha.2.stackRoom
  · intro q hq
    have z := ha.2.stackApart q ((h.stackEq q).mp hq)
    exact ⟨z.1,fun r => z.2.1 (he.readChild r),z.2.2⟩
  · exact ha.2.dataApart
  · intro q hq
    simp only [sub,h.mem]
    exact ha.2.stackPerm q ((h.stackEq q).mp hq)
  · intro q hq
    simp only [sub,h.mem]
    exact ha.2.readPerm q (he.readChild hq)
  · intro q hq
    simp only [sub,h.mem]
    exact ha.2.writePerm q hq

theorem Transfer.samePublic {e' : Env} {n : Reference.Memory} {t' : State}
    (h : Transfer e m a t) (h' : Transfer e' n a t') (pub : SamePublic e e')
    (sel : selected m a = selected n a) :
    SamePublic (sub e t) (sub e' t') := by
  obtain ⟨base,text,_,bound,_,sp,regs⟩ := pub
  refine ⟨base,text,rfl,bound,h.pc.trans (by change _ = t'.pc;rw [h'.pc,ComputeDomain.startPC,base]),
    h.sp.trans (sp.trans h'.sp.symm),?_⟩
  intro j hj
  change get t j = get t' j
  match j with
  | 0 => exact h.kind.trans h'.kind.symm
  | 1 => rw [h.version,h'.version,sel]
  | 2 => exact h.genesis.trans h'.genesis.symm
  | k+3 =>
    exact (h.saved _ (by omega) (by omega) (by omega)).trans
      ((regs _ hj).trans (h'.saved _ (by omega) (by omega) (by omega)).symm)

abbrev front (e : Env) (a : Args) := (ticks a).map (observe e)
theorem frontReads (he : Entry m a) (q : Reference.Address) (hq : q ∈ dataBytes e false (front e a)) :
    Readable a q := by
  obtain ⟨x,hx,hw⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
  change x ∈ [DataAccess.mk false (addr a.epoch) 8,DataAccess.mk false (addr (a.state+64)) 8] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .inr (.inl (byteIn he.epochFit (List.mem_range.mp hj)))
  · obtain rfl := List.mem_singleton.mp hx
    exact he.forkReadable (byteIn he.forkFit (List.mem_range.mp hj))

theorem stackFront (e : Env) (a : Args) (l : List Event) :
    stackUse e (front e a ++ l) = stackUse e l := by
  simp only [stackUse,List.map_append,List.foldl_append]
  have h : ((front e a).map fun ev => (e.state.sp - ev.low).toNat).foldl max 0 = 0 := by
    simp only [front,ticks,List.map_cons,List.map_nil,observe,BitVec.sub_self]
    rfl
  rw [h]

end Lantern.ARM64.GetDomain
