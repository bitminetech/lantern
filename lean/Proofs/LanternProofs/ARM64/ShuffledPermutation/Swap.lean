import LanternProofs.ARM64.ShuffledPermutation.Byte

namespace Lantern.ARM64.ShuffledPermutation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)



open EthLib.Consensus.Shuffle
variable {x j : Nat} {v : Seed}

def writeLog (e : Env) (a : Args) (k : Nat) :=
  [ev e 84 (wr (slot a k) 8),ev e 85,ev e 86,ev e 87]

theorem commitValue (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 84 n j)
    (hk : k < n) (ix : get s 9 = addr k) (lt : x < n) (val : get s 10 = addr x) :
    ∃ t, Round e m a t (if k+1 < n then 70 else 88) n j ∧ Segment e s t (writeLog e a k) ∧
      get t 9 = addr (k+1) ∧ get t 25 = get s 25 ∧ Wrote s.mem.read8 t.mem.read8 (slot a k) 8 x := by
  have small := l.limit
  obtain ⟨u,hu,p84,w,sv,fr,r84⟩ := writeElement l ha h.toReady (by decide) 10 rfl h.base ix hk val
    (by omega) h.regs h.frame
  have seed : seedAt u.mem.read8 (buf e) = seedAt s.mem.read8 (buf e) := by
    apply keepSeed ha
    intro q hq
    exact w.frame q fun z =>
      (ha.2.stackApart q (localStack ha (by unfold Within at *;omega))).2.2 (.inr (l.slotRange hk z))
  have ready : Round e m a u 85 n j :=
    ⟨hu,⟨⟨h.args.keep (fun d _ _ => r84 d),(r84 _).trans h.bc,(r84 _).trans h.base,sv,fr,h.heads.write l hk w⟩,
      (r84 _).trans h.number,(r84 _).trans h.work,seed.trans h.seed⟩⟩
  obtain ⟨w',hw,p85,x85,r85,m85⟩ := ready.write ha (by decide)
    (op := immOp .ADD 9 9 1) rfl rfl rfl 9 (by decide) (addr (k+1)) (by
      rw [ForkDataRoot.addImm,r84,ix];exact congrArg (fun x => (put u 9 x).advancePC) (BitVec.ofNat_add k 1).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  obtain ⟨t,ht,br,mem,regs⟩ := compareBranch ha hw.toReady (by decide)
    (cmp 9 19) rfl rfl rfl (x := k+1) (y := n) (by omega) (by omega)
    (by rw [← x85,← hw.args.count];exact cmpStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨hw.pc,hw.sp,rfl,rfl⟩) .CC (-68) 70 rfl
    (by rw [atPC,atPC,BitVec.add_assoc];rfl) (j := if k+1 < n then 70 else 88)
    (.inr (.inl ⟨rfl,fun lt => ite_eq_left lt,fun ge => ite_eq_right (by omega)⟩))
  exact ⟨_,hw.carry ht mem (fun d _ _ _ => regs d),(p84.join p85).join br,(regs _).trans x85,
    by rw [regs,r85 _ (by decide) (by decide),r84],by rw [mem,m85];exact w⟩

def stepLog (e : Env) (a : Args) (v : Seed) (n j k : Nat) :=
  chooseLog e a k (prefixIndex v n k j) n (pivot v j n) ++ writeLog e a k

theorem step (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 70 n j)
    (hk : k < n) (ix : get s 9 = addr k) (pv : get s 25 = addr (pivot v j n))
    (arr : Table a s.mem.read8 v n j k) (dg : Digests a s.mem.read8 v j (buckets n)) :
    ∃ t, Round e m a t (if k+1 < n then 70 else 88) n j ∧ Segment e s t (stepLog e a v n j k) ∧
      get t 9 = addr (k+1) ∧ get t 25 = addr (pivot v j n) ∧
      Table a t.mem.read8 v n j (k+1) ∧ Digests a t.mem.read8 v j (buckets n) := by
  obtain ⟨u,hu,p1,x1,i1,v1,m1⟩ := choose l ha h hk ix pv (prefixBound v hk j) (arr.get hk) dg
  have bound : indexRound v n j (prefixIndex v n k j) < n := by
    rw [← ShuffledIndex.prefixNext];exact prefixBound v hk _
  obtain ⟨t,ht,p2,i2,v2,w⟩ := commitValue l ha hu hk i1 bound x1
  rw [m1] at w
  refine ⟨_,ht,p1.join p2,i2,v2.trans v1,arr.step l w,dg.keep l (Nat.le_refl _) ?_⟩
  intro q hw
  exact w.frame q (fun ho => Lantern.Reference.ShuffledPermutation.disjoint l.entry hw (l.slotRange hk ho))

def swapLog (e : Env) (a : Args) (v : Seed) (n j k : Nat) :=
  (List.range k).flatMap (stepLog e a v n j)

theorem swapLoop (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 70 n j)
    (pos : 0 < n) (le : k ≤ n) (ix : get s 9 = addr 0) (pv : get s 25 = addr (pivot v j n))
    (arr : Table a s.mem.read8 v n j 0) (dg : Digests a s.mem.read8 v j (buckets n)) :
    ∃ t, Round e m a t (if k < n then 70 else 88) n j ∧ Segment e s t (swapLog e a v n j k) ∧
      get t 9 = addr k ∧ get t 25 = addr (pivot v j n) ∧
      Table a t.mem.read8 v n j k ∧ Digests a t.mem.read8 v j (buckets n) := by
  induction k with
  | zero => rw [ite_eq_left pos];exact ⟨s,h,fun _ _ w => w,ix,pv,arr,dg⟩
  | succ k ih =>
    obtain ⟨u,hu,path,idx,reg,data,digs⟩ := ih (by omega)
    rw [ite_eq_left (show k < n by omega)] at hu
    obtain ⟨t,ht,p,i1,k1,out,d⟩ := step l ha hu (by omega) idx reg data digs
    rw [swapLog,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact ⟨_,ht,path.join p,i1,k1,out,d⟩

theorem advance (ha : admitted e m a) (h : Round e m a s 88 n j) :
    ∃ t, Round e m a t 43 n (j+1) ∧ Segment e s t [ev e 88,ev e 89] ∧ t.mem = s.mem := by
  obtain ⟨u,hu,p88,x88,r88,m88⟩ := register ha h.toReady (by decide)
    (op := immOp .ADD 24 24 1) rfl rfl rfl 24 (by decide) (addr (j+1)) (by
      rw [ForkDataRoot.addImm,h.number];exact congrArg (fun x => (put s 24 x).advancePC) (BitVec.ofNat_add j 1).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  let t := u.setPC (atPC e 43)
  have ht : Ready e 43 t := ⟨rfl,hu.running,hu.sp,hu.fp,hu.saved,hu.stable⟩
  have pc : u.pc+(-184#64) = atPC e 43 := by rw [hu.pc,atPC,atPC,BitVec.add_assoc];rfl
  have p89 := one ha hu (by decide) (op := .b (-184)) rfl rfl rfl (congrArg u.setPC pc) []
    (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  have pre : Prepared e m a t n :=
    ⟨h.args.keep (fun k lo hi => r88 k (by omega) (by omega)),
      (r88 _ (by decide) (by decide)).trans h.bc,(r88 _ (by decide) (by decide)).trans h.base,
      by change Saved e u.mem.read8;rw [m88];exact h.regs,
      by change Frame e a m u.mem.read8;rw [m88];exact h.frame,
      by change Headers a u.mem.read8 n;rw [m88];exact h.heads⟩
  exact ⟨t,⟨ht,⟨pre,x88,(r88 _ (by decide) (by decide)).trans h.work,
    (congrArg (fun b : Arm64.Memory => seedAt b.read8 (buf e)) m88).trans h.seed⟩⟩,p88.join p89,m88⟩

end Lantern.ARM64.ShuffledPermutation
