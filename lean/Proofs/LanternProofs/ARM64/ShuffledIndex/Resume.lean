import LanternProofs.ARM64.ShuffledIndex.Stage

namespace Lantern.ARM64.ShuffledIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledIndex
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


variable {x y j b : Nat} {u : State}

theorem keepSeed {b c : Reference.Memory} (ha : admitted e m a)
    (same : ∀ q, Within (low e) 128 q → c q = b q) :
    seedAt c (buf e) = seedAt b (buf e) := by
  apply rootExt
  intro k hk
  have hq := inside (localFit ha (by decide : 96+32 ≤ 176)) hk
  exact congrArg UInt8.ofBitVec (same _ (by unfold Within at *;unfold buf;omega))

theorem resume (ha : admitted e m a) (h : Round e m a u i x j) {off : BitVec 64}
    (site : Site a.preset i b n off) (hy : y < 2^64) (val : get u b = addr y) :
    ∃ s t l, HashRun e (i+6) n s t l ∧ Round e m a t (i+7) x j ∧
      Segment e u t (preparations e i ++ l) ∧
      seedAt s.mem.read8 (buf e) = seedAt m a.seed ∧
      u64At s.mem.read8 (buf e+32) = y ∧ get t 21 = get u 21 ∧ get t 24 = get u 24 := by
  obtain ⟨s,c,call,keep,last,len,eq1⟩ := stage ha h.toReady site hy val
  have saved (k) (lo : k = 18 ∨ 25 ≤ k) (hi : k ≤ 28) : get s k = get e.state k :=
    (keep k (by omega) hi).trans (h.saved k lo hi)
  obtain ⟨t,l,run,ht,kept,eq2⟩ := hash ha c saved len (by have := site.length;omega)
  have reg (k) (lo : 19 ≤ k) (hi : k ≤ 28) : get t k = get u k :=
    (kept k lo hi).trans (keep k (by omega) hi)
  have same (q) (hq : Within (low e) 128 q) : t.mem.read8 q = u.mem.read8 q :=
    (eq2 q (.inr (by unfold Within at *;omega))).trans (eq1 q (.inr hq))
  have regs : Saved e t.mem.read8 := Saved.keep ha h.regs (fun q hq => same q (by unfold Within at *;omega))
  have orig : Original e m t.mem.read8 := fun q ns =>
    (eq2 q (.inl ns)).trans ((eq1 q (.inl ns)).trans (h.mem q ns))
  have base : Base e m a t (i+7) x :=
    ⟨ht,(reg _ (by decide) (by decide)).trans h.output,(reg _ (by decide) (by decide)).trans h.idx,
      (reg _ (by decide) (by decide)).trans h.count,regs,orig⟩
  refine ⟨s,t,l,run,⟨base,(reg _ (by decide) (by decide)).trans h.number,
    (keepSeed ha same).trans h.seed⟩,?_,(keepSeed ha (fun q hq => eq1 q (.inr hq))).trans h.seed,
    last,reg _ (by decide) (by decide),reg _ (by decide) (by decide)⟩
  intro f log after
  rw [List.append_assoc]
  exact call (dwalk_shift_bind run.path after)

open EthLib.Consensus.Shuffle

theorem pivotCall (ha : admitted e m a) (h : Round e m a u 23 x j) (hj : j < 256) :
    ∃ s t l, HashRun e 29 33 s t l ∧ Round e m a t 30 x j ∧
      Segment e u t (preparations e 23 ++ l) ∧
      u64At t.mem.read8 (low e+136) % n = pivot (seedAt m a.seed) j n := by
  obtain ⟨s,t,l,r,ht,walk,seed,last,_,_⟩ := resume ha h (pivotSite _) (y := j) (by omega) h.number
  exact ⟨s,t,l,r,ht,walk,pivotValue seed hj last r.len
    (j := (get t 0).toNat) (f := t.mem.read8) r.result.result⟩

theorem bucketCall (ha : admitted e m a) (h : Round e m a u 42 x j)
    (hj : j < 256) (hp : p < 2^40) (arg : get u 9 = addr (packed j p)) :
    ∃ s t l, HashRun e 48 37 s t l ∧ Round e m a t 49 x j ∧
      Segment e u t (preparations e 42 ++ l) ∧
      seedAt t.mem.read8 (low e+136) = bucketBits (seedAt m a.seed) j (p/256) ∧
      get t 21 = get u 21 ∧ get t 24 = get u 24 := by
  obtain ⟨s,t,l,r,ht,walk,seed,last,u21,u24⟩ := resume ha h (bucketSite _) (packFits hj hp) arg
  exact ⟨s,t,l,r,ht,walk,bucketValue seed hj last r.len
    (j := (get t 0).toNat) (f := t.mem.read8) r.result.result,u21,u24⟩

end Lantern.ARM64.ShuffledIndex
