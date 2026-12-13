import LanternProofs.ARM64.lantern_zero_deltas.Failure

namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 950000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

theorem successfulStatus (m : Lantern.Reference.Memory) (a : Args)
    (hn : count m a ≤ validatorLimit) (hc : sufficient m a) : expectedStatus m a = Status.OK := by
  unfold sufficient at hc
  simp only [expectedStatus, ite_eq_right (Nat.not_lt.mpr hn), ite_eq_right (Nat.not_lt.mpr hc)]

theorem publishedHeaders (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (hc : sufficient m a) :
    listOffset (publish e m a).read8 a.list = 24 ∧
      listCount (publish e m a).read8 a.list = count m a := by
  have hf := layoutFits m a he hc
  change u64At (publish e m a).read8 (a.list + 8) = 24 ∧
    u64At (publish e m a).read8 (a.list + 16) = count m a
  constructor
  · have hEq : u64At (publish e m a).read8 (a.list + 8) =
        u64At ((frameMem e).write64 (addr (a.list + 8)) 24).read8 (a.list + 8) := by
      apply AllZero.readLE_agree
      intro i hi
      have h : ¬Within (a.list + 16) 8 (addr (a.list + 8 + i)) := by
        have hf := hf.2.1
        unfold Fits at hf
        unfold Within
        rw [show (addr (a.list + 8 + i)).toNat = a.list + 8 + i from Nat.mod_eq_of_lt (by omega)]
        omega
      exact read8_write64_outside _ _ hf.2.1 _ _ h
    rw [hEq, readLE_write64 _ _ _ hf.1]
    rfl
  · rw [publish, readLE_write64 _ _ _ hf.2.1]
    have hz : count m a < 2 ^ 64 := by unfold count; exact Zero.count_lt m ⟨a.countPtr, 0⟩
    exact Nat.mod_eq_of_lt hz

theorem stageOutsideList (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : Admitted e m a) {p : Lantern.Reference.Address} (hp : writable m a p) :
    (callMem e m a).read8 p = (publish e m a).read8 p := by
  have heq : addr (savedLength e).toNat = savedLength e := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hd : ¬Within (savedLength e).toNat 8 p := fun h => (ha.stackApart _ (stageStack e m a ha h)).2.2 hp
  have h := read8_write64_outside (publish e m a) _ (stageFits e m a ha) (addr (8 * count m a)) p hd
  rwa [heq] at h

theorem leafOutsidePayload (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : Admitted e m a) (hn : count m a ≤ validatorLimit) (hc : sufficient m a)
    {after : Lantern.Reference.Memory}
    (hu : ∀ p, ¬Zero.writable (staged e m a) (leafArgs e a) p → after p = (callMem e m a).read8 p)
    {p : Lantern.Reference.Address} (hw : writable m a p)
    (hz : ¬Within (a.list + 24) (8 * count m a) p) : after p = (publish e m a).read8 p :=
  (hu p (fun hh => hz ((leafWritable e m a ha he hc hn p).mp hh))).trans (stageOutsideList e m a ha hw)

theorem publishedOutside (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (hc : sufficient m a) (ha : Admitted e m a)
    {p : Lantern.Reference.Address} (hs : ¬stack e p) (hp : ¬initialized m a p) :
    (publish e m a).read8 p = m p := by
  have hf := layoutFits m a he hc
  have h8 : ¬Within (a.list + 8) 8 p := by
    intro h
    apply hp
    unfold initialized Within at *
    omega
  have h16 : ¬Within (a.list + 16) 8 p := by
    intro h
    apply hp
    unfold initialized Within at *
    omega
  unfold publish
  rw [read8_write64_outside _ _ hf.2.1 _ _ h16, read8_write64_outside _ _ hf.1 _ _ h8]
  exact (frameSafe e m a ha hs).trans (ha.memory p)

theorem successfulResult (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : Admitted e m a) (hn : count m a ≤ validatorLimit) (hc : sufficient m a)
    {after : Lantern.Reference.Memory}
    (hg : Zero.result (staged e m a) (leafArgs e a) Status.OK after) :
    result m a Status.OK after := by
  have hw := (Zero.expected_iff _ _ _).mp hg.2.1
  rw [stageCount e m a ha hn] at hw
  have hh (off : Nat) (ho : off + 8 ≤ 24) :
      u64At after (a.list + off) = u64At (publish e m a).read8 (a.list + off) := by
    apply AllZero.readLE_agree
    intro i hi
    have hp : Within (a.list + off) 8 (addr (a.list + off + i)) := by
      have hl := he.listFits
      have hh := hc
      unfold Fits at hl
      unfold sufficient required at hh
      unfold Within
      rw [show (addr (a.list + off + i)).toNat = a.list + off + i from Nat.mod_eq_of_lt (by omega)]
      omega
    exact leafOutsidePayload e m a he ha hn hc hg.2.2 (writeFits m a hc off ho hp) (fun hz => by
      unfold Within at hp hz
      omega)
  refine ⟨(successfulStatus m a hn hc).symm, ?_⟩
  rw [ite_eq_left rfl]
  refine ⟨(hh 8 (by decide)).trans (publishedHeaders e m a he hc).1,
    (hh 16 (by decide)).trans (publishedHeaders e m a he hc).2, ?_, ?_⟩
  · intro i hi
    have hx : (leafArgs e a).dst = a.list + 24 := payloadExact m a he hc (by omega)
    simpa only [hx] using hw i hi
  · intro p hp hn'
    have hz : ¬Within (a.list + 24) (8 * count m a) p := by
      intro h
      apply hn'
      unfold initialized at ⊢
      unfold Within at h ⊢
      omega
    exact (leafOutsidePayload e m a he ha hn hc hg.2.2 hp hz).trans
      (publishedOutside e m a he hc ha (fun hs => (ha.stackApart _ hs).2.2 hp) hn')

end Lantern.Proofs.ARM64.lantern_zero_deltas
