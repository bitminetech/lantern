import LanternProofs.ARM64.SidecarFulu.Restore

namespace Lantern.Proofs.ARM64.SidecarFulu

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false


variable {e : Env} {a : Args} {m : Lantern.Reference.Memory}
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (get r put getPutSame getPutOther getNext getPc regOp cmpStep subC subZ movZ movZStep)
open Lantern.ARM64.SidecarGloas (field loadField getPS apartReg)


structure Buffer (e : Env) (m : Lantern.Reference.Memory) (a : Args) (v : Nat) (mem : Arm64.Memory) : Prop where
  frame : FrameMemory e mem.read8 mem
  saved : ∀ k, k < 12 → mem.read64 (addr (frameBase e + 8*k)) = e.state.readReg64 (savedReg k)
  value : HoldsU64 mem.read8 a.out v
  same : ∀ q, ¬stack e q → ¬Within a.out 8 q → mem.read8 q = m q

theorem publish {s : State} {n : Lantern.Reference.Memory}
    (ha : Admit e m a) (he : Entry m a) (hm : FrameMemory e n s.mem) (saved : SavedWords e s 12)
    (same : ∀ q, ¬stack e q → ¬Within a.out 8 q → s.mem.read8 q = m q)
    (v : Nat) (hv : v < 2^64) : Buffer e m a v (s.mem.write64 (addr a.out) (addr v)) := by
  have code : e.prog.CodeLoaded (s.mem.write64 (addr a.out) (addr v)) := by
    apply BaseReward.codeLoaded_of_mem_eq hm.loaded _
      (fun p => perm_write64 ..) (fun p => isLazyFree_write64_false _ _ _ _)
    intro i hi
    apply read8_write64_outside _ _ he.outFit
    intro hq
    apply ha.entry.dataApart _ hq
    obtain ⟨_,hg⟩ := ha.matching.words
    rw [show e.prog.base = e.base by rw [hg];rfl]
    have fit : Fits e.base.toNat e.textBytes := ha.entry.placed
    rw [← ha.codeSize] at hi
    have h := within_addr fit hi
    unfold addr at h
    rw [BitVec.ofNat_add,BitVec.ofNat_toNat] at h
    exact h
  refine ⟨⟨fun _ _ => rfl,fun p h => readPerm64 _ _ _ _ (hm.readPerm p h),
    fun p h => by rw [writePerm64];exact hm.writePerm p h,code,
    fun p => (perm_write64 ..).trans (hm.perm p),
    fun p h => isLazyFree_write64_false _ _ _ _ (hm.lazy p h)⟩,?_,⟨hv,?_⟩,?_⟩
  · intro k hk
    refine Eq.trans ?_ (saved k hk)
    apply readWordAgree
    intro j hj
    apply read8_write64_outside _ _ he.outFit
    exact (ha.entry.stackApart _ (slotInside ha (k := 8*k) (by omega) _
      (within_addr (slotFits ha (k := 8*k) (by omega)) hj))).2.2
  · exact (readLE_write64 _ _ (addr v) he.outFit).trans (Nat.mod_eq_of_lt hv)
  · intro q ns no
    rw [read8_write64_outside _ _ he.outFit _ q no,same q ns no]

theorem Buffer.store {mem : Arm64.Memory} (b : Buffer e m a 0 mem)
    (ha : Admit e m a) (he : Entry m a) {i : Nat} (lo : 96 ≤ i) (hi : i + 8 ≤ 128) (v : BitVec 64) :
    Buffer e m a 0 (mem.write64 (addr (frameBase e+i)) v) := by
  let s : State := e.state.setMem mem
  have h := FrameMemory.store (s := s) ha b.frame hi v
  have same (q) (n : ¬stack e q) := h.preserved q n
  refine ⟨⟨fun _ _ => rfl,h.readPerm,h.writePerm,h.loaded,h.perm,h.lazy⟩,?_,⟨by decide,?_⟩,?_⟩
  · intro k hk
    rw [readBeforeWrite _ _ (slotFits ha hi) (slotFits ha (k := 8*k) (by omega))
      (by unfold Apart;omega),b.saved _ hk]
  · apply Eq.trans _ b.value.2
    apply readLE_eq_of_within
    intro j hj
    apply same
    exact fun hq => (ha.entry.stackApart _ hq).2.2 (within_addr he.outFit hj)
  · exact fun q ns no => (same q ns).trans (b.same q ns no)

theorem Buffer.read {mem : Arm64.Memory} (b : Buffer e m a 0 mem)
    (ha : Admit e m a) {p n : Nat} (fit : Fits p n)
    (apart : Apart a.out 8 p n) (rd : ∀ q, Within p n q → readable m a q)
    (i : Nat) (ok : i+8 ≤ n) :
    mem.canRead (addr p + addr i) 8 = true ∧
      mem.read64 (addr p + addr i) = addr (u64At m (p+i)) := by
  rw [← BitVec.ofNat_add]
  have span (j : Nat) (hj : j < 8) : Within p n (addr (p+i+j)) := by
    rw [Nat.add_assoc];exact within_addr fit (by omega)
  constructor
  · apply canRead8_of_canRead1
    intro j hj
    rw [← BitVec.ofNat_add]
    exact b.frame.readPerm _ (ha.entry.readPerm _ (rd _ (span j hj)))
  · apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl),BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetBlobParameters.u64At_lt m _)]
    apply readLE_eq_of_within
    intro j hj
    have hw := span j hj
    apply b.same _ (fun hs => (ha.entry.stackApart _ hs).2.1 (rd _ hw))
    unfold Within at *
    unfold Apart at apart
    omega

end Lantern.Proofs.ARM64.SidecarFulu
