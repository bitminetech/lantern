import LanternProofs.StoreResizeChunk
import LanternProofs.StoreResizeSchedule
import LanternProofs.ARM64.StoreCopy.Pointers

namespace Lantern.Proofs.ARM64.StoreCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Proofs.StoreCopy
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}
private theorem canRead16_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 16, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 16 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 16 fun j hj => ?_, allNoLazyFree_of_canRead1 16 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

private theorem canWrite16_of_canWrite1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 16, m.canWrite (base + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite base 16 = true := by
  apply allPerm_of_forall 16
  intro j hj
  have hj1 := h j hj
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at hj1
  exact hj1

private theorem perm_write128 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 128) :
    (m.write128 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write128, perm_write64]

private theorem isLazyFree_write128_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 128)
    (h : m.isLazyFree p = false) :
    (m.write128 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write128]
  exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ h)

private theorem read8_write128_outside (m : Arm64.Memory) (base : Nat) (hFits : Fits base 16)
    (v : BitVec 128) (p : BitVec 64) (hOut : ¬Within base 16 p) :
    (m.write128 (addr base) v).read8 p = m.read8 p := by
  have hFits0 : Fits base 8 := by unfold Fits at hFits ⊢; omega
  have hFits8 : Fits (base + 8) 8 := by unfold Fits at hFits ⊢; omega
  have hOut0 : ¬Within base 8 p := fun h => hOut (by unfold Within at h ⊢; omega)
  have hOut8 : ¬Within (base + 8) 8 p := fun h => hOut (by unfold Within at h ⊢; omega)
  have hadd8 : addr base + 8#64 = addr (base + 8) := addr_add_nat base 8 (by unfold Fits at hFits; omega)
  unfold Arm64.Memory.write128
  rw [hadd8, read8_write64_outside _ _ hFits8 _ _ hOut8,
    read8_write64_outside _ _ hFits0 _ _ hOut0]

private theorem read64_extractLsb_byte (m : Arm64.Memory) (base : Nat) (hFits : Fits base 8)
    (j : Nat) (hj : j < 8) :
    (m.read64 (addr base)).extractLsb' (8 * j) 8 = m.read8 (addr (base + j)) := by
  have hAddr : ∀ k : Nat, k < 8 → addr base + BitVec.ofNat 64 k = addr (base + k) := fun k hk =>
    addr_add_nat base k (by unfold Fits at hFits; omega)
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  dsimp only [Arm64.Memory.read64]
  rw [BitVec.getLsbD_extractLsb']
  simp only [hb, decide_true, Bool.true_and]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, hAddr 0 (by omega),
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hAddr 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, hAddr 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hAddr 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hAddr 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, hAddr 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, hAddr 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, hAddr 7 (by omega)]
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_append]
  · simp [hb]
  · simp [show ¬(8 * 1 + b < 8) by omega, show 8 * 1 + b - 8 = b by omega, hb]
  · simp [show ¬(8 * 2 + b < 8) by omega, show ¬(8 * 2 + b - 8 < 8) by omega,
      show 8 * 2 + b - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 3 + b < 8) by omega, show ¬(8 * 3 + b - 8 < 8) by omega,
      show ¬(8 * 3 + b - 8 - 8 < 8) by omega, show 8 * 3 + b - 8 - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 4 + b < 8) by omega, show ¬(8 * 4 + b - 8 < 8) by omega,
      show ¬(8 * 4 + b - 8 - 8 < 8) by omega, show ¬(8 * 4 + b - 8 - 8 - 8 < 8) by omega,
      show 8 * 4 + b - 8 - 8 - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 5 + b < 8) by omega, show ¬(8 * 5 + b - 8 < 8) by omega,
      show ¬(8 * 5 + b - 8 - 8 < 8) by omega, show ¬(8 * 5 + b - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 5 + b - 8 - 8 - 8 - 8 < 8) by omega, show 8 * 5 + b - 8 - 8 - 8 - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 6 + b < 8) by omega, show ¬(8 * 6 + b - 8 < 8) by omega,
      show ¬(8 * 6 + b - 8 - 8 < 8) by omega, show ¬(8 * 6 + b - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 6 + b - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 6 + b - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show 8 * 6 + b - 8 - 8 - 8 - 8 - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 7 + b < 8) by omega, show ¬(8 * 7 + b - 8 < 8) by omega,
      show ¬(8 * 7 + b - 8 - 8 < 8) by omega, show ¬(8 * 7 + b - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 7 + b - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 7 + b - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 7 + b - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show 8 * 7 + b - 8 - 8 - 8 - 8 - 8 - 8 - 8 = b by omega, hb]

private theorem read128_lo_hi (m : Arm64.Memory) (base : Nat) (hFits : Fits base 16) :
    (m.read128 (addr base)).extractLsb' 0 64 = m.read64 (addr base) ∧
    (m.read128 (addr base)).extractLsb' 64 64 = m.read64 (addr (base + 8)) := by
  have hadd8 : addr base + 8#64 = addr (base + 8) := addr_add_nat base 8 (by unfold Fits at hFits; omega)
  dsimp only [Arm64.Memory.read128]
  rw [hadd8]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hb]
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hb, show ¬(64 + b < 64) by omega]

private theorem read8_write128_read128 (m m0 : Arm64.Memory) (dst src : Nat)
    (hFitD : Fits dst 16) (hFitS : Fits src 16) (j : Nat) (hj : j < 16) :
    (m.write128 (addr dst) (m0.read128 (addr src))).read8 (addr (dst + j)) =
      m0.read8 (addr (src + j)) := by
  have hFitsD0 : Fits dst 8 := by unfold Fits at hFitD ⊢; omega
  have hFitsD8 : Fits (dst + 8) 8 := by unfold Fits at hFitD ⊢; omega
  have hFitsS0 : Fits src 8 := by unfold Fits at hFitS ⊢; omega
  have hFitsS8 : Fits (src + 8) 8 := by unfold Fits at hFitS ⊢; omega
  have hadd8 : addr dst + 8#64 = addr (dst + 8) := addr_add_nat dst 8 (by unfold Fits at hFitD; omega)
  obtain ⟨hlo, hhi⟩ := read128_lo_hi m0 src hFitS
  unfold Arm64.Memory.write128
  rw [hadd8, hlo, hhi]
  by_cases hj8 : j < 8
  · have hOut : ¬Within (dst + 8) 8 (addr (dst + j)) := by
      unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hFitD; omega)]
      omega
    rw [read8_write64_outside _ _ hFitsD8 _ _ hOut,
      read8_write64_byte _ _ hFitsD0 _ j hj8,
      read64_extractLsb_byte _ _ hFitsS0 j hj8]
  · have hj' : j - 8 < 8 := by omega
    have hidxD : dst + j = (dst + 8) + (j - 8) := by omega
    have hidxS : src + j = (src + 8) + (j - 8) := by omega
    rw [hidxD, read8_write64_byte _ _ hFitsD8 _ (j - 8) hj',
      read64_extractLsb_byte _ _ hFitsS8 (j - 8) hj', ← hidxS]


theorem vector16 (ha : admitted e m a) (he : Entry m a) {q : Lantern.Proofs.StoreCopy.Region}
    (v : Valid a q) (hi : idx+n+16 ≤ q.len)
    {b c : Arm64.Memory} (h : Stable e c)
    (x : Moved b.read8 c.read8 (q.src+idx) (q.dst+idx) n) :
    let d := c.write128 (addr (q.dst+(idx+n))) (b.read128 (addr (q.src+(idx+n))))
    Stable e d ∧ Moved b.read8 d.read8 (q.src+idx) (q.dst+idx) (n+16) := by
  obtain ⟨fit,wr⟩ := v.destRange he hi
  have fr : Outside c.read8
      (c.write128 (addr (q.dst+(idx+n))) (b.read128 (addr (q.src+(idx+n))))).read8
      (q.dst+(idx+n)) 16 := read8_write128_outside c _ fit _
  exact ⟨⟨fun p im => (fr p (fun z => ha.2.dataApart p (wr p z) im)).trans (h.unchanged p im),
    fun p => (perm_write128 c _ p _).trans (h.perm p),
    fun p hz => isLazyFree_write128_false c _ p _ (h.lazy p hz)⟩,
    copiedMore he v hi x (read8_write128_read128 c b _ _ fit (v.source he hi).1) fr⟩

theorem read16 (ha : admitted e m a) (h : Ready e i s)
    (span : Fits p 16 ∧ ∀ q, Within p 16 q → Readable a q) :
    s.mem.canRead (addr p) 16 = true :=
  canRead16_of_canRead1 _ _ fun _ hj => h.stable.read
    (ha.2.readPerm _ (span.2 _ (ForkDataRoot.byteIn span.1 hj)))

theorem write16 (ha : admitted e m a) (h : Ready e i s)
    (span : Fits p 16 ∧ ∀ q, Within p 16 q → Writable a q) :
    s.mem.canWrite (addr p) 16 = true :=
  canWrite16_of_canWrite1 _ _ fun _ hj => h.stable.write
    (ha.2.writePerm _ (span.2 _ (ForkDataRoot.byteIn span.1 hj))).2

end Lantern.Proofs.ARM64.StoreCopy
