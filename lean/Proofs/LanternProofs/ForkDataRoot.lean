import LanternReference.ForkDataRoot
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.GetSeed
import LanternReference.ComputeForkVersion

namespace Lantern.Reference.ForkDataRoot
open Lantern.Contract Lantern.Models
set_option maxHeartbeats 600000
variable {m b f : Memory} {a : Args} {i k n p : Nat}

def Inside (a : Args) (p n : Nat) :=
  (a.version ≤ p ∧ p+n ≤ a.version+4) ∨ (a.genesis ≤ p ∧ p+n ≤ a.genesis+32) ∨
  (a.work ≤ p ∧ p+n ≤ a.work+8)

def Mutable (a : Args) (p n : Nat) :=
  a.work+32 ≤ p ∧ p+n ≤ a.work+104

theorem Inside.fits (h : Inside a p n) (he : Entry m a) : Fits p n := by
  have := he.header
  have v := he.versionFit
  have g := he.genesisFit
  have w := he.workFit
  unfold Inside at h
  unfold Fits at *
  omega

theorem Inside.rd (h : Inside a p n) (he : Entry m a) (q : Address) (hq : Within p n q) :
    Readable a q := by
  have := he.header
  unfold Inside at h
  unfold Readable
  unfold Within at *
  omega

theorem Mutable.fits (h : Mutable a p n) (he : Entry m a) (space : required ≤ a.capacity) :
    Fits p n := by
  have := he.workFit
  unfold Fits at *
  unfold Mutable at h
  unfold required at space
  omega

theorem Mutable.wr (h : Mutable a p n) (space : required ≤ a.capacity) (q : Address)
    (hq : Within p n q) : Writable a q := by
  unfold Mutable at h
  unfold required at space
  left
  unfold Within at *
  omega

theorem tailRead (space : required ≤ a.capacity) (q : Address)
    (hq : SrHash.spec.readable b (pair a) q) : Readable a q := by
  change Sha256At.readable b (pair a) q at hq
  simp only [Sha256At.readable, Sha256At.byteListSize, pair, Within] at hq
  unfold required at space
  right; right
  unfold Within
  omega

theorem tailWrite (space : required ≤ a.capacity) (q : Address)
    (hq : SrHash.spec.writable b (pair a) q) : Writable a q := by
  change Sha256At.writable b (pair a) q at hq
  simp only [Sha256At.writable, pair, Within] at hq
  unfold required at space
  unfold Writable Within
  omega

def payload (m : Memory) (a : Args) (i : Nat) : UInt8 :=
  if i < 4 then byteAt m (a.version+i)
  else if i < 32 then 0 else byteAt m (a.genesis+(i-32))

structure Prefix (m : Memory) (a : Args) (i : Nat) (b : Memory) : Prop where
  bytes : ∀ j < i, byteAt b (a.work+32+j) = payload m a j
  frame : ∀ q, ¬Within (a.work+32) i q → b q = m q

theorem start (m : Memory) (a : Args) : Prefix m a 0 m :=
  ⟨fun _ h => False.elim (by omega), fun _ _ => rfl⟩

theorem Prefix.input (h : Prefix m a i b) (he : Entry m a) (space : required ≤ a.capacity)
    (hi : i ≤ 64) (inside : Inside a p n) : readLE b p n = readLE m p n := by
  have fit := inside.fits he
  have v := he.workVersion
  have g := he.workGenesis
  unfold required at space
  unfold Fits at fit
  unfold Inside at inside
  unfold Apart at *
  apply GetMaxPayloadGasLimit.readLE_congr
  intro j hj
  apply h.frame
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

structure Wrote (b f : Memory) (p n v : Nat) : Prop where
  value : readLE f p n = v
  frame : ∀ q, ¬Within p n q → f q = b q

def Correct (m : Memory) (a : Args) (i n v : Nat) : Prop :=
  ∀ j < n, UInt8.ofNat (v >>> (8*j)) = payload m a (i+j)

theorem first (m : Memory) (a : Args) : Correct m a 0 8 (u32At m a.version) := by
  intro j hj
  rw [Nat.zero_add]
  unfold payload u32At
  split
  · exact GetSeed.byteAt_eq_readLE_shift _ _ _ _ (by omega)
  · have hlt : readLE m a.version 4 < 2^32 := by
      exact ComputeForkVersion.readLE_lt _ _ 4
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega))), ite_eq_left (by omega)]
    rfl

theorem zeros (lo : 4 ≤ i) (hi : i+8 ≤ 32) : Correct m a i 8 0 := by
  intro j hj
  simp [payload, show ¬i+j < 4 by omega, show i+j < 32 by omega]

theorem genesisWord (lo : 32 ≤ i) (h : p = a.genesis+(i-32)) :
    Correct m a i n (readLE m p n) := by
  intro j hj
  rw [GetSeed.byteAt_eq_readLE_shift _ _ _ _ hj, payload, ite_eq_right (by omega),
    ite_eq_right (by omega), show p+j = a.genesis+(i+j-32) by omega]

theorem Prefix.next {v : Nat} (h : Prefix m a i b) (he : Entry m a) (space : required ≤ a.capacity)
    (hi : i+n ≤ 64) (loc : p = a.work+32+i) (w : Wrote b f p n v) (ok : Correct m a i n v) :
    Prefix m a (i+n) f := by
  have fit := he.workFit
  unfold required at space
  unfold Fits at fit
  constructor
  · intro j hj
    by_cases prev : j < i
    · rw [← h.bytes j prev]
      exact congrArg UInt8.ofBitVec (w.frame _ (by
        unfold Within
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega))
    · have eq := ok (j-i) (by omega)
      rw [← w.value, GetSeed.byteAt_eq_readLE_shift _ _ _ _ (by omega),
        show p+(j-i) = a.work+32+j by omega, Nat.add_sub_cancel' (by omega : i ≤ j)] at eq
      exact eq
  · intro q hq
    unfold Within at hq
    exact (w.frame q (by unfold Within;omega)).trans (h.frame q (by unfold Within;omega))

theorem Prefix.finish (h : Prefix m a 64 b) (he : Entry m a) (space : required ≤ a.capacity)
    (w : Wrote b f (a.work+96) 8 64) : Staged m f a := by
  have fit := he.workFit
  unfold required at space
  unfold Fits at fit
  have eq (j : Nat) (hj : j < 64) : byteAt f (a.work+32+j) = payload m a j := by
    rw [← h.bytes j hj]
    exact congrArg UInt8.ofBitVec (w.frame _ (by
      unfold Within
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega))
  refine ⟨?_, ?_, ?_, w.value, ?_⟩
  · intro j hj
    rw [eq j (by omega), payload, ite_eq_left hj]
  · intro j lo hi
    rw [eq j (by omega), payload, ite_eq_right (by omega), ite_eq_left hi]
  · intro j hj
    rw [show a.work+64+j = a.work+32+(32+j) by omega, eq _ (by omega), payload,
      ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  · intro q hq
    unfold Within at hq
    exact (w.frame q (by unfold Within;omega)).trans (h.frame q (by unfold Within;omega))

end Lantern.Reference.ForkDataRoot
