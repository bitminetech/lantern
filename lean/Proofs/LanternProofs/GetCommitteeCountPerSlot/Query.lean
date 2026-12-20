import LanternProofs.GetCommitteeCountPerSlot.Agreement

namespace Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract Lantern.Models
attribute [local irreducible] count seed required keyMatches
set_option maxHeartbeats 1600000
variable {a : Args} {m b : Memory} {i q : Nat}

def probe (a : Args) (q : Nat) : CommitteeFind.Args :=
  ⟨a.preset, a.cache+24, q, q+128, 4, stride a⟩

structure Query (m b : Memory) (a : Args) (q : Nat) : Prop where
  valid : u64At b q = 1
  epoch : u64At b (q+8) = u64At m a.epoch
  ways : u64At b (q+16) = 4
  digest : ∃ key, seed m a = .ok key ∧ HoldsBytes b (q+24) ⟨key.toArray⟩
  roots : ∀ j, j < 8 → u64At b (q+56+8*j) = CommitteeKey.word m (lookupKey m a) j
  step : u64At b (q+120) = stride a

theorem sameRead {p n : Nat} (h : SameBytes m b p n) : readLE b p n = readLE m p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have head : byteAt b p = byteAt m p := congrArg UInt8.ofBitVec (h 0 (by omega))
    have tail : SameBytes m b (p+1) n := by
      intro j hj
      rw [Nat.add_assoc]
      exact h (1+j) (by omega)
    rw [readLE, readLE, head, ih tail]

theorem sameWord {p n x : Nat} (h : SameBytes m b p n)
    (lo : p ≤ x) (hi : x+8 ≤ p+n) : u64At b x = u64At m x := by
  apply sameRead
  intro j hj
  rw [show x+j = p+(x+j-p) by omega]
  exact h _ (by omega)

theorem transportDigest {src dst : Nat} {digest : EthLib.Base.Bytes32}
    (h : HoldsBytes b src ⟨digest.toArray⟩)
    (copied : ∀ j, j < 4 → u64At m (dst+8*j) = u64At b (src+8*j)) :
    HoldsBytes m dst ⟨digest.toArray⟩ := by
  intro j
  have hj : j.val < 32 := by simpa [ByteArray.size] using j.isLt
  have rem := Nat.mod_lt j.val (by decide : 0 < 8)
  have eq := congrArg (fun v : Nat => UInt8.ofNat (v >>> (8*(j.val%8))))
    (copied (j.val/8) (by omega))
  dsimp only [u64At] at eq
  rw [GetSeed.byteAt_eq_readLE_shift _ _ _ _ rem,
      GetSeed.byteAt_eq_readLE_shift _ _ _ _ rem,
      show dst+8*(j.val/8)+j.val%8 = dst+j.val by omega,
      show src+8*(j.val/8)+j.val%8 = src+j.val by omega] at eq
  exact eq.trans (h j)

theorem Cache.reaches (c : Cache m a) (lt : i < 4) :
    row a i + 152 ≤ a.cache + a.cacheBytes := by
  have step : 152 ≤ stride a := by unfold stride; omega
  have h := Nat.mul_le_mul_right (stride a) (show i+1 ≤ 4 from lt)
  rw [Nat.succ_mul] at h
  have room := c.room
  unfold row
  omega

theorem matchOfHit (c : Cache m a) (table : SameBytes m b a.cache a.cacheBytes)
    (query : Query m b a q) (lt : i < 4) (hit : CommitteeFind.hit b (probe a q) i) :
    keyMatches m a i := by
  have lo : a.cache ≤ row a i := by unfold row; omega
  have hi := c.reaches lt
  have keep : ∀ k, k ≤ 112 → u64At m (row a i+k) = u64At b (row a i+k) :=
    fun k h => (sameWord table (by omega) (by omega)).symm
  unfold CommitteeFind.hit at hit
  simp only [show CommitteeFind.atIndex (probe a q) i = row a i from rfl,
    show (probe a q).query = q from rfl] at hit
  obtain ⟨h0,h8,h24,h32,h40,h48,h56,h64,h72,h80,h88,h96,h104,h112⟩ := hit
  obtain ⟨key,hs,hd⟩ := query.digest
  unfold keyMatches
  refine ⟨(keep 0 (by decide)).trans (h0.trans query.valid),
    (keep 8 (by decide)).trans (h8.trans query.epoch), ⟨key,hs,transportDigest hd ?_⟩, ?_⟩
  · intro j hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl | rfl | rfl
    · exact (keep 24 (by decide)).trans h24
    · exact (keep 32 (by decide)).trans h32
    · exact (keep 40 (by decide)).trans h40
    · exact (keep 48 (by decide)).trans h48
  · intro j hj
    refine Eq.trans ?_ (query.roots j hj)
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (keep 56 (by decide)).trans h56
    · exact (keep 64 (by decide)).trans h64
    · exact (keep 72 (by decide)).trans h72
    · exact (keep 80 (by decide)).trans h80
    · exact (keep 88 (by decide)).trans h88
    · exact (keep 96 (by decide)).trans h96
    · exact (keep 104 (by decide)).trans h104
    · exact (keep 112 (by decide)).trans h112

theorem fromProbe (he : Entry m a) (present : a.cache ≠ 0)
    (table : SameBytes m b a.cache a.cacheBytes)
    (query : Query m b a q) (index : CommitteeFind.ref b (probe a q) = i)
    (ok : i ≠ CommitteeFind.missing) :
    i < 4 ∧ answer m a = countOf a.preset (u64At b (row a i+16)) := by
  have c := he.cache
  rw [ite_eq_right present] at c
  have good := foundIndex (f := probe a q) (m := b) rfl (index ▸ ok)
  rw [index] at good
  have h := c.reaches good.1
  have lo : a.cache ≤ row a i := by unfold row; omega
  rw [sameWord table (x := row a i+16) (by omega) (by omega)]
  exact ⟨good.1,cached he present good.1 (matchOfHit c table query good.1 good.2)⟩

end Lantern.Reference.GetCommitteeCountPerSlot
