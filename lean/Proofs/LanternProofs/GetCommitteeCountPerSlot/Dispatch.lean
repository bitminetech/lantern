import LanternProofs.GetCommitteeCountPerSlot.Scan

namespace Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract Lantern.Models
attribute [local irreducible] count seed required keyMatches
set_option maxHeartbeats 1200000

variable {a : Args} {m b f t : Memory} {q j status : Nat}

def Digest (m b : Memory) (a : Args) (q : Nat) :=
  ∃ key, seed m a = .ok key ∧ HoldsBytes b q ⟨key.toArray⟩

theorem digestOfSeed (he : Entry m a) (hs : SameBytes m b a.state a.extent)
    (ep : SameBytes m b a.epoch 8) (domain : u32At b (q+32) = 1)
    (post : GetSeed.result b (seedArgs a q) status f) :
    (status = 0 ∧ Digest m f a q) ∨
      (status = Status.INVALID_OVERFLOW ∧ seed m a = .error (.arith .overflow)) := by
  unfold GetSeed.result at post
  have eq := seedAgreement he hs ep domain
  have complete : (∃ key, seed m a = .ok key) ∨ seed m a = .error (.arith .overflow) := by
    rw [← eq]
    by_cases ok : u64At b (seedArgs a q).epoch +
        GetRandaoMix.epochsPerHistoricalVector (seedArgs a q).preset < 2^64
    · exact .inl ⟨_,GetSeed.ethLibSeed_eq_ok b _ ok⟩
    · exact .inr (GetSeed.ethLibSeed_eq_overflow b _ (Nat.le_of_not_lt ok))
  rw [eq] at post
  rcases complete with ⟨key,h⟩|h
  · rw [h] at post
    exact .inl ⟨post.1,key,h,post.2⟩
  · rw [h] at post
    exact .inr ⟨post.1,h⟩

theorem Digest.keep (d : Digest m b a q) (hs : SameBytes b f q 32) : Digest m f a q := by
  obtain ⟨key,hk,h⟩ := d
  refine ⟨key,hk,?_⟩
  intro i
  have lt : i.val < 32 := by simpa [ByteArray.size] using i.isLt
  exact (congrArg UInt8.ofBitVec (hs i.val lt)).trans (h i)

theorem rootAgreement (he : Entry m a) (hs : SameBytes m b a.state a.extent)
    (lt : j < 8) :
    CommitteeKey.word b (keyArgs m a q) j = CommitteeKey.word m (lookupKey m a) j := by
  have room := keyRoom he
  have nz : 0 < CommitteeKey.window a.preset := by cases a.preset <;> decide
  have smaller := Nat.mod_lt (CommitteeKey.target (lookupKey m a)) nz
  have same (p : Nat) (lo : a.state ≤ p) (hi : p+8 ≤ a.state+a.extent) :
      SeenSize.ethRead b p 8 = SeenSize.ethRead m p 8 := by
    rw [SeenSize.ethRead_eq,SeenSize.ethRead_eq]
    exact sameWord hs lo hi
  change CommitteeKey.word b (lookupKey m a) j = _
  unfold CommitteeKey.word
  split
  · split
    · apply same <;>
        simp only [CommitteeKey.root,CommitteeKey.offset,
          show (lookupKey m a).view = a.state from rfl,
          show (lookupKey m a).preset = a.preset from rfl] <;> omega
    · rfl
  · apply same <;> simp only [show (lookupKey m a).view = a.state from rfl] <;> omega

structure Key (m b : Memory) (a : Args) (q : Nat) : Prop where
  digest : Digest m b a q
  roots : ∀ j, j < 8 → u64At b (q+32+8*j) = CommitteeKey.word m (lookupKey m a) j

theorem keyComplete (he : Entry m a) (hs : SameBytes m b a.state a.extent)
    (d : Digest m b a q) (post : CommitteeKey.result b (keyArgs m a q) status f) :
    status = 0 ∧ Key m f a q := by
  refine ⟨post.1,d.keep post.2.2,?_⟩
  intro j hj
  rw [Nat.mul_comm 8 j]
  exact (post.2.1 j hj).2.trans (rootAgreement (q := q) he hs hj)

theorem queryComplete (key : Key m b a q)
    (valid : u64At f (q+96) = 1)
    (epoch : u64At f (q+104) = u64At m a.epoch)
    (ways : u64At f (q+112) = 4)
    (words : ∀ j, j < 12 → u64At f (q+120+8*j) = u64At b (q+8*j))
    (step : u64At f (q+216) = stride a) :
    Query m f a (q+96) := by
  obtain ⟨v,h,d⟩ := key.digest
  refine ⟨valid,epoch,ways,⟨v,h,transportDigest d ?_⟩,?_,step⟩
  · intro j lt
    exact words j (by omega)
  · intro j lt
    rw [← key.roots j lt,show q+96+56+8*j = q+120+8*(j+4) by omega,
      show q+32+8*j = q+8*(j+4) by omega]
    exact words (j+4) (by omega)

theorem found (he : Entry m a) (present : a.cache ≠ 0)
    (table : SameBytes m b a.cache a.cacheBytes)
    (after : SameBytes m f a.cache a.cacheBytes)
    (query : Query m b a q)
    (post : CommitteeFind.result b (probe a q) status f)
    (ok : u64At f (q+128) ≠ CommitteeFind.missing) :
    let i := u64At f (q+128)
    i < 4 ∧ 0 < row a i ∧ row a i+24 ≤ a.cache+a.cacheBytes ∧
      Completed m a (u64At f (row a i+16)) := by
  have c := he.cache
  rw [ite_eq_right present] at c
  let i := u64At f (q+128)
  have res := fromProbe he present table query post.2.2.symm ok
  have lt : i < 4 := res.1
  have hi := c.reaches lt
  have lo : a.cache+24 ≤ row a i := Nat.le_add_right ..
  have pos : 0 < row a i := by omega
  have room : row a i+24 ≤ a.cache+a.cacheBytes := by omega
  refine ⟨lt,pos,room,GetRandaoMix.u64At_lt _ _,?_⟩
  have read := sameWord (x := row a i+16) table (by omega) (by omega)
  have final := sameWord (x := row a i+16) after (by omega) (by omega)
  exact res.2.trans (congrArg _ (read.trans final.symm))

end Lantern.Reference.GetCommitteeCountPerSlot
