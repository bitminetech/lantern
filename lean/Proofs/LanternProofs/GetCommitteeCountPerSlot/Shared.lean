import LanternProofs.GetCommitteeCountPerSlot.Selection

namespace Lantern.Reference.GetCommitteeCountPerSlot

attribute [local irreducible] seed count required total
set_option maxHeartbeats 3000000

structure Shared (m b : Memory) (a : Args) : Prop where
  state : SameBytes m b a.state a.extent
  epoch : SameBytes m b a.epoch 8
  cache : ∀ p, Within a.cache a.cacheBytes p → b p = m p

variable {m b f g : Memory} {a : Args} {q i : Nat}

theorem shared (he : Entry m a) (h : ∀ x, Readable a x → m x = b x) : Shared m b a := by
  have inside {p n : Nat} (fit : Fits p n) {j} (lt : j < n) : Within p n (addr (p+j)) := by
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]
    omega
  exact ⟨fun _ hj => (h _ (.inl (inside he.stateFit hj))).symm,
    fun _ hj => (h _ (.inr (.inl (inside he.epochFit hj)))).symm,
    fun _ hp => (h _ (.inr (.inr (.inr hp)))).symm⟩

theorem Shared.epochWord (h : Shared m b a) : u64At b a.epoch = u64At m a.epoch :=
  sameRead h.epoch

theorem Shared.seedEq (h : Shared m b a) (he : Entry m a) : seed b a = seed m a := by
  unfold seed
  rw [mixAgreement he h.state,h.epochWord]

theorem Shared.keyEq (h : Shared m b a) (he : Entry m a) : lookupKey b a = lookupKey m a := by
  have room := keyRoom he
  unfold lookupKey
  rw [h.epochWord,sameWord h.state (x := a.state+48) (by omega) (by omega)]

theorem Shared.argsEq (h : Shared m b a) (he : Entry m a) : keyArgs b a q = keyArgs m a q := by
  unfold keyArgs;rw [h.keyEq he]

theorem Shared.table (h : Shared m b a) (c : Cache m a) : SameBytes m b a.cache a.cacheBytes := by
  intro j hj
  apply h.cache
  have fit := c.extent
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]
  omega

theorem Shared.countEq (h : Shared m b a) (c : Cache m a) (lt : i < 4) :
    u64At b (row a i+16) = u64At m (row a i+16) := by
  have hi := c.reaches lt
  have lo : a.cache+24 ≤ row a i := Nat.le_add_right ..
  exact sameWord (h.table c) (by omega) (by omega)

theorem Shared.digest (h : Shared m b a) (he : Entry m a)
    (x : Query m f a q) (y : Query b g a q) : SameBytes f g (q+24) 32 := by
  obtain ⟨k,ok,hx⟩ := x.digest
  obtain ⟨j,ok',hy⟩ := y.digest
  rw [h.seedEq he,ok] at ok'
  cases ok'
  intro i hi
  let idx : Fin (ByteArray.mk k.toArray).size := ⟨i,by simpa [ByteArray.size] using hi⟩
  have eq := (hy idx).trans (hx idx).symm
  exact congrArg UInt8.toBitVec eq

theorem Shared.root (h : Shared m b a) (he : Entry m a)
    (x : Query m f a q) (y : Query b g a q) (lt : i < 8) :
    u64At g (q+56+8*i) = u64At f (q+56+8*i) := by
  rw [x.roots _ lt,y.roots _ lt,h.keyEq he]
  exact rootAgreement (q := 0) he h.state lt

theorem Shared.hit (h : Shared m b a) (he : Entry m a) (c : Cache m a)
    (t : SameBytes m f a.cache a.cacheBytes) (u : SameBytes b g a.cache a.cacheBytes)
    (x : Query m f a q) (y : Query b g a q) (lt : i < (probe a q).count) :
    CommitteeFind.hit f (probe a q) i ↔ CommitteeFind.hit g (probe a q) i := by
  have hi := c.reaches lt
  have lo : a.cache+24 ≤ row a i := Nat.le_add_right ..
  have tab (d : Nat) (hd : d ≤ 112) :
      u64At g (row a i+d) = u64At f (row a i+d) := by
    rw [sameWord u (by omega) (by omega),sameWord t (by omega) (by omega),
      sameWord (h.table c) (by omega) (by omega)]
  have start : u64At g (row a i) = u64At f (row a i) := tab 0 (by decide)
  have dom := h.digest he x y
  have word (d : Nat) (hd : 24 ≤ d ∧ d ≤ 48) :
      u64At g (q+d) = u64At f (q+d) := sameWord dom (by omega) (by omega)
  have w0 : u64At g (q+56) = u64At f (q+56) := by
    rw [show q+56 = q+56+8*0 by omega];exact h.root he x y (by decide)
  have w1 : u64At g (q+64) = u64At f (q+64) := by
    rw [show q+64 = q+56+8*1 by omega];exact h.root he x y (by decide)
  have w2 : u64At g (q+72) = u64At f (q+72) := by
    rw [show q+72 = q+56+8*2 by omega];exact h.root he x y (by decide)
  have w3 : u64At g (q+80) = u64At f (q+80) := by
    rw [show q+80 = q+56+8*3 by omega];exact h.root he x y (by decide)
  have w4 : u64At g (q+88) = u64At f (q+88) := by
    rw [show q+88 = q+56+8*4 by omega];exact h.root he x y (by decide)
  have w5 : u64At g (q+96) = u64At f (q+96) := by
    rw [show q+96 = q+56+8*5 by omega];exact h.root he x y (by decide)
  have w6 : u64At g (q+104) = u64At f (q+104) := by
    rw [show q+104 = q+56+8*6 by omega];exact h.root he x y (by decide)
  have w7 : u64At g (q+112) = u64At f (q+112) := by
    rw [show q+112 = q+56+8*7 by omega];exact h.root he x y (by decide)
  unfold CommitteeFind.hit
  rw [show CommitteeFind.atIndex (probe a q) i = row a i from rfl,show (probe a q).query = q from rfl]
  rw [x.valid,y.valid,x.epoch,y.epoch,h.epochWord,start,
    tab 8 (by decide),
    tab 24 (by decide),
    tab 32 (by decide),
    tab 40 (by decide),
    tab 48 (by decide),
    tab 56 (by decide),
    tab 64 (by decide),
    tab 72 (by decide),
    tab 80 (by decide),
    tab 88 (by decide),
    tab 96 (by decide),
    tab 104 (by decide),
    tab 112 (by decide),
    word 24 (by decide),word 32 (by decide),word 40 (by decide),word 48 (by decide),
    w0,w1,w2,w3,w4,w5,w6,w7]

theorem resultOfHits {r : CommitteeFind.Args}
    (agree : ∀ i, i < r.count → (CommitteeFind.hit f r i ↔ CommitteeFind.hit g r i)) :
    CommitteeFind.ref f r = CommitteeFind.ref g r := by
  suffices ∀ n j, j+n ≤ r.count →
      CommitteeFind.search f r j n = CommitteeFind.search g r j n from this r.count 0 (by omega)
  intro n
  induction n with
  | zero => intro j _;exact (CommitteeFind.empty f r j).trans (CommitteeFind.empty g r j).symm
  | succ n ih =>
    intro j le
    rw [CommitteeFind.more f,CommitteeFind.more g]
    by_cases hit : CommitteeFind.hit f r j
    · rw [ite_eq_left hit,ite_eq_left ((agree j (by omega)).mp hit)]
    · rw [ite_eq_right hit,ite_eq_right (mt (agree j (by omega)).mpr hit)]
      exact ih _ (by omega)

end Lantern.Reference.GetCommitteeCountPerSlot
