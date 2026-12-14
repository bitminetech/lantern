import LanternProofs.ARM64.lantern_zero_deltas.Observe

namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

def EventSafe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) (ev : Event) : Prop :=
  (e.state.sp - ev.low).toNat ≤ 32 ∧ (ev.target = none ∨ ev.target = some c) ∧
  ∀ da ∈ ev.accesses, ∀ p ∈ da.addresses,
    stack e p ∨ if da.write then writable m a p else readable m a p

abbrev TraceSafe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) (vs : List Event) :=
  ∀ ev ∈ vs, EventSafe e m a c ev

theorem stackDistanceFrame (e : Env) : (e.state.sp - frame e).toNat = 32 := by
  have h : e.state.sp - frame e = 32#64 := by unfold frame; bv_omega
  rw [h]
  rfl

theorem safeFrameAccess (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : Admitted e m a) (w : Bool) (off : Nat) (ho : off + 8 ≤ 32)
    (p : Lantern.Reference.Address) (hp : p ∈ (DataAccess.mk w (frame e + addr off) 8).addresses) :
    stack e p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have hi : i < 8 := List.mem_range.mp hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact frameByte e m a ha (off + i) (by omega)

theorem safeLenAccess (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : Admitted e m a) (p : Lantern.Reference.Address)
    (hp : p ∈ (DataAccess.mk true (savedLength e) 8).addresses) :
    stack e p :=
  safeFrameAccess e m a ha true 16 (by decide) p hp

theorem wordByte (base off size : Nat) (hf : Fits base size) (ho : off + 8 ≤ size)
    (w : Bool) (p : Lantern.Reference.Address) (hp : p ∈ (DataAccess.mk w (addr (base + off)) 8).addresses) :
    Within (base + off) 8 p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have hi : i < 8 := List.mem_range.mp hi
  have hh : Fits (base + off) 8 := by unfold Fits at *; omega
  exact addr_within_sub (off := 0) hh (by decide) hi

theorem traceAppend {e : Env} {m : Lantern.Reference.Memory} {a : Args} {c : BitVec 64}
    {xs ys : List Event} (hx : TraceSafe e m a c xs) (hy : TraceSafe e m a c ys) :
    TraceSafe e m a c (xs ++ ys) := by
  intro ev he
  exact (List.mem_append.mp he).elim (hx ev) (hy ev)

theorem safeEmpty (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) (i : Nat) :
    EventSafe e m a c (EventAt e i (frame e)) :=
  ⟨by rw [stackDistanceFrame], Or.inl rfl, fun _ hd => (List.not_mem_nil hd).elim⟩

theorem safePair (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    (ha : Admitted e m a) (w : Bool) (i : Nat) (ls : BitVec 64)
    (hs : (e.state.sp - ls).toNat ≤ 32) :
    EventSafe e m a c (EventAt e i ls [⟨w, frame e, 8⟩, ⟨w, frame e + 8#64, 8⟩]) := by
  refine ⟨hs, Or.inl rfl, ?_⟩
  intro da hd p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · left
    apply safeFrameAccess e m a ha w 0 (by decide) p
    simpa only [show addr 0 = 0#64 from rfl, BitVec.add_zero] using hp
  · exact Or.inl (safeFrameAccess e m a ha w 8 (by decide) p hp)

theorem traceCountSafe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    (he : Entry m a) (ha : Admitted e m a) : TraceSafe e m a c (canonicalCount e a) := by
  intro ev hev
  simp only [canonicalCount, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
  · exact safePair e m a c ha true 0 e.state.sp (by simp)
  · exact safeEmpty e m a c 1
  · refine ⟨by rw [stackDistanceFrame], Or.inl rfl, ?_⟩
    intro da hd p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst da
    exact Or.inr (Or.inl (wordByte a.countPtr 0 8 he.countFits (by decide) false p hp))
  · exact safeEmpty e m a c 3
  · exact safeEmpty e m a c 4
  · exact safeEmpty e m a c 5

theorem traceCapacitySafe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    (he : Entry m a) : TraceSafe e m a c (canonicalCapacity e a) := by
  intro ev hev
  simp only [canonicalCapacity, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl
  · exact safeEmpty e m a c 6
  · exact safeEmpty e m a c 7
  · refine ⟨by rw [stackDistanceFrame], Or.inl rfl, ?_⟩
    intro da hd p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst da
    exact Or.inr (Or.inr (wordByte a.list 0 a.extent he.listFits he.headerFits false p hp))
  · exact safeEmpty e m a c 9
  · exact safeEmpty e m a c 10

theorem traceCallSafe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    (he : Entry m a) (ha : Admitted e m a) (hc : sufficient m a) :
    TraceSafe e m a c (canonicalCall e a c) := by
  intro ev hev
  simp only [canonicalCall, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
  · exact safeEmpty e m a c 11
  · refine ⟨by rw [stackDistanceFrame], Or.inl rfl, ?_⟩
    intro da hd p hp
    change da ∈ [DataAccess.mk true (addr (a.list + 8)) 8, DataAccess.mk true (addr (a.list + 16)) 8] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    have hx := hc
    unfold sufficient required at hx
    rcases hd with rfl | rfl
    · exact Or.inr (writeFits m a hc 8 (by decide) (wordByte a.list 8 a.extent he.listFits (by omega) true p hp))
    · exact Or.inr (writeFits m a hc 16 (by decide) (wordByte a.list 16 a.extent he.listFits (by omega) true p hp))
  · refine ⟨by rw [stackDistanceFrame], Or.inl rfl, ?_⟩
    intro da hd p hp
    change da ∈ [DataAccess.mk true (savedLength e) 8] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst da
    exact Or.inl (safeLenAccess e m a ha p hp)
  · exact safeEmpty e m a c 14
  · exact safeEmpty e m a c 15
  · exact ⟨by rw [stackDistanceFrame], Or.inr rfl, fun _ hd => (List.not_mem_nil hd).elim⟩

theorem traceReturnSafe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    (ha : Admitted e m a) : TraceSafe e m a c (canonicalReturn e) := by
  intro ev hev
  simp only [canonicalReturn, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl
  · exact safePair e m a c ha false 21 (frame e) (by rw [stackDistanceFrame])
  · exact ⟨by simp, Or.inl rfl, fun _ hd => (List.not_mem_nil hd).elim⟩

theorem traceLeafSafe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    (he : Entry m a) (ha : Admitted e m a) (hn : count m a ≤ validatorLimit)
    (hc : sufficient m a) : TraceSafe e m a c (leafEvents e m a c) := by
  have h := Lantern.ARM64.lantern_zero.expectedEvents_shape (leafEnv e m a c) (staged e m a) (leafArgs e a)
    (leafEntry e m a ha he hc hn)
  intro ev hev
  obtain ⟨hsp, ht, hx⟩ := h.2 ev hev
  have hlow : ev.low = frame e := hsp
  refine ⟨by rw [hlow, stackDistanceFrame], Or.inl ht, ?_⟩
  intro da hd p hp
  cases hwrite : da.write
  · left
    apply stageStack e m a ha
    simpa only [hwrite, Bool.false_eq_true, ite_false, Zero.readable, leafArgs] using hx da hd p hp
  · right
    simp [hwrite]
    exact payloadSubset m a hc ((leafWritable e m a ha he hc hn p).mp
      (by simpa [hwrite] using hx da hd p hp))

theorem canonicalTraceSafe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64)
    (he : Entry m a) (ha : Admitted e m a) : TraceSafe e m a c (canonicalTrace e m a c) := by
  unfold canonicalTrace
  apply traceAppend (traceCountSafe e m a c he ha)
  split
  · apply traceAppend _ (traceReturnSafe e m a c ha)
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · exact safeEmpty e m a c 18
    · exact safeEmpty e m a c 19
  · rename_i hn
    apply traceAppend (traceCapacitySafe e m a c he)
    split
    · intro ev hev
      rcases List.mem_cons.mp hev with rfl | ht
      · exact safeEmpty e m a c 20
      · exact traceReturnSafe e m a c ha _ ht
    · rename_i hc
      have hs : sufficient m a := Nat.le_of_not_lt hc
      apply traceAppend (traceCallSafe e m a c he ha hs)
      apply traceAppend (traceLeafSafe e m a c he ha (Nat.le_of_not_lt hn) hs)
      intro ev hev
      rcases List.mem_cons.mp hev with rfl | ht
      · exact safeEmpty e m a c 17
      · exact traceReturnSafe e m a c ha _ ht

end Lantern.Proofs.ARM64.lantern_zero_deltas
