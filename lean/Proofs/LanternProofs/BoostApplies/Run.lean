import LanternProofs.BoostApplies.Backend

namespace Lantern.Reference.BoostApplies
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {ns : List Nat}

variable {S : Type} {isa : Isa}

def blocksPath (m : Memory) (a : Args) (isa : Isa) : Nat → Nat → List Tick
  | 0, _ => ticksBtest isa ++ ticksAllow a isa
  | n+1, i =>
    let more := ticksNextB isa ++ blocksPath m a isa n (i+1)
    ticksBtest isa ++ (ticksParentTest isa ++
      (if node a i = a.parent then more else
       ticksTimeTest a i isa ++ (if timely m (node a i) = 0 then more else
       ticksAuthorTest a i isa ++ (if proposer m (node a i) = proposer m a.parent then
       ticksSlotTest a i isa ++ (if slot m (node a i) = slot m a.parent then ticksDeny a isa else more)
       else more))))

def votersPath (m : Memory) (a : Args) (isa : Isa) : Nat → Nat → Nat → List Tick
  | 0, _, w =>
    ticksVtest isa ++ (ticksThresholdTest a isa ++ (if w < threshold m a then
      ticksWeak a isa ++ blocksPath m a isa a.nodes 0 else ticksAllow a isa))
  | n+1, i, w =>
    ticksVtest isa ++ (ticksSelect a i isa ++ (if flags m a i = 18 then ticksInvalid isa else
      ticksPresent isa ++ (if flags m a i = 22 then ticksAddWeight a i isa ++
        (if w + balance m a i < cap then ticksNextV isa ++ votersPath m a isa n (i+1) (w+balance m a i)
         else ticksOverflow isa)
      else ticksNextV isa ++ votersPath m a isa n (i+1) w)))

def path (m : Memory) (a : Args) (isa : Isa) :=
  ticksStart a isa ++ votersPath m a isa a.validators 0 (score m a)

theorem scanStep (m : Memory) (a : Args) (n i : Nat) :
    scan m a (n+1) i =
      if node a i = a.parent then scan m a n (i+1)
      else if timely m (node a i) = 0 then scan m a n (i+1)
      else if proposer m (node a i) = proposer m a.parent then
        if slot m (node a i) = slot m a.parent then .suppress else scan m a n (i+1)
      else scan m a n (i+1) := by
  rw [scan]
  by_cases p : node a i = a.parent
  · simp [early,p]
  by_cases t : timely m (node a i) = 0
  · simp [early,t,p]
  by_cases k : proposer m (node a i) = proposer m a.parent <;> simp [early,p,t,k]

def Completed (B : Backend S) (m : Memory) (a : Args) (s : S) (r : Answer) (l : List Tick) :=
  ∃ t, B.done r t ∧
    (∀ v, r.value = some v → v ≤ 1 ∧ HoldsU64 (B.mem t) a.out v) ∧
    (r.status ≠ 0 → ∀ x, Writable a x → B.mem t x = m x) ∧
    (∀ q, ¬Writable a q → B.mem t q = m q) ∧ B.segment s t l

variable {B : Backend S} {s : S} {w : Nat}

theorem Completed.prepend {u : S} {xs ys : List Tick} {ans : Answer}
    (c : Completed B m a u ans ys) (seg : B.segment s u xs) : Completed B m a s ans (xs++ys) := by
  obtain ⟨t,ht,out,rb,fr,run⟩ := c
  exact ⟨t,ht,out,rb,fr,B.chain seg run⟩

theorem Steps.runAllow (st : Steps m a isa B) (h : B.allow s) :
    Completed B m a s .applyBoost (ticksAllow a isa) := by
  obtain ⟨t,ht,seg,pub,fr⟩ := st.allow h
  refine ⟨t,ht,?_,fun bad => False.elim (bad rfl),fr,seg⟩
  intro v hv
  cases hv
  exact ⟨by decide,pub⟩

theorem Steps.runDeny (st : Steps m a isa B) (h : B.deny s) :
    Completed B m a s .suppress (ticksDeny a isa) := by
  obtain ⟨t,ht,seg,pub,fr⟩ := st.deny h
  refine ⟨t,ht,?_,fun bad => False.elim (bad rfl),fr,seg⟩
  intro v hv
  cases hv
  exact ⟨by decide,pub⟩

theorem Steps.runOverflow (st : Steps m a isa B) (h : B.overflow s) :
    Completed B m a s .overflow (ticksOverflow isa) := by
  obtain ⟨t,ht,seg,eq⟩ := st.overflow h
  exact ⟨t,ht,(fun v hv => by cases hv),fun _ q _ => congrFun eq q,fun q _ => congrFun eq q,seg⟩

theorem Steps.runInvalid (st : Steps m a isa B) (h : B.invalid s) :
    Completed B m a s .invalidIndex (ticksInvalid isa) := by
  obtain ⟨t,ht,seg,eq⟩ := st.invalid h
  exact ⟨t,ht,(fun v hv => by cases hv),fun _ q _ => congrFun eq q,fun q _ => congrFun eq q,seg⟩


theorem Steps.runBlocks (st : Steps m a isa B) (hi : i+n = a.nodes) (h : B.btest i n s) :
    Completed B m a s (scan m a n i) (blocksPath m a isa n i) := by
  induction n generalizing i s with
  | zero =>
    obtain ⟨t,ht,seg⟩ := st.btest hi h
    simp only [ite_true] at ht
    rw [scan,blocksPath]
    exact (st.runAllow ht).prepend seg
  | succ n ih =>
    have step {u} (hu : B.nextB i n u) :
        Completed B m a u (scan m a n (i+1)) (ticksNextB isa ++ blocksPath m a isa n (i+1)) := by
      obtain ⟨t,ht,x⟩ := st.nextB (by omega) hu
      exact (ih (by omega) ht).prepend x
    obtain ⟨t,ht,x⟩ := st.btest hi h
    simp only [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel] at ht
    rw [scanStep,blocksPath]
    apply Completed.prepend _ x
    obtain ⟨t,ht,x⟩ := st.parentTest (by omega) ht
    apply Completed.prepend _ x
    by_cases h0 : node a i = a.parent
    · simp only [ite_eq_left h0] at ht ⊢
      exact step ht
    simp only [ite_eq_right h0] at ht ⊢
    obtain ⟨t,ht,x⟩ := st.timeTest (by omega) ht
    apply Completed.prepend _ x
    by_cases h1 : timely m (node a i) = 0
    · simp only [ite_eq_left h1] at ht ⊢
      exact step ht
    simp only [ite_eq_right h1] at ht ⊢
    obtain ⟨t,ht,x⟩ := st.authorTest (by omega) ht
    apply Completed.prepend _ x
    by_cases h2 : ¬ proposer m (node a i) = proposer m a.parent
    · simp only [ite_eq_right h2] at ht ⊢
      exact step ht
    simp only [ite_eq_left (Classical.byContradiction h2)] at ht ⊢
    obtain ⟨t,ht,x⟩ := st.slotTest (by omega) ht
    apply Completed.prepend _ x
    by_cases h3 : slot m (node a i) = slot m a.parent
    · simp only [ite_eq_left h3] at ht ⊢
      exact st.runDeny ht
    simp only [ite_eq_right h3] at ht ⊢
    exact step ht

theorem Steps.runVoters (st : Steps m a isa B) (hi : i+n = a.validators) (hw : w < cap)
    (h : B.vtest i n w s) : Completed B m a s (weigh m a n i w) (votersPath m a isa n i w) := by
  induction n generalizing i w s with
  | zero =>
    obtain ⟨t,ht,x⟩ := st.vtest hi hw h
    simp only [ite_true] at ht
    obtain ⟨u,hu,y⟩ := st.thresholdTest hw ht
    rw [weigh,votersPath]
    apply Completed.prepend _ x
    apply Completed.prepend _ y
    by_cases weak : w < threshold m a
    · simp only [ite_eq_left weak] at hu ⊢
      obtain ⟨v,hv,z⟩ := st.weak hu
      exact (st.runBlocks (Nat.zero_add _) hv).prepend z
    · simp only [ite_eq_right weak] at hu ⊢
      exact st.runAllow hu
  | succ n ih =>
    have step {u v} (hv : v < cap) (hu : B.nextV i n v u) :
        Completed B m a u (weigh m a n (i+1) v) (ticksNextV isa ++ votersPath m a isa n (i+1) v) := by
      obtain ⟨t,ht,x⟩ := st.nextV (by omega) hv hu
      exact (ih (by omega) hv ht).prepend x
    obtain ⟨t,ht,x⟩ := st.vtest hi hw h
    simp only [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel] at ht
    rw [weigh_step m a n i w hw,votersPath]
    apply Completed.prepend _ x
    obtain ⟨u,hu,y⟩ := st.select (by omega) hw ht
    apply Completed.prepend _ y
    by_cases invalid : flags m a i = 18
    · simp only [ite_eq_left invalid] at hu ⊢
      exact st.runInvalid hu
    simp only [ite_eq_right invalid] at hu ⊢
    obtain ⟨v,hv,z⟩ := st.present (by omega) hw hu
    apply Completed.prepend _ z
    by_cases eligible : flags m a i = 22
    · simp only [ite_eq_left eligible] at hv ⊢
      obtain ⟨f,hf,p⟩ := st.addWeight (by omega) hw hv
      apply Completed.prepend _ p
      by_cases ok : w + balance m a i < cap
      · simp only [cap] at hf ok ⊢
        simp only [ite_eq_left ok] at hf ⊢
        exact step ok hf
      · simp only [cap] at hf ok ⊢
        simp only [ite_eq_right ok] at hf ⊢
        exact st.runOverflow hf
    · simp only [ite_eq_right eligible] at hv ⊢
      exact step hw hv

theorem Steps.run (st : Steps m a isa B) (hs : B.start s) :
    ∃ t, B.done (ref m a) t ∧ result m a (ref m a).status (B.mem t) ∧
      (∀ q, ¬Writable a q → B.mem t q = m q) ∧ B.segment s t (path m a isa) := by
  obtain ⟨u,hu,x⟩ := st.start hs
  obtain ⟨t,ht,out,rb,fr,seg⟩ := st.runVoters (Nat.zero_add _) (show score m a < cap from SeenSize.u64At_lt ..) hu
  exact ⟨t,ht,⟨rfl,out,rb⟩,fr,B.chain x seg⟩

end Lantern.Reference.BoostApplies
