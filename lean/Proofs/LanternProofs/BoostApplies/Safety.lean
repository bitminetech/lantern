import LanternProofs.BoostApplies.Run

namespace Lantern.Reference.BoostApplies
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {ns : List Nat}

variable {S : Type} {isa : Isa}

def Bounded (a : Args) (xs : List Tick) (n : Nat) := Safe a xs ∧ xs.length ≤ n

theorem Bounded.join {xs ys : List Tick} (x : Bounded a xs i) (y : Bounded a ys j)
    (h : i+j ≤ n) : Bounded a (xs++ys) n :=
  ⟨safeAppend x.1 y.1, by rw [List.length_append];have := x.2;have := y.2;omega⟩


theorem Bounded.relax {xs : List Tick} (x : Bounded a xs i) (h : i ≤ n) : Bounded a xs n :=
  ⟨x.1,Nat.le_trans x.2 h⟩

theorem safeStart (he : Entry m a) : Bounded a (ticksStart a isa) 6 := by
  have g0 : Grant a false (a.scores+8) := he.scoreWord (Or.inr rfl)
  have g1 : Grant a false (a.store+280) := he.headerWord (by decide) (by decide)
  have g2 : Grant a false (a.store+288) := he.headerWord (by decide) (by decide)
  cases isa <;> simp [Bounded,Safe,ticksStart,g0,g1,g2]

theorem safeVtest : Bounded a (ticksVtest isa) 2 := by
  cases isa <;> simp [Bounded,Safe,ticksVtest]

theorem safeSelect (he : Entry m a) (hi : i < a.validators) : Bounded a (ticksSelect a i isa) 4 := by
  have g0 : Grant a false (member a i+24) := he.memberWord hi (Or.inr rfl)
  cases isa <;> simp [Bounded,Safe,ticksSelect,g0]

theorem safePresent : Bounded a (ticksPresent isa) 2 := by
  cases isa <;> simp [Bounded,Safe,ticksPresent]

theorem safeAddWeight (he : Entry m a) (hi : i < a.validators) : Bounded a (ticksAddWeight a i isa) 3 := by
  have g0 : Grant a false (member a i+16) := he.memberWord hi (Or.inl rfl)
  cases isa <;> simp [Bounded,Safe,ticksAddWeight,g0]

theorem safeNextV : Bounded a (ticksNextV isa) 3 := by
  cases isa <;> simp [Bounded,Safe,ticksNextV]

theorem safeThresholdTest (he : Entry m a) : Bounded a (ticksThresholdTest a isa) 3 := by
  have g0 : Grant a false (a.scores) := he.scoreWord (Or.inl rfl)
  cases isa <;> simp [Bounded,Safe,ticksThresholdTest,g0]

theorem safeWeak (he : Entry m a) : Bounded a (ticksWeak a isa) 5 := by
  have g0 : Grant a false (a.parent+64) := he.parentWord (Or.inl rfl)
  have g1 : Grant a false (a.parent+72) := he.parentWord (Or.inr (Or.inl rfl))
  have g2 : Grant a false (a.store+264) := he.headerWord (by decide) (by decide)
  have g3 : Grant a false (a.store+272) := he.headerWord (by decide) (by decide)
  cases isa <;> simp [Bounded,Safe,ticksWeak,g0,g1,g2,g3]

theorem safeBtest : Bounded a (ticksBtest isa) 2 := by
  cases isa <;> simp [Bounded,Safe,ticksBtest]

theorem safeParentTest : Bounded a (ticksParentTest isa) 2 := by
  cases isa <;> simp [Bounded,Safe,ticksParentTest]

theorem safeTimeTest (he : Entry m a) (hi : i < a.nodes) : Bounded a (ticksTimeTest a i isa) 3 := by
  have g0 : Grant a false (node a i+168) := he.nodeWord hi (Or.inr (Or.inr rfl))
  cases isa <;> simp [Bounded,Safe,ticksTimeTest,g0]

theorem safeAuthorTest (he : Entry m a) (hi : i < a.nodes) : Bounded a (ticksAuthorTest a i isa) 3 := by
  have g0 : Grant a false (node a i+72) := he.nodeWord hi (Or.inr (Or.inl rfl))
  cases isa <;> simp [Bounded,Safe,ticksAuthorTest,g0]

theorem safeSlotTest (he : Entry m a) (hi : i < a.nodes) : Bounded a (ticksSlotTest a i isa) 3 := by
  have g0 : Grant a false (node a i+64) := he.nodeWord hi (Or.inl rfl)
  cases isa <;> simp [Bounded,Safe,ticksSlotTest,g0]

theorem safeNextB : Bounded a (ticksNextB isa) 3 := by
  cases isa <;> simp [Bounded,Safe,ticksNextB]

theorem safeAllow (he : Entry m a) : Bounded a (ticksAllow a isa) 3 := by
  cases isa <;> simp [Bounded,Safe,ticksAllow,he.outWord]

theorem safeDeny (he : Entry m a) : Bounded a (ticksDeny a isa) 2 := by
  cases isa <;> simp [Bounded,Safe,ticksDeny,he.outWord]

theorem safeOverflow : Bounded a (ticksOverflow isa) 1 := by
  cases isa <;> simp [Bounded,Safe,ticksOverflow]

theorem safeInvalid : Bounded a (ticksInvalid isa) 1 := by
  cases isa <;> simp [Bounded,Safe,ticksInvalid]


theorem blocksSafe (he : Entry m a) (hi : i+n = a.nodes) :
    Bounded a (blocksPath m a isa n i) (5+18*n) := by
  induction n generalizing i with
  | zero =>
    rw [blocksPath]
    exact safeBtest.join (safeAllow he) (by decide)
  | succ n ih =>
    have lt : i < a.nodes := by omega
    have more := (safeNextB (isa:=isa)).join (ih (i:=i+1) (by omega)) (Nat.le_refl _)
    rw [blocksPath]
    refine safeBtest.join ?_ (show 2+(21+18*n) ≤ _ by omega)
    refine safeParentTest.join ?_ (show 2+(19+18*n) ≤ _ by omega)
    split
    · exact more.relax (by omega)
    refine (safeTimeTest he lt).join ?_ (show 3+(16+18*n) ≤ _ by omega)
    split
    · exact more.relax (by omega)
    refine (safeAuthorTest he lt).join ?_ (show 3+(13+18*n) ≤ _ by omega)
    split
    · refine (safeSlotTest he lt).join ?_ (show 3+(10+18*n) ≤ _ by omega)
      split
      · exact (safeDeny he).relax (by omega)
      · exact more.relax (by omega)
    · exact more.relax (by omega)

theorem votersSafe (he : Entry m a) (hi : i+n = a.validators) (w : Nat) :
    Bounded a (votersPath m a isa n i w) (16+18*a.nodes+16*n) := by
  induction n generalizing i w with
  | zero =>
    rw [votersPath]
    refine safeVtest.join ?_ (show 2+(14+18*a.nodes) ≤ _ by omega)
    refine (safeThresholdTest he).join ?_ (show 3+(11+18*a.nodes) ≤ _ by omega)
    split
    · exact (safeWeak he).join (blocksSafe he (Nat.zero_add _)) (by omega)
    · exact (safeAllow he).relax (by omega)
  | succ n ih =>
    have lt : i < a.validators := by omega
    have more (v : Nat) := (safeNextV (isa:=isa)).join (ih (i:=i+1) (by omega) v) (Nat.le_refl _)
    rw [votersPath]
    refine safeVtest.join ?_ (show 2+(30+18*a.nodes+16*n) ≤ _ by omega)
    refine (safeSelect he lt).join ?_ (show 4+(26+18*a.nodes+16*n) ≤ _ by omega)
    split
    · exact safeInvalid.relax (by omega)
    refine safePresent.join ?_ (show 2+(24+18*a.nodes+16*n) ≤ _ by omega)
    split
    · refine (safeAddWeight he lt).join ?_ (show 3+(21+18*a.nodes+16*n) ≤ _ by omega)
      split
      · exact (more _).relax (by omega)
      · exact safeOverflow.relax (by omega)
    · exact (more _).relax (by omega)

theorem pathSafe (isa : Isa) (he : Entry m a) :
    Safe a (path m a isa) ∧ (path m a isa).length + 1 ≤ budget a := by
  have bound := (safeStart (isa:=isa) he).join
    (votersSafe (isa:=isa) he (Nat.zero_add _) (score m a)) (Nat.le_refl _)
  exact ⟨bound.1,by have := bound.2;unfold path budget;omega⟩

def Same (m b : Memory) (a : Args) :=
  ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = b p

theorem Same.word (h : Same m b a) (g : Grant a false p) : u64At m p = u64At b p := by
  apply SaturatingSub.u64At_of_sameBytes
  intro k hk
  exact h _ (g.inside _ (byteIn g.fits hk)) (fun x => x)

theorem sameBlocks (he : Entry m a) (h : Same m b a) (hi : i+n = a.nodes) :
    blocksPath m a isa n i = blocksPath b a isa n i ∧ scan m a n i = scan b a n i := by
  induction n generalizing i with
  | zero => simp [blocksPath,scan]
  | succ n ih =>
    have lt : i < a.nodes := by omega
    obtain ⟨route,out⟩ := ih (i:=i+1) (by omega)
    simp only [blocksPath,scanStep,route,out,slot,proposer,timely,
      h.word (he.nodeWord lt (Or.inl rfl)),h.word (he.nodeWord lt (Or.inr (Or.inl rfl))),
      h.word (he.nodeWord lt (Or.inr (Or.inr rfl))),h.word (he.parentWord (Or.inl rfl)),
      h.word (he.parentWord (Or.inr (Or.inl rfl))),and_self] <;> constructor <;> rfl

theorem sameVoters (he : Entry m a) (h : Same m b a) (hi : i+n = a.validators)
    {w : Nat} (hw : w < cap) :
    votersPath m a isa n i w = votersPath b a isa n i w ∧ weigh m a n i w = weigh b a n i w := by
  induction n generalizing i w with
  | zero =>
    obtain ⟨route,out⟩ := sameBlocks (isa:=isa) he h (Nat.zero_add _)
    have th : threshold m a = threshold b a := h.word (he.scoreWord (Or.inl rfl))
    simp only [votersPath,weigh,th,route,out,and_self]
  | succ n ih =>
    have lt : i < a.validators := by omega
    have flagsEq : flags m a i = flags b a i :=
      congrArg (· &&& 22) (h.word (he.memberWord lt (Or.inr rfl)))
    have balEq : balance m a i = balance b a i := h.word (he.memberWord lt (Or.inl rfl))
    obtain ⟨route,out⟩ := ih (i:=i+1) (by omega) hw
    rw [votersPath,votersPath,weigh_step m a n i w hw,weigh_step b a n i w hw,flagsEq,balEq,route,out]
    by_cases ok : w + balance b a i < cap
    · obtain ⟨route',out'⟩ := ih (i:=i+1) (by omega) ok
      simp only [route',out',and_self]
    · unfold cap at *
      simp only [ite_eq_right ok,and_self]

theorem sameResult (isa : Isa) (he : Entry m a) (h : Same m b a) :
    path m a isa = path b a isa ∧ ref m a = ref b a := by
  have eq : score m a = score b a := h.word (he.scoreWord (Or.inr rfl))
  obtain ⟨route,out⟩ := sameVoters (isa:=isa) he h (Nat.zero_add _)
    (show score b a < cap from SeenSize.u64At_lt ..)
  exact ⟨by rw [path,path,eq,route],by rw [ref,ref,eq,out]⟩

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂


end Lantern.Reference.BoostApplies
