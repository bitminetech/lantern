import LanternProofs.AttestationScore.Run

namespace Lantern.Reference.AttestationScore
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

theorem safeStart (he : Entry m a) : Bounded a (ticksStart a isa) 5 := by
  have g0 : Grant a false (a.store+264) := he.headerWord (by decide) (by decide)
  have g1 : Grant a false (a.query) := he.queryWord (i:=0) (by simp)
  have g2 : Grant a false (node a a.target+64) := he.nodeWord he.live (by simp)
  cases isa <;> simp [Bounded,Safe,ticksStart,g0,g1,g2]

theorem safeInitRows (he : Entry m a) : Bounded a (ticksInitRows a isa) 4 := by
  have g0 : Grant a false (a.store+280) := he.headerWord (by decide) (by decide)
  have g1 : Grant a false (a.store+288) := he.headerWord (by decide) (by decide)
  cases isa <;> simp [Bounded,Safe,ticksInitRows,g0,g1]

theorem safeInitSum : Bounded a (ticksInitSum isa) 6 := by
  cases isa <;> simp [Bounded,Safe,ticksInitSum]

theorem safeVtest : Bounded a (ticksVtest isa) 2 := by
  cases isa <;> simp [Bounded,Safe,ticksVtest]

theorem safeSelect (he : Entry m a) (hi : i < a.validators) : Bounded a (ticksSelect a i isa) 4 := by
  have g0 : Grant a false (member a i+24) := he.memberWord (k:=24) hi (by simp)
  cases isa <;> simp [Bounded,Safe,ticksSelect,g0]

theorem safeLatestTest (he : Entry m a) (hi : i < a.validators) : Bounded a (ticksLatestTest a i isa) 3 := by
  have g0 : Grant a false (member a i+8) := he.memberWord (k:=8) hi (by simp)
  cases isa <;> simp [Bounded,Safe,ticksLatestTest,g0]

theorem safeModeTest (he : Entry m a) : Bounded a (ticksModeTest a isa) 5 := by
  have g0 : Grant a false (a.query+8) := he.queryWord (i:=8) (by simp)
  cases isa <;> simp [Bounded,Safe,ticksModeTest,g0]

theorem safeParentTest (he : Entry m a) (hj : j < a.nodes) : Bounded a (ticksParentTest a j isa) 3 := by
  have g0 : Grant a false (node a j+264) := he.nodeWord hj (by simp)
  cases isa <;> simp [Bounded,Safe,ticksParentTest,g0]

theorem safeParentStatus (he : Entry m a) {y : Nat} (hy : y < a.nodes) : Bounded a (ticksParentStatus a y isa) 5 := by
  have g0 : Grant a false (node a y+208) := he.nodeWord hy (by simp)
  cases isa <;> simp [Bounded,Safe,ticksParentStatus,g0]

theorem safeSlotTest (he : Entry m a) (hi : i < a.validators) (hj : j < a.nodes) : Bounded a (ticksSlotTest a i j isa) 4 := by
  have g0 : Grant a false (node a j+64) := he.nodeWord hj (by simp)
  have g1 : Grant a false (member a i) := he.memberWord (k:=0) hi (by simp)
  cases isa <;> simp [Bounded,Safe,ticksSlotTest,g0,g1]

theorem safeBitTest (he : Entry m a) (hi : i < a.validators) : Bounded a (ticksBitTest a i isa) 4 := by
  have g0 : Grant a false (member a i+24) := he.memberWord (k:=24) hi (by simp)
  cases isa <;> simp [Bounded,Safe,ticksBitTest,g0]

theorem safeFullTest (he : Entry m a) (hj : j < a.nodes) : Bounded a (ticksFullTest a j isa) 3 := by
  have g0 : Grant a false (node a j+208) := he.nodeWord hj (by simp)
  cases isa <;> simp [Bounded,Safe,ticksFullTest,g0]

theorem safeSetFull : Bounded a (ticksSetFull isa) 2 := by
  cases isa <;> simp [Bounded,Safe,ticksSetFull]

theorem safeSetEmpty : Bounded a (ticksSetEmpty isa) 2 := by
  cases isa <;> simp [Bounded,Safe,ticksSetEmpty]

theorem safeSetPending : Bounded a (ticksSetPending isa) 1 := by
  cases isa <;> simp [Bounded,Safe,ticksSetPending]

theorem safeWalkTest (he : Entry m a) (hj : j < a.nodes) : Bounded a (ticksWalkTest a j isa) 3 := by
  have g0 : Grant a false (node a j+64) := he.nodeWord hj (by simp)
  cases isa <;> simp [Bounded,Safe,ticksWalkTest,g0]

theorem safeStepUp (he : Entry m a) (hj : j < a.nodes) : Bounded a (ticksStepUp a j isa) 4 := by
  have g0 : Grant a false (node a j+256) := he.nodeWord hj (by simp)
  have g1 : Grant a false (node a j+80) := he.nodeWord hj (by simp)
  cases isa <;> simp [Bounded,Safe,ticksStepUp,g0,g1]

theorem safeFollow : Bounded a (ticksFollow isa) 3 := by
  cases isa <;> simp [Bounded,Safe,ticksFollow]

theorem safeSameRoot (he : Entry m a) : Bounded a (ticksSameRoot a isa) 4 := by
  have g0 : Grant a false (a.query) := he.queryWord (i:=0) (by simp)
  cases isa <;> simp [Bounded,Safe,ticksSameRoot,g0]

theorem safePendingTest (he : Entry m a) : Bounded a (ticksPendingTest a isa) 3 := by
  have g0 : Grant a false (a.query+8) := he.queryWord (i:=8) (by simp)
  cases isa <;> simp [Bounded,Safe,ticksPendingTest,g0]

theorem safeMatchStatus : Bounded a (ticksMatchStatus isa) 2 := by
  cases isa <;> simp [Bounded,Safe,ticksMatchStatus]

theorem safeAddWeight (he : Entry m a) (hi : i < a.validators) : Bounded a (ticksAddWeight a i isa) 3 := by
  have g0 : Grant a false (member a i+16) := he.memberWord (k:=16) hi (by simp)
  cases isa <;> simp [Bounded,Safe,ticksAddWeight,g0]

theorem safeCarry : Bounded a (ticksCarry isa) 1 := by
  cases isa <;> simp [Bounded,Safe,ticksCarry]

theorem safeNextV : Bounded a (ticksNextV isa) 3 := by
  cases isa <;> simp [Bounded,Safe,ticksNextV]

theorem safeFinalTest : Bounded a (ticksFinalTest isa) 2 := by
  cases isa <;> simp [Bounded,Safe,ticksFinalTest]

theorem safePublish (he : Entry m a) : Bounded a (ticksPublish a isa) 2 := by
  have g0 : Grant a true (a.out) := he.outWord
  cases isa <;> simp [Bounded,Safe,ticksPublish,g0]

theorem safeOverflow : Bounded a (ticksOverflow isa) 1 := by
  cases isa <;> simp [Bounded,Safe,ticksOverflow]

theorem safeUnknown : Bounded a (ticksUnknown isa) 1 := by
  cases isa <;> simp [Bounded,Safe,ticksUnknown]


theorem Bounded.pair {xs ys : List Tick} (x : Bounded a xs i) (y : Bounded a ys j) :
    Bounded a (xs++ys) (i+j) := x.join y (Nat.le_refl _)

theorem walkSafe (he : Entry m a) (hj : j < a.nodes) (hk : j < k) :
    Bounded a (walkPath m a isa k j) (2 + 10*k) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [walkPath]
    have x := safeWalkTest (isa:=isa) he hj
    split
    · have y := x.pair ((safeSameRoot (isa:=isa)) he)
      split
      · have z := y.pair ((safePendingTest (isa:=isa)) he)
        split
        · simp only [List.append_nil,← List.append_assoc]
          exact z.relax (by omega)
        · simp only [← List.append_assoc]
          exact z.join (safeMatchStatus (isa:=isa)) (by omega)
      · simp only [List.append_nil]
        exact y.relax (by omega)
    · have y := x.pair ((safeStepUp (isa:=isa)) he hj)
      split
      · simp only [List.append_nil]
        exact y.relax (by omega)
      · rename_i absent
        have prev := (he.order j hj).resolve_left absent
        rw [← List.append_assoc]
        exact y.join ((safeFollow (isa:=isa)).pair (ih (by omega) (by omega))) (by omega)

theorem fullSafe (he : Entry m a) (hj : j < a.nodes) :
    Bounded a (fullPath m a isa j) (7+10*a.nodes) := by
  unfold fullPath
  split
  · rw [List.append_nil]
    exact ((safeFullTest (isa:=isa)) he hj).relax (by omega)
  · exact ((safeFullTest (isa:=isa)) he hj).join ((safeSetFull (isa:=isa)).pair ((walkSafe (isa:=isa)) he hj hj)) (by omega)

theorem slotSafe (he : Entry m a) (hi : i < a.validators) (hj : j < a.nodes) :
    Bounded a (slotPath m a isa i j) (15+10*a.nodes) := by
  unfold slotPath
  have x := safeSlotTest (isa:=isa) he hi hj
  split
  · exact x.join ((safeSetPending (isa:=isa)).pair ((walkSafe (isa:=isa)) he hj hj)) (by omega)
  · split
    · exact x.join (((safeBitTest (isa:=isa)) he hi).pair ((safeSetEmpty (isa:=isa)).pair ((walkSafe (isa:=isa)) he hj hj))) (by omega)
    · exact x.join (((safeBitTest (isa:=isa)) he hi).pair ((fullSafe (isa:=isa)) he hj)) (by omega)

theorem modeSafe (he : Entry m a) (hi : i < a.validators) (hj : j < a.nodes) :
    Bounded a (modePath m a isa i j) (28+10*a.nodes) := by
  unfold modePath
  have x := safeModeTest (isa:=isa) he
  split
  · exact x.join ((fullSafe (isa:=isa)) he hj) (by omega)
  · rw [← List.append_assoc]
    have y := x.pair ((safeParentTest (isa:=isa)) he hj)
    split
    · exact y.join ((slotSafe (isa:=isa)) he hi hj) (by omega)
    · rename_i absent
      have z := safeParentStatus (isa:=isa) he ((he.links j hj).resolve_left absent)
      split
      · rw [List.append_nil]
        exact y.join z (by omega)
      · exact y.join (z.pair ((slotSafe (isa:=isa)) he hi hj)) (by omega)

theorem voteSafe (he : Entry m a) (hi : i < a.validators) :
    Bounded a (votePath m a isa i) (35+10*a.nodes) := by
  unfold votePath
  have x := safeSelect (isa:=isa) he hi
  split
  · split
    · rw [List.append_nil]
      exact x.join ((safeLatestTest (isa:=isa)) he hi) (by omega)
    · rename_i absent
      exact x.join (((safeLatestTest (isa:=isa)) he hi).pair
        ((modeSafe (isa:=isa)) he hi ((he.votes i hi).resolve_left absent))) (by omega)
  · rw [List.append_nil]
    exact x.relax (by omega)

theorem votersSafe (he : Entry m a) (hi : i+n = a.validators) (w : Nat) :
    Bounded a (votersPath m a isa n i w) (6+n*(64+10*a.nodes)) := by
  induction n generalizing i w with
  | zero =>
    rw [votersPath]
    split
    · exact (safeVtest (isa:=isa)).join ((safeFinalTest (isa:=isa)).pair ((safePublish (isa:=isa)) he)) (by omega)
    · exact (safeVtest (isa:=isa)).join ((safeFinalTest (isa:=isa)).pair (safeOverflow (isa:=isa))) (by omega)
  | succ n ih =>
    rw [votersPath,Nat.succ_mul,← List.append_assoc]
    have x := (safeVtest (isa:=isa)).pair ((voteSafe (isa:=isa)) he (show i < a.validators by omega))
    have more (v : Nat) := (safeNextV (isa:=isa)).pair (ih (i:=i+1) (by omega) v)
    split
    · exact x.join (safeUnknown (isa:=isa)) (by omega)
    · exact x.join (more _) (by omega)
    · have y := safeAddWeight (isa:=isa) he (show i < a.validators by omega)
      dsimp only
      split
      · exact x.join (y.pair (more _)) (by omega)
      · exact x.join (y.pair ((safeCarry (isa:=isa)).pair (more _))) (by omega)

theorem pathSafe (isa : Isa) (he : Entry m a) :
    Safe a (path m a isa) ∧ (path m a isa).length + 1 ≤ budget a := by
  have bound := (safeStart (isa:=isa) he).pair (((safeInitRows (isa:=isa)) he).pair
    ((safeInitSum (isa:=isa)).pair ((votersSafe (isa:=isa)) he (Nat.zero_add _) 0)))
  exact ⟨bound.1,by have := bound.2;unfold path budget;omega⟩

def Same (m b : Memory) (a : Args) :=
  ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = b p

theorem Same.word (h : Same m b a) (g : Grant a false p) : u64At m p = u64At b p := by
  apply SaturatingSub.u64At_of_sameBytes
  intro k hk
  exact h _ (g.inside _ (byteIn g.fits hk)) (fun x => x)


theorem sameWalk (he : Entry m a) (h : Same m b a) (hj : j < a.nodes) (hk : j < k) (p : Nat) :
    walkPath m a isa k j = walkPath b a isa k j ∧ walk m a k j p = walk b a k j p := by
  induction k generalizing j p with
  | zero => omega
  | succ k ih =>
    have slot : height m a j = height b a j := h.word (he.nodeWord hj (k:=64) (by simp))
    have tgt : targetSlot m a = targetSlot b a := h.word (he.nodeWord he.live (k:=64) (by simp))
    have sel : selector m a = selector b a := h.word (he.queryWord (i:=8) (by simp))
    have par : parent m a j = parent b a j := h.word (he.nodeWord hj (k:=80) (by simp))
    have pl : inherited m a j = inherited b a j := h.word (he.nodeWord hj (k:=256) (by simp))
    rw [walkPath,walkPath,walk,walk,← slot,← tgt,← sel,← par,← pl]
    by_cases stop : height m a j ≤ targetSlot m a
    · simp [stop]
    by_cases miss : parent m a j = missing
    · simp [stop,miss]
    have prev := (he.order j hj).resolve_left miss
    obtain ⟨r,v⟩ := ih (j:=parent m a j) (by omega) (by omega) (inherited m a j)
    simp only [ite_eq_right stop,ite_eq_right miss,r,v,and_self]

theorem sameVote (he : Entry m a) (h : Same m b a) (hi : i < a.validators) :
    votePath m a isa i = votePath b a isa i ∧ vote m a i = vote b a i := by
  have elig : active m a i = active b a i :=
    congrArg (fun k : Nat => k &&& 3) (h.word (he.memberWord hi (k:=24) (by simp)))
  have lat : latest m a i = latest b a i := h.word (he.memberWord hi (k:=8) (by simp))
  rw [votePath,votePath,voteStep,voteStep,← elig,← lat]
  by_cases miss : latest m a i = missing
  · simp [miss]
  let j := latest m a i
  have hj : j < a.nodes := (he.votes i hi).resolve_left miss
  have hp : present m a i = present b a i :=
    congrArg (fun k : Nat => k &&& 8) (h.word (he.memberWord hi (k:=24) (by simp)))
  have ms : messageSlot m a i = messageSlot b a i := h.word (he.memberWord hi (k:=0) (by simp))
  have slot : height m a j = height b a j := h.word (he.nodeWord hj (k:=64) (by simp))
  have sel : selector m a = selector b a := h.word (he.queryWord (i:=8) (by simp))
  have inv : invalid m a j = invalid b a j := h.word (he.nodeWord hj (k:=208) (by simp))
  have par : payloadParent m a j = payloadParent b a j := h.word (he.nodeWord hj (k:=264) (by simp))
  have mode : modePath m a isa i j = modePath b a isa i j ∧ modeVote m a i j = modeVote b a i j := by
    obtain ⟨r,v⟩ := sameWalk (isa:=isa) he h hj hj 1
    have v0 := (sameWalk (isa:=isa) he h hj hj 0).2
    have v2 := (sameWalk (isa:=isa) he h hj hj 2).2
    unfold modePath modeVote slotPath slotVote fullPath fullVote
    rw [← par,sel,slot,inv,ms,hp,r,v,v0,v2]
    by_cases absent : payloadParent m a j = missing
    · simp [absent]
    have eq : invalid m a (payloadParent m a j) = invalid b a (payloadParent m a j) :=
      h.word (he.nodeWord ((he.links j hj).resolve_left absent) (k:=208) (by simp))
    rw [eq]
    exact ⟨rfl,rfl⟩
  rw [mode.1,mode.2]
  exact ⟨rfl,rfl⟩

theorem sameVoters (he : Entry m a) (h : Same m b a) (hi : i+n = a.validators) (w : Nat) :
    votersPath m a isa n i w = votersPath b a isa n i w ∧ tally m a n i w = tally b a n i w := by
  induction n generalizing i w with
  | zero => simp [votersPath,tally]
  | succ n ih =>
    have live : i < a.validators := by omega
    have bal : balance m a i = balance b a i := h.word (he.memberWord live (k:=16) (by simp))
    obtain ⟨r,v⟩ := sameVote (isa:=isa) he h live
    obtain ⟨r1,v1⟩ := ih (i:=i+1) (by omega) (w+balance b a i)
    obtain ⟨r0,v0⟩ := ih (i:=i+1) (by omega) w
    rw [votersPath,votersPath,tally,tally,r,v,bal]
    cases vote b a i with
    | none => exact ⟨rfl,rfl⟩
    | some y => cases y <;> simp only [r1,v1,r0,v0,and_self]

theorem sameResult (isa : Isa) (he : Entry m a) (h : Same m b a) :
    path m a isa = path b a isa ∧ ref m a = ref b a := by
  obtain ⟨r,v⟩ := sameVoters (isa:=isa) he h (Nat.zero_add _) 0
  exact ⟨by rw [path,path,r],v⟩

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂


end Lantern.Reference.AttestationScore
