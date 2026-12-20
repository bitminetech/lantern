import LanternProofs.AttestationScore.Backend

namespace Lantern.Reference.AttestationScore
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {ns : List Nat}

variable {S : Type} {isa : Isa}


def walkPath (m : Memory) (a : Args) (isa : Isa) : Nat → Nat → List Tick
  | 0, _ => []
  | n+1, j =>
    ticksWalkTest a j isa ++
      (if height m a j ≤ targetSlot m a then
        ticksSameRoot a isa ++ (if j = a.target then
          ticksPendingTest a isa ++ (if 2 ≤ selector m a then [] else ticksMatchStatus isa)
          else [])
       else ticksStepUp a j isa ++ (if parent m a j = missing then [] else
          ticksFollow isa ++ walkPath m a isa n (parent m a j)))

def fullPath (m : Memory) (a : Args) (isa : Isa) (j : Nat) :=
  ticksFullTest a j isa ++ (if invalid m a j = 1 then [] else
    ticksSetFull isa ++ walkPath m a isa a.nodes j)

def slotPath (m : Memory) (a : Args) (isa : Isa) (i j : Nat) :=
  ticksSlotTest a i j isa ++ (if messageSlot m a i ≤ height m a j then
    ticksSetPending isa ++ walkPath m a isa a.nodes j
    else ticksBitTest a i isa ++ (if present m a i = 0 then
      ticksSetEmpty isa ++ walkPath m a isa a.nodes j else fullPath m a isa j))

def modePath (m : Memory) (a : Args) (isa : Isa) (i j : Nat) :=
  ticksModeTest a isa ++ (if selector m a = 3 then fullPath m a isa j else
    ticksParentTest a j isa ++ (if payloadParent m a j = missing then slotPath m a isa i j
      else ticksParentStatus a (payloadParent m a j) isa ++
        (if invalid m a (payloadParent m a j) = 1 then [] else slotPath m a isa i j)))

def votePath (m : Memory) (a : Args) (isa : Isa) (i : Nat) :=
  ticksSelect a i isa ++ (if active m a i = 1 then
    ticksLatestTest a i isa ++ (if latest m a i = missing then []
      else modePath m a isa i (latest m a i)) else [])

def votersPath (m : Memory) (a : Args) (isa : Isa) : Nat → Nat → Nat → List Tick
  | 0, _, w => ticksVtest isa ++ (ticksFinalTest isa ++
      (if w < cap then ticksPublish a isa else ticksOverflow isa))
  | n+1, i, w => ticksVtest isa ++ (votePath m a isa i ++
      match vote m a i with
      | none => ticksUnknown isa
      | some false => ticksNextV isa ++ votersPath m a isa n (i+1) w
      | some true =>
        let more := ticksNextV isa ++ votersPath m a isa n (i+1) (w+balance m a i)
        ticksAddWeight a i isa ++ (if subtotal w + balance m a i < cap then more
          else ticksCarry isa ++ more))

def path (m : Memory) (a : Args) (isa : Isa) :=
  ticksStart a isa ++ (ticksInitRows a isa ++ (ticksInitSum isa ++ votersPath m a isa a.validators 0 0))

def fullVote (m : Memory) (a : Args) (j : Nat) :=
  if invalid m a j = 1 then some false else walk m a a.nodes j 1

def slotVote (m : Memory) (a : Args) (i j : Nat) :=
  if messageSlot m a i ≤ height m a j then walk m a a.nodes j 2
  else if present m a i = 0 then walk m a a.nodes j 0
  else fullVote m a j

def modeVote (m : Memory) (a : Args) (i j : Nat) :=
  if selector m a = 3 then fullVote m a j
  else if payloadParent m a j = missing then slotVote m a i j
  else if invalid m a (payloadParent m a j) = 1 then some false else slotVote m a i j

theorem voteStep :
    vote m a i = if active m a i = 1 then
      (if latest m a i = missing then some false else modeVote m a i (latest m a i))
      else some false := by
  by_cases elig : active m a i = 1 <;>
    by_cases root : payloadParent m a (latest m a i) = missing <;>
      simp [vote,modeVote,slotVote,fullVote,elig,root]

def resume (B : Backend S) (i n w : Nat) (s : S) : Option Bool → Prop
  | none => B.unknown s
  | some true => B.addWeight i n w s
  | some false => B.nextV i n w s

def Checked (B : Backend S) (i n w : Nat) (s : S) (v : Option Bool) (l : List Tick) :=
  ∃ t, resume B i n w t v ∧ B.segment s t l

variable {B : Backend S} {s : S} {w : Nat}

theorem Checked.prepend {u : S} {xs ys : List Tick} {v : Option Bool}
    (c : Checked B i n w u v ys) (seg : B.segment s u xs) :
    Checked B i n w s v (xs++ys) := by
  obtain ⟨t,ht,run⟩ := c
  exact ⟨t,ht,B.chain seg run⟩

theorem Steps.runWalk (st : Steps m a isa B) (he : Entry m a)
    (hi : i+n+1 = a.validators) (hj : j < a.nodes) (hk : j < k) (hp : p < cap)
    (h : B.walkTest i n w j p s) :
    Checked B i n w s (walk m a k j p) (walkPath m a isa k j) := by
  induction k generalizing j p s with
  | zero => omega
  | succ k ih =>
    obtain ⟨t,ht,x⟩ := st.walkTest hi hj hp h
    rw [walk,walkPath]
    apply Checked.prepend _ x
    by_cases stop : height m a j ≤ targetSlot m a
    · simp only [ite_eq_left stop] at ht ⊢
      obtain ⟨u,hu,y⟩ := st.sameRoot hi hj hp ht
      by_cases hit : j = a.target
      · simp only [ite_eq_left hit,hit,true_and] at hu ⊢
        apply Checked.prepend _ y
        obtain ⟨v,hv,z⟩ := st.pendingTest hi hp hu
        by_cases any : 2 ≤ selector m a
        · simp [any] at hv ⊢
          exact ⟨v,hv,z⟩
        · simp only [ite_eq_right any,any,false_or] at hv ⊢
          apply Checked.prepend _ z
          obtain ⟨r,hr,b⟩ := st.matchStatus hi hp hv
          by_cases ok : selector m a = p <;> simp [ok] at hr ⊢ <;> exact ⟨r,hr,b⟩
      · simp [hit] at hu ⊢
        exact ⟨u,hu,y⟩
    · simp only [ite_eq_right stop] at ht ⊢
      obtain ⟨u,hu,y⟩ := st.stepUp hi hj ht
      by_cases absent : parent m a j = missing
      · simp [absent] at hu ⊢
        exact ⟨u,hu,y⟩
      · simp only [ite_eq_right absent] at hu ⊢
        have prev := (he.order j hj).resolve_left absent
        have fit : inherited m a j < cap := SeenSize.u64At_lt ..
        obtain ⟨v,hv,z⟩ := st.follow hi (by omega) fit hu
        exact ((ih (by omega) (by omega) fit hv).prepend z).prepend y

theorem Steps.runFull (st : Steps m a isa B) (he : Entry m a)
    (hi : i+n+1 = a.validators) (hj : j < a.nodes) (h : B.fullTest i n w j s) :
    Checked B i n w s (fullVote m a j) (fullPath m a isa j) := by
  obtain ⟨t,ht,x⟩ := st.fullTest hi hj h
  unfold fullVote fullPath
  by_cases bad : invalid m a j = 1
  · simp [bad] at ht ⊢
    exact ⟨t,ht,x⟩
  · simp only [ite_eq_right bad] at ht ⊢
    obtain ⟨u,hu,y⟩ := st.setFull hi hj ht
    exact ((st.runWalk he hi hj hj (by decide) hu).prepend y).prepend x

theorem Steps.runSlot (st : Steps m a isa B) (he : Entry m a)
    (hi : i+n+1 = a.validators) (hj : j < a.nodes) (h : B.slotTest i n w j s) :
    Checked B i n w s (slotVote m a i j) (slotPath m a isa i j) := by
  obtain ⟨t,ht,x⟩ := st.slotTest hi hj h
  unfold slotVote slotPath
  apply Checked.prepend _ x
  by_cases early : messageSlot m a i ≤ height m a j
  · simp only [ite_eq_left early] at ht ⊢
    obtain ⟨u,hu,y⟩ := st.setPending hi hj ht
    exact (st.runWalk he hi hj hj (by decide) hu).prepend y
  · simp only [ite_eq_right early] at ht ⊢
    obtain ⟨u,hu,y⟩ := st.bitTest hi hj ht
    apply Checked.prepend _ y
    by_cases empty : present m a i = 0
    · simp only [ite_eq_left empty] at hu ⊢
      obtain ⟨v,hv,z⟩ := st.setEmpty hi hj hu
      exact (st.runWalk he hi hj hj (by decide) hv).prepend z
    · simp only [ite_eq_right empty] at hu ⊢
      exact st.runFull he hi hj hu

theorem Steps.runMode (st : Steps m a isa B) (he : Entry m a)
    (hi : i+n+1 = a.validators) (hj : j < a.nodes) (h : B.modeTest i n w j s) :
    Checked B i n w s (modeVote m a i j) (modePath m a isa i j) := by
  obtain ⟨t,ht,x⟩ := st.modeTest hi hj h
  unfold modeVote modePath
  apply Checked.prepend _ x
  by_cases legacy : selector m a = 3
  · simp only [ite_eq_left legacy] at ht ⊢
    exact st.runFull he hi hj ht
  simp only [ite_eq_right legacy] at ht ⊢
  obtain ⟨u,hu,y⟩ := st.parentTest hi hj ht
  apply Checked.prepend _ y
  by_cases absent : payloadParent m a j = missing
  · simp only [ite_eq_left absent] at hu ⊢
    exact st.runSlot he hi hj hu
  · simp only [ite_eq_right absent] at hu ⊢
    obtain ⟨v,hv,z⟩ := st.parentStatus hi hj ((he.links j hj).resolve_left absent) hu
    by_cases bad : invalid m a (payloadParent m a j) = 1
    · simp [bad] at hv ⊢
      exact ⟨v,hv,z⟩
    · simp only [ite_eq_right bad] at hv ⊢
      exact (st.runSlot he hi hj hv).prepend z

theorem Steps.runVote (st : Steps m a isa B) (he : Entry m a)
    (hi : i+n+1 = a.validators) (h : B.select i n w s) :
    Checked B i n w s (vote m a i) (votePath m a isa i) := by
  obtain ⟨t,ht,x⟩ := st.select hi h
  rw [voteStep,votePath]
  by_cases elig : active m a i = 1
  · simp only [ite_eq_left elig] at ht ⊢
    apply Checked.prepend _ x
    obtain ⟨u,hu,y⟩ := st.latestTest hi ht
    by_cases absent : latest m a i = missing
    · simp [absent] at hu ⊢
      exact ⟨u,hu,y⟩
    · simp only [ite_eq_right absent] at hu ⊢
      exact (st.runMode he hi ((he.votes i (by omega)).resolve_left absent) hu).prepend y
  · simp [elig] at ht ⊢
    exact ⟨t,ht,x⟩

end Lantern.Reference.AttestationScore
