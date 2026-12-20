import LanternReference.AttestationScore

/-! The score over cached validators agrees with ETHLIB's grouped tally.
The cache invariant is independent of the queried target. It relates the
stored block directory and the multiset of votes before ancestry checks. -/
namespace Lantern.Reference.AttestationScore

open EthLib.Base EthLib.Consensus

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable {m : Memory} {a : Args} {i j n p k w : Nat}

def viewArgs (a : Args) : Ancestor.Args :=
  ⟨a.preset,a.fork,a.store,a.query,node a a.target+64,a.out,a.extent,a.nodes⟩

abbrev Chain (a : Args) := Ancestor.View (viewArgs a)
abbrev VotingState (a : Args) := BeaconState (StoreSize.parameters a.preset) (forkToEthLib a.fork)
abbrev FC := Except ForkChoiceError

def tag (a : Args) (p : Nat) := if a.fork = .gloas then p else 2
def asVote (m : Memory) (a : Args) (j p : Nat) :=
  Ancestor.asNode m (viewArgs a) j (tag a p)
def target (m : Memory) (a : Args) := asVote m a a.target (selector m a)

structure Directory (m : Memory) (a : Args) (st : Chain a) : Prop where
  blocks : Ancestor.Represents m (viewArgs a) st
  unique : ∀ i j, i < a.nodes → j < a.nodes →
    Ancestor.root m (viewArgs a) i = Ancestor.root m (viewArgs a) j → i = j

private theorem rowEq : Ancestor.row (viewArgs a) i = node a i := by
  unfold Ancestor.row Ancestor.offset node offset base viewArgs
  simp [Nat.add_assoc]

private theorem parentEq : Ancestor.parent m (viewArgs a) i = parent m a i := by
  rw [Ancestor.parent,rowEq];rfl

private theorem heightEq : Ancestor.height m (viewArgs a) i = height m a i := by
  rw [Ancestor.height,rowEq];rfl

private theorem edgeEq : Ancestor.inherited m (viewArgs a) i = tag a (inherited m a i) := by
  rw [Ancestor.inherited,rowEq];rfl

private theorem order (he : Entry m a) :
    ∀ i, i < (viewArgs a).size →
      Ancestor.parent m (viewArgs a) i = missing ∨ Ancestor.parent m (viewArgs a) i < i := by
  intro i hi
  rw [parentEq]
  exact he.order i hi

private theorem walkMatch (he : Entry m a) (hj : j < a.nodes) (hk : j < k) (hp : p ≤ 2) :
    match Ancestor.walk m (viewArgs a) k j (tag a p) with
    | none => walk m a k j p = none
    | some (r,y) => r < a.nodes ∧ ∃ q, q ≤ 2 ∧ y = tag a q ∧
        walk m a k j p = some (decide (r = a.target ∧ (2 ≤ selector m a ∨ selector m a = q))) := by
  induction k generalizing j p with
  | zero => omega
  | succ k ih =>
    rw [Ancestor.walk,walk,heightEq,parentEq,edgeEq,
      show Ancestor.target m (viewArgs a) = targetSlot m a from rfl]
    by_cases stop : height m a j ≤ targetSlot m a
    · simp only [ite_eq_left stop]
      exact ⟨hj,p,hp,rfl,rfl⟩
    simp only [ite_eq_right stop]
    by_cases miss : parent m a j = missing
    · rw [ite_eq_left (show parent m a j = Ancestor.missing from miss),ite_eq_left miss]
    simp only [show parent m a j ≠ Ancestor.missing from miss]
    have prev := (he.order j hj).resolve_left miss
    by_cases gl : a.fork = .gloas
    · exact ih (by omega) (by omega) (he.edges j hj gl miss)
    · have mode := he.mode
      rw [ite_eq_right gl] at mode
      have ignore (k r x : Nat) : walk m a k r x = walk m a k r 2 := by
        cases k with
        | zero => rfl
        | succ k => rw [walk,walk];simp [mode]
      rw [ignore k (parent m a j) (inherited m a j),
        show tag a (inherited m a j) = tag a 2 by simp [tag,gl]]
      exact ih (by omega) (by omega) (by decide)

private theorem version (a : Args) :
    EthLib.Base.Fork.glamsterdam ≤ forkToEthLib a.fork ↔ a.fork = .gloas := by
  cases a.fork <;> decide

private theorem statusEq {x y : Nat} (hx : x ≤ 2) (hy : y ≤ 2) :
    Ancestor.asStatus x = Ancestor.asStatus y ↔ x = y := by
  have cases3 (t : Nat) (ht : t ≤ 2) : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases cases3 x hx with rfl|rfl|rfl <;> rcases cases3 y hy with rfl|rfl|rfl <;> decide

variable {st : Chain a}

private theorem matchNode (he : Entry m a) (dir : Directory m a st)
    (hj : j < a.nodes) (hp : p ≤ 2) :
    (if EthLib.Base.Fork.glamsterdam ≤ forkToEthLib a.fork then
      ((asVote m a j p).root == (target m a).root) &&
      (((asVote m a j p).payloadStatus == (target m a).payloadStatus) ||
        ((target m a).payloadStatus == PayloadStatus.pending))
     else (asVote m a j p == target m a)) =
      decide (j = a.target ∧ (2 ≤ selector m a ∨ selector m a = p)) := by
  have roots : Ancestor.root m (viewArgs a) j = Ancestor.root m (viewArgs a) a.target ↔
      j = a.target := ⟨dir.unique j _ hj he.live,fun h => by rw [h]⟩
  have mode := he.mode
  apply Bool.eq_iff_iff.mpr
  by_cases gl : a.fork = .gloas
  · rw [ite_eq_left gl] at mode
    have pend : Ancestor.asStatus (selector m a) = .pending ↔ 2 ≤ selector m a := by
      rw [show PayloadStatus.pending = Ancestor.asStatus 2 from rfl,statusEq mode (by decide)]
      omega
    rw [ite_eq_left ((version a).mpr gl)]
    simp [gl,target,asVote,Ancestor.asNode,tag,roots,statusEq hp mode,pend]
    intro _; exact or_comm.trans (or_congr Iff.rfl eq_comm)
  · rw [ite_eq_right gl] at mode
    simp [version a,gl,target,asVote,Ancestor.asNode,tag,roots,mode]

inductive Checks : FC Bool → Option Bool → Prop
  | ok (v : Bool) : Checks (.ok v) (some v)
  | unknown (root : Root) : Checks (.error (.unknownBlock root)) none

theorem checksAncestor (he : Entry m a) (dir : Directory m a st)
    (hj : j < a.nodes) (hp : p ≤ 2) :
    Checks (st.isAncestor (asVote m a j p) (target m a)) (walk m a a.nodes j p) := by
  have agree := Ancestor.correspondsOrdered (order he) st dir.blocks a.nodes j (tag a p) hj hj
  have path := walkMatch he hj hj hp
  obtain ⟨block,hb,slot,_⟩ := dir.blocks a.target he.live
  have lookup : st.block (target m a).root = .ok block := by
    unfold Store.block
    have hb' : st.blocks[(target m a).root]? = some block := hb
    rw [hb'];rfl
  rw [heightEq] at slot
  have atSlot : UInt64.ofNat (Ancestor.target m (viewArgs a)) = block.slot := by
    change UInt64.ofNat (height m a a.target) = _
    rw [← slot];simp
  unfold Ancestor.Agrees at agree
  rw [atSlot] at agree
  rw [Store.isAncestor,lookup]
  cases found : Ancestor.walk m (viewArgs a) a.nodes j (tag a p) with
  | none =>
    rw [found] at agree path
    obtain ⟨root,err⟩ := agree
    rw [show walk m a a.nodes j p = none from path]
    change st.getAncestor (asVote m a j p) block.slot = _ at err
    simp only [bind,Except.bind,err]
    exact .unknown root
  | some v =>
    obtain ⟨r,y⟩ := v
    rw [found] at agree path
    obtain ⟨hr,q,hq,rfl,hits⟩ := path
    change st.getAncestor (asVote m a j p) block.slot = .ok (asVote m a r q) at agree
    rw [hits,← matchNode he dir hr hq]
    simp only [bind,Except.bind,agree]
    by_cases gl : .glamsterdam ≤ forkToEthLib a.fork <;> simp only [show (viewArgs a).fork = a.fork from rfl,gl,ite_true,ite_false] <;> exact .ok _

end Lantern.Reference.AttestationScore
