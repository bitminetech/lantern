import LanternProofs.StorePrune.Votes
import LanternProofs.StorePrune.Copy

namespace Lantern.Reference.StorePrune
open Lantern.Models
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
open Lantern.Reference.GetCurrentStoreEpoch (u64At_lt)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {m b c d : Memory} {a : Args} {i j k f p n x : Nat} {q : Address}
/-- The first unequal root limb, or four on a match. ARM compares in pairs. -/
def matched (m : Memory) (a : Args) (i : Nat) :=
  let l := row a i
  let r := a.store+72
  if u64At m l ≠ u64At m r then 0 else
  if u64At m (l+8) ≠ u64At m (r+8) then 1 else
  if u64At m (l+16) ≠ u64At m (r+16) then 2 else
  if u64At m (l+24) ≠ u64At m (r+24) then 3 else 4

theorem matches_root : matched m a i = 4 ↔ root m a i = finalized m a := by
  unfold root finalized
  rw [ConsensusEquality.root_eq]
  simp only [matched,ConsensusEquality.words,Bool.and_eq_true,decide_eq_true_eq,Nat.add_assoc,
    Nat.reduceAdd,and_true]
  repeat' first | split | (solve | simp_all)

inductive Chunk where
  | capacityTest
  | prepare
  | scan (i words : Nat)
  | absent
  | initialize
  | mark (i f parent : Nat) (live : Bool)
  | beginCopy
  | skip (i : Nat)
  | relocate (i f dst parent payload : Nat)
  | beginVotes
  | vote (i latest : Nat)
  | publish

def mark (m : Memory) (a : Args) (f i : Nat) : Chunk :=
  .mark i f (parent m a i) (keep m a f i)

def move (m : Memory) (a : Args) (f i : Nat) : Chunk :=
  if keep m a f i then
    .relocate i f (rank m a f i) (parent m a i) (payloadParent m a i)
  else .skip i

def series (action : Nat → Chunk) : Nat → Nat → List Chunk
  | 0, _ => []
  | n+1, i => action i :: series action n (i+1)

def search (m : Memory) (a : Args) : Nat → List Chunk
  | 0 => [.absent]
  | i+1 => .scan i (matched m a i) ::
    (if root m a i = finalized m a then [] else search m a i)

def successPath (m : Memory) (a : Args) (f : Nat) :=
  [.initialize] ++ series (mark m a f) a.blocks 0 ++
  [.beginCopy] ++ series (move m a f) (a.blocks-f) f ++ [.beginVotes] ++
  series (fun i => .vote i (latest m a i)) a.validators 0 ++ [.publish]

def path (m : Memory) (a : Args) :=
  [.capacityTest] ++ if required a ≤ a.room then
    [.prepare] ++ search m a a.blocks ++
      match find m a a.blocks with
      | none => []
      | some f => successPath m a f
    else []

theorem series_congr {x y : Nat → Chunk} (h : ∀ j, i ≤ j → j < i+n → x j = y j) :
    series x n i = series y n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [series,series,h i (by omega) (by omega),ih (i:=i+1) (fun j lo hi => h j (by omega) (by omega))]

theorem samePath (he : Entry m a) (hb : Entry b a)
    (eq : ∀ q, Readable a q → m q = b q) : path m a = path b a ∧ find m a a.blocks = find b a a.blocks := by
  have sz := extent he
  have read (x : Nat) (lo : a.store ≤ x) (hi : x+8 ≤ a.store+a.extent) :
      u64At m x = u64At b x :=
    wordEq (by unfold Fits;omega) (fun q hq => eq q (.inl (by unfold Within at *;omega)))
  have node (j : Nat) (hj : j < a.blocks) (x : Nat) (hx : x+8 ≤ 328) :
      u64At m (row a j+x) = u64At b (row a j+x) := by
    have bd := rowBounds he hj
    have strideLo := (stride_bounds a.preset).1
    unfold base at bd
    apply read <;> omega
  have test (j : Nat) (hj : j < a.blocks) : matched m a j = matched b a j := by
    have rootWord (x : Nat) (hx : x+8 ≤ 32) :
        u64At m (a.store+72+x) = u64At b (a.store+72+x) := read _ (by omega) (by omega)
    unfold matched
    dsimp only
    rw [show u64At m (row a j) = u64At b (row a j) from node j hj 0 (by decide),
        show u64At m (a.store+72) = u64At b (a.store+72) from rootWord 0 (by decide),
        node j hj 8 (by decide),node j hj 16 (by decide),node j hj 24 (by decide),
        rootWord 8 (by decide),rootWord 16 (by decide),rootWord 24 (by decide)]
  have scan (n : Nat) (hn : n ≤ a.blocks) :
      search m a n = search b a n ∧ find m a n = find b a n := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      have prev := ih (by omega)
      simp only [search,find,← matches_root,test n (by omega),prev.1,prev.2,and_self]
  have par (j : Nat) (hj : j < a.blocks) : parent m a j = parent b a j :=
    node j hj 80 (by decide)
  have walk (f j : Nat) (hj : j < a.blocks) : keep m a f j = keep b a f j := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      rw [keep_step he hj,keep_step hb hj,par j hj]
      by_cases miss : parent b a j = missing
      · simp [miss]
      have prev := (hb.order j hj).resolve_left miss
      rw [ih _ prev (by omega)]
  have count (f j : Nat) (hj : j ≤ a.blocks) : rank m a f j = rank b a f j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [rank,rank,ih (by omega),walk f j (by omega)]
  have run (f : Nat) (hf : f < a.blocks) : successPath m a f = successPath b a f := by
    have one : series (mark m a f) a.blocks 0 = series (mark b a f) a.blocks 0 := by
      apply series_congr;intro j _ hj
      unfold mark;rw [par j (by omega),walk f j (by omega)]
    have two : series (move m a f) (a.blocks-f) f = series (move b a f) (a.blocks-f) f := by
      apply series_congr;intro j _ hj
      unfold move payloadParent
      rw [par j (by omega),walk f j (by omega),count f j (by omega),node j (by omega) 264 (by decide)]
    have three : series (fun i => .vote i (latest m a i)) a.validators 0 =
        series (fun i => .vote i (latest b a i)) a.validators 0 := by
      apply series_congr;intro j _ hj
      have bd := voterBounds he (i:=j) (by omega)
      unfold latest;rw [read (voter a j+8) (by omega) (by omega)]
    unfold successPath;rw [one,two,three]
  have both := scan a.blocks (Nat.le_refl _)
  refine ⟨?_,both.2⟩
  unfold path
  rw [both.1,both.2]
  cases ht : find b a a.blocks with
  | none => rfl
  | some f => simp only [run f (found ht).1]

end Lantern.Reference.StorePrune
