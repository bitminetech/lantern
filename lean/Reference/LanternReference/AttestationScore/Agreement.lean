import LanternReference.AttestationScore.Ancestry

namespace Lantern.Reference.AttestationScore

open EthLib.Base EthLib.Consensus

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {m : Memory} {a : Args} {st : Chain a} {i j n p k w : Nat}

structure Ballot where
  index : Nat
  payload : Nat
  weight : Nat

/-- One supported block per eligible latest message, before any query.
The optimistic projection omits invalidated full payloads and their branches. -/
def supported (m : Memory) (a : Args) (i : Nat) : Option Nat :=
  let j := latest m a i
  let full := if invalid m a j = 1 then none else some 1
  if active m a i ≠ 1 then none
  else if j = missing then none
  else if a.fork ≠ .gloas then full
  else if payloadParent m a j ≠ missing ∧ invalid m a (payloadParent m a j) = 1 then none
  else if messageSlot m a i ≤ height m a j then some 2
  else if present m a i = 0 then some 0
  else full

def ballots (m : Memory) (a : Args) : Nat → Nat → List Ballot
  | 0, _ => []
  | n+1, i =>
    let rest := ballots m a n (i+1)
    match supported m a i with
    | none => rest
    | some p => ⟨latest m a i,p,balance m a i⟩ :: rest

/-- A grouping may reorder votes and combine weights on the same node.
Every group is nonempty, even when the effective balance is zero.
No calculated score, ancestor relation or machine state occurs here. -/
inductive Groups (m : Memory) (a : Args) :
    List Ballot → List (ForkChoiceNode × Nat) → Prop
  | nil : Groups m a [] []
  | cons {j p w rows rest} (live : j < a.nodes) (valid : p ≤ 2)
      (tail : Groups m a rows rest) :
      Groups m a (⟨j,p,w⟩ :: rows) ((asVote m a j p,w) :: rest)
  | perm {xs ys rest} (reorder : xs.Perm ys) (grouped : Groups m a ys rest) :
      Groups m a xs rest
  | merge {j p x y rows rest} (grouped : Groups m a (⟨j,p,x+y⟩ :: rows) rest) :
      Groups m a (⟨j,p,x⟩ :: ⟨j,p,y⟩ :: rows) rest

structure Cache (m : Memory) (a : Args) (st : Chain a) (state : VotingState a) : Prop where
  directory : Directory m a st
  messages : (st.tallyVotes state).failure = none
  grouped : Groups m a (ballots m a a.validators 0) (st.tallyVotes state).groups

private def count (m : Memory) (a : Args) : List Ballot → Nat → Answer
  | [], w => finish w
  | b::rest, w =>
    match walk m a a.nodes b.index b.payload with
    | none => .unknown
    | some true => count m a rest (w+b.weight)
    | some false => count m a rest w

private theorem supportEq (he : Entry m a) :
    vote m a i = match supported m a i with
      | none => some false
      | some p => walk m a a.nodes (latest m a i) p := by
  have mode : a.fork ≠ .gloas ↔ selector m a = 3 := by
    have hm := he.mode
    split at hm <;> simp_all <;> omega
  unfold supported vote
  simp only [mode]
  split
  · rfl
  split
  · rfl
  split
  · split <;> rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split <;> rfl

private theorem countBallots (he : Entry m a) (n i w : Nat) :
    count m a (ballots m a n i) w = tally m a n i w := by
  induction n generalizing i w with
  | zero => rfl
  | succ n ih =>
    rw [tally,supportEq he,ballots]
    cases status : supported m a i with
    | none => exact ih _ _
    | some p =>
      simp only [count,ih]
      cases walk m a a.nodes (latest m a i) p with
      | none => rfl
      | some b => cases b <;> rfl

private theorem countPerm {xs ys : List Ballot} (h : xs.Perm ys) (w : Nat) :
    count m a xs w = count m a ys w := by
  induction h generalizing w with
  | nil => rfl
  | cons b _ ih => simp only [count,ih]
  | swap b c rest =>
    have add : w + b.weight + c.weight = w + c.weight + b.weight := by omega
    simp only [count]
    cases walk m a a.nodes b.index b.payload with
    | none => cases walk m a a.nodes c.index c.payload with
      | none => rfl
      | some k => cases k <;> rfl
    | some k =>
      cases walk m a a.nodes c.index c.payload with
      | none => cases k <;> rfl
      | some l => cases k <;> cases l <;> simp only [add]
  | trans _ _ l r => exact (l w).trans (r w)

private def addVote (st : Chain a) (node : ForkChoiceNode)
    (total : Nat) (b : ForkChoiceNode × Nat) : FC Nat := do
  if ← st.isAncestor b.1 node then return total+b.2
  return total

inductive Total : FC Nat → Answer → Prop
  | ok (v : Nat) : Total (.ok v) (finish v)
  | unknown (r : Root) : Total (.error (.unknownBlock r)) .unknown

private theorem foldGroups (he : Entry m a) (dir : Directory m a st)
    {rows groups} (g : Groups m a rows groups) (w : Nat) :
    Total (groups.foldlM (addVote st (target m a)) w) (count m a rows w) := by
  induction g generalizing w with
  | nil => exact .ok w
  | perm reorder _ ih => rw [countPerm reorder];exact ih w
  | @merge j p x y rows rest _ ih =>
    have eq : count m a (⟨j,p,x⟩ :: ⟨j,p,y⟩ :: rows) w = count m a (⟨j,p,x+y⟩ :: rows) w := by
      simp only [count]
      cases walk m a a.nodes j p with
      | none => rfl
      | some v => cases v <;> simp [Nat.add_assoc]
    rw [eq];exact ih w
  | @cons j p x rows rest live valid _ ih =>
    rw [List.foldlM_cons,count]
    have checked := checksAncestor he dir live valid
    cases h : walk m a a.nodes j p with
    | none =>
      rw [h] at checked
      cases eq : st.isAncestor (asVote m a j p) (target m a) with
      | ok b => rw [eq] at checked;cases checked
      | error e =>
        rw [eq] at checked
        cases checked
        simp only [addVote,eq,bind,Except.bind]
        exact .unknown _
    | some v =>
      rw [h] at checked
      cases eq : st.isAncestor (asVote m a j p) (target m a) with
      | error e => rw [eq] at checked;cases checked
      | ok b =>
        rw [eq] at checked
        cases checked
        cases v <;> simp only [addVote,eq,bind,Except.bind,pure,Except.pure,ite_true,ite_false,
          Bool.false_eq_true] <;> exact ih _

def translate : FC Gwei → Option Answer
  | .ok v => some (.ok v.toNat)
  | .error (.unknownBlock _) => some .unknown
  | .error (.arith .overflow) => some .overflow
  | _ => none

private def convert (failure : Option ForkChoiceError) (total : Nat) : FC Gwei := do
  if let some error := failure then throw error
  if 2 ^ 64 ≤ total then throw (.arith .overflow)
  return total.toUInt64

theorem from_store {state : VotingState a} (he : Entry m a) (c : Cache m a st state) :
    translate (st.getAttestationScore (target m a) state) = some (ref m a) := by
  have h := foldGroups he c.directory c.grouped 0
  rw [countBallots he] at h
  let groups := (st.tallyVotes state).groups
  change translate (groups.foldlM (addVote st (target m a)) 0 >>=
    convert (st.tallyVotes state).failure) = some (tally m a a.validators 0 0)
  rw [c.messages]
  generalize groups.foldlM (addVote st (target m a)) 0 = sum at *
  generalize tally m a a.validators 0 0 = answer at *
  cases h with
  | unknown => rfl
  | ok v =>
    by_cases over : 2^64 ≤ v
    · simp [bind,Except.bind,convert,over,finish,Nat.not_lt.mpr over];rfl
    · have fits := Nat.lt_of_not_ge over
      simp [bind,Except.bind,convert,over,finish,fits,pure,Except.pure,translate,
        Nat.toUInt64,Nat.mod_eq_of_lt fits]

end Lantern.Reference.AttestationScore
