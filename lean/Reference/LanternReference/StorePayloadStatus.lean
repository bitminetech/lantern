import EthLib.Consensus.ForkChoice.OptimisticSync
import LanternReference.Ancestor

namespace Lantern.Reference.StorePayloadStatus

open Lantern.Models Lantern.Contract
open EthLib.Consensus (OptimisticStore Root)
export Ancestor (Args Shape shapeBytes argsList index target offset row missing start stride root aligned Write)

def Readable (a : Args) (q : Address) :=
  Within a.store a.extent q ∨ Within a.node 8 q ∨ Within a.slot 8 q

def cell (a : Args) (i : Nat) := row a i + 208

def Mutable (a : Args) (q : Address) := ∃ i, i < a.size ∧ Within (cell a i) 8 q
def Writable (a : Args) (q : Address) := Within a.out 8 q ∨ Mutable a q

abbrev Flags := Nat → Nat
def flags (m : Memory) (a : Args) (i : Nat) := if i < a.size then u64At m (cell a i) else 0
def parent (m : Memory) (a : Args) (i : Nat) := if i < a.size then u64At m (row a i + 264) else missing

/-- The slot argument carries the engine answer. The caller supplies independent
    bounds for the store and the live prefix. Inputs can alias each other. -/
structure Entry (m : Memory) (a : Args) : Prop where
  storeFit : Fits a.store a.extent
  storeAligned : a.store % 8 = 0
  nodeFit : Fits a.node 8
  nodeAligned : a.node % 8 = 0
  slotFit : Fits a.slot 8
  slotAligned : a.slot % 8 = 0
  outFits : Fits a.out 8
  outAligned : a.out % 8 = 0
  apartStore : Apart a.out 8 a.store a.extent
  apartNode : Apart a.out 8 a.node 8
  apartSlot : Apart a.out 8 a.slot 8
  extent : u64At m a.store = a.extent
  blocks : u64At m (a.store+264) = start
  count : u64At m (a.store+272) = a.size
  room : offset a a.size ≤ a.extent
  storeNode : Apart a.store a.extent a.node 8
  storeSlot : Apart a.store a.extent a.slot 8
  order : ∀ i, i < a.size → parent m a i = missing ∨ parent m a i < i


def set (s : Flags) (i v : Nat) : Flags := fun j => if j = i then v else s j

/-- Follow the unverified prefix of the payload chain, starting on a pending row. -/
def validate (p : Flags) : Nat → Nat → Flags → Flags
  | 0, _, s => s
  | n+1, i, s =>
    let updated := set s i 0
    if p i = missing then updated
    else if updated (p i) = 2 then validate p n (p i) updated else updated

/-- Parents precede children, so the propagated decision is available when a
    child's own status is considered. A decided row never changes. -/
def propagate (p : Flags) (s : Flags) (i : Nat) :=
  if p i = missing then s
  else if s (p i) = 1 then if s i = 2 then set s i 1 else s else s

def invalidate (p : Flags) : Nat → Nat → Flags → Flags
  | 0, _, s => s
  | n+1, i, s => invalidate p n (i+1) (propagate p s i)

def update (p : Flags) (size i answer : Nat) (s : Flags) : Flags :=
  if i < size then
    if s i = 2 then
      if answer = 0 then validate p size i s
      else if answer = 1 then invalidate p (size-(i+1)) (i+1) (set s i 1) else s
    else s
  else s

def ref (m : Memory) (a : Args) :=
  update (parent m a) a.size (index m a) (target m a) (flags m a)

def verdict (m : Memory) (a : Args) : Nat :=
  if index m a < a.size then 0 else Status.INVALID_UNKNOWN_BLOCK

abbrev View (a : Args) := OptimisticStore (StoreSize.parameters a.preset) (forkToEthLib a.fork)

/-- A cached payload edge contracts the non-payload blocks skipped by ETHLIB.
    Among optimistic rows, a chain consists of its head followed by the
    optimistic part of the parent's chain. A previously invalidated payload
    cannot have a still optimistic child in a consistent optimistic store. -/
structure Projection (m : Memory) (a : Args) (st : View a) where
  pending : List Nat
  chain : Nat → List Root
  listed : st.optimisticRoots = pending.map (root m a)
  covers : ∀ i, i ∈ pending ↔ i < a.size ∧ flags m a i = 2
  path : ∀ i, i ∈ pending → st.payloadChain (root m a i) = .ok (chain i)
  clean : ∀ i, i ∈ pending → parent m a i ≠ missing → flags m a (parent m a i) ≠ 1
  link : ∀ i, i ∈ pending → ∀ j, j ∈ pending →
    (root m a j ∈ chain i ↔ j = i ∨
      (parent m a i ≠ missing ∧ flags m a (parent m a i) = 2 ∧
       root m a j ∈ chain (parent m a i)))

variable {m : Memory} {a : Args} {st : View a}

private theorem Projection.before (v : Projection m a st) (he : Entry m a)
    {i j : Nat} (hi : i ∈ v.pending) (hj : j ∈ v.pending)
    (h : root m a j ∈ v.chain i) : j ≤ i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases (v.link i hi j hj).mp h with rfl | ⟨edge,hp,mem⟩
    · exact Nat.le_refl _
    have live := ((v.covers i).mp hi).1
    have lt := (he.order i live).resolve_left edge
    exact Nat.le_trans (ih _ lt ((v.covers _).mpr ⟨Nat.lt_trans lt live,hp⟩) mem) (Nat.le_of_lt lt)

private theorem validPath (v : Projection m a st) (he : Entry m a)
    (n i : Nat) (hi : i ∈ v.pending) (enough : i < n)
    (s : Flags) (same : ∀ k, k ≤ i → s k = flags m a k)
    (j : Nat) (hj : j ∈ v.pending) :
    validate (parent m a) n i s j = 2 ↔ s j = 2 ∧ root m a j ∉ v.chain i := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    rw [validate,v.link i hi j hj]
    by_cases edge : parent m a i = missing
    · by_cases eq : j = i <;> simp [edge,set,eq]
    have lt := (he.order i ((v.covers i).mp hi).1).resolve_left edge
    have keep (k : Nat) (hk : k ≤ parent m a i) : set s i 0 k = flags m a k := by
      rw [set,ite_eq_right (by omega),same k (by omega)]
    rw [ite_eq_right edge,keep _ (Nat.le_refl _)]
    by_cases pending : flags m a (parent m a i) = 2
    · have next := (v.covers _).mpr ⟨Nat.lt_trans lt ((v.covers i).mp hi).1,pending⟩
      rw [ite_eq_left pending, ih _ next (by omega) _ keep]
      by_cases eq : j = i <;> simp [set,eq,edge,pending]
    · rw [ite_eq_right pending]
      by_cases eq : j = i <;> simp [set,eq,edge,pending]


private def afterBad (v : Projection m a st) (first j : Nat) : Nat :=
  if flags m a j = 2 ∧ root m a first ∈ v.chain j then 1 else flags m a j

private theorem badStep (v : Projection m a st) (he : Entry m a)
    (first : Nat) (hf : first ∈ v.pending) (i : Nat) (lt : first < i) (hi : i < a.size)
    (s : Flags) (prev : ∀ k, k < i → s k = afterBad v first k) (now : s i = flags m a i) :
    propagate (parent m a) s i i = afterBad v first i := by
  by_cases hp : flags m a i = 2
  case neg =>
    simp [propagate,afterBad,now,hp]
  have live := (v.covers _).mpr ⟨hi,hp⟩
  have ne : first ≠ i := by omega
  unfold propagate afterBad
  simp only [v.link i live first hf]
  by_cases edge : parent m a i = missing
  · simp [edge,ne,now]
  have lp := (he.order i hi).resolve_left edge
  rw [ite_eq_right edge,prev _ lp]
  have clean := v.clean i live edge
  by_cases pp : flags m a (parent m a i) = 2
  · by_cases h : root m a first ∈ v.chain (parent m a i) <;>
      simp [now,hp,afterBad,pp,edge,ne,h,set]
  · simp [now,hp,afterBad,pp,edge,ne,clean]

private theorem badRun (v : Projection m a st) (he : Entry m a)
    (first : Nat) (hf : first ∈ v.pending) (n i : Nat) (lt : first < i) (size : i+n = a.size)
    (s : Flags) (prev : ∀ k, k < i → s k = afterBad v first k)
    (rest : ∀ k, i ≤ k → s k = flags m a k) :
    ∀ k, k < a.size → invalidate (parent m a) n i s k = afterBad v first k := by
  induction n generalizing i s with
  | zero =>
    rw [invalidate]
    exact fun k h => prev k (by omega)
  | succ n ih =>
    rw [invalidate]
    have other (j : Nat) (hne : j ≠ i) : propagate (parent m a) s i j = s j := by
      unfold propagate
      split
      · rfl
      split
      · split
        · exact ite_eq_right hne
        · rfl
      · rfl
    apply ih _ (by omega) (by omega)
    · intro k hk
      by_cases eq : k = i
      · subst k; exact badStep v he first hf i lt (by omega) s prev (rest _ (Nat.le_refl _))
      · rw [other k eq,prev k (by omega)]
    · intro k hk
      rw [other k (by omega), rest k (by omega)]

private theorem invalidPath (v : Projection m a st) (he : Entry m a)
    (i : Nat) (hi : i ∈ v.pending) (j : Nat) (hj : j ∈ v.pending) :
    invalidate (parent m a) (a.size-(i+1)) (i+1) (set (flags m a) i 1) j = 2 ↔
      root m a i ∉ v.chain j := by
  obtain ⟨li,si⟩ := (v.covers i).mp hi
  obtain ⟨lj,sj⟩ := (v.covers j).mp hj
  have prev (k : Nat) (hk : k < i+1) : set (flags m a) i 1 k = afterBad v i k := by
    by_cases eq : k = i
    · subst k
      have self := (v.link i hi i hi).mpr (Or.inl rfl)
      simp [set,afterBad,si,self]
    have no : ¬(flags m a k = 2 ∧ root m a i ∈ v.chain k) := by
      rintro ⟨p,h⟩
      have := v.before he ((v.covers k).mpr ⟨by omega,p⟩) hi h
      omega
    simp [set,afterBad,eq,no]
  rw [badRun v he i hi _ _ (by omega) (by omega) _ prev
    (fun k hk => ite_eq_right (by omega)) j lj]
  by_cases h : root m a i ∈ v.chain j <;> simp [afterBad,sj,h]


def remaining (m : Memory) (a : Args) (s : Flags) (l : List Nat) :=
  (l.filter (fun j => s j == 2)).map (root m a)

private theorem validFilter (v : Projection m a st) (he : Entry m a)
    (i : Nat) (hi : i ∈ v.pending) (l : List Nat) (sub : ∀ j ∈ l, j ∈ v.pending) :
    ((l.map (root m a)).filter fun r => !(v.chain i).contains r) =
      remaining m a (validate (parent m a) a.size i (flags m a)) l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hj := sub j (by simp)
    have eq := validPath v he a.size i hi ((v.covers i).mp hi).1 (flags m a) (fun _ _ => rfl) j hj
    have status := ((v.covers j).mp hj).2
    have tail := ih (fun k h => sub k (List.mem_cons_of_mem _ h))
    unfold remaining at tail ⊢
    simp at tail
    by_cases mem : root m a j ∈ v.chain i
    · have no : validate (parent m a) a.size i (flags m a) j ≠ 2 := fun h => (eq.mp h).2 mem
      simp [mem,no,tail]
    · have yes := eq.mpr ⟨status,mem⟩
      simp [mem,yes,tail]

private theorem invalidFilter (v : Projection m a st) (he : Entry m a)
    (i : Nat) (hi : i ∈ v.pending) (l : List Nat) (sub : ∀ j ∈ l, j ∈ v.pending) :
    ((l.map (root m a)).filterMapM fun r => do
      return if (← st.payloadChain r).contains (root m a i) then none else some r) =
    .ok (remaining m a (invalidate (parent m a) (a.size-(i+1)) (i+1) (set (flags m a) i 1)) l) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hj := sub j (by simp)
    have eq := invalidPath v he i hi j hj
    have tail := ih (fun k h => sub k (List.mem_cons_of_mem _ h))
    rw [List.map_cons,List.filterMapM_cons]
    simp only [v.path j hj,bind,Except.bind,pure,Except.pure] at tail ⊢
    unfold remaining at tail ⊢
    simp at tail
    by_cases mem : root m a i ∈ v.chain j
    · have no := mt eq.mp (fun h => h mem)
      simp [mem,no,tail]
    · have yes := eq.mpr mem
      simp [mem,yes,tail]

def Agrees (m : Memory) (a : Args) (st : View a) (v : Projection m a st) : Prop :=
  index m a ∈ v.pending →
    let final := {st with optimisticRoots := remaining m a (ref m a) v.pending}
    (target m a = 0 → st.onValidPayload (root m a (index m a)) = .ok final) ∧
    (target m a = 1 → st.onInvalidatedPayload (root m a (index m a)) = .ok final)

theorem agrees (he : Entry m a) (v : Projection m a st) : Agrees m a st v := by
  intro hi
  obtain ⟨live,pending⟩ := (v.covers _).mp hi
  constructor
  · intro good
    simp only [ref,update,ite_eq_left live,ite_eq_left pending,good,ite_true,
      OptimisticStore.onValidPayload,v.path _ hi,bind,Except.bind,pure,Except.pure]
    rw [v.listed,validFilter v he _ hi _ (fun _ h => h)]
  · intro bad
    simp only [ref,update,ite_eq_left live,ite_eq_left pending,bad,reduceCtorEq,ite_false,
      ite_true,OptimisticStore.onInvalidatedPayload]
    rw [v.listed,invalidFilter v he _ hi _ (fun _ h => h)]
    rfl


/-- Only live payload decision words may change in the store. -/
def Realizes (m : Memory) (a : Args) (s : Flags) (f : Memory) :=
  (∀ i, i < a.size → HoldsU64 f (cell a i) (s i)) ∧
  ∀ q, ¬Mutable a q → f q = m q

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 f a.out (verdict m a) ∧
  (∀ i, i < a.size → HoldsU64 f (cell a i) (ref m a i)) ∧
  (∀ q, ¬Writable a q → f q = m q) ∧
  ∀ st : View a, ∀ v : Projection m a st, Agrees m a st v

def spec : Spec Args where
  name := "lantern_store_payload_status"
  entry := Entry
  readable := fun _ a => Readable a
  writable := fun _ a => Writable a
  state := fun _ a => Within a.store a.extent
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.StorePayloadStatus
