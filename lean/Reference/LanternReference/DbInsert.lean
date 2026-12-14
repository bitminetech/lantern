import LanternReference.SeenSize
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.DbInsert

open Lantern.Models Lantern.Contract

structure Args where
  preset : Preset
  db : Nat
  root : Nat
  value : Nat
  extent : Nat
  roots : Nat
  count : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.db,a.root,a.value]
abbrev table (a : Args) := a.db+a.roots
abbrev slot (a : Args) (i : Nat) := table a + i*8

def Readable (a : Args) (q : Address) :=
  Within (a.db+40) 16 q ∨ Within a.root 8 q ∨ Within a.value 8 q ∨ Within (table a) (a.count*8) q

structure Entry (m : Memory) (a : Args) : Prop where
  dbFit : Fits a.db a.extent
  dbAligned : a.db % 8 = 0
  rootsEq : u64At m (a.db+40) = a.roots
  countEq : u64At m (a.db+48) = a.count
  rootsAligned : a.roots % 8 = 0
  header : 64 ≤ a.roots
  room : a.roots+a.count*8 ≤ a.extent
  power : ∃ w, a.count = 2^w
  rootFit : Fits a.root 32
  rootAligned : a.root % 8 = 0
  valueFit : Fits a.value 8
  valueAligned : a.value % 8 = 0
  rootApart : Apart a.db a.extent a.root 32
  valueApart : Apart a.db a.extent a.value 8
  nonzero : u64At m a.value ≠ 0
  free : ∃ i, i < a.count ∧ u64At m (slot a i) = 0

/-- The Db layout is internal. ETHLIB decodes the little-endian root prefix,
the probe table and the one-based slot value. -/
def probe (m : Memory) (a : Args) (j : Nat) : Nat :=
  (SeenSize.ethRead m a.root 8 + j) % a.count

def distance (m : Memory) (a : Args) (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if SeenSize.ethRead m (slot a (probe m a j)) 8 = 0 then 0 else distance m a (j+1) n + 1

def steps (m : Memory) (a : Args) := distance m a 0 a.count
def dest (m : Memory) (a : Args) := slot a (probe m a (steps m a))
def ref (m : Memory) (a : Args) := (dest m a, SeenSize.ethRead m a.value 8)

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' (ref m a).1 (ref m a).2

def spec : Spec Args where
  name := "lantern_db_insert"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun m a x => Within (dest m a) 8 x
  state := fun _ a x => Within a.db a.extent x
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


variable {m : Memory} {a : Args}

theorem Entry.positive (h : Entry m a) : 0 < a.count := by
  obtain ⟨i,hi,_⟩ := h.free
  omega

theorem Entry.countLt (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt _ _

theorem Entry.headFit (h : Entry m a) : Fits (a.db+40) 16 := by
  have := h.dbFit
  have := h.room
  have := h.header
  unfold Fits at *
  omega

theorem Entry.tableFit (h : Entry m a) : Fits (table a) (a.count*8) := by
  have := h.dbFit
  have := h.room
  unfold Fits table at *
  omega

theorem Entry.probeLt (h : Entry m a) (j : Nat) : probe m a j < a.count :=
  Nat.mod_lt _ h.positive

theorem Entry.slotFit (h : Entry m a) {i : Nat} (hi : i < a.count) : Fits (slot a i) 8 := by
  have := h.tableFit
  unfold Fits slot at *
  omega

theorem Entry.slotAligned (h : Entry m a) (i : Nat) : slot a i % 8 = 0 := by
  have := h.dbAligned
  have := h.rootsAligned
  unfold slot table
  omega

theorem Entry.cycle (h : Entry m a) : ∃ j, j < a.count ∧ u64At m (slot a (probe m a j)) = 0 := by
  obtain ⟨i,hi,empty⟩ := h.free
  let x := SeenSize.ethRead m a.root 8
  have lt := Nat.mod_lt x h.positive
  have eq (j : Nat) : probe m a j = (x % a.count + j) % a.count := (Nat.mod_add_mod x _ j).symm
  by_cases before : x % a.count ≤ i
  · refine ⟨i-x%a.count,by omega,?_⟩
    rw [eq,Nat.add_sub_of_le before,Nat.mod_eq_of_lt hi,empty]
  · refine ⟨a.count+i-x%a.count,by omega,?_⟩
    rw [eq,Nat.add_sub_of_le (by omega),Nat.add_mod_left,Nat.mod_eq_of_lt hi,empty]

theorem firstFree (m : Memory) (a : Args) (j n : Nat)
    (room : ∃ i, i < n ∧ u64At m (slot a (probe m a (j+i))) = 0) :
    let d := distance m a j n
    d < n ∧ u64At m (slot a (probe m a (j+d))) = 0 ∧
      ∀ i, i < d → u64At m (slot a (probe m a (j+i))) ≠ 0 := by
  induction n generalizing j with
  | zero => obtain ⟨_,h,_⟩ := room; omega
  | succ n ih =>
    dsimp only
    rw [distance,SeenSize.ethRead_eq]
    by_cases zero : readLE m (slot a (probe m a j)) 8 = 0
    · rw [ite_eq_left zero]
      exact ⟨by omega,zero,by intro i hi;omega⟩
    rw [ite_eq_right zero]
    have rest : ∃ i, i < n ∧ u64At m (slot a (probe m a (j+1+i))) = 0 := by
      obtain ⟨i,hi,eq⟩ := room
      cases i with
      | zero => exact (zero eq).elim
      | succ i => exact ⟨i,by omega,by rw [show j+1+i = j+(i+1) by omega];exact eq⟩
    obtain ⟨lt,free,prior⟩ := ih (j+1) rest
    refine ⟨Nat.succ_lt_succ lt,?_,?_⟩
    · rw [show j+(distance m a (j+1) n+1) = j+1+distance m a (j+1) n by omega]
      exact free
    intro i hi
    cases i with
    | zero => exact zero
    | succ i =>
      rw [show j+(i+1) = j+1+i by omega]
      exact prior i (by omega)

theorem Entry.stepsSpec (h : Entry m a) :
    steps m a < a.count ∧ u64At m (dest m a) = 0 ∧
      ∀ i, i < steps m a → u64At m (slot a (probe m a i)) ≠ 0 := by
  simpa only [steps,dest,Nat.zero_add] using firstFree m a 0 a.count (by simpa only [Nat.zero_add] using h.cycle)

theorem Entry.mask (h : Entry m a) (v : Nat) :
    addr v &&& (addr a.count - 1) = addr (v % a.count) := by
  have pos := h.positive
  have sub : addr a.count - 1 = addr (a.count-1) := by
    have eq : addr (a.count-1) + 1 = addr a.count := by
      change addr (a.count-1) + addr 1 = _
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel pos]
    exact (congrArg (fun v => v - 1) eq.symm).trans (BitVec.add_sub_cancel _ _)
  rw [sub,← BitVec.ofNat_and]
  obtain ⟨w,hw⟩ := h.power
  rw [hw,Nat.and_two_pow_sub_one_eq_mod]

theorem Entry.first (h : Entry m a) :
    addr (u64At m a.root) &&& (addr a.count - 1) = addr (probe m a 0) := by
  rw [h.mask,probe,SeenSize.ethRead_eq]
  rfl

theorem Entry.next (h : Entry m a) (j : Nat) :
    (addr (probe m a j) + 1) &&& (addr a.count - 1) = addr (probe m a (j+1)) := by
  change (addr (probe m a j) + addr 1) &&& _ = _
  rw [← BitVec.ofNat_add,h.mask,probe,probe,Nat.mod_add_mod,Nat.add_assoc]

theorem slot_eq (a : Args) (i : Nat) :
    addr (table a) + (addr i <<< 3) = addr (slot a i) := by
  rw [show addr i <<< 3 = addr i * addr 8 by bv_omega,← BitVec.ofNat_mul,← BitVec.ofNat_add]


theorem Entry.destFit (h : Entry m a) : Fits (dest m a) 8 :=
  h.slotFit (h.probeLt _)

theorem Entry.rootWord (h : Entry m a) : Fits a.root 8 := by
  have := h.rootFit
  unfold Fits at *
  omega

theorem Entry.hit (h : Entry m a) {j : Nat} (hj : j ≤ steps m a) :
    u64At m (slot a (probe m a j)) = 0 ↔ j = steps m a := by
  constructor
  · intro hz
    exact Nat.le_antisymm hj (Nat.le_of_not_lt (fun hlt => h.stepsSpec.2.2 j hlt hz))
  · rintro rfl
    exact h.stepsSpec.2.1

theorem Entry.wordZero (h : Entry m a) {j : Nat} (hj : j ≤ steps m a) :
    addr (u64At m (slot a (probe m a j))) = 0 ↔ j = steps m a := by
  rw [← h.hit hj]
  constructor
  · intro eq
    have hx := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)] at hx
    exact hx
  · intro eq;rw [eq];rfl

theorem Entry.destWithin (h : Entry m a) (q : Address) (hq : Within (dest m a) 8 q) :
    Within (table a) (a.count*8) q := by
  have := h.probeLt (steps m a)
  unfold Within dest slot at *
  omega

theorem Entry.slotWithin (h : Entry m a) (j : Nat) (q : Address)
    (hq : Within (slot a (probe m a j)) 8 q) : Readable a q := by
  refine Or.inr (Or.inr (Or.inr ?_))
  have := h.probeLt j
  unfold Within slot at *
  omega

theorem Entry.writeResult {m' : Memory} (_h : Entry m a)
    (eq : u64At m' (dest m a) = u64At m a.value) : result m a Status.OK m' := by
  unfold result ref
  rw [SeenSize.ethRead_eq]
  exact ⟨rfl,SeenSize.u64At_lt m _,eq⟩

theorem positionsAgree {m₁ m₂ : Memory} (h : Entry m₁ a)
    (eq : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    (∀ i, probe m₁ a i = probe m₂ a i) ∧ steps m₁ a = steps m₂ a := by
  have root : u64At m₁ a.root = u64At m₂ a.root := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    refine eq _ (Or.inr (Or.inl ?_)) (fun e => e)
    have := h.rootFit
    unfold Fits at this
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have start (i : Nat) : probe m₁ a i = probe m₂ a i := by
    simp only [probe,SeenSize.ethRead_eq]
    unfold u64At at root
    rw [root]
  refine ⟨start,?_⟩
  have scan (n i : Nat) : distance m₁ a i n = distance m₂ a i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      have cell : u64At m₁ (slot a (probe m₁ a i)) = u64At m₂ (slot a (probe m₁ a i)) := by
        apply GetMaxPayloadGasLimit.u64At_congr
        intro j hj
        refine eq _ (h.slotWithin i _ ?_) (fun e => e)
        have := h.slotFit (h.probeLt i)
        unfold Fits at this
        unfold Within
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega
      unfold u64At at cell
      rw [distance,distance,SeenSize.ethRead_eq,SeenSize.ethRead_eq,cell,start,ih]
  exact scan a.count 0

end Lantern.Reference.DbInsert
