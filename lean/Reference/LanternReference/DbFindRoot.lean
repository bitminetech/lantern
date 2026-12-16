import LanternReference.DbFind
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.DbFindRoot

open Lantern.Models Lantern.Contract

abbrev Args := DbFind.Args
abbrev argsList := DbFind.argsList
abbrev missing := DbFind.missing
abbrev found := DbFind.ref
abbrev first (m : Memory) (a : Args) := u64At m (a.table+8)

/-- Occupied buckets point at slots strictly before the exclusive end slot.
The caller provides the extent independently of the index header. -/
structure Entry (m : Memory) (a : Args) extends DbFind.Entry m a where
  live : ∀ i, i < a.count → DbFind.stored m a i ≠ 0 →
    first m a + DbFind.index m a i < u64At m (a.table+16)

/-- The caller reads the result word after the callee has written it. -/
def Readable (a : Args) (p : Address) := DbFind.Readable a p ∨ Within a.out 8 p
abbrev Writable (a : Args) := Within a.out 8

def ref (m : Memory) (a : Args) :=
  let n := DbFind.ref m a
  if n = missing then missing else n + SeenSize.ethRead m (a.table+8) 8

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_db_find_root"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_db_find"]
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 40
    | .arm64, _, _ => 16
    | .riscv64, _, _ => 32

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

variable {m n : Memory} {a : Args}

theorem expected (m : Memory) (a : Args) :
    ref m a = if found m a = missing then missing else found m a + first m a := by
  unfold ref
  rw [SeenSize.ethRead_eq]
  rfl

theorem Entry.bounds (he : Entry m a) :
    found m a = missing ∨ found m a + first m a < missing := by
  have aux (k i : Nat) (hi : i < a.count) :
      DbFind.search m a i k = missing ∨ DbFind.search m a i k + first m a < missing := by
    induction k generalizing i with
    | zero => exact .inl rfl
    | succ k ih =>
      rw [DbFind.more]
      split
      · exact .inl rfl
      rename_i nz
      split
      · have := he.live i hi nz
        have := SeenSize.u64At_lt m (a.table+16)
        unfold missing DbFind.missing
        right
        omega
      exact ih _ (Nat.mod_lt _ he.positive)
  unfold found
  rw [DbFind.ref_eq _ _ he.toEntry]
  exact aux _ _ (Nat.mod_lt _ he.positive)

theorem Entry.foundLt (he : Entry m a) : found m a < 2^64 := by
  have h := he.bounds
  unfold missing DbFind.missing at h
  omega

theorem Entry.refLt (he : Entry m a) : ref m a < 2^64 := by
  rw [expected]
  have h := he.bounds
  unfold missing DbFind.missing at *
  split <;> omega

theorem Entry.firstFit (he : Entry m a) : Fits (a.table+8) 8 := by
  have := he.tableFit
  have := he.headerFit
  unfold Fits at *
  omega

theorem Entry.readFirst (he : Entry m a) (p : Address) (hp : Within (a.table+8) 8 p) :
    DbFind.Readable a p := by
  have := he.headerFit
  left
  unfold Within at *
  omega

theorem Entry.apart (he : Entry m a) {q : Address} (hq : DbFind.Readable a q) : ¬Writable a q := by
  have := he.apartTable
  have := he.apartQuery
  unfold DbFind.Readable Writable Apart Within at *
  omega

def Inputs (m n : Memory) (a : Args) := ∀ p, DbFind.Readable a p → m p = n p

theorem Inputs.table (h : Inputs m n a) (he : Entry m a) {d : Nat} (hd : d+8 ≤ a.extent) :
    u64At m (a.table+d) = u64At n (a.table+d) := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply h
  left
  have := he.tableFit
  unfold Within Fits at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Inputs.query (h : Inputs m n a) (he : Entry m a) {d : Nat} (hd : d+8 ≤ 32) :
    u64At m (a.query+d) = u64At n (a.query+d) := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply h
  right
  have := he.queryFit
  unfold Within Fits at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Inputs.bucket (h : Inputs m n a) (he : Entry m a) {i : Nat} (hi : i < a.count) :
    DbFind.stored m a i = DbFind.stored n a i := by
  unfold DbFind.stored DbFind.bucket
  rw [Nat.add_assoc]
  exact h.table he (DbFind.fitBucket he.toEntry hi)

theorem Inputs.child (h : Inputs m n a) (he : Entry m a) : DbFind.Entry n a := by
  have := he.headerFit
  exact { he.toEntry with
    slotsEq := (h.table he (by omega)).symm.trans he.slotsEq
    rootsEq := (h.table he (by omega)).symm.trans he.rootsEq
    countEq := (h.table he (by omega)).symm.trans he.countEq
    valid := fun i hi => (h.bucket he hi) ▸ he.valid i hi }

theorem Inputs.same (h : Inputs m n a) (he : Entry m a) : found m a = found n a := by
  have aux (k i : Nat) (hi : i < a.count) :
      DbFind.search m a i k = DbFind.search n a i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      have hb := h.bucket he hi
      rw [DbFind.more,DbFind.more,← hb]
      by_cases z : DbFind.stored m a i = 0
      · rw [ite_eq_left z,ite_eq_left z]
      have ix : DbFind.index n a i = DbFind.index m a i := by unfold DbFind.index;rw [hb]
      have row (d : Nat) (hd : d+8 ≤ 32) :
          u64At m (DbFind.slot a (DbFind.index m a i)+d) =
          u64At n (DbFind.slot a (DbFind.index m a i)+d) := by
        have := DbFind.fitRow he.toEntry hi z
        unfold DbFind.slot
        simp only [Nat.add_assoc]
        exact h.table he (by omega)
      simp only [DbFind.hit,DbFind.matchesRoot,ix,ih _ (Nat.mod_lt (i+1) he.positive),
        h.query he (by decide : 0+8 ≤ 32),h.query he (by decide : 8+8 ≤ 32),
        h.query he (by decide : 16+8 ≤ 32),h.query he (by decide : 24+8 ≤ 32),
        row 0 (by decide),row 8 (by decide),row 16 (by decide),row 24 (by decide)]
  have start : DbFind.start m a = DbFind.start n a :=
    congrArg (· % a.count) (h.query he (by decide : 0+8 ≤ 32))
  unfold found
  rw [DbFind.ref_eq _ _ he.toEntry,DbFind.ref_eq _ _ (h.child he),start]
  exact aux _ _ (Nat.mod_lt _ he.positive)

end Lantern.Reference.DbFindRoot
