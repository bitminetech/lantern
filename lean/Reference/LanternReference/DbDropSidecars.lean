import LanternReference.SeenSize
import LanternReference.GetBalanceAfterWithdrawals

namespace Lantern.Reference.DbDropSidecars

open Lantern.Models Lantern.Contract

/-- Db descriptors and the public, segment-aligned slot at which retention resumes. -/
structure Args where
  preset : Preset
  db : Nat
  request : Nat
  extent : Nat
  slots : Nat
  first : Nat
  stop : Nat
  cutoff : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.db,a.request]
def limit (a : Args) := min a.cutoff a.stop
def count (a : Args) := limit a - a.first
def row (a : Args) (i : Nat) := a.db + a.slots + 104*i
def field (a : Args) (i : Nat) := row a i + 40

structure Entry (m : Memory) (a : Args) : Prop where
  dbFit : Fits a.db a.extent
  dbAligned : a.db % 8 = 0
  requestFit : Fits a.request 8
  requestAligned : a.request % 8 = 0
  apart : Apart a.db a.extent a.request 8
  extentEq : u64At m a.db = a.extent
  firstEq : u64At m (a.db+8) = a.first
  endEq : u64At m (a.db+16) = a.stop
  slotsEq : u64At m (a.db+24) = a.slots
  cutoffEq : u64At m a.request = a.cutoff
  segment : a.cutoff % 8192 = 0
  ordered : a.first ≤ a.stop
  header : 64 ≤ a.slots
  aligned : a.slots % 8 = 0
  room : a.slots + 104*(a.stop-a.first) ≤ a.extent

def Readable (a : Args) (p : Address) := Within a.db a.extent p ∨ Within a.request 8 p

def Writable (a : Args) (p : Address) := ∃ i < count a, Within (field a i) 48 p

/-- Decode the same storage words as DbFind with the pinned ETHLIB little-endian decoder.
The database index is Lantern-local. A whole expired sidecar record spans bytes [40,88). -/
def ref (m : Memory) (a : Args) (p : Address) : Prop :=
  let read := fun q => SeenSize.ethRead m q 8
  ∃ i < min (read a.request) (read (a.db+16)) - read (a.db+8),
    Within (a.db + read (a.db+24) + 104*i + 40) 48 p

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ (∀ p, ref m a p → f p = 0) ∧ (∀ p, ¬ref m a p → f p = m p)

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "lantern_db_drop_sidecars"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.db a.extent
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
  change result m a status m' at h
  rw [h.1]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂




variable {a : Args} {m f g : Memory}

theorem agreement (he : Entry m a) : ref m a = Writable a := by
  funext p
  simp only [ref,SeenSize.ethRead_eq,← show ∀ p, u64At m p = readLE m p 8 from fun _ => rfl,
    he.cutoffEq,he.endEq,he.firstEq,he.slotsEq]
  rfl

theorem bounds (he : Entry m a) : a.db+a.extent ≤ 2^64 ∧ 64 ≤ a.slots ∧
    a.slots + 104*count a ≤ a.extent ∧ count a < 2^64 ∧ a.first < 2^64 ∧
    a.stop < 2^64 ∧ a.cutoff < 2^64 ∧ limit a < 2^64 := by
  have fit := he.dbFit
  unfold Fits at fit
  have := he.room
  have := he.header
  have := he.endEq ▸ GetBalanceAfterWithdrawals.u64At_lt m (a.db+16)
  have := he.cutoffEq ▸ GetBalanceAfterWithdrawals.u64At_lt m a.request
  have := he.ordered
  unfold count limit
  omega

theorem layout (he : Entry m a) {i : Nat} (hi : i < count a) :
    a.db ≤ field a i ∧ field a i + 48 ≤ a.db + a.extent ∧ field a i % 8 = 0 := by
  have := bounds he
  have := he.dbAligned
  have := he.aligned
  unfold field row
  omega

theorem allow {i d : Nat} (hi : i < count a) (hd : d+8 ≤ 48) (p)
    (h : Within (field a i+d) 8 p) : Writable a p := by
  refine ⟨i,hi,?_⟩
  unfold Within at *
  omega

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q

private theorem readLE_inj (m m' : Memory) (a b : Nat) :
    ∀ w, readLE m' a w = readLE m b w → ∀ i < w, m' (addr (a + i)) = m (addr (b + i))
  | 0, _, _, hi => by omega
  | w + 1, heq, i, hi => by
    have ih := readLE_inj m m' (a + 1) (b + 1) w
    have hb1 : (byteAt m' a).toNat < 256 := (byteAt m' a).toBitVec.isLt
    have hb2 : (byteAt m b).toNat < 256 := (byteAt m b).toBitVec.isLt
    simp only [readLE] at heq
    have hhead : (byteAt m' a).toNat = (byteAt m b).toNat := by omega
    have htail : readLE m' (a + 1) w = readLE m (b + 1) w := by omega
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      exact congrArg UInt8.toBitVec (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hhead))
    | succ j =>
      have hj := ih htail j (by omega)
      rwa [show a + (j + 1) = (a + 1) + j by omega, show b + (j + 1) = (b + 1) + j by omega]



structure Clear (m : Memory) (a : Args) (f : Memory) (n d : Nat) : Prop where
  frame : ∀ p, ¬Writable a p → f p = m p
  rows : ∀ i < n, ∀ p, Within (field a i) 48 p → f p = 0
  part : ∀ p, Within (field a n) d p → f p = 0

theorem start (m : Memory) (a : Args) : Clear m a m 0 0 :=
  ⟨fun _ _ => rfl, fun _ h => by omega, fun p h => by unfold Within at h;omega⟩

theorem extend {n d : Nat} (h : Clear m a f n d) (hn : n < count a) (hd : d+8 ≤ 48)
    (w : Write f (field a n+d) 0 g) : Clear m a g n (d+8) := by
  have zero (p) (hp : Within (field a n+d) 8 p) : g p = 0 := by
    unfold Within at hp
    let i := p.toNat - (field a n+d)
    have hw : readLE g (field a n+d) 8 = readLE (fun _ => 0) 0 8 := w.holds.2
    have hh := readLE_inj _ _ _ _ 8 hw i (by unfold i;omega)
    rw [show field a n+d+i = p.toNat by unfold i;omega] at hh
    simpa [addr] using hh
  have keep (p) (hp : f p = 0) : g p = 0 := by
    by_cases inside : Within (field a n+d) 8 p
    · exact zero p inside
    · exact (w.frame _ inside).trans hp
  refine ⟨fun p hp => (w.frame _ (fun hw => hp (allow hn hd _ hw))).trans (h.frame p hp),
    fun i hi p hp => keep _ (h.rows i hi p hp),?_⟩
  intro p hp
  by_cases inside : Within (field a n+d) 8 p
  · exact zero p inside
  · apply keep
    apply h.part
    unfold Within at *
    omega

theorem advance {n : Nat} (h : Clear m a f n 48) : Clear m a f (n+1) 0 := by
  refine ⟨h.frame,?_,fun _ hp => by unfold Within at hp;omega⟩
  intro i hi
  by_cases eq : i = n
  · subst i;exact h.part
  · exact h.rows i (by omega)

theorem after (he : Entry m a) (h : Clear m a f (count a) 0) : Post m a 0 f := by
  refine ⟨⟨rfl,?_,?_⟩,h.frame⟩
  · rw [agreement he]
    rintro p ⟨i,hi,hp⟩
    exact h.rows i hi p hp
  · rw [agreement he];exact h.frame
theorem cwWithin {base len off j : Nat} (hf : Fits base len) (le : off+8 ≤ len)
    (hj : j < 8) : Within base len (addr (base+off) + addr j) := by
  unfold Fits at hf
  unfold Within addr
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def Access (a : Args) (write : Bool) (p : Address) : Prop :=
  ∀ j : Nat, j < 8 → if write then Writable a (p + addr j) else Readable a (p + addr j)


theorem mark (he : Entry m a) {i : Nat} (hi : i < count a) (d : Nat) (hd : d+8 ≤ 48) :
    Access a true (addr (field a i+d)) := by
  intro j hj
  have := bounds he
  have := layout he hi
  exact ⟨i,hi,cwWithin (show Fits (field a i) 48 by unfold Fits;omega) hd hj⟩

end Lantern.Reference.DbDropSidecars
