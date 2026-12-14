import LanternReference.DbSize

/-! The two fixed PartRefs in Db. The containing allocation and its other
fields belong to the caller. Offsets in the output are relative to the Db base. -/

namespace Lantern.Reference.DbLayout

open Lantern.Models Lantern.Contract

abbrev layoutOffset : Nat := 24
abbrev layoutBytes : Nat := 32

structure Args where
  preset : Preset
  room : Nat
  db : Nat
  extent : Nat
  deriving DecidableEq, Repr

def Args.layout (a : Args) : Nat := a.db + layoutOffset

def argsList (a : Args) : List Nat := [a.room, a.layout]

structure Parts where
  slotsOffset : Nat
  slotsCount : Nat
  rootsOffset : Nat
  rootsCount : Nat
  deriving DecidableEq, Repr

def parts (slots roots : Nat) : Parts :=
  ⟨DbSize.fixedBytes, slots, DbSize.fixedBytes + slots * DbSize.slotStride, roots⟩

def Parts.words (p : Parts) : List Nat :=
  [p.slotsOffset, p.slotsCount, p.rootsOffset, p.rootsCount]

def Parts.wellFormed (p : Parts) (extent : Nat) : Prop :=
  p.slotsOffset = DbSize.fixedBytes ∧
  p.slotsOffset % 8 = 0 ∧ p.rootsOffset % 8 = 0 ∧
  p.slotsOffset + p.slotsCount * DbSize.slotStride = p.rootsOffset ∧
  p.rootsCount.isPowerOfTwo ∧ p.rootsOffset + p.rootsCount * DbSize.rootStride ≤ extent

theorem wellFormed {s r extent : Nat} (hRoom : DbSize.accepts s r)
    (hExtent : DbSize.exactSize s r ≤ extent) : (parts s r).wellFormed extent := by
  refine ⟨rfl, (show 64 % 8 = 0 by decide), ?_, rfl, hRoom.1, ?_⟩
  · change (64 + s * 104) % 8 = 0
    omega
  · change 64 + s * 104 + r * 8 ≤ extent
    change r * 8 + s * 104 + 64 ≤ extent at hExtent
    omega

theorem rootOffset_lt {s r : Nat} (hRoom : DbSize.accepts s r) :
    (parts s r).rootsOffset < 2 ^ 64 := by
  change 64 + s * 104 < 2 ^ 64
  have h := hRoom.2
  change r * 8 + s * 104 + 64 < 2 ^ 64 at h
  omega

def roomSlots (m : Memory) (a : Args) : Nat := u64At m a.room
def roomRoots (m : Memory) (a : Args) : Nat := u64At m (a.room + 8)

def entry (m : Memory) (a : Args) : Prop :=
  a.room % 8 = 0 ∧ Fits a.room 16 ∧
  a.db % 8 = 0 ∧ Fits a.db a.extent ∧ Apart a.room 16 a.db a.extent ∧
  u64At m a.db = a.extent ∧ DbSize.accepts (roomSlots m a) (roomRoots m a) ∧
  DbSize.exactSize (roomSlots m a) (roomRoots m a) ≤ a.extent

theorem extent_ge {m : Memory} {a : Args} (h : entry m a) : 72 ≤ a.extent :=
  Nat.le_trans (DbSize.positiveSize _ _ h.2.2.2.2.2.2.1) h.2.2.2.2.2.2.2

theorem layoutFits {m : Memory} {a : Args} (h : entry m a) : Fits a.layout layoutBytes := by
  have he := extent_ge h
  have hf := h.2.2.2.1
  unfold Fits at hf ⊢
  change a.db + 24 + 32 ≤ 2 ^ 64
  omega

theorem layoutWithin {m : Memory} {a : Args} (h : entry m a) {p : Address}
    (hp : Within a.layout layoutBytes p) : Within a.db a.extent p := by
  have he := extent_ge h
  obtain ⟨hl, hh⟩ := hp
  change a.db + 24 ≤ p.toNat at hl
  change p.toNat < a.db + 24 + 32 at hh
  exact ⟨by omega, by omega⟩

def readable (_m : Memory) (a : Args) (p : Address) : Prop := Within a.room 16 p
def writable (_m : Memory) (a : Args) (p : Address) : Prop := Within a.layout layoutBytes p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  let p := parts (roomSlots m a) (roomRoots m a)
  status = Status.OK ∧ p.wellFormed a.extent ∧
  HoldsU64 m' a.layout p.slotsOffset ∧
  HoldsU64 m' (a.layout + 8) p.slotsCount ∧
  HoldsU64 m' (a.layout + 16) p.rootsOffset ∧
  HoldsU64 m' (a.layout + 24) p.rootsCount

def spec : Spec Args where
  name := "lantern_db_layout"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ actions => actions = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  change result m a status m' at h
  rw [h.1]
  decide

/-- The preparation check shared by both callers precedes all layout writes. -/
def prepare (slots roots : UInt64) (extent : Nat) : Nat × Nat × Option Parts :=
  match DbSize.checkedSize slots roots with
  | .error _ => (Status.INVALID_OVERFLOW, 0, none)
  | .ok needed =>
    if needed.toNat ≤ extent then
      (Status.OK, needed.toNat, some (parts slots.toNat roots.toNat))
    else (Status.BUFFER_TOO_SMALL, needed.toNat, none)

theorem prepare_ok_iff {slots roots : UInt64} {extent need : Nat} {p : Parts} :
    prepare slots roots extent = (Status.OK, need, some p) ↔
      DbSize.accepts slots.toNat roots.toNat ∧
      need = DbSize.exactSize slots.toNat roots.toNat ∧ need ≤ extent ∧
      p = parts slots.toNat roots.toNat := by
  unfold prepare
  rw [DbSize.checkedSize_eq]
  unfold DbSize.accepts
  by_cases h : roots.toNat.isPowerOfTwo ∧ DbSize.exactSize slots.toNat roots.toNat < 2 ^ 64
  · rw [ite_eq_left h]
    change (if (UInt64.ofNat (DbSize.exactSize slots.toNat roots.toNat)).toNat ≤ extent then
      (Status.OK, (UInt64.ofNat (DbSize.exactSize slots.toNat roots.toNat)).toNat,
        some (parts slots.toNat roots.toNat))
      else (Status.BUFFER_TOO_SMALL, (UInt64.ofNat (DbSize.exactSize slots.toNat roots.toNat)).toNat, none)) = _ ↔ _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h.2]
    by_cases hn : DbSize.exactSize slots.toNat roots.toNat ≤ extent
    · simp only [ite_eq_left hn, h, true_and, Prod.mk.injEq, Option.some.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, hn, rfl⟩
      · rintro ⟨rfl, _, rfl⟩
        exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hn]
      constructor
      · intro he
        have he' : Status.BUFFER_TOO_SMALL = Status.OK := congrArg Prod.fst he
        exact (by decide : Status.BUFFER_TOO_SMALL ≠ Status.OK) he' |>.elim
      · rintro ⟨_, rfl, hfit, _⟩
        exact (hn hfit).elim
  · rw [ite_eq_right h]
    constructor
    · intro he
      have he' : Status.INVALID_OVERFLOW = Status.OK := congrArg Prod.fst he
      exact (by decide : Status.INVALID_OVERFLOW ≠ Status.OK) he' |>.elim
    · intro he
      exact (h he.1).elim

end Lantern.Reference.DbLayout
