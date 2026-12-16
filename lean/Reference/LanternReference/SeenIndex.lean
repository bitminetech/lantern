import LanternReference.SeenProbe

namespace Lantern.Reference.SeenIndex

open Lantern.Models Lantern.Contract
open SeenProbe (Key keyAt hash members Represents)

structure Args where
  preset : Preset
  seen : Nat
  extent : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.seen]

def Args.base (a : Args) : SeenProbe.Args := ⟨a.preset,a.seen,a.extent,0,0⟩

structure Entry (m : Memory) (a : Args) : Prop where
  geom : SeenKeyRoom.SeenGeometry m a.seen a.extent

/-- Only header fields and the ordered EthLib-decoded numeric keys are
inputs. No invariant on the old index or on key uniqueness is needed. -/
structure Layout where
  slots : Nat
  table : Nat
  keys : Nat
  count : Nat
  digest : Nat → Address

def layout (m : Memory) (a : Args) : Layout :=
  let b := a.base
  ⟨SeenProbe.slots m b,SeenProbe.table m b,SeenProbe.keys m b,SeenProbe.count m b,
    fun i => if i < SeenProbe.count m b then hash (keyAt m b i) else 0⟩

def Layout.row (l : Layout) (i : Nat) := l.keys+i*32
def Layout.mask (l : Layout) := addr l.slots - 1
def Layout.slot (l : Layout) (h : Address) := h &&& l.mask
def Layout.cell (l : Layout) (i : Nat) := l.table+i*4
def Layout.next (l : Layout) (h : Address) := l.slot h + 1

abbrev Index := Nat → Nat
def empty : Index := fun _ => 0
def place (t : Index) (j v : Nat) : Index := fun k => if k = j then v else t k

/-- Exactly n occupied cells, stopping at the first empty one. -/
inductive Probe (l : Layout) (t : Index) : Address → Nat → Address → Prop
  | hit {h} : t (l.slot h).toNat = 0 → Probe l t h 0 h
  | more {h n r} : t (l.slot h).toNat ≠ 0 → Probe l t (l.next h) n r → Probe l t h (n+1) r

/-- Each insertion publishes its one-based key number, in input order.
The list records every collision count and terminal hash. -/
inductive Fill (l : Layout) : Nat → Index → List (Nat × Address) → Index → Prop
  | done {t} : Fill l l.count t [] t
  | step {i t n h tail u} : i < l.count → Probe l t (l.digest i) n h →
      n < l.slots → Fill l (i+1) (place t (l.slot h).toNat (i+1)) tail u →
      Fill l i t ((n,h)::tail) u

def Inside (l : Layout) (p : Address) := Within l.table (l.slots*4) p

def ref (m : Memory) (a : Args) (f : Memory) :=
  let l := layout m a
  (∃ log t, Fill l 0 empty log t ∧ ∀ j, j < l.slots → u32At f (l.cell j) = t j) ∧
  members f a.base = members m a.base ∧ ∀ p, ¬Inside l p → f p = m p

theorem preserves_ethlib {m a f s} (rep : Represents m a.base s) (h : ref m a f) :
    Represents f a.base s := by
  intro k hk
  rw [h.2.1]
  exact rep k hk

def Readable (a : Args) (p : Address) := Within a.seen a.extent p
abbrev Writable := Readable

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ ref m a f

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "lantern_seen_index"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ => Writable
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

variable {m f : Memory} {a : Args} {l : Layout} {t u : Index} {i n : Nat}

structure Valid (l : Layout) (a : Args) : Prop where
  fits : Fits a.seen a.extent
  fixed : a.seen + 112 ≤ l.table
  index : l.table + l.slots*4 ≤ l.keys
  rows : l.row l.count ≤ a.seen + a.extent
  countLt : l.count < 2^31
  room : l.count < l.slots
  power : l.slots.isPowerOfTwo

theorem Entry.valid (he : Entry m a) : Valid (layout m a) a := by
  have g := he.geom
  have h₁ := g.fixedBeforeIndex
  have h₂ := g.indexFits
  have h₃ := g.keysFit
  have h₄ := g.bitsFit
  have h₅ := g.blocksFit
  have h₆ := g.rootsFit
  have h₇ := g.headersFit
  have h₈ := g.capacityLimit
  have hl := Nat.le_nextPowerOfTwo (2 * SeenKeyRoom.keyCapacity (u64At m (a.seen+8)) (u64At m (a.seen+24)))
  have hp := Nat.isPowerOfTwo_nextPowerOfTwo (2 * SeenKeyRoom.keyCapacity (u64At m (a.seen+8)) (u64At m (a.seen+24)))
  have pos : 0 < SeenSize.indexSlots (SeenKeyRoom.keyCapacity (u64At m (a.seen+8)) (u64At m (a.seen+24))) := by
    obtain ⟨k,h⟩ := hp
    unfold SeenSize.indexSlots
    rw [h]
    exact Nat.two_pow_pos _
  unfold SeenSize.indexBytes roundUp8 SeenSize.indexStride at h₂
  unfold SeenSize.fixedBytes at h₁
  unfold SeenKeyRoom.stride SeenSize.keyStride at h₃
  refine ⟨g.extentFits,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [layout,Layout.row,SeenProbe.table,SeenProbe.slots,SeenProbe.keys,SeenProbe.count,
      Args.base,g.indexSlots]
  · omega
  · omega
  · omega
  · unfold SeenKeyRoom.keyCapacity SeenKeyRoom.stride SeenSize.keyStride SeenKeyRoom.keyLimit SeenSize.keysLimit at h₈
    omega
  · unfold SeenSize.indexSlots
    unfold SeenSize.indexSlots at pos
    unfold SeenKeyRoom.keyCapacity SeenKeyRoom.stride SeenSize.keyStride at hl pos ⊢
    omega
  · exact hp


theorem Valid.slotsLt (v : Valid l a) : l.slots < 2^64 := by
  obtain ⟨hf,_,hi,hr,_⟩ := v
  unfold Fits at hf
  unfold Layout.row at hr
  omega

theorem Valid.slotMod (v : Valid l a) (h : Address) : (l.slot h).toNat = h.toNat % l.slots := by
  have hl := v.slotsLt
  have hp := v.room
  have em : l.mask = addr (l.slots - 1) := by
    unfold Layout.mask addr
    exact BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (show 1 ≤ l.slots by omega)
  rw [Layout.slot,BitVec.toNat_and,em,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨k,hk⟩ := v.power
  rw [hk,Nat.and_two_pow_sub_one_eq_mod]

theorem Valid.slotLt (v : Valid l a) (h : Address) : (l.slot h).toNat < l.slots := by
  rw [v.slotMod]
  exact Nat.mod_lt _ (Nat.zero_lt_of_lt v.room)

theorem Valid.advance (v : Valid l a) (h : Address) :
    (l.slot (l.next h)).toNat = if (l.slot h).toNat+1 = l.slots then 0 else (l.slot h).toNat+1 := by
  have := v.slotLt h
  have := v.slotsLt
  rw [v.slotMod,Layout.next,BitVec.toNat_add,show (1 : Address).toNat = 1 by decide,Nat.mod_eq_of_lt (by omega : (l.slot h).toNat + 1 < 2^64)]
  split
  · rename_i eq;rw [eq,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

def distance (l : Layout) (h : Address) (j : Nat) :=
  let k := (l.slot h).toNat
  if k ≤ j then j-k else l.slots-k+j

theorem probe (v : Valid l a) {j} (hj : j < l.slots) (free : t j = 0) (h : Address) :
    ∃ n r, Probe l t h n r ∧ n < l.slots := by
  have go (b : Nat) (h : Address) (hb : distance l h j ≤ b) :
      ∃ n r, Probe l t h n r ∧ n ≤ b := by
    induction b generalizing h with
    | zero =>
      have := v.slotLt h
      have eq : (l.slot h).toNat = j := by unfold distance at hb;dsimp only at hb;split at hb <;> omega
      exact ⟨_,_,.hit (by rwa [eq]),Nat.le_refl _⟩
    | succ b ih =>
      by_cases z : t (l.slot h).toNat = 0
      · exact ⟨_,_,.hit z,Nat.zero_le _⟩
      have ne : (l.slot h).toNat ≠ j := fun e => z (e.symm ▸ free)
      have := v.slotLt h
      have lt : distance l (l.next h) j ≤ b := by
        simp only [distance,v.advance] at hb ⊢
        split at hb <;> split <;> split <;> omega
      obtain ⟨n,r,p,le⟩ := ih _ lt
      exact ⟨_,_,.more z p,Nat.succ_le_succ le⟩
  have := v.slotLt h
  have d : distance l h j < l.slots := by simp only [distance]; split <;> omega
  obtain ⟨n,r,p,le⟩ := go _ h (Nat.le_refl _)
  exact ⟨n,r,p,Nat.lt_of_le_of_lt le d⟩

/-- Unused positions witness termination even if every hash collides. -/
theorem plan (v : Valid l a) : ∃ log u, Fill l 0 empty log u := by
  have go (k i : Nat) (eq : i+k = l.count) (t : Index)
      (free : List Nat) (nd : free.Nodup) (size : k < free.length)
      (ok : ∀ j ∈ free, j < l.slots ∧ t j = 0) : ∃ log u, Fill l i t log u := by
    induction k generalizing i t free with
    | zero => simp only [Nat.add_zero] at eq;subst i;exact ⟨_,_,.done⟩
    | succ k ih =>
      have mem := List.getElem_mem (l := free) (n := 0) (by omega)
      obtain ⟨hj,hz⟩ := ok _ mem
      obtain ⟨n,h,p,hl⟩ := probe v hj hz (l.digest i)
      let r := (l.slot h).toNat
      have sz : k < (free.erase r).length := by
        by_cases e : r ∈ free
        · rw [List.length_erase_of_mem e];omega
        · rw [List.erase_of_not_mem e];omega
      have new (j) (hm : j ∈ free.erase r) : j < l.slots ∧ place t r (i+1) j = 0 := by
        obtain ⟨ne,prev⟩ := nd.mem_erase_iff.mp hm
        simpa only [place,ite_eq_right ne] using ok j prev
      obtain ⟨tail,u,q⟩ := ih (i+1) (by omega) _ _ (.erase r nd) sz new
      exact ⟨_,_,.step (by omega) p hl q⟩
  exact go l.count 0 (by omega) empty (List.range l.slots) List.nodup_range
    (by rw [List.length_range];exact v.room) (fun _ hm => ⟨List.mem_range.mp hm,rfl⟩)

end Lantern.Reference.SeenIndex
