import LanternReference.CheckpointBlock

namespace Lantern.Reference.CheckpointBlock
open Lantern.Models Lantern.Contract
open Ancestor (index payload code target height parent inherited row offset walk missing Readable Writable)
open GetAncestor (word)
open ComputeStartSlotAtEpoch (log2SlotsPerEpoch shiftLimit)

set_option maxHeartbeats 800000

variable {a : Args} {m n : Memory} {p : Nat}

def inner (a : Args) (p : Nat) : Args := {a with slot := p}

def high (m : Memory) (a : Args) := target m a >>> shiftLimit a.preset
def scaled (m : Memory) (a : Args) := target m a <<< log2SlotsPerEpoch a.preset

theorem checked (m : Memory) (a : Args) :
    (match raw m a with | .ok x => some x.toNat | .error _ => none) =
    if high m a = 0 then some (scaled m a) else none := by
  have pe : StoreSize.parameters a.preset = ComputeStartSlotAtEpoch.toEthLibPreset a.preset := by
    cases a.preset <;> rfl
  unfold raw
  rw [pe]
  exact ComputeStartSlotAtEpoch.ref_eq_if _ _ (ComputeStartSlotAtEpoch.u64At_lt _ _)

theorem under (h : high m a = 0) : ∃ slot, raw m a = .ok slot ∧ slot.toNat = scaled m a := by
  have e := checked m a
  rw [ite_eq_left h] at e
  cases hv : raw m a with
  | ok x => exact ⟨x,rfl,by simpa [hv] using e⟩
  | error => simp [hv] at e

theorem lowLt (h : high m a = 0) : scaled m a < 2^64 := by
  obtain ⟨v,_,e⟩ := under h
  rw [← e]
  exact v.toBitVec.isLt

theorem overflow (he : Entry m a) (h : high m a ≠ 0)
    (pres : ∀ x, Writable a x → n x = m x) : result m a 4 n := by
  have e := checked m a
  rw [ite_eq_right h] at e
  refine ⟨?_,?_,fun _ => pres,agrees he⟩
  · unfold expected ref
    cases hv : raw m a with
    | ok x => simp [hv] at e
    | error => rfl
  · intro i v hit
    unfold ref at hit
    cases hv : raw m a <;> simp [hv,Except.map] at e hit

structure Inputs (m n : Memory) (a : Args) (p : Nat) : Prop where
  bytes : ∀ x, Within a.store a.extent x → n x = m x
  idx : index n (inner a p) = index m a
  val : payload n (inner a p) = 2
  tgt : target n (inner a p) = scaled m a

theorem inputs (he : Entry m a) (eq : ∀ x, Readable a x → n x = m x)
    (hs : u64At n p = scaled m a) : Inputs m n a p := by
  have hn : ∀ x, Within a.node 16 x → n x = m x := fun x h => eq x (.inr (.inl h))
  refine ⟨fun x h => eq x (.inl h),?_,?_,hs⟩
  · exact word he.nodeFit (q := a.node) (Nat.le_refl _) (by omega) hn
  · rw [← he.pendingNode]; exact word he.nodeFit (q := a.node+8) (by omega) (by omega) hn

theorem room (he : Entry m a) : 2224 ≤ a.extent := by
  have h := he.room
  unfold offset Ancestor.start at h
  omega

theorem rowFit (he : Entry m a) {i : Nat} (hi : i < a.size) :
    row a i + 264 ≤ a.store + a.extent := by
  have h := Nat.mul_le_mul_right (Ancestor.stride a.preset) hi
  rw [Nat.succ_mul] at h
  have lo : 264 ≤ Ancestor.stride a.preset := by cases a.preset <;> decide
  have cap := he.room
  unfold row
  unfold offset Ancestor.start at cap ⊢
  omega

theorem Inputs.row (h : Inputs m n a p) (he : Entry m a) {i : Nat} (hi : i < a.size) :
    height n (inner a p) i = height m a i ∧ parent n (inner a p) i = parent m a i ∧
    inherited n (inner a p) i = inherited m a i := by
  have fit := rowFit he hi
  have lo : a.store ≤ Ancestor.row a i := Nat.le_add_right _ _
  have eq : Ancestor.row (inner a p) i = Ancestor.row a i := by rfl
  simp only [height,parent,inherited,eq,show (inner a p).fork = a.fork by rfl]
  exact ⟨word he.storeFit (by omega) (by omega) h.bytes,word he.storeFit (by omega) (by omega) h.bytes,
    by split; exact word he.storeFit (by omega) (by omega) h.bytes; rfl⟩


theorem Inputs.entry (h : Inputs m n a p) (he : Entry m a)
    (fit : Fits p 8) (align : p % 8 = 0) (sep : Apart a.out 16 p 8) :
    Ancestor.Entry n (inner a p) := by
  have lo := room he
  refine ⟨he.storeFit,he.storeAligned,he.nodeFit,he.nodeAligned,fit,align,he.outFits,he.outAligned,
    he.apartStore,he.apartNode,sep,?_,?_,?_,he.room,h.idx ▸ he.current,by rw [h.val]; decide,fun _ => h.val,?_,?_⟩
  · exact (word he.storeFit (Nat.le_refl _) (by omega : a.store+8 ≤ a.store+a.extent) h.bytes).trans he.extent
  · exact (word he.storeFit (q := a.store+264) (by omega) (by omega) h.bytes).trans he.blocks
  · exact (word he.storeFit (q := a.store+272) (by omega) (by omega) h.bytes).trans he.count
  · intro i hi; rw [(h.row he hi).2.1]; exact he.order i hi
  · intro i hi; rw [(h.row he hi).2.1,(h.row he hi).2.2]; exact he.status i hi

theorem Inputs.answer (h : Inputs m n a p) (he : Entry m a) (s : high m a = 0) :
    ref m a = .ok (Ancestor.ref n (inner a p)) := by
  obtain ⟨slot,e,lo⟩ := under s
  have same : ∀ fuel i v, i < a.size →
      walk n (inner a p) fuel i v = visit m a slot fuel i v := by
    intro fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih =>
      intro i v hi
      obtain ⟨heightEq,parentEq,statusEq⟩ := h.row he hi
      rw [walk,visit,heightEq,h.tgt,lo,parentEq,statusEq]
      split
      · rfl
      split
      · rfl
      next edge => exact ih _ _ (Nat.lt_trans ((he.order i hi).resolve_left edge) hi)
  rw [ref,e,Ancestor.ref,h.idx,h.val]
  exact congrArg Except.ok (same _ _ _ he.current).symm

theorem Inputs.finish (h : Inputs m n a p) (he : Entry m a) (s : high m a = 0)
    {status : Nat} {f : Memory} (ok : Ancestor.result n (inner a p) status f)
    (pres : ∀ x, Writable a x → n x = m x) : result m a status f := by
  refine ⟨?_,?_,?_,agrees he⟩
  · rw [expected,h.answer he s]; exact ok.1
  · intro j q hit
    rw [h.answer he s] at hit
    exact ok.2.1 j q (Except.ok.inj hit)
  · intro bad x hx
    have none : Ancestor.ref n (inner a p) = none := by
      rw [ok.1] at bad
      cases e : Ancestor.ref n (inner a p) with
      | none => rfl
      | some => rw [e] at bad; exact (bad rfl).elim
    rw [ok.2.2.1 none]; exact pres x hx

theorem epoch {m n : Memory} (he : Entry m a) (same : ∀ x, Readable a x → m x = n x) :
    target m a = target n a :=
  word he.slotFit (Nat.le_refl _) (Nat.le_refl _) (fun x w => same x (.inr (.inr w)))

theorem publicWords {z : Memory} {z' : Memory}
    (he : Entry m a) (h : Inputs m z a p) (h' : Inputs n z' a p)
    (same : ∀ x, Readable a x → m x = n x) :
    (∀ d, d+8 ≤ (inner a p).extent →
        u64At z ((inner a p).store+d) = u64At z' ((inner a p).store+d)) ∧
    target z (inner a p) = target z' (inner a p) ∧ index z (inner a p) = index z' (inner a p) := by
  simp only [h.idx,h'.idx,h.tgt,h'.tgt,show (inner a p).store = a.store by rfl,show (inner a p).extent = a.extent by rfl]
  refine ⟨?_,?_,?_⟩
  · intro d hd
    exact word he.storeFit (by omega) (by omega)
      (fun x w => (h.bytes x w).trans ((same x (.inl w)).trans (h'.bytes x w).symm))
  · unfold scaled; rw [epoch he same]
  · exact word he.nodeFit (Nat.le_refl _) (by omega) (fun x w => same x (.inr (.inl w)))



@[simp] theorem shape (a : Args) (p : Nat) : (inner a p).shape = a.shape := rfl
@[simp] theorem extent (a : Args) (p : Nat) : (inner a p).extent = a.extent := rfl
@[simp] theorem store (a : Args) (p : Nat) : (inner a p).store = a.store := rfl

theorem highWord (m : Memory) (a : Args) :
    addr (target m a) >>> shiftLimit a.preset = addr (high m a) := by
  apply BitVec.eq_of_toNat_eq
  have u : target m a < 2^64 := SeenSize.u64At_lt ..
  have z : high m a < 2^64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) u
  simp only [addr,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt z]
  rfl

theorem scaleWord (m : Memory) (a : Args) :
    addr (target m a) <<< log2SlotsPerEpoch a.preset = addr (scaled m a) := by
  apply BitVec.eq_of_toNat_eq
  have u : target m a < 2^64 := SeenSize.u64At_lt ..
  simp only [addr,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt u]
  rfl

theorem highNe (h : high m a ≠ 0) : addr (high m a) ≠ 0 := by
  have z : high m a < 2^64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (SeenSize.u64At_lt ..)
  intro eq
  have t := congrArg BitVec.toNat eq
  rw [addr, BitVec.toNat_ofNat,Nat.mod_eq_of_lt z] at t
  exact h t

end Lantern.Reference.CheckpointBlock
