import LanternReference.GetAncestor

namespace Lantern.Reference.GetAncestor

open Lantern.Models Lantern.Contract
open Ancestor (Args index payload code target height parent inherited row offset walk missing)

set_option maxHeartbeats 700000

variable {a : Args} {m n : Memory} {p : Nat}

/-- The early layout uses two local node records and a slot between them. -/
def inner (a : Args) (p : Nat) : Args :=
  if a.fork = .gloas then a else {a with node := p, slot := p+16, out := p+24}

@[simp] theorem store (a : Args) (p : Nat) : (inner a p).store = a.store := by unfold inner; split <;> rfl
@[simp] theorem size (a : Args) (p : Nat) : (inner a p).size = a.size := by unfold inner; split <;> rfl
@[simp] theorem extent (a : Args) (p : Nat) : (inner a p).extent = a.extent := by unfold inner; split <;> rfl
@[simp] theorem fork (a : Args) (p : Nat) : (inner a p).fork = a.fork := by unfold inner; split <;> rfl
@[simp] theorem preset (a : Args) (p : Nat) : (inner a p).preset = a.preset := by unfold inner; split <;> rfl
@[simp] theorem shape (a : Args) (p : Nat) : (inner a p).shape = a.shape := by simp [Args.shape]

theorem byte {p q b : Nat} (hf : Fits p b) (l : p ≤ q) (h : q+8 ≤ p+b)
    {j : Nat} (hj : j < 8) : Within p b (addr (q+j)) := by
  unfold Fits at hf
  simp only [Within,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : q+j < 2^64)]
  omega

theorem word {p q b : Nat} (hf : Fits p b) (l : p ≤ q) (h : q+8 ≤ p+b)
    (eq : ∀ x, Within p b x → n x = m x) : u64At n q = u64At m q :=
  GetMaxPayloadGasLimit.u64At_congr fun _ hj => eq _ (byte hf l h hj)

structure Inputs (m n : Memory) (a : Args) (p : Nat) : Prop where
  bytes : ∀ x, Within a.store a.extent x → n x = m x
  idx : index n (inner a p) = index m a
  val : payload n (inner a p) = initial m a
  tgt : target n (inner a p) = target m a

structure Local (a : Args) (p : Nat) : Prop where
  fit : Fits p 40
  align : p % 8 = 0
  apart : Apart p 40 a.store a.extent

theorem direct (he : Entry m a) (g : a.fork = .gloas)
    (eq : ∀ x, Readable a x → n x = m x) (p : Nat) : Inputs m n a p := by
  have w : width a = 16 := by simp [width,g]
  have hf := he.nodeFit
  rw [w] at hf
  have hn : ∀ x, Within a.node 16 x → n x = m x := fun x h =>
    eq x (.inr (.inl (w.symm ▸ h)))
  refine ⟨fun x h => eq x (.inl h),?_,?_,?_⟩
  · simp only [index,inner,g,↓reduceIte]
    exact word hf (by omega) (by omega) hn
  · simp only [initial,payload,inner,g,↓reduceIte]
    exact word hf (by omega) (by omega) hn
  · simp only [target,inner,g,↓reduceIte]
    exact word he.slotFit (by omega) (by omega) (fun x h => eq x (.inr (.inr h)))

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
  have eq : Ancestor.row (inner a p) i = Ancestor.row a i := by simp [Ancestor.row,offset]
  simp only [height,parent,inherited,eq,fork]
  exact ⟨word he.storeFit (by omega) (by omega) h.bytes,word he.storeFit (by omega) (by omega) h.bytes,
    by split; exact word he.storeFit (by omega) (by omega) h.bytes; rfl⟩

theorem Inputs.entry (h : Inputs m n a p) (he : Entry m a) (hl : a.fork ≠ .gloas → Local a p) :
    Ancestor.Entry n (inner a p) := by
  have lo := room he
  have arg :
      Fits (inner a p).node 16 ∧ (inner a p).node % 8 = 0 ∧
      Fits (inner a p).slot 8 ∧ (inner a p).slot % 8 = 0 ∧
      Fits (inner a p).out 16 ∧ (inner a p).out % 8 = 0 ∧
      Apart (inner a p).out 16 (inner a p).store (inner a p).extent ∧
      Apart (inner a p).out 16 (inner a p).node 16 ∧
      Apart (inner a p).out 16 (inner a p).slot 8 := by
    by_cases g : a.fork = .gloas
    · have w : width a = 16 := by simp [width,g]
      rw [show inner a p = a by simp [inner,g]]
      exact ⟨by simpa only [w] using he.nodeFit,he.nodeAligned,he.slotFit,he.slotAligned,
        by simpa only [w] using he.outFits,he.outAligned,by simpa only [w] using he.apartStore,
        by simpa only [w] using he.apartNode,by simpa only [w] using he.apartSlot⟩
    · obtain ⟨fit,al,sep⟩ := hl g
      unfold Fits at fit
      unfold Apart at sep
      simp only [inner,ite_eq_right g,Fits,Apart]
      exact ⟨by omega,al,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨nf,na,sf,sa,ofit,oa,as',an,asl⟩ := arg
  refine ⟨by simpa using he.storeFit,by simpa using he.storeAligned,nf,na,sf,sa,ofit,oa,as',an,asl,
    ?_,?_,?_,by simpa [offset] using he.room,?_,?_,?_,?_,?_⟩
  · rw [store,extent]
    exact (word he.storeFit (Nat.le_refl _) (by omega : a.store+8 ≤ a.store+a.extent) h.bytes).trans he.extent
  · rw [store]
    exact (word he.storeFit (q := a.store+264) (by omega) (by omega) h.bytes).trans he.blocks
  · rw [store,size]
    exact (word he.storeFit (q := a.store+272) (by omega) (by omega) h.bytes).trans he.count
  · rw [h.idx,size]; exact he.current
  · rw [h.val]; exact he.valid
  · rw [h.val,fork]; intro ng; simp [initial,ng]
  · rw [size]; intro i hi; rw [(h.row he hi).2.1]; exact he.order i hi
  · rw [size]; intro i hi; rw [(h.row he hi).2.1,(h.row he hi).2.2]; exact he.status i hi

theorem Inputs.answer (h : Inputs m n a p) (he : Entry m a) :
    Ancestor.ref n (inner a p) = ref m a := by
  have same : ∀ fuel i v, i < a.size →
      walk n (inner a p) fuel i v = walk m a fuel i v := by
    intro fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih =>
      intro i v hi
      obtain ⟨heightEq,parentEq,statusEq⟩ := h.row he hi
      rw [walk,walk,heightEq,h.tgt,parentEq,statusEq]
      split
      · rfl
      split
      · rfl
      next edge => exact ih _ _ (Nat.lt_trans ((he.order i hi).resolve_left edge) hi)
  rw [Ancestor.ref,ref,h.idx,h.val,size]
  exact same _ _ _ he.current

theorem Inputs.gloas (h : Inputs m n a p) (he : Entry m a) (g : a.fork = .gloas)
    {s : Nat} {f : Memory} (ok : Ancestor.result n (inner a p) s f)
    (pres : ∀ x, Writable a x → n x = m x) : result m a s f := by
  unfold Ancestor.result at ok
  rw [h.answer he] at ok
  refine ⟨ok.1,?_,?_,agrees he⟩
  · intro i q hit
    obtain ⟨live,valid,w,z⟩ := ok.2.1 i q hit
    simp only [inner,g,↓reduceIte] at live w z
    exact ⟨live,valid,w,fun _ => z⟩
  · intro miss x hx
    rw [ok.2.2.1 miss]; exact pres x hx

theorem Inputs.early (h : Inputs m n a p) (he : Entry m a) (g : a.fork ≠ .gloas)
    {s : Nat} {f z : Memory} (ok : Ancestor.result n (inner a p) s f)
    (hit : s = 0 → u64At z a.out = u64At f (p+24))
    (miss : s ≠ 0 → ∀ x, Writable a x → z x = m x) : result m a s z := by
  unfold Ancestor.result at ok
  rw [h.answer he] at ok
  refine ⟨ok.1,?_,?_,agrees he⟩
  · intro i q ans
    obtain ⟨live,valid,w,_⟩ := ok.2.1 i q ans
    simp only [inner,ite_eq_right g] at live w
    have zero : s = 0 := by rw [ok.1,ans]; rfl
    exact ⟨live,valid,⟨w.1,(hit zero).trans w.2⟩,fun isG => (g isG).elim⟩
  · intro ans; apply miss; rw [ok.1,ans]; decide

def loc (sp : Address) (d : Nat) := sp.toNat + d

def Slots (sp : Address) (n : Memory) (xs : List (Nat × Address)) :=
  ∀ x ∈ xs, u64At n (loc sp x.1) = x.2.toNat

theorem location {sp : Address} {cap d : Nat} (hf : Fits sp.toNat cap) (hd : d+8 ≤ cap) :
    (sp + addr d).toNat = loc sp d ∧ Fits (loc sp d) 8 := by
  unfold Fits at hf
  unfold loc addr Fits
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : d < 2^64),
    Nat.mod_eq_of_lt (by omega : sp.toNat+d < 2^64)]
  exact ⟨rfl,by omega⟩

theorem address (sp : Address) (d : Nat) : addr (loc sp d) = sp + addr d := by
  unfold loc addr
  simp [BitVec.ofNat_add]

theorem Slots.cons {sp : Address} {cap d : Nat} {xs : List (Nat × Address)}
    {v : Address} (h : Slots sp m xs) (fit : Fits sp.toNat cap) (_hd : d+8 ≤ cap)
    (sep : ∀ x ∈ xs, x.1+8 ≤ cap ∧ (x.1+8 ≤ d ∨ d+8 ≤ x.1))
    (w : Ancestor.Write m (loc sp d) v.toNat n) :
    Slots sp n ((d,v)::xs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact w.holds.2
  · obtain ⟨le,apart⟩ := sep _ hx
    refine Eq.trans (word (location fit le).2 (Nat.le_refl _) (Nat.le_refl _) ?_) (h _ hx)
    intro q hq
    apply w.frame
    unfold Within loc at hq ⊢
    omega

theorem Slots.keep {sp : Address} {cap d : Nat} {xs : List (Nat × Address)}
    (h : Slots sp m xs) (fit : Fits sp.toNat cap)
    (sep : ∀ x ∈ xs, x.1+8 ≤ cap ∧ (x.1+8 ≤ d ∨ d+16 ≤ x.1))
    (eq : ∀ x, ¬Within (loc sp d) 16 x → n x = m x) : Slots sp n xs := by
  intro x hx
  obtain ⟨le,apart⟩ := sep _ hx
  refine Eq.trans (word (location fit le).2 (Nat.le_refl _) (Nat.le_refl _) ?_) (h _ hx)
  intro q hq
  apply eq
  unfold Within loc at hq ⊢
  omega

theorem minWidth (a : Args) : 8 ≤ width a := by unfold width; split <;> decide

theorem Inputs.pack (g : a.fork ≠ .gloas)
    (eq : ∀ x, Within a.store a.extent x → n x = m x)
    (i : u64At n p = index m a) (v : u64At n (p+8) = 2) (t : u64At n (p+16) = target m a) :
    Inputs m n a p := by
  refine ⟨eq,?_,?_,?_⟩ <;> simp only [inner,initial,ite_eq_right g,index,payload,target] <;> assumption

theorem publicWords {z : Memory} {z' : Memory}
    (he : Entry m a) (h : Inputs m z a p) (h' : Inputs n z' a p)
    (same : ∀ x, Readable a x → m x = n x) :
    (∀ d, d+8 ≤ (inner a p).extent →
        u64At z ((inner a p).store+d) = u64At z' ((inner a p).store+d)) ∧
    target z (inner a p) = target z' (inner a p) ∧ index z (inner a p) = index z' (inner a p) := by
  simp only [h.idx,h'.idx,h.tgt,h'.tgt,store,extent]
  refine ⟨?_,?_,?_⟩
  · intro d hd
    exact word he.storeFit (by omega) (by omega)
      (fun x w => (h.bytes x w).trans ((same x (.inl w)).trans (h'.bytes x w).symm))
  · exact word he.slotFit (Nat.le_refl _) (Nat.le_refl _) (fun x w => same x (.inr (.inr w)))
  · have := minWidth a
    exact word he.nodeFit (Nat.le_refl _) (by omega) (fun x w => same x (.inr (.inl w)))

theorem outSpan {x : Address} (g : a.fork ≠ .gloas → Within (p+24) 16 x → False)
    (w : Within (inner a p).out 16 x) : Writable a x := by
  by_cases isG : a.fork = .gloas
  · simpa only [Writable,inner,width,isG,↓reduceIte] using w
  · exact (g isG (by simpa only [inner,ite_eq_right isG] using w)).elim

theorem readSpan {x : Address} (g : a.fork ≠ .gloas → Within p 24 x → False)
    (w : Ancestor.Readable (inner a p) x) : Readable a x := by
  by_cases isG : a.fork = .gloas
  · simpa only [Readable,Ancestor.Readable,inner,width,isG,↓reduceIte] using w
  · simp only [Ancestor.Readable,inner,ite_eq_right isG] at w
    rcases w with st|other
    · exact .inl st
    · apply False.elim; apply g isG; unfold Within at *; omega

theorem publicAnswer {z : Memory}
    (he : Entry m a) (he' : Entry n a) (h : Inputs m z a p)
    (same : ∀ x, Readable a x → m x = n x) : ref m a = ref n a := by
  have hp (x) (w : Within a.node (width a) x) := same x (.inr (.inl w))
  have hw := minWidth a
  have h' : Inputs n z a p := by
    refine ⟨fun x w => (h.bytes x w).trans (same x (.inl w)),?_,?_,?_⟩
    · exact h.idx.trans (word he.nodeFit (Nat.le_refl _) (by omega) hp)
    · rw [h.val,initial,initial]
      split
      · next g =>
        have wide : width a = 16 := by simp [width,g]
        exact word he.nodeFit (by omega) (by omega) hp
      · rfl
    · exact h.tgt.trans (word he.slotFit (Nat.le_refl _) (Nat.le_refl _) (fun x w => same x (.inr (.inr w))))
  exact (h.answer he).symm.trans (h'.answer he')


end Lantern.Reference.GetAncestor
