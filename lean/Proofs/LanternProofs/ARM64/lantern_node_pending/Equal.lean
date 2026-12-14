import LanternProofs.ARM64.lantern_node_pending.Complete

namespace Lantern.Proofs.ARM64.lantern_node_pending

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem scanAccess (e : Env) (n : Nat) (ks : List Kind) :
    (scan e n ks).flatMap Event.accesses = [] := by
  induction ks with
  | nil => rfl
  | cons k tail ih => by_cases h : n = k.number <;> simp [scan, h, atIndex, ih]

theorem prefixAccess (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (prefixEvents e m a).flatMap Event.accesses =
      if active a.fork then [⟨false, addr a.kind, 8⟩] else [] := by
  cases ha : active a.fork <;> by_cases h : u64At m a.kind = 0 <;>
    simp [prefixEvents, h, kindEvent, atIndex, scanAccess, ha]

theorem templateAccess (e : Env) (a : Args) (k : Kind) :
    (templateEvents e a k).flatMap Event.accesses = [] := by
  cases a.preset <;> by_cases h : k = .builderPayments <;> by_cases j : noJump a.fork k <;>
    simp [templateEvents, fieldEvents, atIndex, h, j, *]

theorem eventsAccess (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).flatMap Event.accesses =
      (if active a.fork then [⟨false, addr a.kind, 8⟩] else []) ++
      match selected m a with
      | none => []
      | some k =>
        (if k = .builderPayments then [] else [
          ⟨false, addr (a.state + field a.preset a.fork k), 8⟩,
          ⟨false, addr (a.state + field a.preset a.fork k + 8), 8⟩]) ++ pairWrites a ++ strideWrite a := by
  unfold events
  rw [List.flatMap_append, prefixAccess]
  cases selected m a with
  | none => rfl
  | some k =>
    by_cases h : k = .builderPayments <;>
      simp [h, templateAccess, descEvents, storeEvents, atIndex, List.append_assoc]

def WordAllowed (m : Lantern.Reference.Memory) (a : Args) (d : DataAccess) : Prop :=
  ∀ i < d.bytes, if d.write then writable m a (d.address + addr i) else readable m a (d.address + addr i)

def kindReads (a : Args) : List DataAccess :=
  if active a.fork then [⟨false, addr a.kind, 8⟩] else []

def descReads (a : Args) (k : Kind) : List DataAccess :=
  if k = .builderPayments then [] else
    [⟨false, addr (a.state + field a.preset a.fork k), 8⟩,
      ⟨false, addr (a.state + field a.preset a.fork k + 8), 8⟩]

def writes (a : Args) : List DataAccess :=
  [⟨true, addr a.out, 8⟩, ⟨true, addr (a.out + 8), 8⟩, ⟨true, addr (a.out + 16), 8⟩]

theorem footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).flatMap Event.accesses = kindReads a ++
      match selected m a with
      | none => []
      | some k => descReads a k ++ writes a := by
  rw [eventsAccess]
  cases h : selected m a with
  | none => rfl
  | some k => by_cases hk : k = .builderPayments <;>
      simp [kindReads, descReads, writes, hk, pairWrites, strideWrite,   List.append_assoc]

theorem kindAllowed (he : Entry m a) (d : DataAccess) (hd : d ∈ kindReads a) :
    WordAllowed m a d := by
  unfold kindReads at hd
  split at hd
  · have eq := List.mem_singleton.mp hd
    subst d
    intro i hi
    exact kindAllows he hi
  · exact (List.not_mem_nil hd).elim

theorem descriptorAllowed (he : Entry m a) (hk : available a.fork k = true)
    (d : DataAccess) (hd : d ∈ descReads a k) : WordAllowed m a d := by
  unfold descReads at hd
  split at hd
  · exact (List.not_mem_nil hd).elim
  · rename_i hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> intro i hi
    · exact readsAllow he hk hn (off := 0) (by decide) hi
    · exact readsAllow he hk hn (off := 8) (by decide) hi

theorem writeAllowed (he : Entry m a) (d : DataAccess) (hd : d ∈ writes a) :
    WordAllowed m a d := by
  simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> intro i hi
  · exact writesAllow he (off := 0) (by decide) hi
  · exact writesAllow he (off := 8) (by decide) hi
  · exact writesAllow he (off := 16) (by decide) hi

theorem selectedAllowed (he : Entry m a) (d : DataAccess) (which : Option Kind)
    (av : ∀ k, which = some k → available a.fork k = true)
    (hd : d ∈ match which with | none => [] | some k => descReads a k ++ writes a) :
    WordAllowed m a d := by
  cases which with
  | none => exact (List.not_mem_nil hd).elim
  | some k =>
    rcases List.mem_append.mp hd with h | h
    · exact descriptorAllowed he (av k rfl) d h
    · exact writeAllowed he d h

theorem allowed (he : Entry m a) (w : Bool) (x : Lantern.Reference.Address)
    (hx : x ∈ dataBytes e w (events e m a)) :
    if w then writable m a x else readable m a x := by
  obtain ⟨raw, _⟩ := List.mem_filter.mp hx
  obtain ⟨d, hd, hdx⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd, same⟩ := List.mem_filter.mp hd
  rw [footprint] at hd
  have allowed : WordAllowed m a d := by
    rcases List.mem_append.mp hd with kr | bd
    · exact kindAllowed he d kr
    · exact selectedAllowed he d (selected m a) (fun _ hk => (select_some hk).2) bd
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hdx
  simpa only [beq_iff_eq.mp same] using allowed j (List.mem_range.mp hj)

def LeafEvent (e : Env) (ev : Event) : Prop := ev.low = e.state.sp ∧ ev.target = none

theorem scanLeaf (e : Env) (n : Nat) (ks : List Kind) :
    ∀ ev ∈ scan e n ks, LeafEvent e ev := by
  induction ks with
  | nil => simp [scan]
  | cons k tail ih =>
    intro ev hv
    by_cases h : n = k.number <;>
      simp only [scan, h, ite_true, ite_false, List.cons_append, List.nil_append, List.mem_cons] at hv
    · rcases hv with rfl | rfl | hv
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact (List.not_mem_nil hv).elim
    · rcases hv with rfl | rfl | hv
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ih ev hv

theorem prefixLeaf (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    ∀ ev ∈ prefixEvents e m a, LeafEvent e ev := by
  intro ev hv
  cases h : active a.fork
  · simp [prefixEvents, h] at hv
  · by_cases hz : u64At m a.kind = 0
    · simp only [prefixEvents, h, ite_true, hz, List.append_nil, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact (List.not_mem_nil hv).elim
    · simp only [prefixEvents, h, ite_true, hz, ite_false, List.cons_append, List.nil_append, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact scanLeaf _ _ _ ev hv

theorem leaf (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    ∀ ev ∈ events e m a, LeafEvent e ev := by
  intro ev hv
  rw [events, List.mem_append] at hv
  rcases hv with hv | hv
  · exact prefixLeaf e m a ev hv
  · cases h : selected m a with
    | none =>
      simp only [h, absentEvents, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact ⟨rfl, rfl⟩
    | some k =>
      cases hp : a.preset <;> by_cases hk : k = .builderPayments <;> by_cases hj : noJump a.fork k <;>
        simp [h, hp, hk, hj, templateEvents, fieldEvents, descEvents, storeEvents, List.mem_cons] at hv <;>
        repeat
          first
          | subst ev; exact ⟨rfl, rfl⟩
          | obtain hv | hv := hv

theorem noCalls (e : Env) (m : Lantern.Reference.Memory) (a : Args) : calls e (events e m a) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro name h
  obtain ⟨v, hv, hn⟩ := List.mem_filterMap.mp h
  simp [(leaf e m a v hv).2] at hn

theorem noStack (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    stackUse e (events e m a) = 0 := by
  unfold stackUse
  have hm : (events e m a).map (fun ev => (e.state.sp - ev.low).toNat) =
      (events e m a).map (fun _ => 0) := by
    apply List.map_congr_left
    intro v hv
    simp [(leaf e m a v hv).1]
  rw [hm]
  induction events e m a with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem scanBound (e : Env) (n : Nat) (ks : List Kind) :
    (scan e n ks).length ≤ 2 * ks.length := by
  induction ks with
  | nil => simp only [scan, List.length_nil, Nat.mul_zero, Nat.le_refl]
  | cons k tail ih =>
    by_cases h : n = k.number <;> simp [scan, h] <;> omega

theorem prefixBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (prefixEvents e m a).length ≤ 2 * (kinds a.fork).length := by
  cases h : active a.fork
  · simp [prefixEvents, h]
  · have nonempty (f : Fork) (h : active f = true) : 1 ≤ (kinds f).length := by
      cases f <;> (first | contradiction | decide)
    have above := nonempty a.fork h
    have tail := scanBound e (u64At m a.kind) ((kinds a.fork).drop 1)
    rw [List.length_drop] at tail
    by_cases hz : u64At m a.kind = 0 <;>
      simp only [prefixEvents, h, hz, ite_true, ite_false, List.length_append, List.length_cons, List.length_nil] <;> omega

theorem templateBound (e : Env) (a : Args) (k : Kind) : (templateEvents e a k).length ≤ 5 := by
  cases hp : a.preset <;> by_cases h : k = .builderPayments <;> by_cases j : noJump a.fork k <;>
    simp [templateEvents, fieldEvents, hp, h, j]

theorem steps (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).length ≤ stepBound m a := by
  have pr := prefixBound e m a
  unfold events stepBound
  rw [List.length_append]
  cases h : selected m a with
  | none =>
    have room (p : Preset) (f : Fork) : 2 * (kinds f).length + 2 ≤ (words p f).size := by
      cases p <;> cases f <;> decide
    have w := room a.preset a.fork
    simp only [absentEvents, List.length_cons, List.length_nil]
    omega
  | some k =>
    have hav := activeOfAvailable _ _ (select_some h).2
    have room (p : Preset) (f : Fork) (h : active f = true) :
        2 * (kinds f).length + 12 ≤ (words p f).size := by
      cases p <;> cases f <;> (first | contradiction | decide)
    have w := room a.preset a.fork hav
    have b := templateBound e a k
    by_cases hn : k = .builderPayments
    · simp only [hn] at b ⊢
      simp only [↓reduceIte, descEvents, storeEvents, List.length_append, List.length_nil, List.length_cons]
      omega
    · simp only [hn, ite_false, descEvents, storeEvents, List.length_append, List.length_nil, List.length_cons]
      omega

theorem deterministic (c : Complete e m a) {f : State} {run : Lantern.Contract.Run}
    (ex : Exec e f run) : f = c.final ∧ run = project e c.final (events e m a) := by
  obtain ⟨trail, walk, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique walk c.walked
  exact ⟨rfl, rfl⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execution e m a he ha
  refine ⟨⟨c.final, project e c.final (events e m a), ⟨events e m a, c.walked, rfl⟩⟩, ?_⟩
  intro f run hex
  obtain ⟨rfl, rfl⟩ := deterministic c hex
  refine ⟨⟨c.output, ?_, ?_, fun x hx _ _ => c.unchanged x hx, ?_, fun _ => rfl,
    ?_, ?_, steps e m a, rfl⟩, c.abi⟩
  · exact fun x hx => Or.inl (allowed he true x hx)
  · exact fun x hx => Or.inl (allowed he false x hx)
  · intro _ x hx
    apply c.unchanged
    have h := he.apartState
    unfold Apart at h
    change Within a.state a.stateBytes x at hx
    unfold Within at hx
    unfold writable Within
    omega
  · intro called hc
    change called ∈ calls e (events e m a) at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (events e m a) ≤ 0
    exact Nat.le_of_eq (noStack e m a)

theorem eventsEq {e₁ e₂ : Env} (a : Args) (pub : SamePublic e₁ e₂)
    (same : u64At m₁ a.kind = u64At m₂ a.kind) : events e₁ m₁ a = events e₂ m₂ a := by
  obtain ⟨hb, _, _, _, _, hsp, _⟩ := pub
  have scanSame (n : Nat) (ks : List Kind) : scan e₁ n ks = scan e₂ n ks := by
    induction ks with
    | nil => rfl
    | cons k ks ih => by_cases h : n = k.number <;> simp [scan, h, ih, atIndex, hb, hsp]
  have hs : selected m₁ a = selected m₂ a := by simp only [selected, same]
  simp only [events, prefixEvents, same, scanSame, hs]
  have hk : kindEvent e₁ a = kindEvent e₂ a := by simp [kindEvent, atIndex, hb, hsp]
  simp only [hk, atIndex, hb, hsp]
  cases selected m₂ a with
  | none => simp [absentEvents, atIndex, hb, hsp]
  | some k => simp [templateEvents, fieldEvents, descEvents, storeEvents, atIndex, hb, hsp]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub hp ex₁ ex₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic c₁ ex₁
  obtain ⟨_, rfl⟩ := deterministic c₂ ex₂
  have ev := eventsEq a pub (kind_eq_of_public he₁ hp)
  obtain ⟨hb, ht, _, hs, _, hsp, _⟩ := pub
  have data (w : Bool) : dataBytes e₁ w (events e₁ m₁ a) = dataBytes e₂ w (events e₂ m₂ a) := by
    rw [ev]
    simp only [dataBytes, image, stack, hb, ht, hs, hsp]
  exact ⟨data false, data true, (noCalls e₁ m₁ a).trans (noCalls e₂ m₂ a).symm, rfl,
    congrArg List.length ev⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trail, DWalk e.prog e.mkEvent 0 e.state f trail ∧ pcs = trail.map Event.pc

theorem controlTrace : NodePending.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub hp ex₁ ex₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨_, ex₁, rfl⟩ := ex₁
  obtain ⟨_, ex₂, rfl⟩ := ex₂
  rw [(DWalk.unique ex₁ c₁.walked).2, (DWalk.unique ex₂ c₂.walked).2, eventsEq a pub (kind_eq_of_public he₁ hp)]

end Lantern.Proofs.ARM64.lantern_node_pending
