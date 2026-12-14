import LanternProofs.RISCV64.lantern_node_pending.Complete

namespace Lantern.Proofs.RISCV64.lantern_node_pending

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem scansAccess (e : Env) (n : Nat) (ks : List Kind) :
    (scans e n ks).flatMap Event.accesses = [] := by
  induction ks with
  | nil => rfl
  | cons k tail ih => by_cases h : n = k.number <;> simp [scans, h, row, ih]

theorem prefixAccess (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (prefixEvents e m a).flatMap Event.accesses =
      if active a.fork then [⟨false, addr a.kind, 8⟩] else [] := by
  cases ha : active a.fork <;> by_cases h : u64At m a.kind = 0 <;>
    simp [prefixEvents, h, kindAccess, row, scansAccess, ha]

theorem templateAccess (e : Env) (a : Args) (k : Kind) :
    (templateEvents e a k).flatMap Event.accesses = [] := by
  by_cases h : k = .builderPayments <;> cases hj : hasJump a.fork k <;>
    simp [templateEvents, row, h, hj]

theorem eventsAccess (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).flatMap Event.accesses =
      (if active a.fork then kindAccess a else []) ++
      match selected m a with
      | none => []
      | some k => (if k = .builderPayments then [] else descAccess a k 0 ++ descAccess a k 8) ++
          writeAccess a 0 ++ writeAccess a 8 ++ writeAccess a 16 := by
  unfold events
  rw [List.flatMap_append, prefixAccess]
  cases selected m a with
  | none => rfl
  | some k =>
    by_cases h : k = .builderPayments <;>
      simp [h, templateAccess, descEvents, storeEvents, row, descAccess, writeAccess, kindAccess, List.append_assoc]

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
      simp [kindReads, descReads, writes, hk, writeAccess, kindAccess, descAccess, List.append_assoc]

theorem kindAllowed (he : Entry m a) (d : DataAccess) (hd : d ∈ kindReads a) :
    WordAllowed m a d := by
  unfold kindReads at hd
  split at hd
  · have eq := List.mem_singleton.mp hd
    subst d
    intro i hi
    exact kindWordAllowed he hi
  · exact (List.not_mem_nil hd).elim

theorem descriptorAllowed (he : Entry m a) (hk : available a.fork k = true)
    (d : DataAccess) (hd : d ∈ descReads a k) : WordAllowed m a d := by
  unfold descReads at hd
  split at hd
  · exact (List.not_mem_nil hd).elim
  · rename_i hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> intro i hi
    · exact stateWordAllowed he hk hn (j := 0) (by decide) hi
    · exact stateWordAllowed he hk hn (j := 8) (by decide) hi

theorem writeAllowed (he : Entry m a) (d : DataAccess) (hd : d ∈ writes a) :
    WordAllowed m a d := by
  simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> intro i hi
  · exact outputWordAllowed he (j := 0) (by decide) hi
  · exact outputWordAllowed he (j := 8) (by decide) hi
  · exact outputWordAllowed he (j := 16) (by decide) hi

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

def LeafEvent (e : Env) (ev : Event) : Prop := ev.sp = e.cpu.reg 2 ∧ ev.target = none

theorem scansLeaf (e : Env) (n : Nat) (ks : List Kind) :
    ∀ ev ∈ scans e n ks, LeafEvent e ev := by
  induction ks with
  | nil => simp [scans]
  | cons k tail ih =>
    intro ev hv
    by_cases h : n = k.number <;>
      simp only [scans, h, ite_true, ite_false, List.cons_append, List.nil_append, List.mem_cons] at hv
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
      · exact scansLeaf _ _ _ ev hv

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
      by_cases hk : k = .builderPayments <;> cases hj : hasJump a.fork k <;>
        simp [h, hk, hj, templateEvents, descEvents, storeEvents, List.mem_cons] at hv <;>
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
  have hm : (events e m a).map (fun ev => (e.cpu.reg 2 - ev.sp).toNat) =
      (events e m a).map (fun _ => 0) := by
    apply List.map_congr_left
    intro v hv
    simp [(leaf e m a v hv).1]
  rw [hm]
  induction events e m a with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem scansBound (e : Env) (n : Nat) (ks : List Kind) :
    (scans e n ks).length ≤ 2 * ks.length := by
  induction ks with
  | nil => simp only [scans, List.length_nil, Nat.mul_zero, Nat.le_refl]
  | cons k tail ih =>
    by_cases h : n = k.number <;> simp [scans, h] <;> omega

theorem prefixBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (prefixEvents e m a).length ≤ 2 * (kinds a.fork).length := by
  cases h : active a.fork
  · simp [prefixEvents, h]
  · have nonempty (f : Fork) (h : active f = true) : 1 ≤ (kinds f).length := by
      cases f <;> (first | contradiction | decide)
    have above := nonempty a.fork h
    have tail := scansBound e (u64At m a.kind) ((kinds a.fork).drop 1)
    rw [List.length_drop] at tail
    by_cases hz : u64At m a.kind = 0 <;>
      simp only [prefixEvents, h, hz, ite_true, ite_false, List.length_append, List.length_cons, List.length_nil] <;> omega

theorem templateBound (e : Env) (a : Args) (k : Kind) : (templateEvents e a k).length ≤ 5 := by
  by_cases h : k = .builderPayments
  · subst k
    cases j : hasJump a.fork .builderPayments <;> simp [templateEvents, j]
  · cases j : hasJump a.fork k <;> simp [templateEvents, h, j]

theorem steps (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).length ≤ stepBound m a := by
  have pr := prefixBound e m a
  unfold events stepBound
  rw [List.length_append]
  cases h : selected m a with
  | none =>
    have room (p : Preset) (f : Fork) : 2 * (kinds f).length + 2 ≤ (instructions p f).length := by
      cases p <;> cases f <;> decide
    have w := room a.preset a.fork
    simp only [absentEvents, List.length_cons, List.length_nil]
    omega
  | some k =>
    have hav := activeOfAvailable _ _ (select_some h).2
    have room (p : Preset) (f : Fork) (h : active f = true) :
        2 * (kinds f).length + 13 ≤ (instructions p f).length := by
      cases p <;> cases f <;> (first | contradiction | decide)
    have w := room a.preset a.fork hav
    have b := templateBound e a k
    by_cases hn : k = .builderPayments
    · simp only [hn] at b ⊢
      simp only [↓reduceIte, descEvents, storeEvents, List.length_append, List.length_nil, List.length_cons]
      omega
    · simp only [hn, ite_false, descEvents, storeEvents, List.length_append, List.length_nil, List.length_cons]
      omega

theorem deterministic {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (c : Complete e m a) {f : Final} {run : Lantern.Contract.Run}
    (ex : Exec e f run) : f = c.final ∧ run = project e c.final.cpu (events e m a) := by
  obtain ⟨trail, walk, rfl⟩ := ex
  rw [ha.1.execRun] at walk
  obtain ⟨hss, hcpu, htrail⟩ := GenericSailWalk.unique walk c.walked
  refine ⟨?_, ?_⟩
  · have eta : c.final = ⟨c.final.sail, c.final.cpu⟩ := by cases c.final; rfl
    cases f
    rw [← hss, ← hcpu] at eta
    exact eta.symm
  · rw [hcpu, htrail]

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execution e m a he ha
  refine ⟨⟨c.final, project e c.final.cpu (events e m a), ⟨events e m a, ?_, rfl⟩⟩, ?_⟩
  · rw [ha.1.execRun]; exact c.walked
  intro f run hex
  obtain ⟨rfl, rfl⟩ := deterministic ha c hex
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
  obtain ⟨hb, _, _, _, _, _, hsp, _⟩ := pub
  change e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 at hsp
  have scansSame (n : Nat) (ks : List Kind) : scans e₁ n ks = scans e₂ n ks := by
    induction ks with
    | nil => rfl
    | cons k ks ih => by_cases h : n = k.number <;> simp [scans, h, ih, row, hb, hsp]
  have hs : selected m₁ a = selected m₂ a := by simp only [selected, same]
  simp only [events, prefixEvents, same, scansSame, hs]
  simp only [row, hb, hsp]
  cases selected m₂ a with
  | none => simp [absentEvents, row, hb, hsp]
  | some k => simp [templateEvents, descEvents, storeEvents, row, hb, hsp]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub hp ex₁ ex₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic ha₁ c₁ ex₁
  obtain ⟨_, rfl⟩ := deterministic ha₂ c₂ ex₂
  have ev := eventsEq a pub (kind_eq_of_public he₁ hp)
  obtain ⟨hb, ht, _, hs, _, _, hsp, _⟩ := pub
  have data (w : Bool) : dataBytes e₁ w (events e₁ m₁ a) = dataBytes e₂ w (events e₂ m₂ a) := by
    rw [ev]
    simp only [dataBytes, image, stack, hb, ht, hs, hsp]
  exact ⟨data false, data true, (noCalls e₁ m₁ a).trans (noCalls e₂ m₂ a).symm, rfl,
    congrArg List.length ev⟩

def controlExecution (e : Env) (f : Final) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trail, e.execRun e.sail e.cpu f.sail f.cpu trail ∧ pcs = trail.map Event.pc

theorem controlTrace : NodePending.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub hp ex₁ ex₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨_, ex₁, rfl⟩ := ex₁
  obtain ⟨_, ex₂, rfl⟩ := ex₂
  change admitted e₁ m₁ a at ha₁
  change admitted e₂ m₂ a at ha₂
  rw [ha₁.1.execRun] at ex₁
  rw [ha₂.1.execRun] at ex₂
  rw [(GenericSailWalk.unique ex₁ c₁.walked).2.2, (GenericSailWalk.unique ex₂ c₂.walked).2.2,
    eventsEq a pub (kind_eq_of_public he₁ hp)]

end Lantern.Proofs.RISCV64.lantern_node_pending
