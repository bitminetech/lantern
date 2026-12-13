import LanternProofs.ARM64.lantern_merkle_add.Even

/-! Project physical accesses and stack use over the caller and SHA frames. -/
noncomputable section
namespace Lantern.Proofs.ARM64.lantern_merkle_add

open Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.MerkleAdd
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers

structure TraceSafe (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (evs : List Event) : Prop where
  reads : ∀ p ∈ dataBytes e false evs, spec.readable m a p ∨ spec.writable m a p
  writes : ∀ p ∈ dataBytes e true evs, spec.writable m a p
  calls : ∀ c ∈ calls e evs, c ∈ spec.callees
  stack : ∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 768

theorem dataBytes_append (e : Contract.Env) (write : Bool) (a b : List Event) :
    dataBytes e write (a ++ b) = dataBytes e write a ++ dataBytes e write b := by simp [dataBytes]

theorem TraceSafe.append {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args} {l r : List Event}
    (left : TraceSafe e m a l) (right : TraceSafe e m a r) : TraceSafe e m a (l ++ r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p h; rw [dataBytes_append, List.mem_append] at h; exact h.elim (left.reads p) (right.reads p)
  · intro p h; rw [dataBytes_append, List.mem_append] at h; exact h.elim (left.writes p) (right.writes p)
  · intro c h; simp only [Contract.calls, List.filterMap_append, List.mem_append] at h
    exact h.elim (left.calls c) (right.calls c)
  · intro ev h; rw [List.mem_append] at h; exact h.elim (left.stack ev) (right.stack ev)

theorem TraceSafe.ofAllowed {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args} {evs : List Event}
    (layout : HasLinkedCode e) (hall : ∀ ev ∈ evs, callerEvAllowed e m a e.state.sp ev) :
    TraceSafe e m a evs := by
  refine ⟨?_, ?_, ?_, fun ev h => (hall ev h).2.2⟩
  · intro p hp
    unfold dataBytes at hp
    rw [List.mem_filter] at hp
    obtain ⟨hp_in, hp_fil⟩ := hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp_fil
    rw [List.mem_flatMap] at hp_in
    obtain ⟨acc, hacc_in, hp_acc⟩ := hp_in
    rw [List.mem_filter] at hacc_in
    obtain ⟨hacc_ev, _⟩ := hacc_in
    rw [List.mem_flatMap] at hacc_ev
    obtain ⟨ev, hev, hacc_in_ev⟩ := hacc_ev
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
    obtain ⟨i, hi, rfl⟩ := hp_acc
    rcases (hall ev hev).2.1 acc hacc_in_ev i hi with hst | him | hrd | hwr
    · exact absurd hst hp_fil.1
    · exact absurd him hp_fil.2
    · exact Or.inl hrd.2
    · exact Or.inr hwr
  · intro p hp
    unfold dataBytes at hp
    rw [List.mem_filter] at hp
    obtain ⟨hp_in, hp_fil⟩ := hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp_fil
    rw [List.mem_flatMap] at hp_in
    obtain ⟨acc, hacc_in, hp_acc⟩ := hp_in
    rw [List.mem_filter] at hacc_in
    obtain ⟨hacc_ev, hacc_wr⟩ := hacc_in
    have hwr_true : acc.write = true := by simpa using hacc_wr
    rw [List.mem_flatMap] at hacc_ev
    obtain ⟨ev, hev, hacc_in_ev⟩ := hacc_ev
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
    obtain ⟨i, hi, rfl⟩ := hp_acc
    rcases (hall ev hev).2.1 acc hacc_in_ev i hi with hst | him | hrd | hwr
    · exact absurd hst hp_fil.1
    · exact absurd him hp_fil.2
    · rw [hwr_true] at hrd; exact absurd hrd.1 (by decide)
    · exact hwr
  · intro c hc
    unfold Contract.calls at hc
    rw [List.mem_filterMap] at hc
    obtain ⟨ev, hev, hc_eq⟩ := hc
    rcases (hall ev hev).1 with ht | ht | ht <;> rw [ht] at hc_eq
    · cases hc_eq
    · simp only [Option.map_some, Option.some.injEq] at hc_eq
      rw [← hc_eq, layout.shortName]; simp [spec]
    · simp only [Option.map_some, Option.some.injEq] at hc_eq
      rw [← hc_eq, layout.cryptoName]; simp [spec]

private theorem event_le_peak (e : Contract.Env) {evs : List Event} (ev : Event) (h : ev ∈ evs) :
    (e.state.sp - ev.low).toNat ≤ stackUse e evs := by
  unfold stackUse
  have fold (l : List Nat) (a : Nat) : a ≤ l.foldl max a := by
    induction l generalizing a with
    | nil => exact Nat.le_refl _
    | cons x xs ih => exact (Nat.le_max_left a x).trans (ih _)
  have each (l : List Nat) (x : Nat) (hx : x ∈ l) (a : Nat) : x ≤ l.foldl max a := by
    induction l generalizing a with
    | nil => cases hx
    | cons y ys ih =>
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact (Nat.le_max_right a x).trans (fold ys _)
      · exact ih hx _
  exact each (evs.map fun ev => (e.state.sp - ev.low).toNat) _ (List.mem_map.mpr ⟨ev, h, rfl⟩) 0

set_option maxRecDepth 2048 in
theorem shortDataNil
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (input : Arm64.State)
    (hadm : Admissible (argsList a) 768 (spec.readable m a) (spec.writable m a) e m)
    (hsp : input.sp = e.state.sp - 208#64)
    (hlen : HoldsU64 (fun p => input.mem.read8 p) (input.sp.toNat + 192) 64)
    {out : Arm64.State} {hash : List Event}
    (g : Lantern.Reference.Sha256Short.spec.Guarantees .arm64 lantern_sha256_short.stepBound
      (stack (shortEnv e input)) (fun p => input.mem.read8 p) (shortArgs input.sp)
      (project (shortEnv e input) out hash)) (write : Bool) :
    dataBytes e write hash = [] := by
  have hroom := hadm.stackRoom
  have hsNat : input.sp.toNat = e.state.sp.toNat - 208 := by rw [hsp, bv_sub_toNat (by omega)]
  have hBytes : (shortArgs input.sp).byteCount (fun p => input.mem.read8 p) = 64 := hlen.2
  have stackNested (p : BitVec 64) (hn : stack (shortEnv e input) p) : stack e p := by
    simp only [stack, shortEnv] at hn
    exact stack_of_sub_range e hadm.stackBytes p (by have := hn.1; omega) (by have := hn.2; omega)
  have inside (p : BitVec 64) (hp : p ∈ dataBytes (shortEnv e input) write hash) : stack e p := by
    have bi : input.sp.toNat + 96 ≤ p.toNat ∧ p.toNat < input.sp.toNat + 200 := by
      cases write with
      | false =>
        change p ∈ (project (shortEnv e input) out hash).reads at hp
        rcases g.reads p hp with hr | hw | hf
        · change Within (input.sp.toNat + 96) ((shortArgs input.sp).byteCount _) p ∨ Within (input.sp.toNat + 192) 8 p at hr
          rw [hBytes] at hr
          rcases hr with h | h <;> exact ⟨by have := h.1; omega, by have := h.2; omega⟩
        · change Within (input.sp.toNat + 160) 32 p at hw
          exact ⟨by have := hw.1; omega, by have := hw.2; omega⟩
        · cases hf
      | true =>
        change p ∈ (project (shortEnv e input) out hash).writes at hp
        rcases g.writes p hp with hw | hf
        · change Within (input.sp.toNat + 160) 32 p at hw
          exact ⟨by have := hw.1; omega, by have := hw.2; omega⟩
        · cases hf
    exact stack_of_sub_range e hadm.stackBytes p (by omega) (by omega)
  unfold dataBytes
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  intro ⟨hns, hni⟩
  have sub : ¬ stack (shortEnv e input) p := fun h => hns (stackNested p h)
  apply hns
  apply inside p
  unfold dataBytes
  exact List.mem_filter.mpr ⟨hp, by simp [sub, show ¬image (shortEnv e input) p from hni]⟩

theorem TraceSafe.short
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (input out : Arm64.State)
    (hadm : Admissible (argsList a) 768 (spec.readable m a) (spec.writable m a) e m)
    (hsp : input.sp = e.state.sp - 208#64)
    (hlen : HoldsU64 (fun p => input.mem.read8 p) (input.sp.toNat + 192) 64)
    (hash : List Event)
    (entry : Lantern.Reference.Sha256Short.entry (fun p => input.mem.read8 p) (shortArgs input.sp))
    (adm : lantern_sha256_short.machine.admissible (shortEnv e input) (fun p => input.mem.read8 p) (shortArgs input.sp))
    (exec : lantern_sha256_short.machine.exec (shortEnv e input) out (project (shortEnv e input) out hash)) :
    TraceSafe e m a hash := by
  obtain ⟨_, post⟩ := lantern_sha256_short.equal (shortEnv e input) (fun p => input.mem.read8 p) (shortArgs input.sp)
    entry adm
  have g := (post out _ exec).1
  have hr := shortDataNil e m a input hadm hsp hlen g false
  have hw := shortDataNil e m a input hadm hsp hlen g true
  refine ⟨by simp [hr], by simp [hw], ?_, ?_⟩
  · intro c hc
    have hcall := g.calls c hc
    simp only [spec, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inr (show c = "crypto_sha256" from by
      simpa [Lantern.Reference.Sha256Short.spec] using hcall)
  · intro ev he
    have hPeak := event_le_peak (shortEnv e input) ev he
    have hle : (input.sp - ev.low).toNat ≤ 560 := hPeak.trans g.stack
    have hDiff : e.state.sp - ev.low = (input.sp - ev.low) + 208#64 := by rw [hsp]; bv_omega
    rw [hDiff, bv_add_toNat (by omega)]; omega


theorem preHashAllowed
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (level : Nat)
    (hl : level < MERKLE_DEPTH) (hent : entry m a)
    (hadm : Admissible (argsList a) 768 (spec.readable m a) (spec.writable m a) e m) :
    ∀ ev ∈ preHashEvents (caller e) e.state.sp a level, callerEvAllowed e m a e.state.sp ev := by
    let sp0 := e.state.sp
    have hspEq : e.state.sp = sp0 := rfl
    have hsb := hadm.stackBytes
    have hroom : 768 ≤ sp0.toNat := hadm.stackRoom
    have htreeNat : a.tree + 1288 ≤ 2 ^ 64 := hent.2.1
    have hl40 : level < 40 := hl
    have hlow_val : (sp0 - (sp0 - 208#64)).toNat ≤ 768 := by rw [bv_sub_sub_208]; decide
    intro ev hev
    simp only [preHashEvents, copy32Events, evPairOff, evNoMem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    · exact ⟨Or.inl rfl, by simp, hlow_val⟩
    · exact ⟨Or.inl rfl, by simp, hlow_val⟩
    · exact ⟨Or.inl rfl, by simp, hlow_val⟩
    · exact ⟨Or.inl rfl, by simp, hlow_val⟩
    · refine ⟨Or.inl rfl, ?_, hlow_val⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi ⊢
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by unfold Within TREE_BYTES MERKLE_DEPTH; rw [BitVec.add_zero, addr_add_nat_toNat (a.tree + 8 + 32 * level) i (by omega)]; omega)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by unfold Within TREE_BYTES MERKLE_DEPTH; rw [BitVec.add_zero, addr_add2_nat_toNat (a.tree + 8 + 32 * level) 8 i (by omega)]; omega)⟩))
    · refine ⟨Or.inl rfl, ?_, hlow_val⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi ⊢
      · exact Or.inl (stack_of_sub_range e hsb _ (by rw [hspEq, BitVec.add_zero, addr_add_nat_toNat (sp0.toNat - 112) i (by omega)]; omega) (by rw [hspEq, BitVec.add_zero, addr_add_nat_toNat (sp0.toNat - 112) i (by omega)]; omega))
      · exact Or.inl (stack_of_sub_range e hsb _ (by rw [hspEq, BitVec.add_zero, addr_add2_nat_toNat (sp0.toNat - 112) 8 i (by omega)]; omega) (by rw [hspEq, BitVec.add_zero, addr_add2_nat_toNat (sp0.toNat - 112) 8 i (by omega)]; omega))
    · refine ⟨Or.inl rfl, ?_, hlow_val⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi ⊢
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by unfold Within TREE_BYTES MERKLE_DEPTH; rw [addr_add2_nat_toNat (a.tree + 8 + 32 * level) 16 i (by omega)]; omega)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by unfold Within TREE_BYTES MERKLE_DEPTH; rw [addr_add3_nat_toNat (a.tree + 8 + 32 * level) 16 8 i (by omega)]; omega)⟩))
    · refine ⟨Or.inl rfl, ?_, hlow_val⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi ⊢
      · exact Or.inl (stack_of_sub_range e hsb _ (by rw [hspEq, addr_add2_nat_toNat (sp0.toNat - 112) 16 i (by omega)]; omega) (by rw [hspEq, addr_add2_nat_toNat (sp0.toNat - 112) 16 i (by omega)]; omega))
      · exact Or.inl (stack_of_sub_range e hsb _ (by rw [hspEq, addr_add3_nat_toNat (sp0.toNat - 112) 16 8 i (by omega)]; omega) (by rw [hspEq, addr_add3_nat_toNat (sp0.toNat - 112) 16 8 i (by omega)]; omega))


theorem copyBackAllowed
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) 768 (spec.readable m a) (spec.writable m a) e m) :
    ∀ ev ∈ digestCopyEvents (caller e) e.state.sp, callerEvAllowed e m a e.state.sp ev := by
  have hroom := hadm.stackRoom
  have hLow : (e.state.sp - (e.state.sp - 208#64)).toNat ≤ 768 := by rw [bv_sub_sub_208]; decide
  have fit (k : Nat) (hk : k = 48 ∨ k = 80)
      (off i : Nat) (hoff : off = 0 ∨ off = 16) (hi : i < 8) :
      stack e (addr (e.state.sp.toNat - k) + BitVec.ofNat 64 off + BitVec.ofNat 64 i) ∧
      stack e (addr (e.state.sp.toNat - k) + BitVec.ofNat 64 off + 8#64 + BitVec.ofNat 64 i) := by
    constructor
    · apply stack_of_sub_range e hadm.stackBytes
      · rw [addr_add2_nat_toNat _ _ _ (by omega)]; omega
      · rw [addr_add2_nat_toNat _ _ _ (by omega)]; omega
    · apply stack_of_sub_range e hadm.stackBytes
      · rw [addr_add3_nat_toNat _ _ 8 _ (by omega)]; omega
      · rw [addr_add3_nat_toNat _ _ 8 _ (by omega)]; omega
  have pair (write : Bool) (idx k off : Nat) (hk : k = 48 ∨ k = 80) (hoff : off = 0 ∨ off = 16) :
      callerEvAllowed e m a e.state.sp
        (evPairOff write (caller e) idx (e.state.sp - 208#64) (addr (e.state.sp.toNat - k)) (BitVec.ofNat 64 off)) := by
    refine ⟨Or.inl rfl, ?_, hLow⟩
    intro acc ha i hi
    simp only [evPairOff, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inl (fit k hk off i hoff hi).1
    · exact Or.inl (fit k hk off i hoff hi).2
  intro ev he
  simp only [digestCopyEvents, copy32Events, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (rfl | rfl) | (rfl | rfl | rfl | rfl)
  · exact ⟨Or.inl rfl, by simp [evNoMem], hLow⟩
  · exact ⟨Or.inl rfl, by simp [evNoMem], hLow⟩
  · exact pair false 33 48 0 (by decide) (by decide)
  · exact pair true 34 80 0 (by decide) (by decide)
  · exact pair false 35 48 16 (by decide) (by decide)
  · exact pair true 36 80 16 (by decide) (by decide)

theorem TraceSafe.even
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (level : Nat)
    (layout : HasLinkedCode e) (hl : level < MERKLE_DEPTH) (hent : entry m a)
    (hadm : Admissible (argsList a) 768 (spec.readable m a) (spec.writable m a) e m)
    (hash : List Event) (hHash : TraceSafe e m a hash) :
    TraceSafe e m a (evenEvents e a level hash) := by
  have hLow : (e.state.sp - (e.state.sp - 208#64)).toNat ≤ 768 := by rw [bv_sub_sub_208]; decide
  have setup : TraceSafe e m a (callSetupEvents e (e.state.sp - 208#64)) := by
    apply TraceSafe.ofAllowed layout
    intro ev he
    simp only [callSetupEvents, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨Or.inl rfl, by simp [evNoMem], hLow⟩
    · exact ⟨Or.inl rfl, by simp [evNoMem], hLow⟩
    · exact ⟨Or.inl rfl, by simp [evNoMem], hLow⟩
    · exact ⟨Or.inr (Or.inl rfl), by simp [evNoMem], hLow⟩
  have tail : TraceSafe e m a (carryTailEvents (caller e) (e.state.sp - 208#64) level) := by
    apply TraceSafe.ofAllowed layout
    intro ev he
    have simple (idx : Nat) : callerEvAllowed e m a e.state.sp (evNoMem (caller e) idx (e.state.sp - 208#64)) :=
      ⟨Or.inl rfl, by simp [evNoMem], hLow⟩
    by_cases hb : level + 1 < MERKLE_DEPTH <;> simp [carryTailEvents, hb] at he
    · rcases he with rfl | rfl | rfl | rfl <;> apply simple
    · rcases he with rfl | rfl | rfl | rfl | rfl <;> apply simple
  exact ((((TraceSafe.ofAllowed layout (preHashAllowed e m a level hl hent hadm)).append setup).append hHash).append
    (TraceSafe.ofAllowed layout (copyBackAllowed e m a hadm))).append tail

end Lantern.Proofs.ARM64.lantern_merkle_add
