import LanternProofs.RISCV64.lantern_node_body_item.Witness
import LanternProofs.RISCV64.lantern_node_body_item.Replay

namespace Lantern.Proofs.RISCV64.lantern_node_body_item

open Lantern.Proofs.NodeBodyItem
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeBodyItem Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 8192

set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

def boundedEvent (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ev : Event) : Prop :=
  ev.sp = get e.cpu 2 ∧ ev.target = none ∧
  ∀ d ∈ ev.accesses, Entry m a → ∀ j, j < d.bytes →
    if d.write then writable m a (d.address + addr j) else readable m a (d.address + addr j)

theorem eventBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ev : Event)
    (h : ev ∈ events e m a) : boundedEvent e m a ev := by
  have quiet (i : Nat) : boundedEvent e m a (quietEvent e i) :=
    ⟨rfl,rfl,fun _ hd => (List.not_mem_nil hd).elim⟩
  have read (i d : Nat) (hw : d+8 ≤ 24) : boundedEvent e m a (readEvent e i (a.view+d)) := by
    refine ⟨rfl,rfl,?_⟩
    intro x hx he j hj
    obtain rfl := List.mem_singleton.mp hx
    exact readHeader he hw hj
  have readShort (i p n : Nat) (hw : Entry m a → ∀ j, j < n → readable m a (addr p + addr j)) :
      boundedEvent e m a (smallRead e i p n) := by
    refine ⟨rfl,rfl,?_⟩
    intro x hx he j hj
    obtain rfl := List.mem_singleton.mp hx
    exact hw he j hj
  have write (i d : Nat) (hw : d+8 ≤ 24) : boundedEvent e m a (written e i (a.out+d)) := by
    refine ⟨rfl,rfl,?_⟩
    intro x hx he j hj
    obtain rfl := List.mem_singleton.mp hx
    exact Lantern.Proofs.NodeBodyItem.inWord he hw hj
  have query (i d : Nat) (hw : d+8 ≤ 16) : boundedEvent e m a (readEvent e i (a.query+d)) := by
    refine ⟨rfl,rfl,?_⟩
    intro x hx he j hj
    obtain rfl := List.mem_singleton.mp hx
    exact readQuery he hw hj
  simp only [events,prefixTrace,List.mem_append] at h
  rcases h with (h|h)|h
  case inr => obtain rfl := List.mem_singleton.mp h;exact quiet _
  case inl.inr =>
    unfold tailTrace at h
    split at h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    · rcases h with rfl|rfl|rfl|rfl
      · exact write _ 0 (by decide)
      · exact write _ 8 (by decide)
      · exact write _ 16 (by decide)
      · exact quiet _
    · subst ev;exact quiet _
  rw [trace0] at h
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact read _ 16 (by decide)
    · exact read _ 8 (by decide)
    · exact quiet _
    · exact quiet _
  by_cases h0 : 184 ≤ count m a
  case neg =>
    rw [ite_eq_right h0] at h
    exact (List.not_mem_nil h).elim
  rw [ite_eq_left h0] at h
  rw [trace1] at h
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact quiet _
    · exact readShort _ _ _ (fun he _ hj => readMessage he (by omega) hj)
    · exact quiet _
  by_cases h1 : message m a ≤ count m a
  case neg =>
    rw [ite_eq_right h1] at h
    exact (List.not_mem_nil h).elim
  rw [ite_eq_left h1] at h
  rw [trace2] at h
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact quiet _
    · exact quiet _
    · exact quiet _
  by_cases h2 : 88 ≤ rest m a
  case neg =>
    rw [ite_eq_right h2] at h
    exact (List.not_mem_nil h).elim
  rw [ite_eq_left h2] at h
  rw [trace3] at h
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact quiet _
    · exact quiet _
    · apply readShort
      intro he j hj
      have := he.capacity
      have := he.selector
      simp only [bodyPos,msgPos,rest,bodyLen] at *
      exact inView he (by omega) (by omega) hj
    · apply readShort
      intro he j hj
      have := he.capacity
      have := he.selector
      simp only [bodyPos,msgPos,rest,bodyLen] at *
      exact inView he (by omega) (by omega) hj
    · exact quiet _
    · exact quiet _
    · apply readShort
      intro he j hj
      have := he.capacity
      have := he.selector
      simp only [bodyPos,msgPos,rest,bodyLen] at *
      exact inView he (by omega) (by omega) hj
    · exact quiet _
    · exact quiet _
    · apply readShort
      intro he j hj
      have := he.capacity
      have := he.selector
      simp only [bodyPos,msgPos,rest,bodyLen] at *
      exact inView he (by omega) (by omega) hj
    · exact quiet _
    · exact quiet _
    · exact quiet _
  by_cases h3 : inner m a ≤ rest m a
  case neg =>
    rw [ite_eq_right h3] at h
    exact (List.not_mem_nil h).elim
  rw [ite_eq_left h3] at h
  rw [trace4] at h
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact quiet _
    · exact quiet _
    · exact quiet _
    · exact quiet _
  by_cases h4 : 216 ≤ bodyLen m a
  case neg =>
    rw [ite_eq_right h4] at h
    exact (List.not_mem_nil h).elim
  rw [ite_eq_left h4] at h
  rw [trace5] at h
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact query _ 0 (by decide)
    · exact quiet _
    · exact quiet _
    · apply readShort
      intro he j hj
      have := he.capacity
      have := he.selector
      simp only [bodyPos,msgPos,rest,bodyLen] at *
      exact inView he (by omega) (by omega) hj
    · apply readShort
      intro he j hj
      have := he.capacity
      have := he.selector
      simp only [bodyPos,msgPos,rest,bodyLen] at *
      exact inView he (by omega) (by omega) hj
    · exact quiet _
    · exact quiet _
    · apply readShort
      intro he j hj
      have := he.capacity
      have := he.selector
      simp only [bodyPos,msgPos,rest,bodyLen] at *
      exact inView he (by omega) (by omega) hj
    · exact quiet _
    · exact quiet _
    · apply readShort
      intro he j hj
      have := he.capacity
      have := he.selector
      simp only [bodyPos,msgPos,rest,bodyLen] at *
      exact inView he (by omega) (by omega) hj
    · exact quiet _
    · exact quiet _
    · apply readShort
      intro he j hj
      have := he.capacity
      have := he.selector
      simp only [bodyPos,msgPos,rest,bodyLen] at *
      exact inView he (by omega) (by omega) hj
    · apply readShort
      intro he j hj
      have := he.capacity
      have := he.selector
      simp only [bodyPos,msgPos,rest,bodyLen] at *
      exact inView he (by omega) (by omega) hj
    · exact quiet _
    · exact quiet _
    · apply readShort
      intro he j hj
      have := he.capacity
      have := he.selector
      simp only [bodyPos,msgPos,rest,bodyLen] at *
      exact inView he (by omega) (by omega) hj
    · exact quiet _
    · exact quiet _
    · apply readShort
      intro he j hj
      have := he.capacity
      have := he.selector
      simp only [bodyPos,msgPos,rest,bodyLen] at *
      exact inView he (by omega) (by omega) hj
    · exact quiet _
    · exact quiet _
    · exact quiet _
  by_cases h5 : first m a ≤ limit m a
  case neg =>
    rw [ite_eq_right h5] at h
    exact (List.not_mem_nil h).elim
  rw [ite_eq_left h5] at h
  rw [trace6] at h
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    · exact quiet _
  by_cases h6 : limit m a ≤ bodyLen m a
  case neg =>
    rw [ite_eq_right h6] at h
    exact (List.not_mem_nil h).elim
  rw [ite_eq_left h6] at h
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  rw [trace7] at h
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact quiet _
    · exact quiet _
    · exact quiet _
  by_cases h7 : extent m a ≠ 0
  case neg =>
    rw [ite_eq_right h7] at h
    simp only [trace17,trace18,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact quiet _
    · exact quiet _
    · exact quiet _
  rw [ite_eq_left h7] at h
  rw [trace8] at h
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact quiet _
    · exact quiet _
  by_cases h8 : 4 ≤ extent m a
  case neg =>
    rw [ite_eq_right h8] at h
    exact (List.not_mem_nil h).elim
  rw [ite_eq_left h8] at h
  rw [trace9] at h
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact quiet _
    · apply readShort
      intro he j hj
      have := he.capacity
      have := he.selector
      have := listBound he hdr
      simp only [base,width] at *
      exact inView he (by omega) (by omega) hj
    · apply readShort
      intro he j hj
      have := he.capacity
      have := he.selector
      have := listBound he hdr
      simp only [base,width] at *
      exact inView he (by omega) (by omega) hj
    · exact quiet _
    · exact quiet _
    · apply readShort
      intro he j hj
      have := he.capacity
      have := he.selector
      have := listBound he hdr
      simp only [base,width] at *
      exact inView he (by omega) (by omega) hj
    · exact quiet _
    · exact quiet _
    · apply readShort
      intro he j hj
      have := he.capacity
      have := he.selector
      have := listBound he hdr
      simp only [base,width] at *
      exact inView he (by omega) (by omega) hj
    · exact quiet _
    · exact quiet _
    · exact quiet _
  by_cases h9 : table m a ≤ extent m a
  case neg =>
    rw [ite_eq_right h9] at h
    exact (List.not_mem_nil h).elim
  rw [ite_eq_left h9] at h
  rw [trace10] at h
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact quiet _
    · exact quiet _
  by_cases h10 : entries m a ≠ 0
  case neg =>
    rw [ite_eq_right h10] at h
    exact (List.not_mem_nil h).elim
  rw [ite_eq_left h10] at h
  rw [trace11] at h
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact quiet _
    · exact quiet _
  by_cases h11 : table m a ≤ entries m a * 4
  case neg =>
    rw [ite_eq_right h11] at h
    exact (List.not_mem_nil h).elim
  rw [ite_eq_left h11] at h
  have dir : Directory m a := directoryOK h8 h9 h10 h11
  rw [trace12] at h
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact query _ 8 (by decide)
    · exact quiet _
  by_cases h12 : index m a < entries m a
  case neg =>
    rw [ite_eq_right h12] at h
    simp only [trace17,trace18,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact quiet _
    · exact quiet _
  rw [ite_eq_left h12] at h
  rw [trace13] at h
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact quiet _
      · exact quiet _
      · apply readShort
        intro he j hj
        have := he.capacity
        have := he.selector
        have := listBound he hdr
        unfold Directory at dir
        simp only [base,width] at *
        exact inView he (by omega) (by omega) hj
      · apply readShort
        intro he j hj
        have := he.capacity
        have := he.selector
        have := listBound he hdr
        unfold Directory at dir
        simp only [base,width] at *
        exact inView he (by omega) (by omega) hj
      · exact quiet _
      · exact quiet _
      · apply readShort
        intro he j hj
        have := he.capacity
        have := he.selector
        have := listBound he hdr
        unfold Directory at dir
        simp only [base,width] at *
        exact inView he (by omega) (by omega) hj
      · exact quiet _
      · exact quiet _
      · apply readShort
        intro he j hj
        have := he.capacity
        have := he.selector
        have := listBound he hdr
        unfold Directory at dir
        simp only [base,width] at *
        exact inView he (by omega) (by omega) hj
      · exact quiet _
      · exact quiet _
      · exact quiet _
      · exact quiet _
      · exact quiet _
    split at h
    · rename_i h13
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · apply readShort
        intro he j hj
        have := he.capacity
        have := he.selector
        have := listBound he hdr
        unfold Directory at dir
        simp only [base,width] at *
        exact inView he (by omega) (by omega) hj
      · apply readShort
        intro he j hj
        have := he.capacity
        have := he.selector
        have := listBound he hdr
        unfold Directory at dir
        simp only [base,width] at *
        exact inView he (by omega) (by omega) hj
      · exact quiet _
      · exact quiet _
      · apply readShort
        intro he j hj
        have := he.capacity
        have := he.selector
        have := listBound he hdr
        unfold Directory at dir
        simp only [base,width] at *
        exact inView he (by omega) (by omega) hj
      · exact quiet _
      · exact quiet _
      · apply readShort
        intro he j hj
        have := he.capacity
        have := he.selector
        have := listBound he hdr
        unfold Directory at dir
        simp only [base,width] at *
        exact inView he (by omega) (by omega) hj
      · exact quiet _
      · exact quiet _

    · exact (List.not_mem_nil h).elim
  rw [trace14] at h
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    · exact quiet _
  by_cases h14 : lo m a ≤ hi m a
  case neg =>
    rw [ite_eq_right h14] at h
    exact (List.not_mem_nil h).elim
  rw [ite_eq_left h14] at h
  rw [trace15] at h
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    · exact quiet _
  by_cases h15 : hi m a ≤ extent m a
  case neg =>
    rw [ite_eq_right h15] at h
    exact (List.not_mem_nil h).elim
  rw [ite_eq_left h15] at h
  unfold trace16 at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact quiet _
  · exact quiet _
  · exact quiet _

theorem allowed {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (w : Bool) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e w (events e m a)) :
    if w then writable m a p else readable m a p := by
  obtain ⟨raw, _⟩ := List.mem_filter.mp hp
  obtain ⟨d, hd, hdp⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd, same⟩ := List.mem_filter.mp hd
  obtain ⟨ev, hev, hde⟩ := List.mem_flatMap.mp hd
  have kind : d.write = w := beq_iff_eq.mp same
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hdp
  rw [← kind]
  exact (eventBound e m a ev hev).2.2 d hde he j (List.mem_range.mp hj)

theorem noCalls (e : Env) (m : Lantern.Reference.Memory) (a : Args) : calls e (events e m a) = [] := by
  have silent : ∀ ev ∈ events e m a, ev.target = none :=
    fun ev h => (eventBound e m a ev h).2.1
  generalize events e m a = log at silent ⊢
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro name h
  obtain ⟨ev, hev, target⟩ := List.mem_filterMap.mp h
  simp only [silent ev hev, Option.map_none] at target
  contradiction

theorem noStack (e : Env) (m : Lantern.Reference.Memory) (a : Args) : stackUse e (events e m a) = 0 := by
  unfold stackUse
  have mapped : (events e m a).map (fun ev => (get e.cpu 2 - Event.sp ev).toNat) =
      (events e m a).map (fun _ => 0) := by
    apply List.map_congr_left
    intro ev h
    rw [(eventBound e m a ev h).1, BitVec.sub_self]
    rfl
  rw [mapped]
  generalize events e m a = evs
  induction evs with
  | nil => rfl
  | cons _ rest ih => exact ih

theorem stepsBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).length ≤ stepBound m a := by
  have t18 : (trace18 e m a).length ≤ 2 := by
    unfold trace18
    simp
  have t17 : (trace17 e m a).length ≤ 3 := by
    unfold trace17
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have t16 : (trace16 e m a).length ≤ 6 := by
    unfold trace16
    simp
  have t15 : (trace15 e m a).length ≤ 7 := by
    unfold trace15
    by_cases h : hi m a ≤ extent m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t14 : (trace14 e m a).length ≤ 8 := by
    unfold trace14
    by_cases h : lo m a ≤ hi m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t13 : (trace13 e m a).length ≤ 33 := by
    unfold trace13
    by_cases h : index m a + 1 < entries m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t12 : (trace12 e m a).length ≤ 35 := by
    unfold trace12
    by_cases h : index m a < entries m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t11 : (trace11 e m a).length ≤ 37 := by
    unfold trace11
    by_cases h : table m a ≤ entries m a * 4
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t10 : (trace10 e m a).length ≤ 39 := by
    unfold trace10
    by_cases h : entries m a ≠ 0
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t9 : (trace9 e m a).length ≤ 51 := by
    unfold trace9
    by_cases h : table m a ≤ extent m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t8 : (trace8 e m a).length ≤ 53 := by
    unfold trace8
    by_cases h : 4 ≤ extent m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t7 : (trace7 e m a).length ≤ 56 := by
    unfold trace7
    by_cases h : extent m a ≠ 0
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t6 : (trace6 e m a).length ≤ 57 := by
    unfold trace6
    by_cases h : limit m a ≤ bodyLen m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t5 : (trace5 e m a).length ≤ 81 := by
    unfold trace5
    by_cases h : first m a ≤ limit m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t4 : (trace4 e m a).length ≤ 85 := by
    unfold trace4
    by_cases h : 216 ≤ bodyLen m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t3 : (trace3 e m a).length ≤ 98 := by
    unfold trace3
    by_cases h : inner m a ≤ rest m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t2 : (trace2 e m a).length ≤ 101 := by
    unfold trace2
    by_cases h : 88 ≤ rest m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t1 : (trace1 e m a).length ≤ 104 := by
    unfold trace1
    by_cases h : message m a ≤ count m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t0 : (trace0 e m a).length ≤ 108 := by
    unfold trace0
    by_cases h : 184 ≤ count m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have tail : (tailTrace e a (decide (Valid m a))).length ≤ 4 := by
    unfold tailTrace
    split <;> simp
  simp only [events,prefixTrace,List.length_append,List.length_cons,List.length_nil,stepBound]
  omega

theorem deterministic {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (c : Completed e m a) {f : Final} {run : Lantern.Contract.Run}
    (hx : Exec e f run) : f = c.final ∧ run = project e c.final.cpu (events e m a) := by
  obtain ⟨tr, w, hproj⟩ := hx
  rw [ha.1.execRun] at w
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique w c.walked
  have hf : f = c.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨c.final.sail, c.final.cpu⟩ := by rw [hs, hc]
      _ = c.final := by cases c.final; rfl
  exact ⟨hf, by rw [hproj, hf, ht]⟩

private theorem guaranteeFor (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (f : CPU) (tr : List Event)
    (res : result m a (f.reg 10).toNat f.mem)
    (reads : ∀ p ∈ dataBytes e false tr, readable m a p)
    (writes : ∀ p ∈ dataBytes e true tr, writable m a p)
    (frame : ∀ p, ¬writable m a p → f.mem p = m p)
    (nocall : calls e tr = []) (depth : stackUse e tr = 0)
    (steps : tr.length ≤ stepBound m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e f tr) := by
  refine ⟨res, fun p hp => Or.inl (writes p hp), fun p hp => Or.inl (reads p hp),
    fun p outside _ _ => frame p outside, fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, steps, rfl⟩
  · intro name h
    change name ∈ calls e tr at h
    rw [nocall] at h
    exact (List.not_mem_nil h).elim
  · change stackUse e tr ≤ 0
    rw [depth]
    exact Nat.le_refl _

private theorem projectedGuarantees {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (_ha : admitted e m a) (c : Completed e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e c.final.cpu (events e m a)) := by
  refine guaranteeFor e m a c.final.cpu (events e m a) c.outcome
    (fun p hp => allowed (e := e) he false p hp) (fun p hp => allowed (e := e) he true p hp)
    ?_ (noCalls e m a) (noStack e m a) (stepsBound e m a)
  exact c.frame

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execute e m a he ha
  have eval : Exec e c.final (project e c.final.cpu (events e m a)) := by
    refine ⟨events e m a, ?_, rfl⟩
    rw [ha.1.execRun]
    exact c.walked
  refine ⟨⟨c.final, _, eval⟩, ?_⟩
  intro f run hx
  change Final at f
  obtain ⟨rfl, rfl⟩ := deterministic ha c (show Exec e f run from hx)
  exact ⟨projectedGuarantees he ha c, c.abi⟩

theorem eventsEq {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} (a : Args)
    (ent : Entry m₁ a) (pub : SamePublic e₁ e₂)
    (bytes : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    events e₁ m₁ a = events e₂ m₂ a := by
  obtain ⟨hb, _, _, _, _, _, hs, _⟩ := pub
  have same (p n : Nat) (rd : ∀ j, j < n → readable m₁ a (addr p + addr j)) :
      readLE m₁ p n = readLE m₂ p n := by
    apply readLE_congr
    intro j hj
    rw [show addr (p+j) = addr p + addr j from BitVec.ofNat_add ..]
    exact bytes _ (rd j hj)
  have countE : count m₂ a = count m₁ a := (same _ 8 (fun _ => readHeader ent (d := 16) (by decide))).symm
  have startE : start m₂ a = start m₁ a := (same _ 8 (fun _ => readHeader ent (d := 8) (by decide))).symm
  have payloadE : payload m₂ a = payload m₁ a := by rw [payload,payload,startE]
  have fieldE : field m₂ a = field m₁ a := (same _ 8 (fun _ => readQuery ent (d := 0) (by decide))).symm
  have indexE : index m₂ a = index m₁ a := (same _ 8 (fun _ => readQuery ent (d := 8) (by decide))).symm
  by_cases h0 : 184 ≤ count m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject0 h0
    have v2 : ¬Valid m₂ a := by
      exact reject0 (by simpa only [countE,startE,payloadE,fieldE,indexE] using h0)
    simp only [events,prefixTrace,tailTrace,quietEvent,readEvent,smallRead,get,written,pcAt,hb,hs,trace0,trace17,trace18,
        countE,startE,payloadE,fieldE,indexE,h0,ite_true,ite_false,v1,v2,decide_true,decide_false]
  have messageE : message m₂ a = message m₁ a := by
    rw [message,message,offset_eq,offset_eq,payloadE]
    exact (same _ 4 (fun j hj => readMessage ent (by omega) hj)).symm
  have restE : rest m₂ a = rest m₁ a := by rw [rest,rest,countE,messageE]
  have msgPosE : msgPos m₂ a = msgPos m₁ a := by rw [msgPos,msgPos,startE,messageE]
  by_cases h1 : message m₁ a ≤ count m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject1 h1
    have v2 : ¬Valid m₂ a := by
      exact reject1 (by simpa only [countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE] using h1)
    simp only [events,prefixTrace,tailTrace,quietEvent,readEvent,smallRead,get,written,pcAt,hb,hs,trace0,trace1,trace17,
        trace18,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,h0,h1,ite_true,ite_false,v1,v2,decide_true,decide_false]
  by_cases h2 : 88 ≤ rest m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject2 h2
    have v2 : ¬Valid m₂ a := by
      exact reject2 (by simpa only [countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE] using h2)
    simp only [events,prefixTrace,tailTrace,quietEvent,readEvent,smallRead,get,written,pcAt,hb,hs,trace0,trace1,trace2,trace17,
        trace18,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,h0,h1,h2,ite_true,ite_false,v1,v2,decide_true,decide_false]
  have innerE : inner m₂ a = inner m₁ a := by
    rw [inner,inner,offset_eq,offset_eq,msgPosE]
    exact (same _ 4 (fun j hj => readInner ent h2 hj)).symm
  have bodyPosE : bodyPos m₂ a = bodyPos m₁ a := by rw [bodyPos,bodyPos,msgPosE,innerE]
  have bodyLenE : bodyLen m₂ a = bodyLen m₁ a := by rw [bodyLen,bodyLen,restE,innerE]
  by_cases h3 : inner m₁ a ≤ rest m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject3 h3
    have v2 : ¬Valid m₂ a := by
      exact reject3 (by simpa only [countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE] using h3)
    simp only [events,prefixTrace,tailTrace,quietEvent,readEvent,smallRead,get,written,pcAt,hb,hs,trace0,trace1,trace2,trace3,
        trace17,trace18,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,h0,h1,h2,h3,
        ite_true,ite_false,v1,v2,decide_true,decide_false]
  by_cases h4 : 216 ≤ bodyLen m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject4 h4
    have v2 : ¬Valid m₂ a := by
      exact reject4 (by simpa only [countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE] using h4)
    simp only [events,prefixTrace,tailTrace,quietEvent,readEvent,smallRead,get,written,pcAt,hb,hs,trace0,trace1,trace2,trace3,
        trace4,trace17,trace18,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,h0,h1,h2,
        h3,h4,ite_true,ite_false,v1,v2,decide_true,decide_false]
  have directoryE : directory m₂ a = directory m₁ a := by rw [directory,directory,bodyPosE,fieldE]
  have firstE : first m₂ a = first m₁ a := by
    rw [first,first,offset_eq,offset_eq,directoryE]
    exact (same _ 4 (fun j hj => readField ent h4 (d := 204) (by decide) hj)).symm
  have limitE : limit m₂ a = limit m₁ a := by
    rw [limit,limit,offset_eq,offset_eq,directoryE]
    exact (same _ 4 (fun j hj => readField ent h4 (d := 208) (by decide) hj)).symm
  have listPosE : listPos m₂ a = listPos m₁ a := by rw [listPos,listPos,bodyPosE,firstE]
  have extentE : extent m₂ a = extent m₁ a := by rw [extent,extent,limitE,firstE]
  have baseE : base m₂ a = base m₁ a := by rw [base,base,listPosE]
  by_cases h5 : first m₁ a ≤ limit m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject5 h5
    have v2 : ¬Valid m₂ a := by
      exact reject5 (by simpa only [countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,
          directoryE,firstE,limitE,listPosE,extentE,baseE] using h5)
    simp only [events,prefixTrace,tailTrace,quietEvent,readEvent,smallRead,get,written,pcAt,hb,hs,trace0,trace1,trace2,trace3,
        trace4,trace5,trace17,trace18,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,
        directoryE,firstE,limitE,listPosE,extentE,baseE,h0,h1,h2,h3,h4,h5,ite_true,ite_false,v1,v2,decide_true,decide_false]
  by_cases h6 : limit m₁ a ≤ bodyLen m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject6 h6
    have v2 : ¬Valid m₂ a := by
      exact reject6 (by simpa only [countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,
          directoryE,firstE,limitE,listPosE,extentE,baseE] using h6)
    simp only [events,prefixTrace,tailTrace,quietEvent,readEvent,smallRead,get,written,pcAt,hb,hs,trace0,trace1,trace2,trace3,
        trace4,trace5,trace6,trace17,trace18,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,
        bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,h0,h1,h2,h3,h4,h5,h6,ite_true,ite_false,v1,v2,decide_true,decide_false]
  have hdr : Header m₁ a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  by_cases h7 : extent m₁ a ≠ 0
  case neg =>
    have v1 : Valid m₁ a := ⟨hdr, Or.inl (Decidable.of_not_not h7)⟩
    have v2 : Valid m₂ a := by
      simpa only [Valid,Header,Directory,Slice,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,
          bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,show extent m₁ a = 0 from Decidable.of_not_not h7,true_or] using v1
    simp only [events,prefixTrace,tailTrace,quietEvent,readEvent,smallRead,get,written,pcAt,hb,hs,trace0,trace1,trace2,trace3,
        trace4,trace5,trace6,trace7,trace17,trace18,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,
        bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,h0,h1,h2,h3,h4,h5,h6,h7,ite_true,ite_false,v1,v2,
        decide_true,decide_false,show ¬((0:Nat) ≠ 0) by decide,show extent m₁ a = 0 from Decidable.of_not_not h7]
  by_cases h8 : 4 ≤ extent m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject8 h7 h8
    have v2 : ¬Valid m₂ a := by
      exact reject8 (by rw [extentE]; exact h7) (by simpa only [countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,
          innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE] using h8)
    simp only [events,prefixTrace,tailTrace,quietEvent,readEvent,smallRead,get,written,pcAt,hb,hs,trace0,trace1,trace2,trace3,
        trace4,trace5,trace6,trace7,trace8,trace17,trace18,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,
        bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,h0,h1,h2,h3,h4,h5,h6,h7,h8,ite_true,ite_false,v1,v2,
        decide_true,decide_false]
  have tableE : table m₂ a = table m₁ a := by
    rw [table,table,offset_eq,offset_eq,baseE]
    exact (same _ 4 (fun j hj => readTable ent hdr h8 hj)).symm
  have entriesE : entries m₂ a = entries m₁ a := by rw [entries,entries,tableE]
  by_cases h9 : table m₁ a ≤ extent m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject9 h7 h9
    have v2 : ¬Valid m₂ a := by
      exact reject9 (by rw [extentE]; exact h7) (by simpa only [countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,
          innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE] using h9)
    simp only [events,prefixTrace,tailTrace,quietEvent,readEvent,smallRead,get,written,pcAt,hb,hs,trace0,trace1,trace2,trace3,
        trace4,trace5,trace6,trace7,trace8,trace9,trace17,trace18,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,
        innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,
        ite_true,ite_false,v1,v2,decide_true,decide_false]
  by_cases h10 : entries m₁ a ≠ 0
  case neg =>
    have v1 : ¬Valid m₁ a := reject10 h7 h10
    have v2 : ¬Valid m₂ a := by
      exact reject10 (by rw [extentE]; exact h7) (by simpa only [countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,
          innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE] using h10)
    simp only [events,prefixTrace,tailTrace,quietEvent,readEvent,smallRead,get,written,pcAt,hb,hs,trace0,trace1,trace2,trace3,
        trace4,trace5,trace6,trace7,trace8,trace9,trace10,trace17,trace18,countE,startE,payloadE,fieldE,indexE,messageE,restE,
        msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE,h0,h1,h2,h3,h4,h5,h6,
        h7,h8,h9,h10,ite_true,ite_false,v1,v2,decide_true,decide_false]
  by_cases h11 : table m₁ a ≤ entries m₁ a * 4
  case neg =>
    have v1 : ¬Valid m₁ a := reject11 h7 h11
    have v2 : ¬Valid m₂ a := by
      exact reject11 (by rw [extentE]; exact h7) (by simpa only [countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,
          innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE] using h11)
    simp only [events,prefixTrace,tailTrace,quietEvent,readEvent,smallRead,get,written,pcAt,hb,hs,trace0,trace1,trace2,trace3,
        trace4,trace5,trace6,trace7,trace8,trace9,trace10,trace11,trace17,trace18,countE,startE,payloadE,fieldE,indexE,
        messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE,h0,h1,
        h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,ite_true,ite_false,v1,v2,decide_true,decide_false]
  have dir : Directory m₁ a := directoryOK h8 h9 h10 h11
  by_cases h12 : index m₁ a < entries m₁ a
  case neg =>
    have v1 : Valid m₁ a := ⟨hdr,Or.inr ⟨dir,Or.inl (Nat.le_of_not_lt h12)⟩⟩
    have v2 : Valid m₂ a := by
      simpa only [Valid,Header,Directory,Slice,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,
          bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE,Nat.le_of_not_lt h12,true_or] using v1
    simp only [events,prefixTrace,tailTrace,quietEvent,readEvent,smallRead,get,written,pcAt,hb,hs,trace0,trace1,trace2,trace3,
        trace4,trace5,trace6,trace7,trace8,trace9,trace10,trace11,trace12,trace17,trace18,countE,startE,payloadE,fieldE,indexE,
        messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE,h0,h1,
        h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,ite_true,ite_false,v1,v2,decide_true,decide_false]
  have itemE : item m₂ a = item m₁ a := by rw [item,item,baseE,indexE]
  have loE : lo m₂ a = lo m₁ a := by
    rw [lo,lo,offset_eq,offset_eq,itemE]
    exact (same _ 4 (fun j hj => readItem ent hdr dir h12 hj)).symm
  have hiE : hi m₂ a = hi m₁ a := by
    rw [hi,hi,indexE,entriesE,itemE,extentE]
    split
    · rename_i h
      rw [offset_eq,offset_eq,width]
      exact (same _ 4 (fun j hj => readNext ent hdr dir h hj)).symm
    · rfl
  by_cases h14 : lo m₁ a ≤ hi m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject14 h7 h12 h14
    have v2 : ¬Valid m₂ a := by
      exact reject14 (by rw [extentE]; exact h7) (by rw [indexE,entriesE];exact h12) (by simpa only [countE,startE,payloadE,
          fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,
          entriesE,itemE,loE,hiE] using h14)
    simp only [events,prefixTrace,tailTrace,quietEvent,readEvent,smallRead,get,written,pcAt,hb,hs,trace0,trace1,trace2,trace3,
        trace4,trace5,trace6,trace7,trace8,trace9,trace10,trace11,trace12,trace13,trace14,trace17,trace18,countE,startE,
        payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,
        tableE,entriesE,itemE,loE,hiE,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h14,ite_true,ite_false,v1,v2,decide_true,decide_false]
  by_cases h15 : hi m₁ a ≤ extent m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject15 h7 h12 h15
    have v2 : ¬Valid m₂ a := by
      exact reject15 (by rw [extentE]; exact h7) (by rw [indexE,entriesE];exact h12) (by simpa only [countE,startE,payloadE,
          fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,
          entriesE,itemE,loE,hiE] using h15)
    simp only [events,prefixTrace,tailTrace,quietEvent,readEvent,smallRead,get,written,pcAt,hb,hs,trace0,trace1,trace2,trace3,
        trace4,trace5,trace6,trace7,trace8,trace9,trace10,trace11,trace12,trace13,trace14,trace15,trace17,trace18,countE,
        startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,
        extentE,baseE,tableE,entriesE,itemE,loE,hiE,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h14,h15,ite_true,ite_false,v1,v2,
        decide_true,decide_false]
  have v1 : Valid m₁ a := ⟨hdr,Or.inr ⟨dir,Or.inr ⟨h14,h15⟩⟩⟩
  have v2 : Valid m₂ a := by
    simpa only [Valid,Header,Directory,Slice,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,
        bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE,itemE,loE,hiE] using v1
  simp only [events,prefixTrace,tailTrace,quietEvent,readEvent,smallRead,get,written,pcAt,hb,hs,trace0,trace1,trace2,trace3,
      trace4,trace5,trace6,trace7,trace8,trace9,trace10,trace11,trace12,trace13,trace14,trace15,trace16,trace17,trace18,countE,
      startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,
      baseE,tableE,entriesE,itemE,loE,hiE,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h14,h15,ite_true,ite_false,v1,v2,
      decide_true,decide_false]

private theorem projectionTrace (e₁ e₂ : Env) (f₁ f₂ : CPU) (es₁ es₂ : List Event)
    (pub : SamePublic e₁ e₂) (same : es₁ = es₂)
    (no₁ : calls e₁ es₁ = []) (no₂ : calls e₂ es₂ = []) :
    let r₁ := project e₁ f₁ es₁
    let r₂ := project e₂ f₂ es₂
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps := by
  obtain ⟨hb, ht, _, hs, _, _, hsp, _⟩ := pub
  have data (w : Bool) : dataBytes e₁ w es₁ = dataBytes e₂ w es₂ := by
    rw [same]
    simp only [dataBytes, image, stack, hb, ht, hs, hsp]
  exact ⟨data false, data true, no₁.trans no₂.symm, rfl, congrArg List.length same⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  change Final at f₁ f₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic ha₁ c₁ (show Exec e₁ f₁ run₁ from hx₁)
  obtain ⟨_, rfl⟩ := deterministic ha₂ c₂ (show Exec e₂ f₂ run₂ from hx₂)
  exact projectionTrace e₁ e₂ c₁.final.cpu c₂.final.cpu (events e₁ m₁ a) (events e₂ m₂ a) pub
    (eventsEq a he₁ pub fun p hp => bytes p hp (fun h => h)) (noCalls e₁ m₁ a) (noCalls e₂ m₂ a)

def controlExecution (e : Env) (f : Final) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, e.execRun e.sail e.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

theorem controlTrace : NodeBodyItem.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  obtain ⟨tr₁, w₁, rfl⟩ := hx₁
  obtain ⟨tr₂, w₂, rfl⟩ := hx₂
  rw [ha₁.1.execRun] at w₁
  rw [ha₂.1.execRun] at w₂
  rw [(GenericSailWalk.unique w₁ c₁.walked).2.2, (GenericSailWalk.unique w₂ c₂.walked).2.2,
    eventsEq a he₁ pub bytes]

end Lantern.Proofs.RISCV64.lantern_node_body_item

namespace Lantern.RISCV64.lantern_node_body_item

abbrev machine := Lantern.Proofs.RISCV64.lantern_node_body_item.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_node_body_item.stepBound

theorem equal : Lantern.Reference.NodeBodyItem.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_node_body_item.equal

theorem publicTrace : Lantern.Reference.NodeBodyItem.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_node_body_item.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeBodyItem.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_node_body_item.nonVacuity

theorem controlTrace (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Lantern.Reference.NodeBodyItem.Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Lantern.Reference.Address) (h₁ : Lantern.Reference.NodeBodyItem.spec.entry m₁ a)
    (h₂ : Lantern.Reference.NodeBodyItem.spec.entry m₂ a)
    (ha₁ : machine.admissible e₁ m₁ a) (ha₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (bytes : ∀ p, Lantern.Reference.NodeBodyItem.spec.readable m₁ a p →
      ¬Lantern.Reference.NodeBodyItem.spec.secret m₁ a p → m₁ p = m₂ p) :
    Lantern.Proofs.RISCV64.lantern_node_body_item.controlExecution e₁ f₁ pcs₁ →
      Lantern.Proofs.RISCV64.lantern_node_body_item.controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ :=
  Lantern.Proofs.RISCV64.lantern_node_body_item.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
    h₁ h₂ ha₁ ha₂ pub (fun p hp => bytes p hp (fun h => h))

end Lantern.RISCV64.lantern_node_body_item
