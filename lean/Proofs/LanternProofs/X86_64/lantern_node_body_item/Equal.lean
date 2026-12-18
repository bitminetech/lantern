import LanternProofs.X86_64.lantern_node_body_item.Witness
import LanternProofs.X86_64.lantern_node_body_item.Replay

namespace Lantern.Proofs.X86_64.lantern_node_body_item

open Lantern.Proofs.NodeBodyItem
open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeBodyItem Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

private abbrev observations (e : Env) (m : Memory) (a : Args) :=
  observe e.cpu ((fullPath e m a).map Prod.snd)

private def visible (e : Env) (p : Lantern.Reference.Address) := !decide (stack e p) && !decide (code e p)

private theorem returnFiltered (e : Env) {p : Preset} (ha : Match e p) :
    (returnRead e).addresses.filter (visible e) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  have hs := returnSlotStack ha (List.mem_range.mp hj)
  simp [visible, returnRead, hs]

private def bytesFor (e : Env) (w : Bool) (xs : List DataAccess) : List Lantern.Reference.Address :=
  ((xs.filter (·.write == w)).flatMap DataAccess.addresses).filter (visible e)

private theorem inputs (m : Memory) (a : Args) {d : DataAccess}
    (hd : d ∈ stemAccess m a) :
    d.write = false ∧ (Entry m a → ∀ p ∈ d.addresses, readable m a p) := by
  unfold stemAccess at hd
  rw [data0] at hd
  rcases List.mem_append.mp hd with hd|hd
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl <;>
      refine ⟨rfl,fun he p h => ?_⟩ <;> obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    · exact readHeader he (d := 16) (by decide) (List.mem_range.mp hj)
    · exact readHeader he (d := 8) (by decide) (List.mem_range.mp hj)
  by_cases h0 : 184 ≤ count m a
  case neg =>
    rw [ite_eq_right h0] at hd
    exact (List.not_mem_nil hd).elim
  rw [ite_eq_left h0] at hd
  rw [data1] at hd
  rcases List.mem_append.mp hd with hd|hd
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl <;>
      refine ⟨rfl,fun he p h => ?_⟩ <;> obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    · exact readMessage he (by omega) (List.mem_range.mp hj)
  by_cases h1 : message m a ≤ count m a
  case neg =>
    rw [ite_eq_right h1] at hd
    exact (List.not_mem_nil hd).elim
  rw [ite_eq_left h1] at hd
  rw [data2] at hd
  rcases List.mem_append.mp hd with hd|hd
  · exact (List.not_mem_nil hd).elim
  by_cases h2 : 88 ≤ rest m a
  case neg =>
    rw [ite_eq_right h2] at hd
    exact (List.not_mem_nil hd).elim
  rw [ite_eq_left h2] at hd
  rw [data3] at hd
  rcases List.mem_append.mp hd with hd|hd
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl <;>
      refine ⟨rfl,fun he p h => ?_⟩ <;> obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    · exact readInner he h2 (List.mem_range.mp hj)
  by_cases h3 : inner m a ≤ rest m a
  case neg =>
    rw [ite_eq_right h3] at hd
    exact (List.not_mem_nil hd).elim
  rw [ite_eq_left h3] at hd
  rw [data4] at hd
  rcases List.mem_append.mp hd with hd|hd
  · exact (List.not_mem_nil hd).elim
  by_cases h4 : 216 ≤ bodyLen m a
  case neg =>
    rw [ite_eq_right h4] at hd
    exact (List.not_mem_nil hd).elim
  rw [ite_eq_left h4] at hd
  rw [data5] at hd
  rcases List.mem_append.mp hd with hd|hd
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl <;>
      refine ⟨rfl,fun he p h => ?_⟩ <;> obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    · exact readQuery he (d := 0) (by decide) (List.mem_range.mp hj)
    · exact readField he h4 (d := 204) (by decide) (List.mem_range.mp hj)
    · exact readField he h4 (d := 208) (by decide) (List.mem_range.mp hj)
  by_cases h5 : first m a ≤ limit m a
  case neg =>
    rw [ite_eq_right h5] at hd
    exact (List.not_mem_nil hd).elim
  rw [ite_eq_left h5] at hd
  rw [data6] at hd
  rcases List.mem_append.mp hd with hd|hd
  · exact (List.not_mem_nil hd).elim
  by_cases h6 : limit m a ≤ bodyLen m a
  case neg =>
    rw [ite_eq_right h6] at hd
    exact (List.not_mem_nil hd).elim
  rw [ite_eq_left h6] at hd
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  rw [data7] at hd
  rcases List.mem_append.mp hd with hd|hd
  · exact (List.not_mem_nil hd).elim
  by_cases h7 : extent m a ≠ 0
  case neg =>
    rw [ite_eq_right h7] at hd
    simp [data17,data18] at hd
  rw [ite_eq_left h7] at hd
  rw [data8] at hd
  rcases List.mem_append.mp hd with hd|hd
  · exact (List.not_mem_nil hd).elim
  by_cases h8 : 4 ≤ extent m a
  case neg =>
    rw [ite_eq_right h8] at hd
    exact (List.not_mem_nil hd).elim
  rw [ite_eq_left h8] at hd
  rw [data9] at hd
  rcases List.mem_append.mp hd with hd|hd
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl <;>
      refine ⟨rfl,fun he p h => ?_⟩ <;> obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    · exact readTable he hdr h8 (List.mem_range.mp hj)
  by_cases h9 : table m a ≤ extent m a
  case neg =>
    rw [ite_eq_right h9] at hd
    exact (List.not_mem_nil hd).elim
  rw [ite_eq_left h9] at hd
  rw [data10] at hd
  rcases List.mem_append.mp hd with hd|hd
  · exact (List.not_mem_nil hd).elim
  by_cases h10 : entries m a ≠ 0
  case neg =>
    rw [ite_eq_right h10] at hd
    exact (List.not_mem_nil hd).elim
  rw [ite_eq_left h10] at hd
  rw [data11] at hd
  rcases List.mem_append.mp hd with hd|hd
  · exact (List.not_mem_nil hd).elim
  by_cases h11 : table m a ≤ entries m a * 4
  case neg =>
    rw [ite_eq_right h11] at hd
    exact (List.not_mem_nil hd).elim
  rw [ite_eq_left h11] at hd
  have dir : Directory m a := directoryOK h8 h9 h10 h11
  rw [data12] at hd
  rcases List.mem_append.mp hd with hd|hd
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl <;>
      refine ⟨rfl,fun he p h => ?_⟩ <;> obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    · exact readQuery he (d := 8) (by decide) (List.mem_range.mp hj)
  by_cases h12 : index m a < entries m a
  case neg =>
    rw [ite_eq_right h12] at hd
    simp [data17,data18] at hd
  rw [ite_eq_left h12] at hd
  rw [data13] at hd
  rcases List.mem_append.mp hd with hd|hd
  · rcases List.mem_append.mp hd with hd|hd
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl <;>
        refine ⟨rfl,fun he p h => ?_⟩ <;> obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      · exact readItem he hdr dir h12 (List.mem_range.mp hj)
    split at hd
    case isFalse => exact (List.not_mem_nil hd).elim
    rename_i h13
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl <;>
      refine ⟨rfl,fun he p h => ?_⟩ <;> obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    · exact Lantern.Reference.NodeBodyItem.readNext he hdr dir h13 (List.mem_range.mp hj)
  rw [data14] at hd
  rcases List.mem_append.mp hd with hd|hd
  · exact (List.not_mem_nil hd).elim
  by_cases h14 : lo m a ≤ hi m a
  case neg =>
    rw [ite_eq_right h14] at hd
    exact (List.not_mem_nil hd).elim
  rw [ite_eq_left h14] at hd
  rw [data15] at hd
  rcases List.mem_append.mp hd with hd|hd
  · exact (List.not_mem_nil hd).elim
  by_cases h15 : hi m a ≤ extent m a
  case neg =>
    rw [ite_eq_right h15] at hd
    exact (List.not_mem_nil hd).elim
  rw [ite_eq_left h15] at hd
  exact (List.not_mem_nil hd).elim

private theorem readBytes {e : Env} {m : Memory} {a : Args} (ha : Match e a.preset)
    (c : Completed e m a) :
    dataBytes e false (observations e m a) = ((stemAccess m a).flatMap DataAccess.addresses).filter (visible e) := by
  change bytesFor e false (accessList (observations e m a)) = _
  rw [c.rawAccesses]
  unfold bytesFor
  have filtered : (stemAccess m a ++ writes m a ++ [returnRead e]).filter (·.write == false) =
      stemAccess m a ++ [returnRead e] := by
    have pr : (stemAccess m a).filter (·.write == false) = stemAccess m a := by
      apply List.filter_eq_self.mpr
      intro d hd
      simp [(inputs m a hd).1]
    rw [List.filter_append,List.filter_append,pr]
    unfold writes
    split <;> simp [returnRead]
  rw [filtered, List.flatMap_append, List.filter_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, returnFiltered e ha]

private theorem writeBytes {e : Env} {m : Memory} {a : Args} (c : Completed e m a) :
    dataBytes e true (observations e m a) = ((writes m a).flatMap DataAccess.addresses).filter (visible e) := by
  change bytesFor e true (accessList (observations e m a)) = _
  rw [c.rawAccesses]
  have pr : (stemAccess m a).filter (·.write == true) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d hd
    simp [(inputs m a hd).1]
  unfold bytesFor
  rw [List.filter_append,List.filter_append,pr]
  unfold writes
  split <;> simp [returnRead]

private theorem readPermitted {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : Match e a.preset)
    (c : Completed e m a) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e false (observations e m a)) :
    readable m a p := by
  rw [readBytes ha c] at hp
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  exact (inputs m a hd).2 he p h

private theorem writePermitted {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (c : Completed e m a) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e true (observations e m a)) :
    writable m a p := by
  rw [writeBytes c] at hp
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  unfold writes at hd
  split at hd
  case isFalse => exact (List.not_mem_nil hd).elim
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl <;> obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  · exact Lantern.Proofs.NodeBodyItem.inWord he (d := 0) (by decide) (List.mem_range.mp hj)
  · exact Lantern.Proofs.NodeBodyItem.inWord he (d := 8) (by decide) (List.mem_range.mp hj)
  · exact Lantern.Proofs.NodeBodyItem.inWord he (d := 16) (by decide) (List.mem_range.mp hj)

theorem noCalls {e : Env} {m : Memory} {a : Args} (c : Completed e m a) :
    calls e (observations e m a) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  obtain ⟨row, hmem, eq⟩ := List.mem_map.mp (observe_mem_snd hx)
  rw [← eq]
  exact c.noCall row hmem

theorem stepsBound (e : Env) (m : Memory) (a : Args) :
    (fullPath e m a).length ≤ stepBound m a := by
  have t18 : (rows18 m a).length ≤ 2 := by
    unfold rows18
    decide
  have t17 : (rows17 m a).length ≤ 3 := by
    unfold rows17
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have t16 : (rows16 m a).length ≤ 7 := by
    unfold rows16
    decide
  have t15 : (rows15 m a).length ≤ 9 := by
    unfold rows15
    by_cases h : hi m a ≤ extent m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t14 : (rows14 m a).length ≤ 11 := by
    unfold rows14
    by_cases h : lo m a ≤ hi m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t13 : (rows13 m a).length ≤ 21 := by
    unfold rows13
    by_cases h : index m a + 1 < entries m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t12 : (rows12 m a).length ≤ 24 := by
    unfold rows12
    by_cases h : index m a < entries m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t11 : (rows11 m a).length ≤ 29 := by
    unfold rows11
    by_cases h : table m a ≤ entries m a * 4
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t10 : (rows10 m a).length ≤ 33 := by
    unfold rows10
    by_cases h : entries m a ≠ 0
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t9 : (rows9 m a).length ≤ 38 := by
    unfold rows9
    by_cases h : table m a ≤ extent m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t8 : (rows8 m a).length ≤ 40 := by
    unfold rows8
    by_cases h : 4 ≤ extent m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t7 : (rows7 m a).length ≤ 45 := by
    unfold rows7
    by_cases h : extent m a ≠ 0
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t6 : (rows6 m a).length ≤ 47 := by
    unfold rows6
    by_cases h : limit m a ≤ bodyLen m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t5 : (rows5 m a).length ≤ 55 := by
    unfold rows5
    by_cases h : first m a ≤ limit m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t4 : (rows4 m a).length ≤ 59 := by
    unfold rows4
    by_cases h : 216 ≤ bodyLen m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t3 : (rows3 m a).length ≤ 65 := by
    unfold rows3
    by_cases h : inner m a ≤ rest m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t2 : (rows2 m a).length ≤ 68 := by
    unfold rows2
    by_cases h : 88 ≤ rest m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t1 : (rows1 m a).length ≤ 73 := by
    unfold rows1
    by_cases h : message m a ≤ count m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  have t0 : (rows0 m a).length ≤ 77 := by
    unfold rows0
    by_cases h : 184 ≤ count m a
    · rw [ite_eq_left h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [ite_eq_right h]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  unfold fullPath stemRows
  split <;> simp only [path,List.length_map,List.length_append,List.length_cons,List.length_nil,stepBound] <;> omega

private theorem deterministic {e : Env} {m : Memory} {a : Args} (c : Completed e m a)
    {f : Cpu} {run : Lantern.Contract.Run} (he : Exec e f run) :
    f = c.final ∧ run = project e c.final (fullPath e m a) := by
  obtain ⟨tr, hw, hc, hp⟩ := he
  obtain ⟨rfl, rfl⟩ := closes_unique hw hc c.walked c.closes
  exact ⟨rfl, hp⟩

private theorem guaranteeFor (e : Env) (m : Memory) (a : Args) (f : Cpu)
    (tr : List (Val × Instr))
    (res : result m a (get f .rax).toNat f.mem.read)
    (reads : ∀ p ∈ dataBytes e false (observe e.cpu (tr.map Prod.snd)), readable m a p)
    (writes : ∀ p ∈ dataBytes e true (observe e.cpu (tr.map Prod.snd)), writable m a p)
    (frame : ∀ p, ¬writable m a p → f.mem.read p = m p)
    (nocall : calls e (observe e.cpu (tr.map Prod.snd)) = [])
    (depth : stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 8)
    (steps : tr.length ≤ stepBound m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) := by
  refine ⟨res, fun p hp => Or.inl (writes p hp), fun p hp => Or.inl (reads p hp),
    fun p outside _ _ => frame p outside, fun _ _ h => h.elim, fun _ => rfl, ?_, depth, steps, rfl⟩
  intro name h
  change name ∈ calls e (observe e.cpu (tr.map Prod.snd)) at h
  rw [nocall] at h
  exact (List.not_mem_nil h).elim

private theorem depthBound {e : Env} {m : Memory} {a : Args} (c : Completed e m a) :
    stackUse e (observations e m a) ≤ 8 := by
  apply stackUse_le_of_all
  intro pair hp
  have hs : pair.1.regs.get .rsp = e.cpu.regs.get .rsp := c.stackAtStep pair hp
  rw [hs]
  have h : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
  rw [h]
  decide

private theorem projectedGuarantees {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (c : Completed e m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e c.final (fullPath e m a)) := by
  refine guaranteeFor e m a c.final (fullPath e m a) c.outcome
    (readPermitted he ha.1 c) (writePermitted he c) ?_ (noCalls c) (depthBound c) (stepsBound e m a)
  exact c.frame

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execute e m a he ha
  refine ⟨⟨c.final, project e c.final _, ⟨_, c.walked, c.closes, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨rfl, rfl⟩ := deterministic c hx
  exact ⟨projectedGuarantees he ha c, c.abi⟩

theorem bodyRowsEq {m₁ m₂ : Memory} {a : Args} (ent : Entry m₁ a)
    (bytes : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    stemRows m₁ a = stemRows m₂ a ∧ stemAccess m₁ a = stemAccess m₂ a ∧ Valid m₁ a = Valid m₂ a := by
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
    simp only [stemRows,stemAccess,and_self,and_true,true_and,data0,data17,data18,rows0,rows17,rows18,countE,startE,payloadE,
        fieldE,indexE,h0,ite_true,ite_false,v1,v2,decide_true,decide_false]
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
    simp only [stemRows,stemAccess,and_self,and_true,true_and,data0,data1,data17,data18,rows0,rows1,rows17,rows18,countE,
        startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,h0,h1,ite_true,ite_false,v1,v2,decide_true,decide_false]
  by_cases h2 : 88 ≤ rest m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject2 h2
    have v2 : ¬Valid m₂ a := by
      exact reject2 (by simpa only [countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE] using h2)
    simp only [stemRows,stemAccess,and_self,and_true,true_and,data0,data1,data2,data17,data18,rows0,rows1,rows2,rows17,rows18,
        countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,h0,h1,h2,ite_true,ite_false,v1,v2,decide_true,decide_false]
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
    simp only [stemRows,stemAccess,and_self,and_true,true_and,data0,data1,data2,data3,data17,data18,rows0,rows1,rows2,rows3,
        rows17,rows18,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,h0,h1,h2,h3,
        ite_true,ite_false,v1,v2,decide_true,decide_false]
  by_cases h4 : 216 ≤ bodyLen m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject4 h4
    have v2 : ¬Valid m₂ a := by
      exact reject4 (by simpa only [countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE] using h4)
    simp only [stemRows,stemAccess,and_self,and_true,true_and,data0,data1,data2,data3,data4,data17,data18,rows0,rows1,rows2,
        rows3,rows4,rows17,rows18,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,h0,h1,
        h2,h3,h4,ite_true,ite_false,v1,v2,decide_true,decide_false]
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
    simp only [stemRows,stemAccess,and_self,and_true,true_and,data0,data1,data2,data3,data4,data5,data17,data18,rows0,rows1,
        rows2,rows3,rows4,rows5,rows17,rows18,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,
        bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,h0,h1,h2,h3,h4,h5,ite_true,ite_false,v1,v2,decide_true,decide_false]
  by_cases h6 : limit m₁ a ≤ bodyLen m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject6 h6
    have v2 : ¬Valid m₂ a := by
      exact reject6 (by simpa only [countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,
          directoryE,firstE,limitE,listPosE,extentE,baseE] using h6)
    simp only [stemRows,stemAccess,and_self,and_true,true_and,data0,data1,data2,data3,data4,data5,data6,data17,data18,rows0,
        rows1,rows2,rows3,rows4,rows5,rows6,rows17,rows18,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,
        bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,h0,h1,h2,h3,h4,h5,h6,ite_true,ite_false,v1,v2,
        decide_true,decide_false]
  have hdr : Header m₁ a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  by_cases h7 : extent m₁ a ≠ 0
  case neg =>
    have v1 : Valid m₁ a := ⟨hdr, Or.inl (Decidable.of_not_not h7)⟩
    have v2 : Valid m₂ a := by
      simpa only [Valid,Header,Directory,Slice,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,
          bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,show extent m₁ a = 0 from Decidable.of_not_not h7,true_or] using v1
    simp only [stemRows,stemAccess,and_self,and_true,true_and,data0,data1,data2,data3,data4,data5,data6,data7,data17,data18,
        rows0,rows1,rows2,rows3,rows4,rows5,rows6,rows7,rows17,rows18,countE,startE,payloadE,fieldE,indexE,messageE,restE,
        msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,h0,h1,h2,h3,h4,h5,h6,h7,ite_true,
        ite_false,v1,v2,decide_true,decide_false,show ¬((0:Nat) ≠ 0) by decide,show extent m₁ a = 0 from Decidable.of_not_not h7]
  by_cases h8 : 4 ≤ extent m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject8 h7 h8
    have v2 : ¬Valid m₂ a := by
      exact reject8 (by rw [extentE]; exact h7) (by simpa only [countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,
          innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE] using h8)
    simp only [stemRows,stemAccess,and_self,and_true,true_and,data0,data1,data2,data3,data4,data5,data6,data7,data8,data17,
        data18,rows0,rows1,rows2,rows3,rows4,rows5,rows6,rows7,rows8,rows17,rows18,countE,startE,payloadE,fieldE,indexE,
        messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,h0,h1,h2,h3,h4,h5,h6,
        h7,h8,ite_true,ite_false,v1,v2,decide_true,decide_false]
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
    simp only [stemRows,stemAccess,and_self,and_true,true_and,data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,
        data17,data18,rows0,rows1,rows2,rows3,rows4,rows5,rows6,rows7,rows8,rows9,rows17,rows18,countE,startE,payloadE,fieldE,
        indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE,
        h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,ite_true,ite_false,v1,v2,decide_true,decide_false]
  by_cases h10 : entries m₁ a ≠ 0
  case neg =>
    have v1 : ¬Valid m₁ a := reject10 h7 h10
    have v2 : ¬Valid m₂ a := by
      exact reject10 (by rw [extentE]; exact h7) (by simpa only [countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,
          innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE] using h10)
    simp only [stemRows,stemAccess,and_self,and_true,true_and,data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,
        data10,data17,data18,rows0,rows1,rows2,rows3,rows4,rows5,rows6,rows7,rows8,rows9,rows10,rows17,rows18,countE,startE,
        payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,
        tableE,entriesE,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,ite_true,ite_false,v1,v2,decide_true,decide_false]
  by_cases h11 : table m₁ a ≤ entries m₁ a * 4
  case neg =>
    have v1 : ¬Valid m₁ a := reject11 h7 h11
    have v2 : ¬Valid m₂ a := by
      exact reject11 (by rw [extentE]; exact h7) (by simpa only [countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,
          innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE] using h11)
    simp only [stemRows,stemAccess,and_self,and_true,true_and,data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,
        data10,data11,data17,data18,rows0,rows1,rows2,rows3,rows4,rows5,rows6,rows7,rows8,rows9,rows10,rows11,rows17,rows18,
        countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,
        extentE,baseE,tableE,entriesE,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,ite_true,ite_false,v1,v2,decide_true,decide_false]
  have dir : Directory m₁ a := directoryOK h8 h9 h10 h11
  by_cases h12 : index m₁ a < entries m₁ a
  case neg =>
    have v1 : Valid m₁ a := ⟨hdr,Or.inr ⟨dir,Or.inl (Nat.le_of_not_lt h12)⟩⟩
    have v2 : Valid m₂ a := by
      simpa only [Valid,Header,Directory,Slice,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,
          bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE,Nat.le_of_not_lt h12,true_or] using v1
    simp only [stemRows,stemAccess,and_self,and_true,true_and,data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,
        data10,data11,data12,data17,data18,rows0,rows1,rows2,rows3,rows4,rows5,rows6,rows7,rows8,rows9,rows10,rows11,rows12,
        rows17,rows18,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,
        limitE,listPosE,extentE,baseE,tableE,entriesE,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,ite_true,ite_false,v1,v2,
        decide_true,decide_false]
  have itemE : item m₂ a = item m₁ a := by rw [item,item,baseE,indexE]
  have loE : lo m₂ a = lo m₁ a := by
    rw [lo,lo,offset_eq,offset_eq,itemE]
    exact (same _ 4 (fun j hj => readItem ent hdr dir h12 hj)).symm
  have hiE : hi m₂ a = hi m₁ a := by
    rw [hi,hi,indexE,entriesE,itemE,extentE]
    split
    · rename_i h
      rw [offset_eq,offset_eq,width]
      exact (same _ 4 (fun j hj => Lantern.Reference.NodeBodyItem.readNext ent hdr dir h hj)).symm
    · rfl
  by_cases h14 : lo m₁ a ≤ hi m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject14 h7 h12 h14
    have v2 : ¬Valid m₂ a := by
      exact reject14 (by rw [extentE]; exact h7) (by rw [indexE,entriesE];exact h12) (by simpa only [countE,startE,payloadE,
          fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,
          entriesE,itemE,loE,hiE] using h14)
    simp only [stemRows,stemAccess,and_self,and_true,true_and,data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,
        data10,data11,data12,data13,data14,data17,data18,rows0,rows1,rows2,rows3,rows4,rows5,rows6,rows7,rows8,rows9,rows10,
        rows11,rows12,rows13,rows14,rows17,rows18,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,
        bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE,itemE,loE,hiE,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,
        h10,h11,h12,h14,ite_true,ite_false,v1,v2,decide_true,decide_false]
  by_cases h15 : hi m₁ a ≤ extent m₁ a
  case neg =>
    have v1 : ¬Valid m₁ a := reject15 h7 h12 h15
    have v2 : ¬Valid m₂ a := by
      exact reject15 (by rw [extentE]; exact h7) (by rw [indexE,entriesE];exact h12) (by simpa only [countE,startE,payloadE,
          fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,
          entriesE,itemE,loE,hiE] using h15)
    simp only [stemRows,stemAccess,and_self,and_true,true_and,data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,
        data10,data11,data12,data13,data14,data15,data17,data18,rows0,rows1,rows2,rows3,rows4,rows5,rows6,rows7,rows8,rows9,
        rows10,rows11,rows12,rows13,rows14,rows15,rows17,rows18,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,
        innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE,itemE,loE,hiE,h0,h1,h2,h3,h4,
        h5,h6,h7,h8,h9,h10,h11,h12,h14,h15,ite_true,ite_false,v1,v2,decide_true,decide_false]
  have v1 : Valid m₁ a := ⟨hdr,Or.inr ⟨dir,Or.inr ⟨h14,h15⟩⟩⟩
  have v2 : Valid m₂ a := by
    simpa only [Valid,Header,Directory,Slice,countE,startE,payloadE,fieldE,indexE,messageE,restE,msgPosE,innerE,bodyPosE,
        bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE,itemE,loE,hiE] using v1
  simp only [stemRows,stemAccess,and_self,and_true,true_and,data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,
      data11,data12,data13,data14,data15,data16,data17,data18,rows0,rows1,rows2,rows3,rows4,rows5,rows6,rows7,rows8,rows9,
      rows10,rows11,rows12,rows13,rows14,rows15,rows16,rows17,rows18,countE,startE,payloadE,fieldE,indexE,messageE,restE,
      msgPosE,innerE,bodyPosE,bodyLenE,directoryE,firstE,limitE,listPosE,extentE,baseE,tableE,entriesE,itemE,loE,hiE,h0,h1,h2,
      h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h14,h15,ite_true,ite_false,v1,v2,decide_true,decide_false]

private theorem projectionTrace (e₁ e₂ : Env) (f₁ f₂ : Cpu) (p₁ p₂ : List (Val × Instr))
    (r : dataBytes e₁ false (observe e₁.cpu (p₁.map Prod.snd)) =
      dataBytes e₂ false (observe e₂.cpu (p₂.map Prod.snd)))
    (w : dataBytes e₁ true (observe e₁.cpu (p₁.map Prod.snd)) =
      dataBytes e₂ true (observe e₂.cpu (p₂.map Prod.snd)))
    (no₁ : calls e₁ (observe e₁.cpu (p₁.map Prod.snd)) = [])
    (no₂ : calls e₂ (observe e₂.cpu (p₂.map Prod.snd)) = []) (same : p₁ = p₂) :
    let r₁ := project e₁ f₁ p₁
    let r₂ := project e₂ f₂ p₂
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps :=
  ⟨r, w, no₁.trans no₂.symm, rfl, congrArg List.length same⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic c₁ hx₁
  obtain ⟨_, rfl⟩ := deterministic c₂ hx₂
  obtain ⟨sameRows, sameAccess, valid⟩ := bodyRowsEq he₁ (fun p hp => bytes p hp (fun x => x))
  obtain ⟨hb, ht, _, hs, _, hsp, _⟩ := pub
  have same : fullPath e₁ m₁ a = fullPath e₂ m₂ a := by
    simp only [fullPath, path, hb, sameRows, valid]
  have vis : visible e₁ = visible e₂ := by
    funext p
    have st : stack e₁ p = stack e₂ p := by simp only [stack, stackLow, hs, hsp]
    have cd : code e₁ p = code e₂ p := by simp only [code, hb, ht]
    simp only [visible, st, cd]
  have r : dataBytes e₁ false (observations e₁ m₁ a) = dataBytes e₂ false (observations e₂ m₂ a) := by
    rw [readBytes ha₁.1 c₁, readBytes ha₂.1 c₂, vis, sameAccess]
  have w : dataBytes e₁ true (observations e₁ m₁ a) = dataBytes e₂ true (observations e₂ m₂ a) := by
    rw [writeBytes c₁, writeBytes c₂, vis]
    simp only [writes,valid]
  exact projectionTrace e₁ e₂ c₁.final c₂.final (fullPath e₁ m₁ a) (fullPath e₂ m₂ a) r w
    (noCalls c₁) (noCalls c₂) same

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr : List (Val × Instr), Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ pcs = tr.map Prod.fst

theorem controlTrace : NodeBodyItem.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub bytes hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨tr₁, w₁, h₁, rfl⟩ := hx₁
  obtain ⟨tr₂, w₂, h₂, rfl⟩ := hx₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  rw [(closes_unique w₁ h₁ c₁.walked c₁.closes).1,
    (closes_unique w₂ h₂ c₂.walked c₂.closes).1]
  obtain ⟨same,_,valid⟩ := bodyRowsEq he₁ bytes
  simp only [fullPath, path, pub.1, same,valid]

end Lantern.Proofs.X86_64.lantern_node_body_item

namespace Lantern.X86_64.lantern_node_body_item

abbrev machine := Lantern.Proofs.X86_64.lantern_node_body_item.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_node_body_item.stepBound

theorem equal : Lantern.Reference.NodeBodyItem.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_node_body_item.equal

theorem publicTrace : Lantern.Reference.NodeBodyItem.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_node_body_item.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.NodeBodyItem.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_node_body_item.nonVacuity

theorem controlTrace (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Lantern.Reference.NodeBodyItem.Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Lantern.Reference.Address) (h₁ : Lantern.Reference.NodeBodyItem.spec.entry m₁ a)
    (h₂ : Lantern.Reference.NodeBodyItem.spec.entry m₂ a)
    (ha₁ : machine.admissible e₁ m₁ a) (ha₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (bytes : ∀ p, Lantern.Reference.NodeBodyItem.spec.readable m₁ a p →
      ¬Lantern.Reference.NodeBodyItem.spec.secret m₁ a p → m₁ p = m₂ p) :
    Lantern.Proofs.X86_64.lantern_node_body_item.controlExecution e₁ f₁ pcs₁ →
      Lantern.Proofs.X86_64.lantern_node_body_item.controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ :=
  Lantern.Proofs.X86_64.lantern_node_body_item.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
    h₁ h₂ ha₁ ha₂ pub (fun p hp => bytes p hp (fun h => h))

end Lantern.X86_64.lantern_node_body_item
