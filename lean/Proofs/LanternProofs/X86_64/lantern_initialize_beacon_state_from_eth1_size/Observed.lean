import LanternProofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.Composed

import LanternReference.SaturatingSub

namespace Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

open X86 Lantern.Reference Lantern.Models Lantern.Models.X86_64
open Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 4000000

abbrev linear (tr : List (Val × Instr)) : Prop :=
  ∀ a ∈ tr, isReturn a.2 = false ∧ isCall a.2 = false

theorem closeLinear (head tail : List (Val × Instr)) (h : linear head) :
    closes 0 (head++tail) = closes 0 tail := by
  induction head with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨pc,i⟩ := a
    obtain ⟨hr,hc⟩ := h ⟨pc,i⟩ (by simp)
    simp only [List.cons_append, closes, hr, hc, Bool.false_eq_true, ite_false]
    apply ih
    intro x hx
    exact h x (List.mem_cons_of_mem _ hx)

theorem linearOfAll (tr : List (Val × Instr))
    (h : tr.all (fun pr => !isReturn pr.2 && !isCall pr.2) = true) : linear tr := by
  intro z hz
  simpa only [Bool.and_eq_true, Bool.not_eq_true'] using List.all_eq_true.mp h z hz

theorem termLinear (e : Env) (t : Term) (overflow : Bool) : linear (t.steps e overflow) := by
  apply linearOfAll
  cases t <;> cases overflow <;> rfl

theorem phaseLinear (e : Env) (p : Preset) :
    linear ((prologuePath e 6 ++ [(e.base + 10, reserve)]) ++ inputPath e p) := by
  apply linearOfAll
  cases p <;> rfl

theorem productLinear (e : Env) (x : Counts) (t : Term) : linear (productPath e x t) := by
  cases t with
  | validators => exact termLinear e _ _
  | votes =>
    intro i hi
    rcases List.mem_append.mp hi with hh | hh
    · exact linearOfAll _ (by rfl) i hh
    · exact termLinear e _ _ i hh
  | roots =>
    intro i hi
    rcases List.mem_append.mp hi with hh | hh
    · exact linearOfAll _ (by rfl) i hh
    · exact termLinear e _ _ i hh
  | attestations =>
    intro i hi
    rcases List.mem_append.mp hi with hh | hh
    · exact linearOfAll _ (by rfl) i hh
    · exact termLinear e _ _ i hh

theorem tailCloses (e : Env) (b : Bool) : closes 0 (tailPath e b) = true := by
  cases b <;> rfl

theorem pathCloses (e : Env) (p : Preset) (x : Counts) : closes 0 (expectedPath e p x) = true := by
  unfold expectedPath
  rw [closeLinear _ _ (phaseLinear _ _)]
  split
  · exact tailCloses _ _
  · rw [closeLinear _ _ (productLinear _ _ _)]
    split
    · exact tailCloses _ _
    · rw [closeLinear _ _ (productLinear _ _ _)]
      split
      · exact tailCloses _ _
      · rw [closeLinear _ _ (productLinear _ _ _)]
        split
        · exact tailCloses _ _
        · rw [closeLinear _ _ (productLinear _ _ _)]
          exact tailCloses _ _

theorem pathBound (e : Env) (p : Preset) (x : Counts) : (expectedPath e p x).length ≤ 48 := by
  have hb (t : Term) (b : Bool) : (t.steps e b).length ≤ 5 := by
    cases t <;> cases b <;>
      first | exact (show 3 ≤ 5 by decide) | exact (show 5 ≤ 5 by decide)
  have ht (b : Bool) : (tailPath e b).length ≤ 11 := by
    cases b
    · exact (show 9 ≤ 11 by decide)
    · exact (show 11 ≤ 11 by decide)
  have hv : (productPath e x .validators).length ≤ 5 := hb _ _
  have hp (t : Term) : (productPath e x t).length ≤ 6 := by
    cases t with
    | validators => omega
    | votes =>
      rw [productPath, List.length_append]
      change 1 + (Term.votes.steps e (decide (2^64 ≤ voteBytes x))).length ≤ 6
      have := hb .votes (decide (2^64 ≤ voteBytes x))
      omega
    | roots =>
      rw [productPath, List.length_append]
      change 1 + (Term.roots.steps e (decide (2^64 ≤ rootBytes x))).length ≤ 6
      have := hb .roots (decide (2^64 ≤ rootBytes x))
      omega
    | attestations =>
      rw [productPath, List.length_append]
      change 1 + (Term.attestations.steps e (decide (2^64 ≤ attestationBytes x))).length ≤ 6
      have := hb .attestations (decide (2^64 ≤ attestationBytes x))
      omega
  have hh : ((prologuePath e 6 ++ [(e.base + 10, reserve)]) ++ inputPath e p).length = 13 := by
    cases p <;> rfl
  unfold expectedPath
  rw [List.length_append, hh]
  split
  · exact Nat.le_trans (Nat.add_le_add_left (ht false) 13) (by decide)
  · simp only [List.length_append]
    split
    · have := ht false; omega
    · simp only [List.length_append]
      split
      · have := ht false; have := hp .votes; omega
      · simp only [List.length_append]
        split
        · have := ht false; have := hp .votes; have := hp .roots; omega
        · simp only [List.length_append]
          have := ht (decide (afterAttestations p x < 2^64))
          have := hp .votes
          have := hp .roots
          have := hp .attestations
          omega

theorem pathUnique {e : Env} {m : Memory} {a : Args} {f g : Cpu} {tr : List (Val × Instr)}
    (hr : Run e.fetch e.cpu (expectedPath e a.preset (Counts.fromMemory m a)) g)
    (h : Run e.fetch e.cpu tr f) (hc : closes 0 tr = true) :
    tr = expectedPath e a.preset (Counts.fromMemory m a) ∧ f = g :=
  closes_unique h hc hr (pathCloses e _ _)

theorem bytesInRoom {m : Memory} {a : Args} (ha : entry m a) {off j : Nat}
    (hoff : off+8 ≤ 80) (hj : j < 8) :
    readable m a (addr (a.room + off + j)) := by
  refine Or.inr ?_
  have hb := ha.2.2.2.1
  unfold Fits at hb
  unfold Within
  rw [addrToNat (by omega)]
  omega

theorem countsEq {m₁ m₂ : Memory} {a : Args}
    (he : entry m₁ a) (h : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    Counts.fromMemory m₁ a = Counts.fromMemory m₂ a := by
  have hb : u64At m₁ a.depositCount = u64At m₂ a.depositCount := by
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    apply h
    left
    rw [← addrPlus]
    exact within_of_add he.2.1 hj
  have hr (off : Nat) (hf : off+8 ≤ 80) : u64At m₁ (a.room+off) = u64At m₂ (a.room+off) := by
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    exact h _ (bytesInRoom he hf hj)
  have h0 := hr 0 (by decide)
  rw [Nat.add_zero] at h0
  simp only [Counts.fromMemory, hb, h0, hr 8 (by decide), hr 48 (by decide), hr 56 (by decide)]

theorem basePathEq {e f : Env} (p : Preset) (x : Counts) (h : e.base = f.base) :
    expectedPath e p x = expectedPath f p x := by
  simp only [expectedPath, productPath, Term.steps, LaterTerm.path, prologuePath,
    inputPath, tailPath, epiloguePath, popPath, h]

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ pcs = tr.map Prod.fst

abbrev ControlTrace : Prop :=
  ∀ (e f : Env) (m n : Memory) (a : Args) (s t : Cpu) (xs ys : List Lantern.Reference.Address),
    spec.entry m a → spec.entry n a → machine.admissible e m a → machine.admissible f n a →
      machine.samePublic e f →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) →
      controlExecution e s xs → controlExecution f t ys → xs = ys

theorem controlTrace : ControlTrace := by
  intro e f m n a s t xs ys he hf hae haf hp hm hex hey
  obtain ⟨es, hrs, hcs, rfl⟩ := hex
  obtain ⟨fs, hrf, hcf, rfl⟩ := hey
  obtain ⟨g,mf,hg,_⟩ := executionExists hae he
  obtain ⟨k,nf,hk,_⟩ := executionExists haf hf
  have hx := (pathUnique hg.run hrs hcs).1
  have hy := (pathUnique hk.run hrf hcf).1
  rw [hx, hy, countsEq he (fun p h => hm p h not_false), basePathEq _ _ hp.1]

theorem finalResult {e : Env} {m : Memory} {a : Args} {f frame : Cpu}
    (ha : admitted e m a) (he : entry m a)
    (hm : f.mem = finalSizeMem frame a (if memorySize m a < 2^64 then some (memorySize m a) else none))
    (hout : ∀ q, ¬stack e q → frame.mem.read q = m q)
    (hstatus : f.regs.get .rax = (if memorySize m a < 2^64 then 0 else 4)) :
    result m a (f.regs.get .rax).toNat f.mem.read := by
  rw [result_iff, hstatus, hm]
  have hf : Fits a.size 8 := he.2.2.2.2.2.1
  by_cases h : memorySize m a < 2^64
  · simp only [h, ite_true, finalSizeMem]
    refine ⟨rfl, ?_⟩
    rw [HoldsU64, u64At, Mem.writeSize, show Size.q.bytes = 8 from rfl,
      readLE_write8 _ _ _ hf, addrToNat h]
    exact ⟨h, rfl⟩
  · simp only [h, ite_false, finalSizeMem]
    refine ⟨rfl, ?_⟩
    intro k hk
    apply hout
    intro hs
    exact (ha.2.stackApart _ hs).2.2
      (by
        change Within a.size 8 (addr (a.size+k))
        rw [← addrPlus]
        exact within_of_add hf hk)

theorem finalUnchanged {e : Env} {m : Memory} {a : Args} {f frame : Cpu}
    (he : entry m a)
    (hm : f.mem = finalSizeMem frame a (if memorySize m a < 2^64 then some (memorySize m a) else none))
    (hout : ∀ q, ¬stack e q → frame.mem.read q = m q) :
    ∀ q, ¬writable m a q → ¬stack e q → f.mem.read q = m q := by
  intro q hw hs
  rw [hm]
  by_cases h : memorySize m a < 2^64
  · simp only [h, ite_true, finalSizeMem]
    exact (writeSize_q_unchanged _ _ _ he.2.2.2.2.2.1 _ hw).trans (hout q hs)
  · simp only [h, ite_false, finalSizeMem]
    exact hout q hs

end Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size
