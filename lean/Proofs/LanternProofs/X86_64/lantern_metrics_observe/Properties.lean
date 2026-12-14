import LanternProofs.X86_64.lantern_metrics_observe.Path
import LanternReference.SaturatingSub

namespace Lantern.Proofs.X86_64.lantern_metrics_observe

open X86 Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem scansSucc (base : Val) (n : Nat) :
    scans base (n + 1) = scanTrace base ++ scans base n := by
  simp [scans, List.replicate_succ]

theorem scansLength (base : Val) (n : Nat) : (scans base n).length = 7 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scansSucc, List.length_append, ih]
    change 7 + 7 * n = 7 * (n + 1)
    omega

theorem pathLength (e : Env) (m : Memory) (a : Args) :
    (path e m a).length ≤ stepBound m a := by
  have hn : chosen m a ≤ 11 := Nat.le_trans (bucket_le_length _ _) (by cases a.boundSet <;> decide)
  have hs : (stopTrace e.base (decide (chosen m a = a.boundSet.count))).length ≤ 4 := by
    cases decide (chosen m a = a.boundSet.count) <;> simp [stopTrace]
  unfold path stepBound
  simp only [List.length_append, scansLength]
  change 13 + 7 * chosen m a + _ + 3 ≤ _
  omega

private theorem scansClose (base : Val) (tail : List (Val × Instr)) (n : Nat) :
    closes 0 (scans base n ++ tail) = closes 0 tail := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scansSucc, List.append_assoc]
    exact ih

theorem pathCloses (e : Env) (m : Memory) (a : Args) : closes 0 (path e m a) = true := by
  unfold path
  rw [List.append_assoc, List.append_assoc]
  change closes 0 (scans e.base (chosen m a) ++
    (stopTrace e.base (decide (chosen m a = a.boundSet.count)) ++ finishTrace e.base)) = true
  rw [scansClose]
  cases decide (chosen m a = a.boundSet.count) <;> rfl

private theorem scansNoCalls (base : Val) (n : Nat) :
    ((scans base n).map Prod.snd).all (fun i => !isCall i) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scansSucc, List.map_append, List.all_append, ih]
    rfl

theorem pathNoCalls (e : Env) (m : Memory) (a : Args) :
    calls e (observe e.cpu ((path e m a).map Prod.snd)) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  have h : ((path e m a).map Prod.snd).all (fun i => !isCall i) = true := by
    unfold path
    simp only [List.map_append, List.all_append, scansNoCalls]
    cases decide (chosen m a = a.boundSet.count) <;> rfl
  have hh := List.all_eq_true.mp h x.2 (observe_mem_snd hx)
  simpa using hh

theorem pathStack {e : Env} {m : Memory} {a : Args} {f : Cpu}
    (h : Walk e e.cpu f (path e m a) (footprint e m a)) :
    stackUse e (observe e.cpu ((path e m a).map Prod.snd)) ≤ 8 := by
  apply stackUse_le_of_all
  intro z hz
  rw [h.stack z hz]
  have hword : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
  rw [hword]
  decide

theorem chosenPublic {m₁ m₂ : Memory} {a : Args} (he : Entry m₁ a)
    (h : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    chosen m₁ a = chosen m₂ a := by
  have hs : u64At m₁ a.value = u64At m₂ a.value := by
    apply SaturatingSub.u64At_of_sameBytes
    intro i hi
    have hv := byte_within he.valueFits hi
    exact h _ (Or.inr (Or.inr (Or.inl hv))) (fun hw => disjoint he.apartValue hw hv)
  unfold chosen sample
  rw [decode_nat, decode_nat, hs]

theorem pathPublic {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (hbase : e₁.base = e₂.base) (hk : chosen m₁ a = chosen m₂ a) : path e₁ m₁ a = path e₂ m₂ a := by
  simp only [path, hbase, hk]

theorem footprintPublic {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args}
    (hsp : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp) (hk : chosen m₁ a = chosen m₂ a) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  simp only [footprint, scanFootprint, finishFootprint, hsp, hk]

end Lantern.Proofs.X86_64.lantern_metrics_observe
