import LanternProofs.RISCV64.lantern_app_fork.Finish
import LanternReference.SaturatingSub

noncomputable section

namespace Lantern.RISCV64.lantern_app_fork

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Contract Lantern.Reference Lantern.Reference.AppFork
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_app_fork hiding machine stepBound

abbrev machine := Lantern.Proofs.RISCV64.lantern_app_fork.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_app_fork.stepBound

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

def loopAccesses (m : Memory) (a : Args) : Nat → List DataAccess
  | 0 => []
  | k+1 => ⟨false, addr (a.schedule + 16 * (k+1)), 8⟩ ::
    if u64At m (a.schedule + 16 * (k+1)) ≤ slotEpoch m a then [] else loopAccesses m a k

theorem loop_accesses (e : Env) (m : Memory) (a : Args) (k : Nat) :
    (loopTrace e m a k).flatMap Event.accesses = loopAccesses m a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [loopTrace, loopAccesses]
    split <;> simp [readEvent, quietEvent, ih]

theorem orderedAccesses (e : Env) (m : Memory) (a : Args) :
    (trace e m a).flatMap Event.accesses =
      ⟨false, addr a.slot, 8⟩ :: loopAccesses m a 7 ++ [⟨true, addr a.out, 8⟩] := by
  simp [trace, loop_accesses, finishTrace, readEvent, quietEvent]

theorem observedLoop (e : Env) (m : Memory) (a : Args) (k : Nat) :
    ∀ ev ∈ loopTrace e m a k, ev.sp = get e.cpu 2 ∧ ev.target = none := by
  induction k with
  | zero => simp [loopTrace, quietEvent]
  | succ k ih =>
    simp only [loopTrace]
    split <;> simp_all [readEvent, quietEvent]

theorem observed (e : Env) (m : Memory) (a : Args) :
    ∀ ev ∈ trace e m a, ev.sp = get e.cpu 2 ∧ ev.target = none := by
  simp [trace, finishTrace, readEvent, quietEvent]
  intro ev h
  rcases h with h | rfl | rfl | rfl | rfl
  all_goals first | exact observedLoop e m a 7 ev h | exact ⟨rfl, rfl⟩

private theorem noStack (e : Env) (m : Memory) (a : Args) :
    stackUse e (trace e m a) = 0 := by
  unfold stackUse
  have hmap : (trace e m a).map (fun ev => (e.cpu.reg 2 - ev.sp).toNat) =
      (trace e m a).map (fun _ => 0) := by
    apply List.map_congr_left
    intro ev hev
    rw [(observed e m a ev hev).1, BitVec.sub_self]
    rfl
  rw [hmap]
  generalize trace e m a = tr
  induction tr with
  | nil => rfl
  | cons ev tl ih => simpa using ih

private theorem noCalls (e : Env) (m : Memory) (a : Args) :
    calls e (trace e m a) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  obtain ⟨ev, hev, hname⟩ := List.mem_filterMap.mp hc
  rw [(observed e m a ev hev).2] at hname
  cases hname

private theorem loopBytes (he : Entry m a) :
    ∀ k ≤ 7, ∀ ac ∈ loopAccesses m a k, ac.write = false ∧
      ∀ p ∈ ac.addresses, readable m a p := by
  intro k
  induction k with
  | zero => simp [loopAccesses]
  | succ k ih =>
    intro hk ac hac
    simp only [loopAccesses, List.mem_cons] at hac
    rcases hac with rfl | hac
    · refine ⟨rfl, fun p hp => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hj' := List.mem_range.mp hj
      exact Or.inr (withinWord he.scheduleFits (by
        change 16*(k+1) + j < 120
        change j < 8 at hj'
        omega))
    · split at hac
      · exact (List.not_mem_nil hac).elim
      · exact ih (by omega) ac hac

private theorem accessBytes (he : Entry m a) (e : Env) :
    ∀ ac ∈ (trace e m a).flatMap Event.accesses, ∀ p ∈ ac.addresses,
      if ac.write then writable m a p else readable m a p := by
  rw [orderedAccesses]
  intro ac hac p hp
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hac
  rcases hac with (rfl | h) | rfl
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact Or.inl (by simpa only [Nat.add_zero] using withinWord (off := 0) (j := j) he.slotFits (by have h : j < 8 := List.mem_range.mp hj; omega))
  · obtain ⟨hw, hr⟩ := loopBytes he 7 (by decide) ac h
    simpa only [hw, Bool.false_eq_true, ↓reduceIte] using hr p hp
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    change Within a.out 8 (addr a.out + addr j)
    simpa only [Nat.add_zero] using withinWord (off := 0) (j := j) he.outFits (by have h : j < 8 := List.mem_range.mp hj; omega)

theorem dataInFootprint (he : Entry m a) (e : Env) (w : Bool) (p : Address)
    (hp : p ∈ dataBytes e w (trace e m a)) :
    if w then writable m a p else readable m a p := by
  obtain ⟨ac, hac, hbytes⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  obtain ⟨hac', hw⟩ := List.mem_filter.mp hac
  have h : ac.write = w := beq_iff_eq.mp hw
  rw [← h]
  exact accessBytes he e ac hac' p hbytes

theorem exactExecution (he : Entry m a) (ha : admitted e m a) (hx : Exec e f run) :
    e.execRun e.sail e.cpu f.sail f.cpu (trace e m a) ∧
      run = project e f.cpu (trace e m a) ∧ machine.returned e f ∧
      f.cpu.reg 10 = 0 ∧
      f.cpu.mem = store64Mem m (addr a.out) (addr (select m a.schedule (slotEpoch m a) 7)) := by
  obtain ⟨r, hr, hret, hsys, hres, hmem⟩ := execute e m a he ha
  obtain ⟨tr, hw, hp⟩ := hx
  rw [ha.1.execRun] at hw
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique hw hr
  refine ⟨?_, hp.trans (congrArg (project e f.cpu) ht), ?_, hc.symm ▸ hres, hc.symm ▸ hmem⟩
  · rw [ha.1.execRun, hs, hc]; exact hr
  · change Returned e f ∧ SystemRegistersAgree e.sail f.sail
    have eq : f = r := by cases f; cases r; cases hs; cases hc; rfl
    exact eq.symm ▸ ⟨hret, hsys⟩

attribute [local irreducible] trace

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨f, hf, _, _, _, _⟩ := execute e m a he ha
  refine ⟨⟨f, project e f.cpu _, ⟨_, ha.1.execRun.symm ▸ hf, rfl⟩⟩, ?_⟩
  intro f run hex
  obtain ⟨_, hp, hret, hstatus, hmem⟩ := exactExecution he ha hex
  rw [hp]
  refine ⟨⟨?_, ?_, ?_, ?_, fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, trace_bound e m a, rfl⟩, hret⟩
  · change result m a (f.cpu.reg 10).toNat f.cpu.mem
    rw [result_iff_select, hstatus, hmem, u64At_store64Mem _ _ _ he.outFits]
    exact ⟨rfl, Nat.mod_eq_of_lt (by have hs := select_le m a.schedule (slotEpoch m a) 7; omega)⟩
  · intro p hp
    change p ∈ dataBytes e true (trace e m a) at hp
    exact Or.inl (dataInFootprint he e true p hp)
  · intro p hp
    change p ∈ dataBytes e false (trace e m a) at hp
    exact Or.inl (dataInFootprint he e false p hp)
  · intro p hw _ _
    change f.cpu.mem p = m p
    rw [hmem]
    exact store64Mem_outside _ _ _ he.outFits p hw
  · intro c hc
    change c ∈ calls e (trace e m a) at hc
    rw [noCalls e m a] at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (trace e m a) ≤ 0
    exact Nat.le_of_eq (noStack e m a)

attribute [local semireducible] trace

theorem sameTrace (e₁ e₂ : Env) (m₁ m₂ : Memory) (a : Args) (he : Entry m₁ a)
    (heq : SamePublic e₁ e₂) (hm : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    trace e₁ m₁ a = trace e₂ m₂ a := by
  have word (p : Nat) (h : ∀ j < 8, readable m₁ a (addr (p+j))) :
      u64At m₁ p = u64At m₂ p :=
    Lantern.Reference.SaturatingSub.u64At_of_sameBytes (fun j hj => hm _ (h j hj))
  have sl : slotEpoch m₁ a = slotEpoch m₂ a := by
    unfold slotEpoch
    rw [word a.slot (fun j hj => Or.inl (by
      simpa only [Nat.add_zero, ← BitVec.ofNat_add] using
        withinWord (off := 0) he.slotFits (by omega : 0 + j < 8)))]
  have th (k : Nat) (hk : k ≤ 7) :
      u64At m₁ (a.schedule + 16*k) = u64At m₂ (a.schedule + 16*k) :=
    word _ fun j hj => Or.inr (by
      change Within a.schedule scheduleBytes (BitVec.ofNat 64 ((a.schedule + 16*k) + j))
      rw [BitVec.ofNat_add]
      exact withinWord he.scheduleFits (by change 16*k+j < 120; omega))
  have sp : get e₁.cpu 2 = get e₂.cpu 2 := heq.2.2.2.2.2.2.1
  have quiet (i : Nat) : quietEvent e₁ i = quietEvent e₂ i := by
    unfold quietEvent pcAt
    rw [heq.1, sp]
  have read (i p : Nat) : readEvent e₁ i p = readEvent e₂ i p := by
    unfold readEvent pcAt
    rw [heq.1, sp]
  have hloop (k : Nat) (hk : k ≤ 7) : loopTrace e₁ m₁ a k = loopTrace e₂ m₂ a k := by
    induction k with
    | zero => simp [loopTrace, quiet]
    | succ k ih =>
      simp only [loopTrace, quiet, read, sl, th (k+1) hk, ih (by omega)]
  simp [trace, finishTrace, hloop 7 (by decide), quiet, read, pcAt, heq.1]
  exact sp

attribute [local irreducible] trace

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ pub hm hx₁ hx₂
  obtain ⟨_, h₁, _, _⟩ := exactExecution he₁ ha₁ hx₁
  obtain ⟨_, h₂, _, _⟩ := exactExecution he₂ ha₂ hx₂
  have tr := sameTrace e₁ e₂ m₁ m₂ a he₁ pub (fun p h => hm p h (fun s => s))
  obtain ⟨hb, ht, _, hs, _, _, hsp, _⟩ := pub
  have data (w : Bool) : dataBytes e₁ w (trace e₁ m₁ a) = dataBytes e₂ w (trace e₂ m₂ a) := by
    rw [tr]
    simp only [dataBytes, image, stack, hb, ht, hs, hsp]
  rw [h₁, h₂]
  exact ⟨data false, data true, (noCalls e₁ m₁ a).trans (noCalls e₂ m₂ a).symm,
    rfl, congrArg List.length tr⟩

def controlExecution (e : Env) (f : Final) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, e.execRun e.sail e.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

theorem controlTrace : ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub hm hx₁ hx₂
  obtain ⟨_, hw₁, _, _, _, _⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _, _, _, _⟩ := execute e₂ m₂ a he₂ ha₂
  obtain ⟨_, ex₁, rfl⟩ := hx₁
  obtain ⟨_, ex₂, rfl⟩ := hx₂
  rw [ha₁.1.execRun] at ex₁
  rw [ha₂.1.execRun] at ex₂
  rw [(GenericSailWalk.unique ex₁ hw₁).2.2, (GenericSailWalk.unique ex₂ hw₂).2.2,
    sameTrace e₁ e₂ m₁ m₂ a he₁ pub (fun p h => hm p h (fun s => s))]

end Lantern.RISCV64.lantern_app_fork
