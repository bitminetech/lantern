import LanternProofs.X86_64.lantern_api_builder_status.Witness

namespace Lantern.Proofs.X86_64.lantern_api_builder_status

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ApiBuilderStatus
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

private abbrev observations (e : Env) := observe e.cpu ((path e).map Prod.snd)

private def visible (e : Env) (p : Lantern.Reference.Address) := !decide (stack e p) && !decide (code e p)

private theorem returnFiltered (e : Env) (ha : Match e) :
    (returnRead e).addresses.filter (visible e) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  have hs := returnSlotStack ha (List.mem_range.mp hj)
  simp [visible, returnRead, hs]

private def bytesFor (e : Env) (w : Bool) (xs : List DataAccess) : List Lantern.Reference.Address :=
  ((xs.filter (·.write == w)).flatMap DataAccess.addresses).filter (visible e)

private theorem readBytes {e : Env} {m : Memory} {a : Args} (ha : Match e)
    (c : Completed e m a) :
    dataBytes e false (observations e) = ((reads a).flatMap DataAccess.addresses).filter (visible e) := by
  change bytesFor e false (accessList (observations e)) = _
  rw [c.rawAccesses]
  unfold bytesFor
  have filtered : (reads a ++ writes a ++ [returnRead e]).filter (·.write == false) =
      reads a ++ [returnRead e] := rfl
  rw [filtered, List.flatMap_append, List.filter_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, returnFiltered e ha]

private theorem writeBytes {e : Env} {m : Memory} {a : Args} (c : Completed e m a) :
    dataBytes e true (observations e) = ((writes a).flatMap DataAccess.addresses).filter (visible e) := by
  change bytesFor e true (accessList (observations e)) = _
  rw [c.rawAccesses]
  rfl

private theorem readPermitted {e : Env} {m : Memory} {a : Args} (he : Entry m a) (ha : Match e)
    (c : Completed e m a) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e false (observations e)) :
    readable m a p := by
  rw [readBytes ha c] at hp
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  simp only [reads, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;>
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  · exact readBuilderWord he (off := withdrawableOffset) (by decide) (List.mem_range.mp hj)
  · exact readBuilderWord he (off := depositOffset) (by decide) (List.mem_range.mp hj)
  · exact readEpochWord he (List.mem_range.mp hj)

private theorem writePermitted {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (c : Completed e m a) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e true (observations e)) :
    writable m a p := by
  rw [writeBytes c] at hp
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  have same := List.mem_singleton.mp hd
  subst d
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  exact writeOutputWord he (List.mem_range.mp hj)

private theorem noCalls (e : Env) : calls e (observations e) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  have hall : ((path e).map Prod.snd).all (fun i => !isCall i) = true := rfl
  have hi := List.all_eq_true.mp hall x.2 (observe_mem_snd hx)
  simpa using hi

private theorem pathCloses (e : Env) : closes 0 (path e) = true := rfl

private theorem deterministic {e : Env} {m : Memory} {a : Args} (c : Completed e m a)
    {f : Cpu} {run : Lantern.Contract.Run} (he : Exec e f run) :
    f = c.final ∧ run = project e c.final (path e) := by
  obtain ⟨tr, hw, hc, hp⟩ := he
  obtain ⟨rfl, rfl⟩ := closes_unique hw hc c.walked (pathCloses e)
  exact ⟨rfl, hp⟩

private theorem projectedResult {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (c : Completed e m a) : result m a (c.final.regs.get .rax).toNat c.final.mem.read := by
  rw [result, c.after, c.status]
  refine ⟨rfl, output_fits _ _, ?_⟩
  rw [u64At, Mem.writeSize, show Size.q.bytes = 8 from rfl, readLE_write8 _ _ _ he.outFits,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (output_fits _ _)]

private theorem projectedGuarantees {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (c : Completed e m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e c.final (path e)) := by
  refine ⟨projectedResult he c, fun p h => Or.inl (writePermitted he c p h),
    fun p h => Or.inl (readPermitted he ha.1 c p h), ?_, fun _ _ h => h.elim, fun _ => rfl,
    ?_, ?_, by change 12 ≤ 12; exact Nat.le_refl _, rfl⟩
  · intro p hp _ _
    change c.final.mem.read p = m p
    rw [c.after, ← ha.2.memory p]
    exact writeSize_q_unchanged _ _ _ he.outFits p hp
  · intro name h
    change name ∈ calls e (observations e) at h
    rw [noCalls] at h
    exact (List.not_mem_nil h).elim
  · change stackUse e (observations e) ≤ 8
    apply stackUse_le_of_all
    intro pair hp
    rw [c.stackAtStep pair hp]
    have h : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [h]
    decide

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execute e m a he ha
  refine ⟨⟨c.final, project e c.final _, ⟨_, c.walked, pathCloses e, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨rfl, rfl⟩ := deterministic c hx
  exact ⟨projectedGuarantees he ha c, c.abi⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub _ hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic c₁ hx₁
  obtain ⟨_, rfl⟩ := deterministic c₂ hx₂
  obtain ⟨hb, ht, _, hs, _, hsp, _⟩ := pub
  have vis : visible e₁ = visible e₂ := by
    funext p
    have st : stack e₁ p = stack e₂ p := by simp only [stack, stackLow, hs, hsp]
    have cd : code e₁ p = code e₂ p := by simp only [code, hb, ht]
    simp only [visible, st, cd]
  refine ⟨?_, ?_, (noCalls e₁).trans (noCalls e₂).symm, rfl, rfl⟩
  · change dataBytes e₁ false (observations e₁) = dataBytes e₂ false (observations e₂)
    rw [readBytes ha₁.1 c₁, readBytes ha₂.1 c₂, vis]
  · change dataBytes e₁ true (observations e₁) = dataBytes e₂ true (observations e₂)
    rw [writeBytes c₁, writeBytes c₂, vis]

theorem orderedAccessTrace {e₁ e₂ : Env} {m₁ m₂ : Memory} {a : Args} {f₁ f₂ : Cpu}
    (he₁ : Entry m₁ a) (he₂ : Entry m₂ a) (ha₁ : admitted e₁ m₁ a) (ha₂ : admitted e₂ m₂ a)
    (pub : SamePublic e₁ e₂) {tr₁ tr₂ : List (Val × Instr)}
    (w₁ : Run e₁.fetch e₁.cpu tr₁ f₁) (w₂ : Run e₂.fetch e₂.cpu tr₂ f₂)
    (h₁ : closes 0 tr₁ = true) (h₂ : closes 0 tr₂ = true) :
    accessList (observe e₁.cpu (tr₁.map Prod.snd)) =
      accessList (observe e₂.cpu (tr₂.map Prod.snd)) := by
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  rw [(closes_unique w₁ h₁ c₁.walked (pathCloses e₁)).1,
    (closes_unique w₂ h₂ c₂.walked (pathCloses e₂)).1, c₁.rawAccesses, c₂.rawAccesses]
  simp only [returnRead, pub.2.2.2.2.2.1]

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr : List (Val × Instr), Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ pcs = tr.map Prod.fst

theorem controlTrace : ApiBuilderStatus.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub _ hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨tr₁, w₁, h₁, rfl⟩ := hx₁
  obtain ⟨tr₂, w₂, h₂, rfl⟩ := hx₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  rw [(closes_unique w₁ h₁ c₁.walked (pathCloses e₁)).1,
    (closes_unique w₂ h₂ c₂.walked (pathCloses e₂)).1]
  simp only [path, pub.1]

end Lantern.Proofs.X86_64.lantern_api_builder_status

namespace Lantern.X86_64.lantern_api_builder_status

abbrev machine := Lantern.Proofs.X86_64.lantern_api_builder_status.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_api_builder_status.stepBound

theorem equal : Lantern.Reference.ApiBuilderStatus.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_api_builder_status.equal

theorem publicTrace : Lantern.Reference.ApiBuilderStatus.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_api_builder_status.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ApiBuilderStatus.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_api_builder_status.nonVacuity

theorem controlTrace : Lantern.Reference.ApiBuilderStatus.ControlTrace machine Lantern.Proofs.X86_64.lantern_api_builder_status.controlExecution :=
  Lantern.Proofs.X86_64.lantern_api_builder_status.controlTrace

end Lantern.X86_64.lantern_api_builder_status
