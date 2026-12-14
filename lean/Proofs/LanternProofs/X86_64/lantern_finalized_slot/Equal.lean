import LanternProofs.X86_64.lantern_finalized_slot.Replay

namespace Lantern.Proofs.X86_64.lantern_finalized_slot

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_finalized_slot
open Lantern.Reference Lantern.Reference.FinalizedSlot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4500000

private abbrev events (e : Env) (m : Memory) (a : Args) := observe e.cpu ((path e m a).map Prod.snd)

private def visible (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (stack e p) && !decide (code e p)

private def readFootprint (a : Args) : List DataAccess := [⟨false, addr a.epoch, 8⟩]

private def writeFootprint (a : Args) : List DataAccess := [⟨true, addr a.out, 8⟩]

private theorem retHidden (e : Env) (hb : e.bound = 8) :
    (DataAccess.addresses ⟨false, e.cpu.regs.get .rsp, 8⟩).filter (visible e) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  have h := returnSlotIsStack e hb (List.mem_range.mp hj)
  simp [visible, h]

private theorem readBytes (r : Replay e m a) (hb : e.bound = 8) :
    dataBytes e false (events e m a) = ((readFootprint a).flatMap DataAccess.addresses).filter (visible e) := by
  unfold dataBytes
  rw [r.runPrefix.accesses]
  change (((readFootprint a).flatMap DataAccess.addresses ++
    (DataAccess.mk false (e.cpu.regs.get .rsp) 8).addresses).filter (visible e)) = _
  rw [List.filter_append, retHidden e hb, List.append_nil]

private theorem writeBytes (r : Replay e m a) :
    dataBytes e true (events e m a) = ((writeFootprint a).flatMap DataAccess.addresses).filter (visible e) := by
  unfold dataBytes
  rw [r.runPrefix.accesses]
  rfl

private theorem readPermitted (r : Replay e m a) (he : Entry m a) (hb : e.bound = 8) :
    ∀ q ∈ dataBytes e false (events e m a), readable m a q := by
  intro q hq
  rw [readBytes r hb] at hq
  obtain ⟨x, hx, haddr⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp haddr
  have hj' : j < x.bytes := List.mem_range.mp hj
  simp only [readFootprint, List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst x
  change Within a.epoch 8 (addr a.epoch + addr j)
  simpa only [Nat.add_zero] using AppStoreSlot.inside (off := 0) he.epochFits (by decide) hj'

private theorem writePermitted (r : Replay e m a) (he : Entry m a) :
    ∀ q ∈ dataBytes e true (events e m a), writable m a q := by
  intro q hq
  rw [writeBytes r] at hq
  obtain ⟨x, hx, haddr⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp haddr
  have hj' : j < x.bytes := List.mem_range.mp hj
  simp only [writeFootprint, List.mem_cons, List.mem_nil_iff, or_false] at hx
  subst x
  change Within a.out 8 (addr a.out + addr j)
  simpa only [Nat.add_zero] using AppStoreSlot.inside (off := 0) he.outFits (by decide) hj'

private theorem noCalls (e : Env) (m : Memory) (a : Args) : calls e (events e m a) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  have hall : ((path e m a).map Prod.snd).all (fun i => !isCall i) = true := by
    unfold path branchPath
    split <;> rfl
  simpa using List.all_eq_true.mp hall x.2 (observe_mem_snd hx)

private theorem execUnique (r : Replay e m a) {f : Cpu} {run : Lantern.Contract.Run}
    (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (path e m a) := by
  obtain ⟨trace, hw, hclose, hp⟩ := h
  obtain ⟨rfl, rfl⟩ := closes_unique hw hclose r.runPrefix.walked (pathCloses e m a)
  exact ⟨rfl, hp⟩

private theorem guarantees (r : Replay e m a) (he : Entry m a) (ha : admitted e m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e r.final (path e m a)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (writePermitted r he q hq),
    fun q hq => Or.inl (readPermitted r he ha.1.bound q hq),
    fun q hq _ _ => r.frame q hq, fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro c hc
    change c ∈ calls e (events e m a) at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (events e m a) ≤ 8
    apply stackUse_le_of_all
    intro y hy
    rw [r.runPrefix.stack _ hy]
    have h : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [h]
    decide
  · exact pathBound e m a

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  refine ⟨⟨r.final, project e r.final (path e m a), ⟨path e m a, r.runPrefix.walked, pathCloses e m a, rfl⟩⟩, ?_⟩
  intro f run ex
  obtain ⟨rfl, rfl⟩ := execUnique r ex
  exact ⟨guarantees r he ha, r.returnAbi⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 run1 run2 he1 he2 h1 h2 pub hmem ex1 ex2
  obtain ⟨r1⟩ := replay e1 m1 a h1 he1
  obtain ⟨r2⟩ := replay e2 m2 a h2 he2
  obtain ⟨rfl, rfl⟩ := execUnique r1 ex1
  obtain ⟨rfl, rfl⟩ := execUnique r2 ex2
  change Env at e1 e2
  have hp : visible e1 = visible e2 := by
    funext q
    rcases pub with ⟨hb, hz, _, hk, _, hs, _⟩
    simp [visible, stack, stackLow, code, hb, hz, hk, hs]
  refine ⟨?_, ?_, (noCalls e1 m1 a).trans (noCalls e2 m2 a).symm, rfl, ?_⟩
  · change dataBytes e1 false (events e1 m1 a) = dataBytes e2 false (events e2 m2 a)
    rw [readBytes r1 h1.1.bound, readBytes r2 h2.1.bound, hp]
  · change dataBytes e1 true (events e1 m1 a) = dataBytes e2 true (events e2 m2 a)
    rw [writeBytes r1, writeBytes r2, hp]
  · have hh : high m1 a = high m2 a := by
      unfold high
      rw [publicEpoch he1 (m₂ := m2) (fun q hq => hmem q hq (by simp [spec]))]
    change (path e1 m1 a).length = (path e2 m2 a).length
    simp only [path, hh, List.length_map]

private def controlExecution (e : Env) (f : Cpu)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Val × Instr), Lantern.Models.X86_64.Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧ pcs = trace.map Prod.fst

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : Cpu) (pcs₁ pcs₂ : List Lantern.Reference.Address),
    spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem hex₁ hex₂
  obtain ⟨es₁, hw₁, hc₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, hc₂, rfl⟩ := hex₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a ha₂ he₂
  have h₁ := (closes_unique hw₁ hc₁ r₁.runPrefix.walked (pathCloses e₁ m₁ a)).1
  have h₂ := (closes_unique hw₂ hc₂ r₂.runPrefix.walked (pathCloses e₂ m₂ a)).1
  rw [h₁, h₂]
  have hh : high m₁ a = high m₂ a := by
    unfold high
    rw [publicEpoch he₁ (m₂ := m₂) (fun q hq => hmem q hq (by simp [spec]))]
  simp only [path, hh, hpub.1]

private def sample : Args := ⟨.minimal, 0x2000, 0x2100⟩
private def sampleBase : Val := 0x39db60
private def sampleSp : Val := 0x3008
private def baseMem : Mem := mkCodeMem sampleBase bytes1
private def sampleMem : Mem := (baseMem.writeSize .q 0x2008 1).writeSize .q 0x2100 72
private def sampleEnv : Env := {
  base := sampleBase
  textSize := 29
  fetch := fetchAt bytes1 (instrAt .minimal) sampleBase
  loaded := bytesLoaded bytes1 sampleBase
  valid := True
  calleeName := fun _ => ""
  cpu := { regs := ((({} : Regs).set .rsp sampleSp).set .rdi (addr sample.epoch)).set .rsi (addr sample.out)
           rip := sampleBase, flags := {}, mem := sampleMem, ms := none }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 8
  entryOffset := 0
}

private theorem sampleLoaded : bytesLoaded bytes1 sampleBase sampleMem := by
  have hl : bytesLoaded bytes1 sampleBase baseMem := mkCodeMem_bytesLoaded _ _ (by decide) (by decide)
  refine ⟨hl.1, fun i => ⟨(hl.2 i).1, ?_⟩⟩
  have hi : i.val < 29 := by have h := i.isLt; exact h
  have hp : (sampleBase + addr i.val).toNat = 0x39db60 + i.val := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 64), show sampleBase.toNat = 0x39db60 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  change ((baseMem.writeSize .q (addr 0x2008) 1).writeSize .q (addr 0x2100) 72).read _ = _
  rw [writeSize_q_unchanged _ _ _ (by unfold Fits; decide : Fits 0x2100 8) _
      (by unfold Within; rw [hp]; omega),
    writeSize_q_unchanged _ _ _ (by unfold Fits; decide : Fits 0x2008 8) _
      (by unfold Within; rw [hp]; omega)]
  exact (hl.2 i).2

private theorem sampleEntry : Entry sampleMem.read sample :=
  ⟨by decide, by decide, by unfold Fits; decide, by unfold Fits; decide, by unfold Apart; decide⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read, sample, sampleEntry, ⟨⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  · exact ⟨⟨none, .minimal, some .phase0, 1⟩, by decide, rfl, rfl, rfl⟩
  · refine ⟨trivial, sampleLoaded, rfl, by decide, fun _ => rfl, by decide, by decide, ?_, rfl,
      by decide, by decide, by decide, ?_, ?_, fun _ _ => ⟨trivial, trivial⟩,
      fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩
    · intro i hi
      match i with
      | 0 => rfl
      | 1 => rfl
      | i + 2 => change i + 2 < 2 at hi; omega
    · intro q hs
      change (q - 0x3008#64).toNat < 8 at hs
      rw [BitVec.toNat_sub, show (0x3008#64).toNat = 0x3008 from rfl] at hs
      have hq : 0x3008 ≤ q.toNat ∧ q.toNat < 0x3010 := by have := q.isLt; omega
      refine ⟨?_, ?_, ?_⟩
      · intro hc
        change (q - sampleBase).toNat < 29 at hc
        rw [BitVec.toNat_sub, show sampleBase.toNat = 0x39db60 from rfl] at hc
        have := q.isLt
        omega
      · intro h
        change 0x2000 ≤ q.toNat ∧ q.toNat < 0x2008 at h
        omega
      · intro h
        change 0x2100 ≤ q.toNat ∧ q.toNat < 0x2108 at h
        omega
    · intro q hw hc
      change 0x2100 ≤ q.toNat ∧ q.toNat < 0x2108 at hw
      change (q - sampleBase).toNat < 29 at hc
      rw [BitVec.toNat_sub, show sampleBase.toNat = 0x39db60 from rfl] at hc
      have := q.isLt
      omega

end Lantern.Proofs.X86_64.lantern_finalized_slot

namespace Lantern.X86_64.lantern_finalized_slot

abbrev machine := Lantern.Proofs.X86_64.lantern_finalized_slot.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_finalized_slot.stepBound

theorem equal : Lantern.Reference.FinalizedSlot.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_finalized_slot.equal

theorem publicTrace : Lantern.Reference.FinalizedSlot.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_finalized_slot.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.FinalizedSlot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_finalized_slot.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_finalized_slot.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_finalized_slot.controlTrace

end Lantern.X86_64.lantern_finalized_slot
