import LanternProofs.X86_64.lantern_db_layout.Replay

namespace Lantern.Proofs.X86_64.lantern_db_layout

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_db_layout
open Lantern.Reference Lantern.Reference.DbLayout Lantern.Proofs.DbLayout
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4500000

private abbrev events (e : Env) := observe e.cpu ((path e).map Prod.snd)

private def visible (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (stack e p) && !decide (code e p)

private def readFootprint (a : Args) : List DataAccess :=
  [⟨false, addr a.room, 8⟩, ⟨false, addr (a.room + 8), 8⟩]

private def writeFootprint (a : Args) : List DataAccess :=
  [⟨true, addr a.layout, 8⟩, ⟨true, addr (a.layout + 8), 8⟩,
   ⟨true, addr (a.layout + 16), 8⟩, ⟨true, addr (a.layout + 24), 8⟩]

private theorem retHidden (e : Env) (hb : e.bound = 8) :
    (DataAccess.addresses ⟨false, e.cpu.regs.get .rsp, 8⟩).filter (visible e) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  have h := returnSlotIsStack e hb (List.mem_range.mp hj)
  simp [visible, h]

private theorem readBytes (r : Replay e m a) (hb : e.bound = 8) :
    dataBytes e false (events e) = ((readFootprint a).flatMap DataAccess.addresses).filter (visible e) := by
  unfold dataBytes
  rw [r.runPrefix.accesses]
  change (((readFootprint a).flatMap DataAccess.addresses ++
    (DataAccess.mk false (e.cpu.regs.get .rsp) 8).addresses).filter (visible e)) = _
  rw [List.filter_append, retHidden e hb, List.append_nil]

private theorem writeBytes (r : Replay e m a) :
    dataBytes e true (events e) = ((writeFootprint a).flatMap DataAccess.addresses).filter (visible e) := by
  unfold dataBytes
  rw [r.runPrefix.accesses]
  rfl

private theorem readPermitted (r : Replay e m a) (he : entry m a) (hb : e.bound = 8) :
    ∀ q ∈ dataBytes e false (events e), readable m a q := by
  intro q hq
  rw [readBytes r hb] at hq
  obtain ⟨x, hx, haddr⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp haddr
  have hj' : j < x.bytes := List.mem_range.mp hj
  simp only [readFootprint, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact roomByte he (off := 0) (by change j < 8 at hj'; omega)
  · exact roomByte he (off := 8) (by change j < 8 at hj'; omega)

private theorem writePermitted (r : Replay e m a) (he : entry m a) :
    ∀ q ∈ dataBytes e true (events e), writable m a q := by
  intro q hq
  rw [writeBytes r] at hq
  obtain ⟨x, hx, haddr⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp haddr
  have hj' : j < x.bytes := List.mem_range.mp hj
  simp only [writeFootprint, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact layoutByte he (off := 0) (by change j < 8 at hj'; change 0 + j < 32; omega)
  · exact layoutByte he (off := 8) (by change j < 8 at hj'; change 8 + j < 32; omega)
  · exact layoutByte he (off := 16) (by change j < 8 at hj'; change 16 + j < 32; omega)
  · exact layoutByte he (off := 24) (by change j < 8 at hj'; change 24 + j < 32; omega)

private theorem noCalls (e : Env) : calls e (events e) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  have hall : ((path e).map Prod.snd).all (fun i => !isCall i) = true := by rfl
  simpa using List.all_eq_true.mp hall x.2 (observe_mem_snd hx)

private theorem execUnique (r : Replay e m a) {f : Cpu} {run : Lantern.Contract.Run}
    (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (path e) := by
  obtain ⟨trace, hw, hclose, hp⟩ := h
  obtain ⟨rfl, rfl⟩ := closes_unique hw hclose r.runPrefix.walked (pathCloses e)
  exact ⟨rfl, hp⟩

private theorem guarantees (r : Replay e m a) (he : entry m a) (ha : admitted e m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e r.final (path e)) := by
  refine ⟨r.written.result he (by change (r.final.regs.get .rax).toNat = _; rw [r.status]; rfl),
    fun q hq => Or.inl (writePermitted r he q hq),
    fun q hq => Or.inl (readPermitted r he ha.1.bound q hq),
    fun q hq _ _ => r.written.frame q hq, fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro c hc
    change c ∈ calls e (events e) at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (events e) ≤ 8
    apply stackUse_le_of_all
    intro y hy
    rw [r.runPrefix.stack _ hy]
    have h : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [h]
    decide
  · change List.length (path e) ≤ 10
    rw [show List.length (path e) = 10 by rfl]
    decide

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  refine ⟨⟨r.final, project e r.final (path e), ⟨path e, r.runPrefix.walked, pathCloses e, rfl⟩⟩, ?_⟩
  intro f run ex
  obtain ⟨rfl, rfl⟩ := execUnique r ex
  exact ⟨guarantees r he ha, r.returnAbi⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 run1 run2 he1 he2 h1 h2 pub _ ex1 ex2
  obtain ⟨r1⟩ := replay e1 m1 a h1 he1
  obtain ⟨r2⟩ := replay e2 m2 a h2 he2
  obtain ⟨rfl, rfl⟩ := execUnique r1 ex1
  obtain ⟨rfl, rfl⟩ := execUnique r2 ex2
  change Env at e1 e2
  have hp : visible e1 = visible e2 := by
    funext q
    rcases pub with ⟨hb, hz, _, hk, _, hs, _⟩
    simp [visible, stack, stackLow, code, hb, hz, hk, hs]
  refine ⟨?_, ?_, (noCalls e1).trans (noCalls e2).symm, rfl, rfl⟩
  · change dataBytes e1 false (events e1) = dataBytes e2 false (events e2)
    rw [readBytes r1 h1.1.bound, readBytes r2 h2.1.bound, hp]
  · change dataBytes e1 true (events e1) = dataBytes e2 true (events e2)
    rw [writeBytes r1, writeBytes r2, hp]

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
  have h₁ := (closes_unique hw₁ hc₁ r₁.runPrefix.walked (pathCloses e₁)).1
  have h₂ := (closes_unique hw₂ hc₂ r₂.runPrefix.walked (pathCloses e₂)).1
  rw [h₁, h₂]
  simp only [path, hpub.1]

private def sample : Args := ⟨.minimal, 0x2000, 0x2100, 72⟩
private def sampleBase : Val := 0x4b8060
private def sampleSp : Val := 0x3008
private def baseMem : Mem := mkCodeMem sampleBase bytes0
private def sampleMem : Mem := (baseMem.writeSize .q 0x2008 1).writeSize .q 0x2100 72
private def sampleEnv : Env := {
  base := sampleBase
  textSize := 37
  fetch := fetchAt bytes0 instrAt sampleBase
  loaded := bytesLoaded bytes0 sampleBase
  valid := True
  calleeName := fun _ => ""
  cpu := { regs := ((({} : Regs).set .rsp sampleSp).set .rdi (addr sample.room)).set .rsi (addr sample.layout)
           rip := sampleBase, flags := {}, mem := sampleMem, ms := none }
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 8
  entryOffset := 0
}

private theorem sampleLoaded : bytesLoaded bytes0 sampleBase sampleMem := by
  have hl : bytesLoaded bytes0 sampleBase baseMem := mkCodeMem_bytesLoaded _ _ (by decide) (by decide)
  refine ⟨hl.1, fun i => ⟨(hl.2 i).1, ?_⟩⟩
  have hi : i.val < 37 := by simpa only [imageSize] using i.isLt
  have hp : (sampleBase + addr i.val).toNat = 0x4b8060 + i.val := by
    rw [BitVec.toNat_add, addr_exact (by omega), show sampleBase.toNat = 0x4b8060 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  change ((baseMem.writeSize .q (addr 0x2008) 1).writeSize .q (addr 0x2100) 72).read _ = _
  rw [writeSize_q_unchanged _ _ _ (by unfold Fits; decide : Fits 0x2100 8) _
      (by unfold Within; rw [hp]; omega),
    writeSize_q_unchanged _ _ _ (by unfold Fits; decide : Fits 0x2008 8) _
      (by unfold Within; rw [hp]; omega)]
  exact (hl.2 i).2

private theorem sampleEntry : entry sampleMem.read sample := by
  refine ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits; decide,
    by unfold Apart; decide, ?_, ?_, ?_⟩
  · decide
  · change DbSize.accepts (u64At sampleMem.read 0x2000) (u64At sampleMem.read 0x2008)
    decide
  · decide

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read, sample, sampleEntry, ⟨⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩⟩
  · exact ⟨⟨none, .minimal, none, 0⟩, by decide, rfl, rfl, rfl⟩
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
        change (q - sampleBase).toNat < 37 at hc
        rw [BitVec.toNat_sub, show sampleBase.toNat = 0x4b8060 from rfl] at hc
        have := q.isLt
        omega
      · intro h
        change 0x2000 ≤ q.toNat ∧ q.toNat < 0x2010 at h
        omega
      · intro h
        change 0x2118 ≤ q.toNat ∧ q.toNat < 0x2138 at h
        omega
    · intro q hw hc
      change 0x2118 ≤ q.toNat ∧ q.toNat < 0x2138 at hw
      change (q - sampleBase).toNat < 37 at hc
      rw [BitVec.toNat_sub, show sampleBase.toNat = 0x4b8060 from rfl] at hc
      have := q.isLt
      omega
  · intro q hq
    change 0x2100 ≤ q.toNat ∧ q.toNat < 0x2148 at hq
    refine ⟨?_, ?_, trivial, trivial⟩
    · intro hc
      change (q - sampleBase).toNat < 37 at hc
      rw [BitVec.toNat_sub, show sampleBase.toNat = 0x4b8060 from rfl] at hc
      have := q.isLt
      omega
    · intro hs
      change (q - 0x3008#64).toNat < 8 at hs
      rw [BitVec.toNat_sub, show (0x3008#64).toNat = 0x3008 from rfl] at hs
      have := q.isLt
      omega

end Lantern.Proofs.X86_64.lantern_db_layout

namespace Lantern.X86_64.lantern_db_layout

abbrev machine := Lantern.Proofs.X86_64.lantern_db_layout.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_db_layout.stepBound

theorem equal : Lantern.Reference.DbLayout.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_db_layout.equal

theorem publicTrace : Lantern.Reference.DbLayout.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_db_layout.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.DbLayout.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_db_layout.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_db_layout.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_db_layout.controlTrace

end Lantern.X86_64.lantern_db_layout
