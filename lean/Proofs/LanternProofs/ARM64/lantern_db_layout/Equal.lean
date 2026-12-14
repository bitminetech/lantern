import LanternProofs.ARM64.lantern_db_layout.Replay

namespace Lantern.Proofs.ARM64.lantern_db_layout

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_db_layout
open Lantern.Reference Lantern.Reference.DbLayout Lantern.Proofs.DbLayout
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers

set_option maxRecDepth 4096
set_option maxHeartbeats 5500000

private def visible (e : Env) (q : Lantern.Reference.Address) : Bool :=
  !decide (stack e q) && !decide (image e q)

private def reads (a : Args) : List DataAccess :=
  [⟨false, addr a.room, 8⟩, ⟨false, addr (a.room + 8), 8⟩]

private def writes (a : Args) : List DataAccess :=
  [⟨true, addr a.layout, 8⟩, ⟨true, addr (a.layout + 8), 8⟩,
   ⟨true, addr (a.layout + 16), 8⟩, ⟨true, addr (a.layout + 24), 8⟩]

private theorem readBytes (e : Env) (a : Args) :
    dataBytes e false (events e a) = ((reads a).flatMap DataAccess.addresses).filter (visible e) := rfl

private theorem writeBytes (e : Env) (a : Args) :
    dataBytes e true (events e a) = ((writes a).flatMap DataAccess.addresses).filter (visible e) := rfl

private theorem readPermitted (e : Env) (a : Args) (he : entry m a) :
    ∀ q ∈ dataBytes e false (events e a), readable m a q := by
  intro q hq
  rw [readBytes e a] at hq
  obtain ⟨x, hx, haddr⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp haddr
  have hj' : j < x.bytes := List.mem_range.mp hj
  simp only [reads, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact roomByte he (off := 0) (by change j < 8 at hj'; omega)
  · exact roomByte he (off := 8) (by change j < 8 at hj'; omega)

private theorem writePermitted (e : Env) (a : Args) (he : entry m a) :
    ∀ q ∈ dataBytes e true (events e a), writable m a q := by
  intro q hq
  rw [writeBytes e a] at hq
  obtain ⟨x, hx, haddr⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp haddr
  have hj' : j < x.bytes := List.mem_range.mp hj
  simp only [writes, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact layoutByte he (off := 0) (by change j < 8 at hj'; change 0 + j < 32; omega)
  · exact layoutByte he (off := 8) (by change j < 8 at hj'; change 8 + j < 32; omega)
  · exact layoutByte he (off := 16) (by change j < 8 at hj'; change 16 + j < 32; omega)
  · exact layoutByte he (off := 24) (by change j < 8 at hj'; change 24 + j < 32; omega)

private theorem noCalls (e : Env) (a : Args) : calls e (events e a) = [] := rfl

private theorem stackUseZero (e : Env) (a : Args) : stackUse e (events e a) = 0 := by
  apply stackUse_eq_zero_of_sp
  intro event he
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
  rfl

private theorem execUnique (r : Replay e m a) (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (events e a) := by
  obtain ⟨trace, hw, hp⟩ := h
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw r.walked
  exact ⟨rfl, hp⟩

private theorem guarantees (r : Replay e m a) (he : entry m a) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e r.final (events e a)) := by
  refine ⟨r.written.result he (by change (r.final.readReg64 (lantern_db_layout.r 0)).toNat = _; rw [r.status]; rfl),
    fun q hq => Or.inl (writePermitted e a he q hq),
    fun q hq => Or.inl (readPermitted e a he q hq),
    fun q hq _ _ => r.written.frame q hq, fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro c hc
    change c ∈ calls e (events e a) at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (events e a) ≤ 0
    rw [stackUseZero]
    decide
  · change List.length (events e a) ≤ 9
    rw [show List.length (events e a) = 9 by rfl]
    decide

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a he ha
  refine ⟨⟨r.final, project e r.final (events e a), ⟨events e a, r.walked, rfl⟩⟩, ?_⟩
  intro f run ex
  obtain ⟨rfl, rfl⟩ := execUnique r ex
  exact ⟨guarantees r he, r.returnAbi⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 run1 run2 he1 he2 h1 h2 pub _ ex1 ex2
  obtain ⟨r1⟩ := replay e1 m1 a he1 h1
  obtain ⟨r2⟩ := replay e2 m2 a he2 h2
  obtain ⟨rfl, rfl⟩ := execUnique r1 ex1
  obtain ⟨rfl, rfl⟩ := execUnique r2 ex2
  change Env at e1 e2
  have hp : visible e1 = visible e2 := by
    funext q
    rcases pub with ⟨hb, hz, _, hk, _, hs, _⟩
    simp [visible, stack, image, hb, hz, hk, hs]
  refine ⟨?_, ?_, (noCalls e1 a).trans (noCalls e2 a).symm, rfl, rfl⟩
  · change dataBytes e1 false (events e1 a) = dataBytes e2 false (events e2 a)
    rw [readBytes, readBytes, hp]
  · change dataBytes e1 true (events e1 a) = dataBytes e2 true (events e2 a)
    rw [writeBytes, writeBytes, hp]

private def controlExecution (e : Env) (f : State)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : State) (pcs₁ pcs₂ : List Lantern.Reference.Address),
    spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem hex₁ hex₂
  obtain ⟨es₁, hw₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, rfl⟩ := hex₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a he₁ ha₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a he₂ ha₂
  have h₁ := (DWalk.unique hw₁ r₁.walked).2
  have h₂ := (DWalk.unique hw₂ r₂.walked).2
  rw [h₁, h₂]
  obtain ⟨hb, _, _, _, _, hp, _⟩ := hpub
  simp only [events, atOffset, hb, hp]

private def sampleArgs : Args := ⟨.minimal, 0x2000000, 0x2100000, 72⟩
private def sampleBase : Lantern.Reference.Address := 0x470470
private def sampleProg : Program := .ofWords sampleBase words0.toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000008 then 1 else if q = 0x2100000 then 72 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 36 then
    some (some Perm.rx, sampleProg.code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.room)).write 1 (addr sampleArgs.layout)
    mem := sampleMem
    status := .Running
  }
  prog := sampleProg
  base := sampleBase
  textBytes := 36
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : sampleProg.CodeLoaded sampleMem := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 36 at hi
  have hp : (sampleBase + addr i).toNat = 0x470470 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x470470 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : sampleMem.cells (sampleBase + addr i) = some (some Perm.rx, sampleProg.code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x470470 from rfl, hi']
    rw [ite_eq_left (by omega : 0x470470 ≤ 0x470470 + i ∧ 0x470470 + i < 0x470470 + 36),
      getElem!_pos sampleProg.code i hi]
  change sampleMem.read8 (sampleBase + addr i) = _ ∧ sampleMem.perm (sampleBase + addr i) = some Perm.rx ∧
    sampleMem.isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x470470 + 36 ≤ q.toNat) :
    sampleMem.canRead q 1 = true ∧ sampleMem.canWrite q 1 = true := by
  have hc : sampleMem.cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x470470 ≤ q.toNat ∧ q.toNat < 0x470470 + 36 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x470470 ≤ q.toNat ∧ q.toNat < 0x470470 + 36))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read8, sampleArgs, ?_, ?_⟩
  · change entry sampleMem.read8 sampleArgs
    unfold entry Fits Apart roomSlots roomRoots DbSize.accepts
    decide
  · refine ⟨⟨⟨⟨none, .minimal, none, 0⟩, by decide, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
      { loaded := sampleLoaded
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := ?_
        argFit := by decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }, ?_⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100018 ≤ q.toNat ∧ q.toNat < 0x2100018 + 32 at hq
      change 0x470470 ≤ q.toNat ∧ q.toNat < 0x470470 + 36 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 16 at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change 0x2100018 ≤ q.toNat ∧ q.toNat < 0x2100018 + 32 at hq
      exact samplePerm q (by omega)
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 72 at hq
      refine ⟨?_, ?_, samplePerm q (by omega)⟩
      · intro h
        change 0x470470 ≤ q.toNat ∧ q.toNat < 0x470470 + 36 at h
        omega
      · intro h
        change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at h
        omega


end Lantern.Proofs.ARM64.lantern_db_layout

namespace Lantern.ARM64.lantern_db_layout

abbrev machine := Lantern.Proofs.ARM64.lantern_db_layout.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_db_layout.stepBound

theorem equal : Lantern.Reference.DbLayout.spec.Equal .arm64 stepBound machine := Lantern.Proofs.ARM64.lantern_db_layout.equal
theorem publicTrace : Lantern.Reference.DbLayout.spec.PublicTrace machine := Lantern.Proofs.ARM64.lantern_db_layout.publicTrace
theorem nonVacuity : ∃ e m a, Lantern.Reference.DbLayout.spec.entry m a ∧ machine.admissible e m a := Lantern.Proofs.ARM64.lantern_db_layout.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_db_layout.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_db_layout.controlTrace

end Lantern.ARM64.lantern_db_layout
