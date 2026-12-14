import LanternProofs.RISCV64.lantern_db_layout.Replay
import LanternReference.SaturatingSub

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_db_layout

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_db_layout
open Lantern.Reference Lantern.Reference.DbLayout Lantern.Proofs.DbLayout
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.SailData

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

private def keep (e : Env) (q : Lantern.Reference.Address) : Bool :=
  !decide (stack e q) && !decide (image e q)

private def reads (a : Args) : List DataAccess :=
  [⟨false, addr a.room, 8⟩, ⟨false, addr (a.room + 8), 8⟩]

private def writes (a : Args) : List DataAccess :=
  [⟨true, addr a.layout, 8⟩, ⟨true, addr (a.layout + 8), 8⟩,
   ⟨true, addr (a.layout + 16), 8⟩, ⟨true, addr (a.layout + 24), 8⟩]

private theorem readBytes (e : Env) (a : Args) :
    dataBytes e false (events e a) = ((reads a).flatMap DataAccess.addresses).filter (keep e) := rfl

private theorem writeBytes (e : Env) (a : Args) :
    dataBytes e true (events e a) = ((writes a).flatMap DataAccess.addresses).filter (keep e) := rfl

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

private theorem stackZero (e : Env) (a : Args) : stackUse e (events e a) = 0 := by
  have allSp : ∀ ev ∈ events e a, ev.sp = e.cpu.reg 2 := by
    intro ev he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    rfl
  have fold (l : List Event) (h : ∀ ev ∈ l, ev.sp = e.cpu.reg 2) :
      (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
    induction l with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.map_cons, List.foldl_cons, h ev (List.mem_cons_self ..), BitVec.sub_self]
      change (rest.map _).foldl max 0 = _
      exact ih (fun ev hm => h ev (List.mem_cons_of_mem _ hm))
  exact fold _ allSp

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (r : Replay e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (events e a)) := by
  refine ⟨r.written.result he (by change (r.final.cpu.reg 10).toNat = _; rw [r.status]; rfl),
    fun q hq => Or.inl (writePermitted e a he q hq),
    fun q hq => Or.inl (readPermitted e a he q hq), fun q hq _ _ => r.written.frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro c hc
    change c ∈ calls e (events e a) at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (events e a) ≤ 0
    rw [stackZero]
    decide
  · change List.length (events e a) ≤ 12
    rw [show List.length (events e a) = 12 by rfl]
    decide

private theorem expectedRun (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (r : Replay e m a) {f : Final} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (events e a) := by
  obtain ⟨es, hw, he⟩ := hx
  rw [ha.1.execRun] at hw
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique hw r.walk
  have hfinal : f = r.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨r.final.sail, r.final.cpu⟩ := by rw [hs, hc]
      _ = r.final := by cases r.final; rfl
  exact ⟨hfinal, by rw [he, hfinal, ht]⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  let es := events e a
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    rw [ha.1.execRun]
    exact r.walk
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨hf, hrun⟩ := expectedRun e m a ha r hx
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he r, hf.symm ▸ r.returnAbi⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _ ex₁ ex₂
  obtain ⟨rep₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨rep₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ rep₂ ex₂
  rw [hr₁, hr₂]
  change Env at e₁ e₂
  obtain ⟨hb, ht, _, hk, _, _, hp, _⟩ := hpub
  have hkeep : keep e₁ = keep e₂ := by
    funext q
    simp only [keep, stack, image, hb, ht, hk, hp]
  refine ⟨?_, ?_, (noCalls e₁ a).trans (noCalls e₂ a).symm, rfl, rfl⟩
  · change dataBytes e₁ false (events e₁ a) = dataBytes e₂ false (events e₂ a)
    rw [readBytes, readBytes, hkeep]
  · change dataBytes e₁ true (events e₁ a) = dataBytes e₂ true (events e₂ a)
    rw [writeBytes, writeBytes, hkeep]

private def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : Final) (pcs₁ pcs₂ : List Lantern.Reference.Address),
    spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem hex₁ hex₂
  obtain ⟨es₁, hw₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, rfl⟩ := hex₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a ha₂ he₂
  rw [ha₁.1.execRun] at hw₁
  rw [ha₂.1.execRun] at hw₂
  have h₁ := (GenericSailWalk.unique hw₁ r₁.walk).2.2
  have h₂ := (GenericSailWalk.unique hw₂ r₂.walk).2.2
  rw [h₁, h₂]
  obtain ⟨hb, _, _, _, _, _, hp, _⟩ := hpub
  simp only [events, atOffset, hb, hp]

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

-- Minimal Linux linked entry +0x16a710 mapped with bias 0x80000000 into scalar RAM.
private def base : Addr := 0x8016a710
private def wArgs : Args := ⟨.minimal, 0x8016a740, 0x8016a750, 72⟩
private def wMemory : Memory := fun p =>
  if 0x8016a710 ≤ p.toNat ∧ p.toNat < 0x8016a710 + 44 then linkedByte (p.toNat - 0x8016a710)
  else if p = 0x8016a748 then 1 else if p = 0x8016a750 then 72 else 0
private def wAddresses : List Nat := List.range' 0x8016a710 (0x8016a7a0 - 0x8016a710)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8016a710 ≤ p.toNat ∧ p.toNat + n ≤ 0x8016a7a0)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x8016a7b0 else if i = 2 then 0x8016a7a0
    else if i = 10 then addr wArgs.room else if i = 11 then addr wArgs.layout else 0
  mem := wMemory
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, wMemory (addr q)))
private def wSail : SailMachine := scalarStateInit base wCpu.regs wRam
private def wEnv : Env := {
  sail := wSail
  cpu := wCpu
  base := base
  textBytes := 44
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := Agrees wPerm wSail wCpu
  board := ScalarBoard wSail
  placed := Placed wPerm base wMemory
  imageRead := ∀ q, Within base.toNat 44 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 44 q) : wPerm q 1 = true := by
  change 0x8016a710 ≤ q.toNat ∧ q.toNat < 0x8016a710 + 44 at hq
  exact decide_eq_true (by change 0x8016a710 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8016a7a0; omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hram : RAMAgrees wPerm wMemory wSail := by
    intro p hp
    have hrange : 0x8016a710 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x8016a7a0 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8016a710, by omega, by omega⟩
    have hkv : (p.toNat, wMemory p) ∈ wAddresses.map (fun q => (q, wMemory (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, wMemory (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change wRam[p.toNat]? = some (wMemory p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : BytesLoaded base wMemory := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8016a710 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8016a710 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8016a710 + i < 0x8016a710 + 44 by omega]
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_⟩
  · change entry wMemory wArgs
    unfold entry Fits Apart roomSlots roomRoots DbSize.accepts
    decide
  · refine ⟨⟨⟨⟨none, .minimal, none, 0⟩, by decide, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
        fun q hq => ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree wCpu _, hram⟩
        placed := ⟨by decide, by decide, hcode, wImage⟩
        imageRead := wImage
        memory := fun _ => rfl
        pc := rfl
        argCount := by decide
        argRegs := ?_
        argFit := by decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := by decide
        raEven := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }, by decide, ?_⟩
    · have h : 0x8016a710 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8016a7a0 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x8016a7a0 - 0 ≤ q.toNat ∧ q.toNat < 0x8016a7a0 at hq
      omega
    · intro q hq h
      change 0x8016a768 ≤ q.toNat ∧ q.toNat < 0x8016a768 + 32 at hq
      change 0x8016a710 ≤ q.toNat ∧ q.toNat < 0x8016a710 + 44 at h
      omega
    · intro q hq
      change 0x8016a7a0 - 0 ≤ q.toNat ∧ q.toNat < 0x8016a7a0 at hq
      omega
    · intro q hq
      change 0x8016a740 ≤ q.toNat ∧ q.toNat < 0x8016a740 + 16 at hq
      exact decide_eq_true (by change 0x8016a710 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8016a7a0; omega)
    · intro q hq
      change 0x8016a768 ≤ q.toNat ∧ q.toNat < 0x8016a768 + 32 at hq
      have h : wPerm q 1 = true := decide_eq_true (by change 0x8016a710 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8016a7a0; omega)
      exact ⟨h, h⟩
    · intro q hq
      change 0x8016a750 ≤ q.toNat ∧ q.toNat < 0x8016a750 + 72 at hq
      have h : wPerm q 1 = true := decide_eq_true (by
        change 0x8016a710 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8016a7a0
        omega)
      refine ⟨?_, ?_, h, h⟩
      · intro hi
        change 0x8016a710 ≤ q.toNat ∧ q.toNat < 0x8016a710 + 44 at hi
        omega
      · intro hs
        change 0x8016a7a0 - 0 ≤ q.toNat ∧ q.toNat < 0x8016a7a0 at hs
        omega


end Lantern.Proofs.RISCV64.lantern_db_layout

namespace Lantern.RISCV64.lantern_db_layout

abbrev machine := Lantern.Proofs.RISCV64.lantern_db_layout.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_db_layout.stepBound

theorem equal : Lantern.Reference.DbLayout.spec.Equal .riscv64 stepBound machine := Lantern.Proofs.RISCV64.lantern_db_layout.equal
theorem publicTrace : Lantern.Reference.DbLayout.spec.PublicTrace machine := Lantern.Proofs.RISCV64.lantern_db_layout.publicTrace
theorem nonVacuity : ∃ e m a, Lantern.Reference.DbLayout.spec.entry m a ∧ machine.admissible e m a := Lantern.Proofs.RISCV64.lantern_db_layout.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_db_layout.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_db_layout.controlTrace

end Lantern.RISCV64.lantern_db_layout
