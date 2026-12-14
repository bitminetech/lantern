import LanternProofs.ARM64.lantern_api_pending_kind.Replay

namespace Lantern.ARM64.lantern_api_pending_kind

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_api_pending_kind
open Lantern.Reference Lantern.Reference.ApiPendingKind
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_api_pending_kind hiding machine stepBound
open Lantern.Proofs.ARM64.lantern_node_pending (event)

abbrev machine := Lantern.Proofs.ARM64.lantern_api_pending_kind.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_api_pending_kind.stepBound

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def visible (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (stack e p)) && !(decide (image e p))

theorem bytes (e : Env) (a : Args) (k : Kind) :
    dataBytes e false (events e a k) = (DataAccess.mk false (addr a.op) 8).addresses.filter (visible e) ∧
    dataBytes e true (events e a k) = (DataAccess.mk true (addr a.out) 8).addresses.filter (visible e) := by
  cases k <;> exact ⟨rfl, rfl⟩

theorem noCalls (e : Env) (a : Args) (k : Kind) : calls e (events e a k) = [] := by
  cases k <;> rfl

theorem noStack (e : Env) (a : Args) (k : Kind) : stackUse e (events e a k) ≤ 0 := by
  unfold stackUse
  have point (i : Nat) : (e.state.sp - (eventAt e a i).low).toNat = 0 := by
    change (e.state.sp - e.state.sp).toNat = 0
    rw [BitVec.sub_self]
    rfl
  rw [show (events e a k).map (fun ev => (e.state.sp - ev.low).toNat) =
      (offsets k).map (fun _ => 0) by simp only [events, List.map_map, Function.comp_def, point]]
  cases k <;> decide

theorem agrees (r : Replay e a k) (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (events e a k) := by
  obtain ⟨tr, hw, hr⟩ := h
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw r.walked
  exact ⟨rfl, hr⟩

private theorem guarantees (ha : admitted e m a) (he : Entry m a) (k : Kind)
    (hop : u64At m a.op = operation k) (r : Replay e a k) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e r.final (events e a k)) := by
  have hres : result m a (value r.final 0).toNat r.final.mem.read8 := by
    rw [r.status, r.memory]
    refine ⟨rfl, k, hop ▸ select_operation k, ?_⟩
    refine ⟨by cases k <;> decide, ?_⟩
    rw [readLE_write64 _ _ _ he.outFits]
    cases k <;> rfl
  refine ⟨hres, ?_, ?_, ?_, fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro p hp
    change p ∈ dataBytes e true (events e a k) at hp
    rw [(bytes e a k).2] at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
    exact Or.inl (inWord he.outFits (List.mem_range.mp hj))
  · intro p hp
    change p ∈ dataBytes e false (events e a k) at hp
    rw [(bytes e a k).1] at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
    exact Or.inl (inWord he.opFits (List.mem_range.mp hj))
  · intro p h _ _
    change r.final.mem.read8 p = m p
    rw [r.memory, ← ha.2.memory p]
    exact read8_write64_outside _ _ he.outFits _ p h
  · intro c hc
    change c ∈ calls e (events e a k) at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · exact noStack e a k
  · change (events e a k).length ≤ 11
    simp only [events, List.length_map]
    cases k <;> decide

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨k, hk⟩ := he.valid
  obtain ⟨r⟩ := replay ha he k hk
  refine ⟨⟨r.final, project e r.final _, ⟨_, r.walked, rfl⟩⟩, ?_⟩
  intro f run hex
  obtain ⟨hf, hr⟩ := agrees r hex
  exact ⟨hr.symm ▸ guarantees ha he k hk r, hf.symm ▸ r.abi⟩

theorem eventsEq (pub : SamePublic e₁ e₂) (a : Args) (k : Kind) :
    events e₁ a k = events e₂ a k := by
  obtain ⟨hb, _, _, _, _, hsp, _⟩ := pub
  unfold events
  apply List.map_congr_left
  intro i _
  simp only [eventAt, observe, hb, hsp]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨k, hk⟩ := he₁.valid
  obtain ⟨p₁⟩ := replay ha₁ he₁ k hk
  obtain ⟨p₂⟩ := replay ha₂ he₂ k ((op_agrees he₁ hm).symm.trans hk)
  obtain ⟨_, h₁⟩ := agrees p₁ ex₁
  obtain ⟨_, h₂⟩ := agrees p₂ ex₂
  have ev := eventsEq hp a k
  obtain ⟨hb, ht, _, hs, _, hsp, _⟩ := hp
  have data (w : Bool) : dataBytes e₁ w (events e₁ a k) = dataBytes e₂ w (events e₂ a k) := by
    rw [ev]
    simp only [dataBytes, image, stack, hb, ht, hs, hsp]
  rw [h₁, h₂]
  exact ⟨data false, data true, (noCalls e₁ a k).trans (noCalls e₂ a k).symm, rfl,
    congrArg List.length ev⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ pcs = tr.map Event.pc

theorem controlTrace : ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub hp ex₁ ex₂
  obtain ⟨k, hk⟩ := he₁.valid
  obtain ⟨p₁⟩ := replay ha₁ he₁ k hk
  obtain ⟨p₂⟩ := replay ha₂ he₂ k ((op_agrees he₁ hp).symm.trans hk)
  obtain ⟨_, ex₁, rfl⟩ := ex₁
  obtain ⟨_, ex₂, rfl⟩ := ex₂
  rw [(DWalk.unique ex₁ p₁.walked).2, (DWalk.unique ex₂ p₂.walked).2, eventsEq pub a k]

private def sampleArgs : Args := ⟨.minimal, 0x2000000, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x46fd40
private def sampleProg : Program := .ofWords sampleBase words0.toList
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 44 then
    some (some Perm.rx, sampleProg.code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, if p.toNat = 0x2000000 then 14 else 0)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.op)).write 1 (addr sampleArgs.out)
    mem := sampleMem
    status := .Running
  }
  prog := sampleProg
  base := sampleBase
  textBytes := 44
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : sampleProg.CodeLoaded sampleMem := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 44 at hi
  have hp : (sampleBase + addr i).toNat = 0x46fd40 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x46fd40 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : sampleMem.cells (sampleBase + addr i) = some (some Perm.rx, sampleProg.code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x46fd40 from rfl, hi']
    rw [ite_eq_left (by omega : 0x46fd40 ≤ 0x46fd40 + i ∧ 0x46fd40 + i < 0x46fd40 + 44),
      getElem!_pos sampleProg.code i hi]
  change sampleMem.read8 (sampleBase + addr i) = _ ∧ sampleMem.perm (sampleBase + addr i) = some Perm.rx ∧
    sampleMem.isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x46fd40 + 44 ≤ q.toNat) :
    sampleMem.canRead q 1 = true ∧ sampleMem.canWrite q 1 = true := by
  have hc : sampleMem.cells q = some (some Perm.rw, if q.toNat = 0x2000000 then 14 else 0) := by
    change (if 0x46fd40 ≤ q.toNat ∧ q.toNat < 0x46fd40 + 44 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x46fd40 ≤ q.toNat ∧ q.toNat < 0x46fd40 + 44))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read8, sampleArgs, ?_, ?_⟩
  · change Entry sampleMem.read8 sampleArgs
    refine ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits; decide,
      by unfold Apart; decide, ⟨.consolidations, by decide⟩⟩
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
        writePerm := ?_ }⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x46fd40 ≤ q.toNat ∧ q.toNat < 0x46fd40 + 44 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000000 ≤ q.toNat ∧ q.toNat < 0x2000000 + 8 at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact samplePerm q (by omega)

end Lantern.ARM64.lantern_api_pending_kind
