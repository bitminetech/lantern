import LanternReference.NodeMaxBlobs
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.lantern_node_max_blobs.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_max_blobs

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeForkLimit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

set_option linter.unusedSimpArgs false

open lantern_store_size (SailWalk)

private theorem canWriteFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry k m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e true (footprint e m a)) :
    Within a.out 8 q := by
  have h := (List.mem_filter.mp hq).1
  have hx : q ∈ (DataAccess.mk true (addr a.out) 8).addresses ++ [] := by
    by_cases hf : laterFork m a <;> by_cases hc : useBound m a <;> simp only [footprint, hf, hc, ite_true, ite_false] at h <;> exact h
  rw [List.append_nil] at hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)

private theorem canReadFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry k m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e false (footprint e m a)) :
    Within a.view (viewBytes k) q := by
  have h := (List.mem_filter.mp hq).1
  have word (off : Nat) (hoff : off + 8 ≤ 32)
      (hm : q ∈ (DataAccess.mk false (addr (a.view + off)) 8).addresses) :
      Within a.view (viewBytes k) q := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    exact addr_within_sub he.viewFit hoff (List.mem_range.mp hj)
  by_cases hf : laterFork m a
  · have hx : q ∈ (DataAccess.mk false (addr (a.view + 0)) 8).addresses ++
        (DataAccess.mk false (addr (a.view + 8)) 8).addresses ++
        (DataAccess.mk false (addr (a.view + 16)) 8).addresses ++
        (DataAccess.mk false (addr (a.view + 24)) 8).addresses ++ [] := by
      by_cases hc : useBound m a <;> simp only [footprint, hf, hc, ite_true, ite_false] at h <;> exact h
    simp only [List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with ((hh|hh)|hh)|hh
    · exact word 0 (by decide) hh
    · exact word 8 (by decide) hh
    · exact word 16 (by decide) hh
    · exact word 24 (by decide) hh
  · have hx : q ∈ (DataAccess.mk false (addr (a.view + 0)) 8).addresses ++
        (DataAccess.mk false (addr (a.view + 8)) 8).addresses ++
        (DataAccess.mk false (addr (a.view + 16)) 8).addresses ++ [] := by
      by_cases hc : useBound m a <;> simp only [footprint, hf, hc, ite_true, ite_false] at h <;> exact h
    simp only [List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with (hh|hh)|hh
    · exact word 0 (by decide) hh
    · exact word 8 (by decide) hh
    · exact word 16 (by decide) hh

private theorem stackZero (e : Env) (m : Lantern.Reference.Memory) (a : Args) : stackUse e (footprint e m a) = 0 := by
  have allSp : ∀ ev ∈ footprint e m a, ev.sp = e.cpu.reg 2 := by
    intro ev he
    by_cases hf : laterFork m a <;> by_cases hc : useBound m a <;>
      simp only [footprint, hf, hc, ite_true, ite_false, tailEvents, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he <;>
      repeat' first | rfl | rcases he with rfl | he
  have fold (l : List Event) (h : ∀ ev ∈ l, ev.sp = e.cpu.reg 2) :
      (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
    induction l with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.map_cons, List.foldl_cons, h ev (List.mem_cons_self ..), BitVec.sub_self]
      change (rest.map _).foldl max 0 = _
      exact ih (fun ev hm => h ev (List.mem_cons_of_mem _ hm))
  exact fold _ allSp

attribute [local irreducible] footprint

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry k m a) (r : Replay e m a) :
    (spec k).Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (footprint e m a)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (canWriteFootprint e he q hq),
    fun q hq => Or.inl (canReadFootprint e he q hq), fun q hq _ _ => r.frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro c hc
    change c ∈ calls e (footprint e m a) at hc
    by_cases hf : laterFork m a <;> by_cases hh : useBound m a <;> simp only [footprint, hf, hh, ite_true, ite_false] at hc <;>
      exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint e m a) ≤ 0
    exact Nat.le_of_eq (stackZero e m a)
  · change (footprint e m a).length ≤ 14
    by_cases hf : laterFork m a <;> by_cases hc : useBound m a <;> simp [footprint, hf, hc, tailEvents]

private theorem expectedRun (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (r : Replay e m a) {f : Final} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (footprint e m a) := by
  obtain ⟨es, hw, he⟩ := hx
  rw [ha.1.execRun] at hw
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique hw r.walk
  have hfinal : f = r.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨r.final.sail, r.final.cpu⟩ := by rw [hs, hc]
      _ = r.final := by cases r.final; rfl
  exact ⟨hfinal, by rw [he, hfinal, ht]⟩

theorem equal : (spec k).Equal .riscv64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  let es := footprint e m a
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    rw [ha.1.execRun]
    exact r.walk
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨hf, hrun⟩ := expectedRun e m a ha r hx
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he r, hf.symm ▸ r.returnAbi⟩

private theorem sameBranch {m₁ m₂ : Lantern.Reference.Memory} {a : Args} (he : Entry k m₁ a)
    (hmem : ∀ p, (spec k).readable m₁ a p → ¬(spec k).secret m₁ a p → m₁ p = m₂ p) :
    (laterFork m₁ a ↔ laterFork m₂ a) ∧ (useBound m₁ a ↔ useBound m₂ a) := by
  have h (off : Nat) (hoff : off + 8 ≤ 32) :
      u64At m₁ (a.view + off) = u64At m₂ (a.view + off) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro i hi
    apply hmem
    · change Within a.view (viewBytes k) (addr (a.view + off + i))
      simpa only [addr, ← BitVec.ofNat_add] using addr_within_sub he.viewFit (off := off) hoff hi
    · exact id
  have h0 : u64At m₁ a.view = u64At m₂ a.view := h 0 (by decide)
  simp only [useBound, available, bound, laterFork, early, late, k, h0, h 8 (by decide), h 16 (by decide), h 24 (by decide)]
  <;> constructor <;> trivial

theorem publicTrace : (spec k).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨rep₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨rep₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ rep₂ ex₂
  rw [hr₁, hr₂]
  change Env at e₁ e₂
  obtain ⟨hb, ht, _, hk, _, _, hp, _⟩ := hpub
  obtain ⟨hf,hc⟩ := sameBranch he₁ hmem
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    simp only [dataBytes, footprint, hf, hc, tailEvents, List.map_cons, List.map_nil, atStep, pcAt, stack, image, hb, ht, hk, hp]
  refine ⟨hd false, hd true, ?_, ?_, ?_⟩ <;>
    simp only [project, footprint, hf, hc, tailEvents, List.map_cons, List.map_nil, atStep, pcAt, hb, hp] <;>
    by_cases f : laterFork m₂ a <;> by_cases h : useBound m₂ a <;> simp only [f, h, ite_true, ite_false] <;> rfl

private def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace := Lantern.Reference.NodeForkLimit.ControlTrace k machine controlExecution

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
  change Env at e₁ e₂
  rw [h₁, h₂]
  obtain ⟨hb, _, _, _, _, _, hp, _⟩ := hpub
  obtain ⟨hf,hc⟩ := sameBranch he₁ hmem
  simp only [footprint, hf, hc, tailEvents, List.map_cons, List.map_nil, atStep, pcAt, hb, hp]

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def base : Addr := 0x8018f2b0
private def wArgs : Args := ⟨.mainnet, 0x8018f340, 0x8018f360⟩
private def wMemory : Memory := fun p =>
  if 0x8018f2b0 ≤ p.toNat ∧ p.toNat < 0x8018f2b0 + 52 then linkedByte (p.toNat - 0x8018f2b0)
  else if p.toNat = 0x8018f340 then 88 else 0
private def wAddresses : List Nat := List.range' 0x8018f2b0 (0x8018f380 - 0x8018f2b0)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f2b0 ≤ p.toNat ∧ p.toNat + n ≤ 0x8018f380)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x8018f390 else if i = 2 then 0x8018f380
    else if i = 10 then addr wArgs.view else if i = 11 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 52
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 52 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 52 q) : wPerm q 1 = true := by
  change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 52 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, (spec k).entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f2b0 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x8018f380 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f2b0, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 52, (wMemory) (base + addr i) = linkedByte i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f2b0 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f2b0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f2b0 + i < 0x8018f2b0 + 52 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry k (wMemory) wArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree (wCpu) _, hram⟩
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
        writePerm := ?_ }, by decide, by decide⟩
    · have h : 0x8018f2b0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8018f380 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x8018f380 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f380 at hq
      omega
    · intro q hq h
      change 0x8018f360 ≤ q.toNat ∧ q.toNat < 0x8018f360 + 8 at hq
      change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 52 at h
      omega
    · intro q hq
      change 0x8018f380 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f380 at hq
      omega
    · intro q hq
      change 0x8018f340 ≤ q.toNat ∧ q.toNat < 0x8018f340 + 32 at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change 0x8018f360 ≤ q.toNat ∧ q.toNat < 0x8018f360 + 8 at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_node_max_blobs

namespace Lantern.RISCV64.lantern_node_max_blobs

abbrev machine := Lantern.Proofs.RISCV64.lantern_node_max_blobs.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_node_max_blobs.stepBound

theorem equal : (Lantern.Reference.NodeForkLimit.spec .blobs).Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_node_max_blobs.equal

theorem publicTrace : (Lantern.Reference.NodeForkLimit.spec .blobs).PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_node_max_blobs.publicTrace

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_node_max_blobs.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_node_max_blobs.controlTrace

theorem nonVacuity : ∃ e m a, (Lantern.Reference.NodeForkLimit.spec .blobs).entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_node_max_blobs.nonVacuity

end Lantern.RISCV64.lantern_node_max_blobs
