import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.lantern_verify_block_body_operation_limits.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_verify_block_body_operation_limits

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BlockBodyOperationLimits
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

set_option linter.unusedSimpArgs false

open lantern_store_size (SailWalk)

private def Bounded (a : Args) (xs : List (Nat × Nat)) :=
  ∀ x ∈ xs, x.1 + 8 ≤ extent a.preset

private theorem inBounds (a : Args) : Bounded a (tests a.preset) := by
  unfold Bounded
  cases a.preset <;> decide

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  reads : ∀ x ∈ l.flatMap Event.accesses,
    ∃ d, d + 8 ≤ extent a.preset ∧ x = ⟨false,addr (a.view+d),8⟩
  steps : l.length ≤ fuel

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (xs : List (Nat × Nat)) (j : Nat) (ok : Bounded a xs) :
    Safe e a (logSteps e m a.view j xs) (3 * xs.length + 2) := by
  induction xs generalizing j with
  | nil => constructor <;> simp [logSteps,successLog,rejectLog,quiet,calls]
  | cons x xs ih =>
    obtain ⟨d,k⟩ := x
    have fit : d + 8 ≤ extent a.preset := ok (d,k) (by simp)
    have tail := ih (j+4+(if k < 32 then 2 else 4)+4) (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    by_cases over : k < u64At m (a.view+d) <;> simp only [logSteps,over,ite_true,ite_false]
    · refine ⟨?_,rfl,?_,?_⟩
      · simp [quiet,successLog,rejectLog]
      · simp only [quiet,successLog,rejectLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          List.nil_append,List.mem_singleton]
        intro x hx
        exact ⟨d,fit,hx⟩
      · simp [successLog,rejectLog]; omega
    · refine ⟨?_,tail.silent,?_,?_⟩
      · intro ev h
        simp only [List.mem_cons] at h
        rcases h with rfl | rfl | rfl | h <;> first | rfl | exact tail.sp _ h
      · intro x h
        simp only [List.flatMap_cons,quiet,List.nil_append,List.cons_append,List.mem_cons] at h
        rcases h with eq | h
        · exact ⟨d,fit,eq⟩
        · exact tail.reads _ h
      · simp only [List.length_cons]; have := tail.steps; omega

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have bound : 3 * (tests a.preset).length + 2 = stepBound m a := by
    unfold stepBound; cases a.preset <;> decide
  rw [← bound]
  exact safe _ _ _ _ _ (inBounds a)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint e m a)) :
    w = false ∧ Within a.view (extent a.preset) q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  obtain ⟨d,hd,rfl⟩ := (safety e m a).reads _ hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact ⟨(beq_iff_eq.mp hw).symm,addr_within_sub he.viewFit hd (List.mem_range.mp hj)⟩

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  suffices h : ∀ xs, Bounded a xs → ∀ i,
      logSteps e₁ m₁ a.view i xs = logSteps e₂ m₂ a.view i xs from h _ (inBounds a) 0
  intro xs
  induction xs with
  | nil => intro ok i; simp only [logSteps,successLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  | cons x xs ih =>
    intro ok i
    obtain ⟨d,k⟩ := x
    have fit : d + 8 ≤ extent a.preset := ok (d,k) (by simp)
    have word : u64At m₁ (a.view+d) = u64At m₂ (a.view+d) := by
      apply GetMaxPayloadGasLimit.u64At_congr
      intro j hj
      apply hm _ _ (fun h => h)
      rw [show addr (a.view+d+j) = addr (a.view+d) + addr j from BitVec.ofNat_add ..]
      exact addr_within_sub he.viewFit fit hj
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz)) (i+4+(if k < 32 then 2 else 4)+4)
    simp only [logSteps,word,rest,quiet,successLog,rejectLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]

private theorem stackZero (e : Env) (m : Lantern.Reference.Memory) (a : Args) : stackUse e (footprint e m a) = 0 := by
  have allSp := (safety e m a).sp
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
    (he : Entry m a) (r : Replay e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (footprint e m a)) := by
  refine ⟨r.written,
    fun q hq => Bool.noConfusion (access (e := e) he true q hq).1,
    fun q hq => Or.inl (access (e := e) he false q hq).2, fun q hq _ _ => r.frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, Nat.le_of_eq (stackZero e m a), (safety e m a).steps, rfl⟩
  intro c hc
  change c ∈ calls e (footprint e m a) at hc
  rw [(safety e m a).silent] at hc
  exact (List.not_mem_nil hc).elim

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

theorem equal : spec.Equal .riscv64 stepBound (machine) := by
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

theorem publicTrace : spec.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨rep₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨rep₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ rep₂ ex₂
  rw [hr₁, hr₂]
  change Env at e₁ e₂
  have same := sameLog he₁ hpub hmem
  obtain ⟨hb, ht, _, hk, _, _, hp, _⟩ := hpub
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    simp only [dataBytes,same,stack,image,hb,ht,hk,hp]
  exact ⟨hd false,hd true,(safety e₁ m₁ a).silent.trans (safety e₂ m₂ a).silent.symm,
    rfl,congrArg List.length same⟩


def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace := Lantern.Reference.BlockBodyOperationLimits.ControlTrace machine controlExecution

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
  exact congrArg (List.map Event.pc) (sameLog he₁ hpub hmem)

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def base : Addr := 0x8018f2b0
private def wArgs : Args := ⟨.mainnet, 0x8018f340⟩
private def wMemory : Memory := fun p =>
  if 0x8018f2b0 ≤ p.toNat ∧ p.toNat < 0x8018f2b0 + 80 then linkedByte .mainnet (p.toNat - 0x8018f2b0)
  else 0
private def wAddresses : List Nat := List.range' 0x8018f2b0 (0x8018f600 - 0x8018f2b0)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f2b0 ≤ p.toNat ∧ p.toNat + n ≤ 0x8018f600)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x8018f620 else if i = 2 then 0x8018f600
    else if i = 10 then addr wArgs.view else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 80
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .mainnet wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 80 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 80 q) : wPerm q 1 = true := by
  change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 80 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f2b0 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x8018f600 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f2b0, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 80, (wMemory) (base + addr i) = linkedByte .mainnet i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f2b0 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f2b0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f2b0 + i < 0x8018f2b0 + 80 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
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
        writePerm := ?_ }, by decide⟩
    · have h : 0x8018f2b0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8018f600 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 => rfl
      | _ + 1 => change _ < 1 at hi; omega
    · intro q hq
      change 0x8018f600 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f600 at hq
      omega
    · intro q hq; exact False.elim hq
    · intro q hq
      change 0x8018f600 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f600 at hq
      omega
    · intro q hq
      change 0x8018f340 ≤ q.toNat ∧ q.toNat < 0x8018f340 + 512 at hq
      exact decide_eq_true (by omega)
    · intro q hq; exact False.elim hq

end Lantern.Proofs.RISCV64.lantern_verify_block_body_operation_limits

namespace Lantern.RISCV64.lantern_verify_block_body_operation_limits

abbrev machine := Lantern.Proofs.RISCV64.lantern_verify_block_body_operation_limits.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_verify_block_body_operation_limits.stepBound
abbrev controlExecution := Lantern.Proofs.RISCV64.lantern_verify_block_body_operation_limits.controlExecution

theorem equal : Lantern.Reference.BlockBodyOperationLimits.spec.Equal .riscv64 stepBound machine := Lantern.Proofs.RISCV64.lantern_verify_block_body_operation_limits.equal
theorem publicTrace : Lantern.Reference.BlockBodyOperationLimits.spec.PublicTrace machine := Lantern.Proofs.RISCV64.lantern_verify_block_body_operation_limits.publicTrace
theorem nonVacuity : ∃ e m a, Lantern.Reference.BlockBodyOperationLimits.spec.entry m a ∧ machine.admissible e m a := Lantern.Proofs.RISCV64.lantern_verify_block_body_operation_limits.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_verify_block_body_operation_limits.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_verify_block_body_operation_limits.controlTrace

end Lantern.RISCV64.lantern_verify_block_body_operation_limits
