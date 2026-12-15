import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.NodeStateCheckpoints.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeStateCheckpoints

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeStateCheckpoints
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

set_option linter.unusedSimpArgs false



private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨false,addr (src a+0),8⟩ ∨
    x = ⟨true,addr (a.out+0),8⟩ ∨
    x = ⟨false,addr (src a+8),8⟩ ∨
    x = ⟨true,addr (a.out+8),8⟩ ∨
    x = ⟨false,addr (src a+16),8⟩ ∨
    x = ⟨true,addr (a.out+16),8⟩ ∨
    x = ⟨false,addr (src a+24),8⟩ ∨
    x = ⟨true,addr (a.out+24),8⟩ ∨
    x = ⟨false,addr (src a+32),8⟩ ∨
    x = ⟨true,addr (a.out+32),8⟩ ∨
    x = ⟨false,addr (src a+40),8⟩ ∨
    x = ⟨true,addr (a.out+40),8⟩ ∨
    x = ⟨false,addr (src a+48),8⟩ ∨
    x = ⟨true,addr (a.out+48),8⟩ ∨
    x = ⟨false,addr (src a+56),8⟩ ∨
    x = ⟨true,addr (a.out+56),8⟩ ∨
    x = ⟨false,addr (src a+64),8⟩ ∨
    x = ⟨true,addr (a.out+64),8⟩ ∨
    x = ⟨false,addr (src a+72),8⟩ ∨
    x = ⟨true,addr (a.out+72),8⟩ ∨
    x = ⟨false,addr (src a+80),8⟩ ∨
    x = ⟨true,addr (a.out+80),8⟩ ∨
    x = ⟨false,addr (src a+88),8⟩ ∨
    x = ⟨true,addr (a.out+88),8⟩ ∨
    x = ⟨false,addr (src a+96),8⟩ ∨
    x = ⟨true,addr (a.out+96),8⟩ ∨
    x = ⟨false,addr (src a+104),8⟩ ∨
    x = ⟨true,addr (a.out+104),8⟩ ∨
    x = ⟨false,addr (src a+112),8⟩ ∨
    x = ⟨true,addr (a.out+112),8⟩
  steps : l.length ≤ fuel

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  refine ⟨?_,rfl,?_,by simp [footprint,stepBound]⟩
  · simp [footprint,readLog,writeLog,quiet]
  · simp [footprint,readLog,writeLog,quiet]

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have hf : Fits (src a) 120 := by
    have := he.stateFit
    have := layout he
    unfold Fits src at *
    omega
  rcases hs.accesses _ hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sourceWithin he (addr_within_sub hf (by decide : 0+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 0+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 8+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 8+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 16+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 16+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 24+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 24+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 32+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 32+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 40+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 40+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 48+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 48+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 56+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 56+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 64+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 64+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 72+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 72+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 80+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 80+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 88+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 88+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 96+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 96+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 104+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 104+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 112+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 112+8 ≤ 120) (List.mem_range.mp hj)

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  simp only [footprint,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]

private theorem stackZero (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) : stackUse e (footprint e m a) = 0 := by
  have allSp := (safety e m a he).sp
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
    (he : Entry m a) (r : Replay e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (footprint e m a)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (access he (safety e m a he) true q hq),
    fun q hq => Or.inl (access he (safety e m a he) false q hq), fun q hq _ _ => r.frame q hq,
    fun bad _ _ => (bad r.written.1).elim, fun _ => rfl, ?_, Nat.le_of_eq (stackZero e m a he), (safety e m a he).steps, rfl⟩
  intro c hc
  change c ∈ calls e (footprint e m a) at hc
  rw [(safety e m a he).silent] at hc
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

theorem publicTrace : contract.PublicTrace (machine) := by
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
  exact ⟨hd false,hd true,(safety e₁ m₁ a he₁).silent.trans (safety e₂ m₂ a he₂).silent.symm,
    rfl,congrArg List.length same⟩


def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace := Lantern.Reference.NodeStateCheckpoints.ControlTrace machine controlExecution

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

private def base : Addr := 0x8018f280
private def wArgs : Args := ⟨.minimal, 0x80190000, 0x80193f00, 0x1be8⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 136 then linkedByte .minimal (p.toNat - 0x8018f280)
  else 0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80194020 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80194020)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80194030 else if i = 2 then 0x80194020
    else if i = 10 then addr wArgs.state else if i = 11 then addr wArgs.out
    else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 136
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimal wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 136 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 136 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 136 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f280 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80194020 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f280, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 136, (wMemory) (base + addr i) = linkedByte .minimal i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 136 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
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
    · have h : 0x8018f280 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80194020 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x80194020 - 0 ≤ q.toNat ∧ q.toNat < 0x80194020 at hq
      omega
    · intro q hq h
      change 0x80193f00 ≤ q.toNat ∧ q.toNat < 0x80193f00 + 120 at hq
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 136 at h
      omega
    · intro q hq
      change 0x80194020 - 0 ≤ q.toNat ∧ q.toNat < 0x80194020 at hq
      omega
    · intro q hq
      change Within 0x80190000 0x1be8 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change 0x80193f00 ≤ q.toNat ∧ q.toNat < 0x80193f00 + 120 at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.NodeStateCheckpoints

namespace Lantern.RISCV64.NodeStateCheckpoints

abbrev machine := Lantern.Proofs.RISCV64.NodeStateCheckpoints.machine
abbrev stepBound := Lantern.Proofs.RISCV64.NodeStateCheckpoints.stepBound
abbrev controlExecution := Lantern.Proofs.RISCV64.NodeStateCheckpoints.controlExecution
export Lantern.Proofs.RISCV64.NodeStateCheckpoints (equal controlTrace publicTrace nonVacuity)

end Lantern.RISCV64.NodeStateCheckpoints
