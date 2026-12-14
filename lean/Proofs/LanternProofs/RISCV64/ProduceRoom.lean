import LanternProofs.RISCV64.ProduceRoom.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.ProduceRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

set_option linter.unusedSimpArgs false


attribute [local irreducible] footprint

private structure Safe (e : Env) (a : Args) (l : List Event) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  reads : l.flatMap Event.accesses = [⟨false,addr a.span,8⟩,⟨false,addr (a.span+8),8⟩,⟨false,addr a.cap,8⟩]
  steps : l.length ≤ 9

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    Safe e a (footprint e m a) := by
  unfold footprint
  cases path m a <;> refine ⟨?_,rfl,rfl,by simp [events,suffix]⟩ <;> intro ev hv <;>
    simp only [events,suffix,List.mem_cons,List.not_mem_nil,or_false] at hv <;>
    repeat' first | rfl | rcases hv with rfl | hv

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint e m a)) :
    w = false ∧ spec.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [(safety e m a).reads] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  · exact ⟨(beq_iff_eq.mp hw).symm,Or.inr (addr_within_sub he.spanFits (by decide : 0+8 ≤ 16) (List.mem_range.mp hj))⟩
  · exact ⟨(beq_iff_eq.mp hw).symm,Or.inr (addr_within_sub he.spanFits (by decide : 8+8 ≤ 16) (List.mem_range.mp hj))⟩
  · exact ⟨(beq_iff_eq.mp hw).symm,Or.inl (addr_within_sub he.capFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))⟩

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
  have safe := safety e m a
  refine ⟨r.written, ?_,fun q hq => Or.inl (access (e := e) he false q hq).2, fun q hq _ _ => r.frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, safe.steps, rfl⟩
  · intro q hq
    exact Bool.noConfusion (access (e := e) he true q hq).1
  · intro c hc
    change c ∈ calls e (footprint e m a) at hc
    rw [safe.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackZero e m a)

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

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  obtain ⟨hb,_,_,_,_,_,hs,_⟩ := hp
  unfold footprint
  rw [samePath he hm]
  cases path m₂ a <;> simp only [events,suffix,rd,quiet,pcAt,hb,hs]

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
  exact ⟨hd false,hd true,(safety e₁ m₁ a).silent.trans (safety e₂ m₂ a).silent.symm,rfl,
    congrArg List.length same⟩

def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace := Lantern.Reference.ProduceRoom.ControlTrace machine controlExecution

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
private def wArgs : Args := ⟨.mainnet, 0x8018f340, 0x8018f360⟩
private def wMemory : Memory := fun p =>
  if 0x8018f2b0 ≤ p.toNat ∧ p.toNat < 0x8018f2b0 + 32 then linkedByte (p.toNat - 0x8018f2b0)
  else if p.toNat = 0x8018f340 then 88 else 0
private def wAddresses : List Nat := List.range' 0x8018f2b0 (0x8018f380 - 0x8018f2b0)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f2b0 ≤ p.toNat ∧ p.toNat + n ≤ 0x8018f380)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x8018f390 else if i = 2 then 0x8018f380
    else if i = 10 then addr wArgs.cap else if i = 11 then addr wArgs.span else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 32
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 32 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 32 q) : wPerm q 1 = true := by
  change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 32 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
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
  have hcode : ∀ i < 32, (wMemory) (base + addr i) = linkedByte i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f2b0 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f2b0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f2b0 + i < 0x8018f2b0 + 32 by omega]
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
    · exact fun _ h => h.elim
    · intro q hq
      change 0x8018f380 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f380 at hq
      omega
    · intro q hq
      change Within 0x8018f340 8 q ∨ Within 0x8018f360 16 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · exact fun _ h => h.elim

end Lantern.Proofs.RISCV64.ProduceRoom

namespace Lantern.RISCV64.ProduceRoom

abbrev machine := Lantern.Proofs.RISCV64.ProduceRoom.machine
abbrev stepBound := Lantern.Proofs.RISCV64.ProduceRoom.stepBound
abbrev controlExecution := Lantern.Proofs.RISCV64.ProduceRoom.controlExecution
export Lantern.Proofs.RISCV64.ProduceRoom (equal controlTrace publicTrace nonVacuity)

end Lantern.RISCV64.ProduceRoom
