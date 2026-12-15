import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.NextForkEpoch.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.NextForkEpoch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NextForkEpoch
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

set_option linter.unusedSimpArgs false



private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.epoch+d),8⟩) ∨
      ∃ d, d+8 ≤ 1928 ∧ x = ⟨false,addr (a.config+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.epoch+d),8⟩) ∨
      ∃ d, d+8 ≤ 1928 ∧ x = ⟨false,addr (a.config+d),8⟩) :
    Safe e a (⟨pcAt e i,e.cpu.reg 2,xs,none⟩ :: l) (fuel+1) := by
  refine ⟨?_,?_,?_,Nat.succ_le_succ h.steps⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h.sp x hx
  · exact h.silent
  · intro x hx
    rw [List.flatMap_cons,List.mem_append] at hx
    exact hx.elim (ok x) (h.accesses x)

private theorem Safe.skip {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) : Safe e a (quiet e i :: l) (fuel+1) :=
  h.add i [] (by simp)


private theorem Safe.cfg {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 1928) :
    Safe e a (readLog e i (a.config+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.ep {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 8) :
    Safe e a (readLog e i (a.epoch+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 102).skip 100
  exact tail.add 96 [⟨true,addr a.out,8⟩] (by simp)


private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (floor d n b fuel : Nat)
    (tail : List Event) (h : Safe e a tail fuel) (fit : d+16*n ≤ 1928) :
    Safe e a (walkLog e m a floor tail d n b) (9*n+1+fuel) := by
  induction n generalizing d b with
  | zero => rw [walkLog]; exact (h.skip 36).raise (by omega)
  | succ n ih =>
    rw [walkLog,walkLogBody]
    have rest := ih (d+16) (improve (epoch m a) floor (value m a d) b) (by omega)
    split
    · exact ((((((rest.skip 68).skip 64).skip 60).skip 44).cfg 40 d (by omega)).skip 36).raise (by omega)
    split
    · split
      · exact (((((((((rest.skip 68).skip 64).skip 60).skip 56).skip 52).skip 48).skip 44).cfg 40 d (by omega)).skip 36).raise (by omega)
      · exact ((((((((rest.skip 68).skip 64).skip 60).skip 52).skip 48).skip 44).cfg 40 d (by omega)).skip 36).raise (by omega)
    · exact (((((((rest.skip 68).skip 64).skip 60).skip 48).skip 44).cfg 40 d (by omega)).skip 36).raise (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have ok := safeFinish e a
  have f := forkBound a.fork
  have hc := countBound m a
  let v := scan m a (fulu m a) 408 (count m a) future
  have later : Safe e a (walkLogResume e m a v) (9*a.fork.number+11) := by
    unfold walkLogResume
    split
    · exact (ok.skip 72).raise (by omega)
    · have after := safe e m a 0 16 a.fork.number v 4 (walkLogEnd e a) (ok.skip 72) (by omega)
      exact ((((((after.skip 92).skip 88).skip 84).skip 80).skip 76).skip 72).raise (by omega)
  have prefixRun := safe e m a (fulu m a) 408 (count m a) future _ _ later (by omega)
  unfold footprint stepBound
  split
  · exact ((((((((prefixRun.skip 32).skip 24).skip 20).cfg 16 400 (by omega)).cfg 12 96 (by omega)).skip 8).skip 4).ep 0 0 (by decide)).raise (by omega)
  · exact (((((((((prefixRun.skip 32).skip 28).skip 24).skip 20).cfg 16 400 (by omega)).cfg 12 96 (by omega)).skip 8).skip 4).ep 0 0 (by decide)).raise (by omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.epochFit hd (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub he.configFit hd (List.mem_range.mp hj))

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have hepoch (d : Nat) (hd : d+8 ≤ 8) :
      u64At m₁ (a.epoch+d) = u64At m₂ (a.epoch+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.epoch+d+j) = addr (a.epoch+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (addr_within_sub he.epochFit hd hj)
  have hc (d : Nat) (hd : d+8 ≤ 1928) :
      u64At m₁ (a.config+d) = u64At m₂ (a.config+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.config+d+j) = addr (a.config+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (addr_within_sub he.configFit hd hj)
  have epEq : epoch m₁ a = epoch m₂ a := hepoch 0 (by decide)
  have fuluEq : fulu m₁ a = fulu m₂ a := hc 96 (by decide)
  have rawEq := hc 400 (by decide)
  have countEq : count m₁ a = count m₂ a := by unfold count;rw [rawEq]
  have valEq (d : Nat) (h : d+8 ≤ 1928) : value m₁ a d = value m₂ a d := hc d h
  have sc (floor d n b : Nat) (fit : d+16*n ≤ 1928) :
      scan m₁ a floor d n b = scan m₂ a floor d n b := by
    induction n generalizing d b with
    | zero => rfl
    | succ n ih =>
      rw [scan,scan,epEq,valEq d (by omega),ih _ _ (by omega)]
  have f := forkBound a.fork
  have cap := countBound m₂ a
  have aux (floor d n b : Nat) (l : List Event) (fit : d+16*n ≤ 1928) :
      walkLog e₁ m₁ a floor l d n b = walkLog e₂ m₂ a floor l d n b := by
    induction n generalizing d b with
    | zero => simp only [walkLog,readLog,quiet,finishLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih =>
      have agree (b : Nat) := ih (d+16) b (by omega)
      rw [walkLog,walkLog]
      simp only [walkLogBody,epEq,valEq d (by omega),agree,readLog,quiet,finishLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have later (b : Nat) : walkLogResume e₁ m₁ a b = walkLogResume e₂ m₂ a b := by
    have second (l : List Event) := aux 0 16 a.fork.number b l (by omega)
    simp only [walkLogResume,second,walkLogEnd,readLog,quiet,finishLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have first (l : List Event) := aux (fulu m₂ a) 408 (count m₂ a) future l (by omega)
  have eqScan := sc (fulu m₂ a) 408 (count m₂ a) future (by omega)
  simp only [footprint,fuluEq,countEq,rawEq,eqScan,later,first,readLog,quiet,finishLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]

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
    fun _ _ h => h.elim, fun _ => rfl, ?_, Nat.le_of_eq (stackZero e m a he), (safety e m a he).steps, rfl⟩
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
abbrev ControlTrace := Lantern.Reference.NextForkEpoch.ControlTrace machine controlExecution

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
private def wArgs : Args := ⟨.mainnet, .gloas, 0x80190000, 0x80192000, 0x80194008⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 104 then linkedByte .gloas (p.toNat - 0x8018f280)
  else 0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80194020 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80194020)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80194030 else if i = 2 then 0x80194020
    else if i = 10 then addr wArgs.epoch else if i = 11 then addr wArgs.config
    else if i = 12 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 104
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .gloas wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 104 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 104 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 104 at hq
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
  have hcode : ∀ i < 104, (wMemory) (base + addr i) = linkedByte .gloas i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 104 by omega]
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
        writePerm := ?_ }, by decide, by decide, by decide⟩
    · have h : 0x8018f280 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80194020 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x80194020 - 0 ≤ q.toNat ∧ q.toNat < 0x80194020 at hq
      omega
    · intro q hq h
      change 0x80194008 ≤ q.toNat ∧ q.toNat < 0x80194008 + 8 at hq
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 104 at h
      omega
    · intro q hq
      change 0x80194020 - 0 ≤ q.toNat ∧ q.toNat < 0x80194020 at hq
      omega
    · intro q hq
      change Within 0x80190000 8 q ∨ Within 0x80192000 1928 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change 0x80194008 ≤ q.toNat ∧ q.toNat < 0x80194008 + 8 at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.NextForkEpoch

namespace Lantern.RISCV64.NextForkEpoch

abbrev machine := Lantern.Proofs.RISCV64.NextForkEpoch.machine
abbrev stepBound := Lantern.Proofs.RISCV64.NextForkEpoch.stepBound
abbrev controlExecution := Lantern.Proofs.RISCV64.NextForkEpoch.controlExecution
export Lantern.Proofs.RISCV64.NextForkEpoch (equal controlTrace publicTrace nonVacuity)

end Lantern.RISCV64.NextForkEpoch
