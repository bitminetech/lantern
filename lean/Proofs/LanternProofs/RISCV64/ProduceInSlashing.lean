import LanternProofs.RISCV64.ProduceInSlashing.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.ProduceInSlashing

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceInSlashing
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

set_option linter.unusedSimpArgs false



private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ x = ⟨false,addr a.index,8⟩ ∨
      ∃ d n, d+n ≤ extent a ∧ x = ⟨false,addr (a.record+d),n⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ x = ⟨false,addr a.index,8⟩ ∨
      ∃ d n, d+n ≤ extent a ∧ x = ⟨false,addr (a.record+d),n⟩) :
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


private theorem Safe.idx {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) :
    Safe e a (readLog e i a.index :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl (List.mem_singleton.mp hx)))

private theorem Safe.short {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+4 ≤ extent a) :
    Safe e a (shortLog e i (a.record+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,4,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.long {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ extent a) :
    Safe e a (readLog e i (a.record+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,8,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {i n : Nat}
    (h : Safe e a l i) (le : i ≤ n) : Safe e a l n :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩


private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 134).skip 132
  exact tail.add 128 [⟨true,addr a.out,8⟩] (by simp)

private theorem safeSearch (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (tail : List Event) (k : Nat) (ok : Safe e a tail k) (cap : 4 ≤ k)
    (d n : Nat) (fit : d+8*n ≤ total a) :
    Safe e a (walkLog e m a tail d n) (10*n+k+3) := by
  induction n generalizing d with
  | zero =>
    rw [walkLog,missLog]
    exact ((((safeFinish e a).skip 124).skip 60).skip 56).raise (by omega)
  | succ n ih =>
    rw [walkLog]
    have more := ih (d+8) (by omega)
    split
    · have safe := ((((((((ok.skip 84).skip 80).skip 76).short 72 (16+(d+4)) (by unfold extent;omega)).short 68 (16+d) (by unfold extent;omega)).skip 64).skip 60).skip 56)
      simp only [base,Nat.add_assoc] at safe ⊢
      exact safe.raise (by omega)
    · have safe := ((((((((((more.skip 92).skip 88).skip 84).skip 80).skip 76).short 72 (16+(d+4)) (by unfold extent;omega)).short 68 (16+d) (by unfold extent;omega)).skip 64).skip 60).skip 56)
      simp only [base,Nat.add_assoc] at safe ⊢
      exact safe.raise (by omega)

private theorem safeBegin (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (tail : List Event) (k : Nat) (ok : Safe e a tail k) (cap : 4 ≤ k)
    (start n : Nat) (fit : start+228+8*n ≤ total a) :
    Safe e a (beginLog e m a tail start n) (10*n+k+7) := by
  have more := safeSearch e m a tail k ok cap (start+228) n fit
  have safe := ((((more.skip 52).short 48 (16+start) (by unfold extent;omega)).skip 44).skip 40)
  simp only [beginLog,base,Nat.add_assoc] at safe ⊢
  exact safe.raise (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have hit : Safe e a (hitLog e a) 6 := ((((safeFinish e a).skip 120).skip 116).skip 96)
  have later := safeBegin e m a _ _ hit (by decide) (mid a) a.second (by unfold total;omega)
  have second : Safe e a (secondLog e m a) (10*a.second+18) :=
    (((((later.skip 112).skip 108).skip 104).skip 100).skip 96)
  have more := safeBegin e m a _ _ second (by omega) 8 a.first (by unfold total mid;omega)
  have limit : 464 ≤ total a := by unfold total mid;omega
  have safe := ((((((((((more.skip 36).skip 32).skip 28).short 24 20 (by unfold extent;omega)).short 20 16 (by unfold extent;omega)).skip 16).skip 12).skip 8).long 4 8 (by unfold extent;omega)).idx 0)
  simp only [footprint,base,Nat.add_assoc,Nat.reduceAdd] at safe ⊢
  exact safe.raise (by unfold stepBound;omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | rfl | ⟨d,n,hd,rfl⟩
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.indexFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))
  · have lt : j < n := List.mem_range.mp hj
    have fit : a.record + extent a ≤ 2^64 := he.recordFit
    apply Or.inr
    change Within a.record (extent a) (addr (a.record+d) + addr j)
    rw [← BitVec.ofNat_add]
    simp only [Within,addr,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have nd : needle m₁ a = needle m₂ a := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.index+j) = addr a.index + addr j from BitVec.ofNat_add ..]
    exact Or.inl (addr_within_sub he.indexFit (by decide : 0+8 ≤ 8) hj)
  have val (d : Nat) (fit : d+8 ≤ total a) : value m₁ a d = value m₂ a d := by
    unfold value base
    rw [Nat.add_assoc]
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.record+(16+d)+j) = addr (a.record+(16+d)) + addr j from BitVec.ofNat_add ..]
    have hd : 16+d+8 ≤ extent a := by unfold extent;omega
    exact Or.inr (addr_within_sub he.recordFit hd hj)
  have aux (l₁ l₂ : List Event) (same : l₁ = l₂) (d n : Nat) (fit : d+8*n ≤ total a) :
      walkLog e₁ m₁ a l₁ d n = walkLog e₂ m₂ a l₂ d n := by
    subst l₁
    induction n generalizing d with
    | zero => simp only [walkLog,missLog,quiet,shortLog,readLog,finishLog,pcAt,hp.1,hp.2.2.2.2.2.2.1,writeLog]
    | succ n ih =>
      have next := ih (d+8) (by omega)
      simp only [walkLog,nd,val d (by omega),next,quiet,shortLog,readLog,finishLog,pcAt,hp.1,hp.2.2.2.2.2.2.1,writeLog]
  have hit : hitLog e₁ a = hitLog e₂ a := by simp only [hitLog,quiet,shortLog,readLog,finishLog,pcAt,hp.1,hp.2.2.2.2.2.2.1,writeLog]
  have second : secondLog e₁ m₁ a = secondLog e₂ m₂ a := by
    have later := aux _ _ hit (mid a+228) a.second (by unfold total;omega)
    simp only [secondLog,beginLog,later,quiet,shortLog,readLog,finishLog,pcAt,hp.1,hp.2.2.2.2.2.2.1,writeLog]
  have first := aux _ _ second (8+228) a.first (by unfold total mid;omega)
  simp only [footprint,beginLog,first,quiet,shortLog,readLog,finishLog,pcAt,hp.1,hp.2.2.2.2.2.2.1,writeLog]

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
abbrev ControlTrace := Lantern.Reference.ProduceInSlashing.ControlTrace machine controlExecution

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
private def wArgs : Args := ⟨0x80190000, 0x80192000, 0x80194008, 0, 0⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 136 then linkedByte (p.toNat - 0x8018f280)
  else if p.toNat = 0x80192008 then 208 else
  if p.toNat = 0x80192009 then 1 else
  if p.toNat = 0x80192010 then 8 else
  if p.toNat = 0x80192014 then 236 else
  if p.toNat = 0x80192018 then 228 else
  if p.toNat = 0x801920fc then 228 else
  0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80194020 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80194020)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80194030 else if i = 2 then 0x80194020
    else if i = 10 then addr wArgs.index else if i = 11 then addr wArgs.record
    else if i = 12 then addr wArgs.out else 0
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
  placed := Placed wPerm base (wMemory)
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
  have hcode : ∀ i < 136, (wMemory) (base + addr i) = linkedByte i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 136 by omega]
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
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 136 at h
      omega
    · intro q hq
      change 0x80194020 - 0 ≤ q.toNat ∧ q.toNat < 0x80194020 at hq
      omega
    · intro q hq
      change Within 0x80190000 8 q ∨ Within 0x80192000 480 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change 0x80194008 ≤ q.toNat ∧ q.toNat < 0x80194008 + 8 at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.ProduceInSlashing

namespace Lantern.RISCV64.ProduceInSlashing

abbrev machine := Lantern.Proofs.RISCV64.ProduceInSlashing.machine
abbrev stepBound := Lantern.Proofs.RISCV64.ProduceInSlashing.stepBound
abbrev controlExecution := Lantern.Proofs.RISCV64.ProduceInSlashing.controlExecution
export Lantern.Proofs.RISCV64.ProduceInSlashing (equal controlTrace publicTrace nonVacuity)

end Lantern.RISCV64.ProduceInSlashing
