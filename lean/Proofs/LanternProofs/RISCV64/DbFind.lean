import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.DbFind.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.DbFind

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.DbFind
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

set_option linter.unusedSimpArgs false



structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      ∃ d, d+8 ≤ 32 ∧ x = ⟨false,addr (a.query+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      ∃ d, d+8 ≤ 32 ∧ x = ⟨false,addr (a.query+d),8⟩) :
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


private theorem Safe.query {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 32) :
    Safe e a (readLog e i (a.query+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.row {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.extent) :
    Safe e a (readLog e i (a.table+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 142).skip 140
  exact tail.add 136 [⟨true,addr a.out,8⟩] (by simp)


private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (n i : Nat) (fit : 0 < n → i < a.count) : Safe e a (scan e m a i n) (25*n+4) := by
  have miss := (safeFinish e a).skip 132
  induction n generalizing i with
  | zero => rw [scan]; exact miss
  | succ n ih =>
    have lt := fit (by omega)
    have next := ih ((i+1)%a.count) (fun _ => Nat.mod_lt _ (by omega))
    rw [scan]
    unfold bucket
    rw [Nat.add_assoc a.table]
    by_cases nz : stored m a i = 0
    · rw [ite_eq_left nz]
      exact ((((miss.skip 44).row 40 _ (fitBucket he lt)).skip 36).skip 32).raise (by omega)
    rw [ite_eq_right nz]
    have fit := fitRow he lt nz
    have tail : Safe e a (scanAdvance e a n (scan e m a ((i+1)%a.count) n)) (25*n+9) := by
      unfold scanAdvance
      split
      · exact ((miss.skip 116).skip 112).raise (by omega)
      · exact (((((next.skip 128).skip 124).skip 120).skip 116).skip 112)
    have ok3 : Safe e a (scanTest3 e m a i
        (scanAdvance e a n (scan e m a ((i+1)%a.count) n))) (25*n+12) := by
      unfold scanTest3
      rw [show rowBase m a i+24 = a.table + (a.slots+ index m a i*104+24) by simp only [rowBase,slot,Nat.add_assoc]]
      split
      · exact ((((safeFinish e a).skip 108).query 104 24 (by decide)).row 100 (a.slots+ index m a i*104+24) (by omega)).raise (by omega)
      · exact (((tail.skip 108).query 104 24 (by decide)).row 100 (a.slots+ index m a i*104+24) (by omega)).raise (by omega)
    have ok2 : Safe e a (scanTest2 e m a i
        (scanAdvance e a n (scan e m a ((i+1)%a.count) n))) (25*n+15) := by
      unfold scanTest2
      rw [show rowBase m a i+16 = a.table + (a.slots+ index m a i*104+16) by simp only [rowBase,slot,Nat.add_assoc]]
      split
      · exact (((ok3.skip 96).query 92 16 (by decide)).row 88 (a.slots+ index m a i*104+16) (by omega)).raise (by omega)
      · exact (((tail.skip 96).query 92 16 (by decide)).row 88 (a.slots+ index m a i*104+16) (by omega)).raise (by omega)
    have ok1 : Safe e a (scanTest1 e m a i
        (scanAdvance e a n (scan e m a ((i+1)%a.count) n))) (25*n+18) := by
      unfold scanTest1
      rw [show rowBase m a i+8 = a.table + (a.slots+ index m a i*104+8) by simp only [rowBase,slot,Nat.add_assoc]]
      split
      · exact (((ok2.skip 84).query 80 8 (by decide)).row 76 (a.slots+ index m a i*104+8) (by omega)).raise (by omega)
      · exact (((tail.skip 84).query 80 8 (by decide)).row 76 (a.slots+ index m a i*104+8) (by omega)).raise (by omega)
    have ok0 : Safe e a (scanTest0 e m a i
        (scanAdvance e a n (scan e m a ((i+1)%a.count) n))) (25*n+25) := by
      unfold scanTest0
      rw [show rowBase m a i+0 = a.table + (a.slots+ index m a i*104+0) by simp only [rowBase,slot,Nat.add_assoc]]
      split
      · exact (((((((ok1.skip 72).query 68 0 (by decide)).row 64 (a.slots+ index m a i*104+0) (by omega)).skip 60).skip 56).skip 52).skip 48).raise (by omega)
      · exact (((((((tail.skip 72).query 68 0 (by decide)).row 64 (a.slots+ index m a i*104+0) (by omega)).skip 60).skip 56).skip 52).skip 48).raise (by omega)
    exact ((((ok0.skip 44).row 40 _ (fitBucket he lt)).skip 36).skip 32).raise (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have := he.headerFit
  have h := safe e m a he a.count (start m a) (fun lt => Nat.mod_lt _ lt)
  exact (((((((h.skip 28).query 24 0 (by decide)).skip 20).row 16 24 (by omega)).skip 12).row 8 48 (by omega)).skip 4).row 0 40 (by omega)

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
  · exact Or.inl (addr_within_sub he.tableFit hd (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub he.queryFit hd (List.mem_range.mp hj))

theorem sameLogAt {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (baseEq : e₁.base = e₂.base) (spEq : e₁.cpu.reg 2 = e₂.cpu.reg 2)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have hq (d : Nat) (hd : d+8 ≤ 32) :
      u64At m₁ (a.query+d) = u64At m₂ (a.query+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.query+d+j) = addr (a.query+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (addr_within_sub he.queryFit hd hj)
  have hd (d : Nat) (hd : d+8 ≤ a.extent) :
      u64At m₁ (a.table+d) = u64At m₂ (a.table+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.table+d+j) = addr (a.table+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (addr_within_sub he.tableFit hd hj)
  have startEq : start m₁ a = start m₂ a := by
    unfold start
    have eq := hq 0 (by decide)
    rw [Nat.add_zero] at eq
    rw [eq]
  have aux (n i : Nat) (lt : i < a.count) :
      scan e₁ m₁ a i n = scan e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scan,readLog,quiet,finishLog,writeLog,pcAt,baseEq,spEq]
    | succ n ih =>
      have same := ih ((i+1)%a.count) (Nat.mod_lt _ he.positive)
      have hb : stored m₁ a i = stored m₂ a i := by
        unfold stored bucket
        rw [Nat.add_assoc]
        exact hd _ (fitBucket he lt)
      rw [scan,scan,← hb]
      by_cases nz : stored m₁ a i = 0
      · simp only [ite_eq_left nz,readLog,quiet,finishLog,writeLog,pcAt,baseEq,spEq]
      have hr : rowBase m₂ a i = rowBase m₁ a i := by rw [rowBase,rowBase,index,index,hb]
      have ht (j : Nat) (hj : j+8 ≤ 32) :
          u64At m₁ (rowBase m₁ a i+j) = u64At m₂ (rowBase m₁ a i+j) := by
        have := fitRow he lt nz
        unfold rowBase slot
        simp only [Nat.add_assoc]
        exact hd _ (by omega)
      simp only [ite_eq_right nz,scanTest0,scanTest1,scanTest2,scanTest3,scanAdvance,readLog,quiet,finishLog,writeLog,pcAt,baseEq,spEq,same,hr,
        hq 0 (by decide),hq 8 (by decide),hq 16 (by decide),hq 24 (by decide),
        ht 0 (by decide),ht 8 (by decide),ht 16 (by decide),ht 24 (by decide)]
  have all := aux a.count (start m₁ a) (Nat.mod_lt _ he.positive)
  rw [startEq] at all
  simp only [footprint,startEq,all,readLog,quiet,finishLog,writeLog,pcAt,baseEq,spEq]

theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a :=
  sameLogAt he hp.1 hp.2.2.2.2.2.2.1 hm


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
abbrev ControlTrace := Lantern.Reference.DbFind.ControlTrace machine controlExecution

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
private def wArgs : Args := ⟨.mainnet, 0x8018f340, 0x8018f400, 0x8018f500, 1, 72, 64, 0, 64⟩
private def wMemory : Memory := fun p =>
  if 0x8018f2b0 ≤ p.toNat ∧ p.toNat < 0x8018f2b0 + 144 then linkedByte (p.toNat - 0x8018f2b0)
  else if p = 0x8018f358 ∨ p = 0x8018f368 then 64 else if p = 0x8018f370 then 1 else 0
private def wAddresses : List Nat := List.range' 0x8018f2b0 (0x8018f580 - 0x8018f2b0)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f2b0 ≤ p.toNat ∧ p.toNat + n ≤ 0x8018f580)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x8018f590 else if i = 2 then 0x8018f580
    else if i = 10 then addr wArgs.table else if i = 11 then addr wArgs.query
    else if i = 12 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 144
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 144 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 144 q) : wPerm q 1 = true := by
  change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 144 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f2b0 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f2b0, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 144, (wMemory) (base + addr i) = linkedByte i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f2b0 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f2b0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f2b0 + i < 0x8018f2b0 + 144 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel) | exact ⟨0,rfl⟩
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
    · have h : 0x8018f2b0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x8018f580 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f580 at hq
      omega
    · intro q hq h
      change 0x8018f500 ≤ q.toNat ∧ q.toNat < 0x8018f500 + 8 at hq
      change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 144 at h
      omega
    · intro q hq
      change 0x8018f580 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f580 at hq
      omega
    · intro q hq
      change (0x8018f340 ≤ q.toNat ∧ q.toNat < 0x8018f340 + 72) ∨
        (0x8018f400 ≤ q.toNat ∧ q.toNat < 0x8018f400 + 32) at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change 0x8018f500 ≤ q.toNat ∧ q.toNat < 0x8018f500 + 8 at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.DbFind

namespace Lantern.RISCV64.DbFind

abbrev machine := Lantern.Proofs.RISCV64.DbFind.machine
abbrev stepBound := Lantern.Proofs.RISCV64.DbFind.stepBound
abbrev controlExecution := Lantern.Proofs.RISCV64.DbFind.controlExecution

export Lantern.Proofs.RISCV64.DbFind (equal controlTrace publicTrace nonVacuity)

end Lantern.RISCV64.DbFind
