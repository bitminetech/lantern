import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.NodeEnrPair.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeEnrPair

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeEnrPair
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

set_option linter.unusedSimpArgs false



variable {e : Env} {a : Args}

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ ∃ p n, Covers a p n ∧ x = ⟨false,addr p,n⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ ∃ p n, Covers a p n ∧ x = ⟨false,addr p,n⟩) :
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



private theorem Safe.read {l : List Event} {fuel : Nat} (h : Safe e a l fuel) (i : Nat)
    {p n : Nat} (cov : Covers a p n) :
    Safe e a (⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,n⟩],none⟩ :: l) (fuel+1) :=
  h.add i _ fun _ hx => Or.inr ⟨p,n,cov,List.mem_singleton.mp hx⟩

private theorem Safe.raise {l : List Event} {fuel bound : Nat} (h : Safe e a l fuel)
    (le : fuel ≤ bound) : Safe e a l bound :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a 108) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 116).skip 112
  exact tail.add 108 [⟨true,addr a.out,8⟩] (by simp)


private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have miss : Safe e a (failLog e a) 4 := (safeFinish e a).skip 104
  have sel (i : Nat) (hi : i < a.count) : Safe e a (selected e m a i) 8 := by
    have endp : Safe e a (if kind m a i = 1 then readLog e 84 (row a i+8) :: quiet e 88 :: finishLog e a 108 else failLog e a) 5 := by
      split
      · exact ((safeFinish e a).skip 88).read 84 (rowRead he hi (by omega) (by omega))
      · exact miss.raise (by decide)
    exact ((endp.skip 80).skip 76).read 72 (rowRead he hi (by omega) (by omega))
  have check (i : Nat) (hi : i < a.count) (len : keyLen m a i = a.len)
      {l : List Event} {fuel : Nat} (next : Safe e a l fuel) (j : Nat) (hj : j ≤ a.len) :
      Safe e a (checkLog e m a i l j) (fuel+9+9*j) := by
    induction j with
    | zero => exact ((sel i hi).skip 40).raise (by omega)
    | succ j ih =>
      have endp : Safe e a (if hit m a i j then quiet e 68 :: checkLog e m a i l j else l)
          (fuel+9+9*j+1) := by
        split
        · exact (ih (by omega)).skip 68
        · exact next.raise (by omega)
      have x := ((endp.skip 64).read 60 (queryRead he (by omega : j < a.len))).skip 56
      have y := x.read 52 (keyRead he hi (by omega : j < keyLen m a i))
      exact (((y.skip 48).skip 44).skip 40).raise (by omega)
  have aux (i n : Nat) (fit : i+n = a.count) :
      Safe e a (scan e m a i n) (128*n+5) := by
    induction n generalizing i with
    | zero => exact miss.skip 16
    | succ n ih =>
      have hi : i < a.count := by omega
      have tail : Safe e a (advance e (scan e m a (i+1) n)) (128*n+5+3) :=
        (((ih (i+1) (by omega)).skip 100).skip 96).skip 92
      have front {l : List Event} {fuel : Nat} (r : Safe e a l fuel) :=
        ((r.skip 24).read 20 (rowRead (n := 4) (p := row a i+4) he hi (by omega) (by omega))).skip 16
      rw [scan]
      split
      · rename_i len
        have x := ((check i hi len tail a.len (by omega)).skip 36).skip 32
        have y := x.read 28 (rowRead (n := 4) (p := row a i) he hi (by omega) (by omega))
        exact (front y).raise (by have := he.shortKey;omega)
      · exact (front tail).raise (by omega)
  have x := ((aux 0 a.count (by omega)).skip 12).read 8 (lengthRead he)
  exact ((x.skip 4).read 0 (pairsRead he)).raise (by unfold stepBound;omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | ⟨p,n,hp,rfl⟩
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · exact hp j (List.mem_range.mp hj)

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by


  have aux (i n : Nat) (fit : i+n = a.count) :
      scan e₁ m₁ a i n = scan e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scan,failLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih =>
      have tail := ih (i+1) (by omega)
      have h := publicRow he (fun p read => hm p read (by simp [contract,spec])) (by omega : i < a.count)
      have check (len : keyLen m₁ a i = a.len) (j : Nat) (hj : j ≤ a.len) :
          checkLog e₁ m₁ a i (advance e₁ (scan e₁ m₁ a (i+1) n)) j =
          checkLog e₂ m₂ a i (advance e₂ (scan e₂ m₂ a (i+1) n)) j := by
        induction j with
        | zero =>
          simp only [checkLog,selected,h.kindEq,failLog,shortLog,quiet,readLog,finishLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
        | succ j step =>
          rw [checkLog,checkLog,step (by omega)]
          simp only [advance,tail,h.cmp j (by omega) len,h.ptr,quiet,byteLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
      rw [scan,scan,← h.len]
      by_cases len : keyLen m₁ a i = a.len
      · rw [ite_eq_left len,ite_eq_left len,check len a.len (by omega)]
        simp only [quiet,shortLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
      · rw [ite_eq_right len,ite_eq_right len]
        simp only [advance,tail,quiet,shortLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  simp only [footprint,aux 0 a.count (by omega),readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]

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
abbrev ControlTrace := Lantern.Reference.NodeEnrPair.ControlTrace machine controlExecution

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
private def wArgs : Args := ⟨.mainnet, 0x8018f340, 0x80190400, 0x80190440, 0x80190500, 0, 0, 0⟩
private def wMemory : Memory := fun p =>
  if 0x8018f2b0 ≤ p.toNat ∧ p.toNat < 0x8018f2b0 + 120 then linkedByte (p.toNat - 0x8018f2b0)
  else 0
private def wAddresses : List Nat := List.range' 0x8018f2b0 (0x80190580 - 0x8018f2b0)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f2b0 ≤ p.toNat ∧ p.toNat + n ≤ 0x80190580)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80190590 else if i = 2 then 0x80190580
    else if i = 10 then addr wArgs.enr else if i = 11 then addr wArgs.bytes
    else if i = 12 then addr wArgs.query else if i = 13 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 120
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 120 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 120 q) : wPerm q 1 = true := by
  change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 120 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f2b0 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80190580 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f2b0, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 120, (wMemory) (base + addr i) = linkedByte i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f2b0 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f2b0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f2b0 + i < 0x8018f2b0 + 120 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    all_goals first | (intro i hi; change i < 0 at hi; omega) | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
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
        writePerm := ?_ }, by decide, by decide, by decide, by decide⟩
    · have h : 0x8018f2b0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80190580 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x80190580 - 0 ≤ q.toNat ∧ q.toNat < 0x80190580 at hq
      omega
    · intro q hq h
      change 0x80190500 ≤ q.toNat ∧ q.toNat < 0x80190500 + 8 at hq
      change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 120 at h
      omega
    · intro q hq
      change 0x80190580 - 0 ≤ q.toNat ∧ q.toNat < 0x80190580 at hq
      omega
    · intro q hq
      change (0x8018f340 ≤ q.toNat ∧ q.toNat < 0x8018f340 + 3208) ∨
        (0x80190400 ≤ q.toNat ∧ q.toNat < 0x80190400 + 0) ∨ (0x80190440 ≤ q.toNat ∧ q.toNat < 0x80190440 + 16) at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change 0x80190500 ≤ q.toNat ∧ q.toNat < 0x80190500 + 8 at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.NodeEnrPair

namespace Lantern.RISCV64.NodeEnrPair

abbrev machine := Lantern.Proofs.RISCV64.NodeEnrPair.machine
abbrev stepBound := Lantern.Proofs.RISCV64.NodeEnrPair.stepBound
abbrev controlExecution := Lantern.Proofs.RISCV64.NodeEnrPair.controlExecution

export Lantern.Proofs.RISCV64.NodeEnrPair (equal controlTrace publicTrace nonVacuity)

end Lantern.RISCV64.NodeEnrPair
