import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.lantern_get_validator_from_deposit.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_get_validator_from_deposit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorFromDeposit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

set_option linter.unusedSimpArgs false

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ p, Mutable a p 8 ∧ x = ⟨true,addr p,8⟩) ∨
      (∃ p, Inside a p 8 ∧ x = ⟨false,addr p,8⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ p, Mutable a p 8 ∧ x = ⟨true,addr p,8⟩) ∨
      (∃ p, Inside a p 8 ∧ x = ⟨false,addr p,8⟩)) :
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

private theorem Safe.out {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) {p : Nat} (ok : Mutable a p 8) :
    Safe e a (writeLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inl ⟨p,ok,List.mem_singleton.mp hx⟩)

private theorem Safe.read {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) {p : Nat} (ok : Inside a p 8) :
    Safe e a (readLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr ⟨p,ok,List.mem_singleton.mp hx⟩)
private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have t168 := nil.skip 168
  have t164 := t168.skip 164
  have t160 := t164.out 160 (outInside a (i := 15) (by decide))
  have t156 := t160.out 156 (outInside a (i := 14) (by decide))
  have t152 := t156.out 152 (outInside a (i := 13) (by decide))
  have t148 := t152.out 148 (outInside a (i := 12) (by decide))
  have t144 := t148.skip 144
  have t140 := t144.out 140 (outInside a (i := 11) (by decide))
  have t136 := t140.out 136 (outInside a (i := 10) (by decide))
  have t132 := t136.out 132 (outInside a (i := 9) (by decide))
  have t128 := t132.read 128 (srcInside a (i := 9) (by decide))
  have t124 := t128.out 124 (outInside a (i := 8) (by decide))
  have t120 := t124.read 120 (srcInside a (i := 8) (by decide))
  have t116 := t120.out 116 (outInside a (i := 7) (by decide))
  have t112 := t116.read 112 (srcInside a (i := 7) (by decide))
  have t108 := t112.out 108 (outInside a (i := 6) (by decide))
  have t104 := t108.read 104 (srcInside a (i := 6) (by decide))
  have t100 := t104.out 100 (outInside a (i := 5) (by decide))
  have t96 := t100.read 96 (srcInside a (i := 5) (by decide))
  have t92 := t96.out 92 (outInside a (i := 4) (by decide))
  have t88 := t92.read 88 (srcInside a (i := 4) (by decide))
  have t84 := t88.out 84 (outInside a (i := 3) (by decide))
  have t80 := t84.read 80 (srcInside a (i := 3) (by decide))
  have t76 := t80.out 76 (outInside a (i := 2) (by decide))
  have t72 := t76.read 72 (srcInside a (i := 2) (by decide))
  have t68 := t72.out 68 (outInside a (i := 1) (by decide))
  have t64 := t68.read 64 (srcInside a (i := 1) (by decide))
  have t60 := t64.out 60 (outInside a (i := 0) (by decide))
  have t56 := t60.read 56 (srcInside a (i := 0) (by decide))
  have t52 := t56.skip 52
  have minSafe : Safe e a (minLog e m a) 32 := by
    unfold minLog
    split
    · exact (t52.skip 44).raise (by decide)
    · exact (t52.skip 48).skip 44
  have t36 : Safe e a (if tag m a = 2 then quiet e 36 :: quiet e 40 :: minLog e m a else minLog e m a) 34 := by
    split
    · exact (minSafe.skip 40).skip 36
    · exact minSafe.raise (by decide)
  have t32 := t36.skip 32
  have t28 := t32.skip 28
  have t24 := t28.skip 24
  have t20 := t24.skip 20
  have t16 := t20.read 16 (tagInside a)
  have t12 := t16.skip 12
  have t8 := t12.skip 8
  have t4 := t8.skip 4
  have t0 := t4.read 0 (amountInside a)
  exact t0

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact hd.atByte he (List.mem_range.mp hj)
  · exact hd.atByte he (List.mem_range.mp hj)

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have ht := sameTag he (fun q h => hm q h (fun x => x))
  have ha := sameAmount he (fun q h => hm q h (fun x => x))
  simp only [footprint,minLog,applyLog,copyLog,tailLog,units,limit,ht,ha,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1] <;> rfl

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
    (fun _ _ h => h.elim), fun _ => rfl, ?_, Nat.le_of_eq (stackZero e m a he), (safety e m a he).steps, rfl⟩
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
abbrev ControlTrace := Lantern.Reference.GetValidatorFromDeposit.ControlTrace machine controlExecution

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
private def wArgs : Args := ⟨.minimal,.fulu,0x80190000,0x80198000,0x80198100,0x80198908⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 172 then linkedByte true (p.toNat - 0x8018f280)
  else 0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80198a00 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80198a00)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80198a10 else if i = 2 then 0x80198a00
    else if i = 10 then addr wArgs.key else if i = 11 then addr wArgs.credentials
    else if i = 12 then addr wArgs.amount else if i = 13 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 172
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed true wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 172 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 172 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 172 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f280 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80198a00 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f280, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 172, (wMemory) (base + addr i) = linkedByte true i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 172 by omega]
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
        writePerm := ?_ }, by decide, by decide, by decide, by decide⟩
    · have h : 0x8018f280 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80198a00 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq h
      change 0x80198908 ≤ q.toNat ∧ q.toNat < 0x80198908 + 128 at hq
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 172 at h
      omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq
      change Within 0x80190000 48 q ∨ Within 0x80198000 32 q ∨ Within 0x80198100 8 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change 0x80198908 ≤ q.toNat ∧ q.toNat < 0x80198908 + 128 at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_get_validator_from_deposit

namespace Lantern.RISCV64.lantern_get_validator_from_deposit

abbrev machine := Lantern.Proofs.RISCV64.lantern_get_validator_from_deposit.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_get_validator_from_deposit.stepBound

theorem equal : Lantern.Reference.GetValidatorFromDeposit.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_get_validator_from_deposit.equal

theorem publicTrace : Lantern.Reference.GetValidatorFromDeposit.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_get_validator_from_deposit.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetValidatorFromDeposit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_get_validator_from_deposit.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_get_validator_from_deposit.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_get_validator_from_deposit.controlTrace

end Lantern.RISCV64.lantern_get_validator_from_deposit
