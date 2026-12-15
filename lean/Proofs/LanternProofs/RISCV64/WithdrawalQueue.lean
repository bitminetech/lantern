import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.WithdrawalQueue.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.WithdrawalQueue

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WithdrawalQueue
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

set_option linter.unusedSimpArgs false



private def Allowed (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,addr a.request,8⟩ ∨ x = ⟨false,addr (header a),8⟩ ∨
  x = ⟨false,addr (lengthAt a),8⟩ ∨ x = ⟨true,addr (lengthAt a),8⟩ ∨
  (∃ d, d+8 ≤ span a ∧ x = ⟨true,addr (dst a+d),8⟩) ∨
  (∃ d, a.processed < a.count ∧ d+8 ≤ span a ∧ x = ⟨false,addr (src a+d),8⟩)

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    Allowed a x
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, Allowed a x) :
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

private theorem Safe.extendFuel {e : Env} {a : Args} {l : List Event} {fuel b : Nat}
    (h : Safe e a l fuel) (le : fuel ≤ b) : Safe e a l b :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

private theorem Safe.word {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : a.processed < a.count) (le : d+8 ≤ span a) :
    Safe e a (readLog e i (src a+d) :: writeLog e (i+4) (dst a+d) :: l) (fuel+2) := by
  have w : Safe e a (writeLog e (i+4) (dst a+d) :: l) (fuel+1) :=
    h.add _ _ (fun _ hx => .inr (.inr (.inr (.inr (.inl ⟨d,le,List.mem_singleton.mp hx⟩)))))
  exact w.add _ _ (fun _ hx => .inr (.inr (.inr (.inr (.inr ⟨d,ok,le,List.mem_singleton.mp hx⟩)))))

private theorem loopSafe (e : Env) (a : Args) (ok : a.processed < a.count)
    (n left : Nat) (le : n+width a*left = span a) :
    Safe e a (loopLog e a n left) (2+14*left) := by
  induction left generalizing n with
  | zero =>
    rw [loopLog]
    exact ⟨by simp [quiet],rfl,by simp [quiet],by simp⟩
  | succ j ih =>
    rw [Nat.mul_succ] at le
    have tail := ih (n+width a) (by omega)
    let k := bodyEnd a.version
    have t := (((tail.skip (k+12)).skip (k+8)).skip (k+4)).skip k
    rw [loopLog,rowLog]
    split
    next hb =>
      have size : width a = 40 := by simp [width,stride,hb]
      exact (((((t.word 88 (n+32) ok (by omega)).word 80 (n+24) ok (by omega)).word 72
        (n+16) ok (by omega)).word 64 (n+8) ok (by omega)).word 56 (n+0) ok
        (by omega)).extendFuel (b := 2+14*(j+1)) (by omega)
    next hb =>
      have size : width a = 24 := by simp [width,stride,hb]
      exact (((t.word 72 (n+16) ok (by omega)).word 64 (n+8) ok (by omega)).word 56
        (n+0) ok (by omega)).extendFuel (b := 2+14*(j+1)) (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have short : Safe e a (shortLog e a) 2 :=
    ⟨by simp [shortLog,quiet],rfl,by simp [shortLog,quiet],by simp [shortLog]⟩
  have br : Safe e a (branchLog e a) (9+14*remaining a) := by
    rw [branchLog]
    split
    next =>
      exact (short.add _ _ (fun _ hx => .inr (.inr (.inr (.inl
        (List.mem_singleton.mp hx)))))).extendFuel (by omega)
    next more =>
      have tail := loopSafe e a (by omega) 0 (remaining a) (by rw [Nat.zero_add];rfl)
      have t := (((tail.skip 52).skip 48).skip 44).skip 40
      have u := t.add 36 [⟨false,addr (header a),8⟩] (fun _ hx => .inr (.inl (List.mem_singleton.mp hx)))
      have v := u.add 32 [⟨true,addr (lengthAt a),8⟩] (fun _ hx =>
        .inr (.inr (.inr (.inl (List.mem_singleton.mp hx)))))
      exact (v.skip 28).extendFuel (by omega)
  rw [footprint]
  unfold stepBound
  split
  next =>
    exact ((short.skip 4).add 0 _ (fun _ hx => .inl (List.mem_singleton.mp hx))).extendFuel (by omega)
  next =>
    have t := (br.skip 24).add 20 [⟨false,addr (lengthAt a),8⟩]
      (fun _ hx => .inr (.inr (.inl (List.mem_singleton.mp hx))))
    exact (((((t.skip 16).skip 12).skip 8).skip 4).add 0 _ (fun _ hx => .inl (List.mem_singleton.mp hx))).extendFuel (by omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have bounds := sizes he
  have room := headerWithin he
  have j8 := List.mem_range.mp hj
  rcases hs.accesses _ hx with rfl|rfl|rfl|rfl|⟨d,hd,rfl⟩|⟨d,ok,hd,rfl⟩
  · exact Or.inr (addr_within_sub he.requestFit (by decide : 0+8 ≤ 8) j8)
  · exact Or.inl (addr_within_sub he.stateFit (show offset a.version+8 ≤ a.stateBytes by omega) j8)
  · change Readable a (addr (a.state+offset a.version+8)+addr j)
    rw [Nat.add_assoc]
    exact Or.inl (addr_within_sub he.stateFit (show offset a.version+8+8 ≤ a.stateBytes by omega) j8)
  · exact Or.inl (addr_within_sub (countRoom he) (by decide : 0+8 ≤ 8) j8)
  · have hf : Fits (dst a) (span a) := by have := spanBound a;unfold Fits;omega
    exact Or.inr (addr_within_sub hf hd j8)
  · obtain ⟨l,u,_⟩ := srcLayout he ok
    have h := addr_within_sub (show Fits (src a) (span a) by unfold Fits;omega) hd j8
    apply Or.inl
    change Within a.state a.stateBytes (addr (src a+d)+BitVec.ofNat 64 j)
    unfold Within at h ⊢
    omega

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have same (n j : Nat) : loopLog e₁ a n j = loopLog e₂ a n j := by
    induction j generalizing n with
    | zero => simp only [loopLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ j ih =>
      rw [loopLog,loopLog,ih]
      simp only [rowLog,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  simp only [footprint,nonzeroLog,shortLog,branchLog,moveLog,same,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]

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
abbrev ControlTrace := Lantern.Reference.WithdrawalQueue.ControlTrace machine controlExecution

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

namespace Sample0

private def base : Addr := 0x8018f280
private def wArgs : Args := ⟨.smallPartial, 0x80190000, 0x80193f00, 0x3000, 0x3000, 0, 0⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 116 then linkedByte .smallPartial (p.toNat - 0x8018f280)
  else if p = 0x801928c9 then 0x30 else 0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80194020 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80194020)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80194030 else if i = 2 then 0x80194020
    else if i = 10 then addr wArgs.state else if i = 11 then addr wArgs.request
    else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 116
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .smallPartial wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 116 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 116 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 116 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, (specialize false).entry m a ∧ (machine).admissible e m a := by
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
  have hcode : ∀ i < 116, (wMemory) (base + addr i) = linkedByte .smallPartial i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 116 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ⟨?_,rfl⟩, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    all_goals try intro _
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
      change (0x801928d0 ≤ q.toNat ∧ q.toNat < 0x801928d8) ∨ (0x80193000 ≤ q.toNat ∧ q.toNat < 0x80193000) at hq
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 116 at h
      omega
    · intro q hq
      change 0x80194020 - 0 ≤ q.toNat ∧ q.toNat < 0x80194020 at hq
      omega
    · intro q hq
      change Within 0x80190000 0x3000 q ∨ Within 0x80193f00 8 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change (0x801928d0 ≤ q.toNat ∧ q.toNat < 0x801928d8) ∨ (0x80193000 ≤ q.toNat ∧ q.toNat < 0x80193000) at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩


end Sample0

theorem nonVacuity0 : ∃ e m a, (specialize false).entry m a ∧ machine.admissible e m a :=
  Sample0.nonVacuity

namespace Sample1

private def base : Addr := 0x8018f280
private def wArgs : Args := ⟨.smallBuilder, 0x80190000, 0x80193f00, 0x3000, 0x3000, 0, 0⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 132 then linkedByte .smallBuilder (p.toNat - 0x8018f280)
  else if p = 0x80192d19 then 0x30 else 0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80194020 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80194020)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80194030 else if i = 2 then 0x80194020
    else if i = 10 then addr wArgs.state else if i = 11 then addr wArgs.request
    else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 132
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .smallBuilder wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 132 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 132 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 132 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, (specialize true).entry m a ∧ (machine).admissible e m a := by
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
  have hcode : ∀ i < 132, (wMemory) (base + addr i) = linkedByte .smallBuilder i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 132 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ⟨?_,rfl⟩, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    all_goals try intro _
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
      change (0x80192d20 ≤ q.toNat ∧ q.toNat < 0x80192d28) ∨ (0x80193000 ≤ q.toNat ∧ q.toNat < 0x80193000) at hq
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 132 at h
      omega
    · intro q hq
      change 0x80194020 - 0 ≤ q.toNat ∧ q.toNat < 0x80194020 at hq
      omega
    · intro q hq
      change Within 0x80190000 0x3000 q ∨ Within 0x80193f00 8 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change (0x80192d20 ≤ q.toNat ∧ q.toNat < 0x80192d28) ∨ (0x80193000 ≤ q.toNat ∧ q.toNat < 0x80193000) at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩


end Sample1

theorem nonVacuity1 : ∃ e m a, (specialize true).entry m a ∧ machine.admissible e m a :=
  Sample1.nonVacuity

end Lantern.Proofs.RISCV64.WithdrawalQueue

namespace Lantern.RISCV64.WithdrawalQueue

abbrev machine := Lantern.Proofs.RISCV64.WithdrawalQueue.machine
abbrev stepBound := Lantern.Proofs.RISCV64.WithdrawalQueue.stepBound
abbrev controlExecution := Lantern.Proofs.RISCV64.WithdrawalQueue.controlExecution
export Lantern.Proofs.RISCV64.WithdrawalQueue (equal controlTrace publicTrace nonVacuity0 nonVacuity1)

end Lantern.RISCV64.WithdrawalQueue
