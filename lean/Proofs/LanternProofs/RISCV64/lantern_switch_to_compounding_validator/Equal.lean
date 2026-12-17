import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.lantern_switch_to_compounding_validator.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_switch_to_compounding_validator

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SwitchToCompoundingValidator
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

set_option linter.unusedSimpArgs false

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ p n, (∀ j, j < n → Writable a (addr p+addr j)) ∧ x = ⟨true,addr p,n⟩) ∨
      (∃ p n, (∀ j, j < n → Readable a (addr p+addr j)) ∧ x = ⟨false,addr p,n⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ p n, (∀ j, j < n → Writable a (addr p+addr j)) ∧ x = ⟨true,addr p,n⟩) ∨
      (∃ p n, (∀ j, j < n → Readable a (addr p+addr j)) ∧ x = ⟨false,addr p,n⟩)) :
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
private theorem addrIn {x n i : Nat} (fit : Fits x n) (h : i < n) :
    Within x n (addr (x + i)) := by
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega
private theorem Safe.io {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (w : Bool) (p n : Nat)
    (perm : ∀ j, j < n → if w then Writable a (addr p + addr j) else Readable a (addr p + addr j)) :
    Safe e a (⟨pcAt e i,e.cpu.reg 2,[⟨w,addr p,n⟩],none⟩ :: l) (fuel+1) := by
  apply h.add
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  cases w
  · exact .inr ⟨p,n,perm,rfl⟩
  · exact .inl ⟨p,n,perm,rfl⟩
private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have b := he.bounds
  have idx (j : Nat) (hj : j < 8) : Readable a (addr a.index + addr j) := by
    rw [← BitVec.ofNat_add]
    exact .inr (addrIn he.indexFit hj)
  have rd (p : Nat) (lo : a.state ≤ p) (hi : p+8 ≤ a.state+a.extent) (j : Nat) (hj : j < 8) :
      Readable a (addr p + addr j) := by
    left
    unfold Within
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have done (ok : Good a) : Safe e a (commitLog e a) 42 := by
    have := he.space ok
    have data (i : Nat) (hi : i < 24) (j : Nat) (hj : j < 8) :
        Writable a (addr (dst a + 8 * i) + addr j) := by
      rw [← BitVec.ofNat_add]
      exact allowData ok hi (addrIn (by unfold Fits;omega) hj)
    have source (i : Nat) (hi : i < 10) := rd (src a+8 * i) (by omega) (by omega)
    have cnt (j : Nat) (hj : j < 8) : Writable a (addr (base a+8) + addr j) := by
      rw [← BitVec.ofNat_add]
      exact allowCount ok (addrIn (by unfold Fits;omega) hj)
    have bal (j : Nat) (hj : j < 8) : Writable a (addr (cell a) + addr j) := by
      rw [← BitVec.ofNat_add]
      exact allowBalance ok (addrIn (by unfold Fits;omega) hj)
    have part : Safe e a (padLog e a) 17 := (((((((((((((((((nil.skip 300).skip 296).io 292 true (dst a+8*23) 8 (data 23 (by decide))).io 288 true (dst a+8*22) 8 (data 22 (by decide))).io 284 true (dst a+8*21) 8 (data 21 (by decide))).io 280 true (dst a+8*20) 8 (data 20 (by decide))).io 276 true (dst a+8*19) 8 (data 19 (by decide))).io 272 true (dst a+8*18) 8 (data 18 (by decide))).io 268 true (dst a+8*17) 8 (data 17 (by decide))).io 264 true (dst a+8*16) 8 (data 16 (by decide))).io 260 true (dst a+8*15) 8 (data 15 (by decide))).io 256 true (dst a+8*14) 8 (data 14 (by decide))).io 252 true (dst a+8*13) 8 (data 13 (by decide))).io 248 true (dst a+8*12) 8 (data 12 (by decide))).io 244 true (dst a+8*11) 8 (data 11 (by decide))).skip 240).io 236 true (dst a+8*10) 8 (data 10 (by decide)))
    have both : Safe e a (copyLog e a) 37 := ((((((((((((((((((((part.io 232 true (dst a+8*9) 8 (data 9 (by decide))).io 228 false (src a+8*9) 8 (source 9 (by decide))).io 224 true (dst a+8*8) 8 (data 8 (by decide))).io 220 false (src a+8*8) 8 (source 8 (by decide))).io 216 true (dst a+8*7) 8 (data 7 (by decide))).io 212 false (src a+8*7) 8 (source 7 (by decide))).io 208 true (dst a+8*6) 8 (data 6 (by decide))).io 204 false (src a+8*6) 8 (source 6 (by decide))).io 200 true (dst a+8*5) 8 (data 5 (by decide))).io 196 false (src a+8*5) 8 (source 5 (by decide))).io 192 true (dst a+8*4) 8 (data 4 (by decide))).io 188 false (src a+8*4) 8 (source 4 (by decide))).io 184 true (dst a+8*3) 8 (data 3 (by decide))).io 180 false (src a+8*3) 8 (source 3 (by decide))).io 176 true (dst a+8*2) 8 (data 2 (by decide))).io 172 false (src a+8*2) 8 (source 2 (by decide))).io 168 true (dst a+8*1) 8 (data 1 (by decide))).io 164 false (src a+8*1) 8 (source 1 (by decide))).io 160 true (dst a+8*0) 8 (data 0 (by decide))).io 156 false (src a+8*0) 8 (source 0 (by decide)))
    exact (((((both.skip 152).skip 148).io 144 true (cell a) 8 bal).io 140 true (base a+8) 8 cnt).skip 136)
  have changePrefix (hs : space a) : Safe e a (prefixLog e a) 51 := by
    have byte (j : Nat) (hj : j < 1) : Writable a (addr (credential a) + addr j) := by
      rw [← BitVec.ofNat_add]
      exact allowPrefix hs (addrIn (by unfold Fits credential;omega) hj)
    have rest : Safe e a (if threshold < a.balance then commitLog e a else [quiet e 128,quiet e 132]) 42 := by
      split
      · exact done ⟨by assumption,hs⟩
      · exact ((nil.skip 132).skip 128).raise (by decide)
    exact (((((((rest.skip 124).io 120 true (credential a) 1 byte).skip 116).skip 112).skip 108).skip 104).io 100 false (valRef a) 8 (rd (valRef a) (by omega) (by omega))).raise (by decide)
  have check (cap : a.count >>> (shape a).bits = 0) : Safe e a (roomLog e a) 58 := by
    have rest : Safe e a (if 192 ≤ room a then prefixLog e a else [quiet e 92,quiet e 96]) 51 := by
      split
      · next fit => exact changePrefix ((enough he).mpr ⟨cap,fit⟩)
      · exact ((nil.skip 96).skip 92).raise (by decide)
    exact (((((rest.skip 88).skip 84).skip 80).skip 76).skip 72).raise (by decide)
  have body : Safe e a (capLog e a) 65 := by
    have rest : Safe e a (if a.count >>> (shape a).bits = 0 then roomLog e a else [quiet e 92,quiet e 96]) 58 := by
      split
      · exact check (by assumption)
      · exact ((nil.skip 96).skip 92).raise (by decide)
    exact (((((((rest.skip 68).skip 64).io 60 false (base a+16) 8 (rd (base a+16) (by omega) (by omega))).io 56 false (base a+8) 8 (rd (base a+8) (by omega) (by omega))).io 52 false (base a) 8 (rd (base a) (by omega) (by omega))).skip 48).skip 44)
  exact (((((((((((body.skip 40).skip 36).skip 32).io 28 false (cell a) 8 (rd (cell a) (by omega) (by omega))).skip 24).skip 20).skip 16).io 12 false (header a) 8 (rd (header a) (by omega) (by omega))).skip 8).skip 4).io 0 false (a.index) 8 idx).raise (by unfold stepBound;decide)
private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,n,hd,rfl⟩ | ⟨d,n,hd,rfl⟩
  · exact hd _ (List.mem_range.mp hj)
  · exact hd _ (List.mem_range.mp hj)

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  simp only [footprint,capLog,roomLog,prefixLog,commitLog,copyLog,padLog,wb,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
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
    rollback ⟨r.written,r.frame⟩, fun _ => rfl, ?_, Nat.le_of_eq (stackZero e m a he), (safety e m a he).steps, rfl⟩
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
abbrev ControlTrace := Lantern.Reference.SwitchToCompoundingValidator.ControlTrace machine controlExecution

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
private def wArgs : Args := ⟨.minimal,.electra,0x80190000,0x80198000,0x8000,0x4000,0x4080,1,0x4100,0,0x8000,0,0⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 304 then linkedByte .minimalE (p.toNat - 0x8018f280)
  else if p = 0x80190001 then 128 else
  if p = 0x80191129 then 64 else
  if p = 0x80191130 then 1 else
  if p = 0x80191138 then 128 else
  if p = 0x80191139 then 64 else
  if p = 0x80191140 then 1 else
  if p = 0x801928b9 then 65 else
  if p = 0x801928c9 then 128 else
  0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80198a00 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80198a00)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80198a10 else if i = 2 then 0x80198a00
    else if i = 10 then addr wArgs.state else if i = 11 then addr wArgs.index else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 304
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimalE wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 304 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 304 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 304 at hq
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
  have hcode : ∀ i < 304, (wMemory) (base + addr i) = linkedByte .minimalE i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 304 by omega]
  have ent : Entry wMemory wArgs := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  refine ⟨(wEnv), (wMemory), wArgs, ent, ?_⟩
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
    · have h : 0x8018f280 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80198a00 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq h
      change Writable wArgs q at hq
      have hw := written ent hq
      change 0x80190000 ≤ q.toNat ∧ q.toNat < 0x80190000 + 0x8000 at hw
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 304 at h
      omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq
      change Within 0x80190000 0x8000 q ∨ Within 0x80198000 8 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change Writable wArgs q at hq
      have hw := written ent hq
      change 0x80190000 ≤ q.toNat ∧ q.toNat < 0x80190000 + 0x8000 at hw
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_switch_to_compounding_validator

namespace Lantern.RISCV64.lantern_switch_to_compounding_validator

abbrev machine := Lantern.Proofs.RISCV64.lantern_switch_to_compounding_validator.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_switch_to_compounding_validator.stepBound

theorem equal : Lantern.Reference.SwitchToCompoundingValidator.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_switch_to_compounding_validator.equal

theorem publicTrace : Lantern.Reference.SwitchToCompoundingValidator.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_switch_to_compounding_validator.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SwitchToCompoundingValidator.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_switch_to_compounding_validator.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_switch_to_compounding_validator.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_switch_to_compounding_validator.controlTrace

end Lantern.RISCV64.lantern_switch_to_compounding_validator
