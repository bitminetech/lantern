import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.lantern_process_eth1_data.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_process_eth1_data

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessEth1Data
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
  have idx (j : Nat) (hj : j < 8) : Readable a (addr a.scratch + addr j) := by
    rw [← BitVec.ofNat_add]
    exact .inr (.inr (addrIn (by unfold Fits;omega) hj))
  have rd (p : Nat) (lo : a.state ≤ p) (hi : p+8 ≤ a.state+a.extent) (j : Nat) (hj : j < 8) :
      Readable a (addr p + addr j) := by
    left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  have source (i : Nat) (hi : i < 9) (j : Nat) (hj : j < 8) : Readable a (addr (src a+8 * i)+addr j) := by
    right;left;unfold Within;rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  have done (ok : sufficient a) : Safe e a (commitLog e a) 43 := by
    have := he.space ok
    have cnt (j : Nat) (hj : j < 8) : Writable a (addr (base a+8) + addr j) := by
      rw [← BitVec.ofNat_add];exact allowCount ok (addrIn (by unfold Fits;omega) hj)
    have data (i : Nat) (hi : i < 9) (j : Nat) (hj : j < 8) : Writable a (addr (dst a+8 * i)+addr j) := by
      rw [← BitVec.ofNat_add];exact allowVote ok hi (addrIn (by unfold Fits;omega) hj)
    have result (j : Nat) (hj : j < 8) : Writable a (addr a.out+addr j) := by
      rw [← BitVec.ofNat_add];exact allowOut ok (addrIn he.outFit hj)
    have finish : Safe e a (outLog e a) 3 := (((nil.skip 376).skip 372).io 368 true (a.out) 8 result)
    have choice : Safe e a (if wins a then adoptLog e a else outLog e a) 21 := by
      split
      · next win =>
        have select (i : Nat) (hi : i < 9) (j : Nat) (hj : j < 8) : Writable a (addr (selected a+8 * i)+addr j) := by
          rw [← BitVec.ofNat_add];exact allowAdopt ok win hi (addrIn (by unfold Fits;omega) hj)
        exact ((((((((((((((((((finish.io 364 true (selected a+8*8) 8 (select 8 (by decide))).io 360 false (src a+8*8) 8 (source 8 (by decide))).io 356 true (selected a+8*7) 8 (select 7 (by decide))).io 352 false (src a+8*7) 8 (source 7 (by decide))).io 348 true (selected a+8*6) 8 (select 6 (by decide))).io 344 false (src a+8*6) 8 (source 6 (by decide))).io 340 true (selected a+8*5) 8 (select 5 (by decide))).io 336 false (src a+8*5) 8 (source 5 (by decide))).io 332 true (selected a+8*4) 8 (select 4 (by decide))).io 328 false (src a+8*4) 8 (source 4 (by decide))).io 324 true (selected a+8*3) 8 (select 3 (by decide))).io 320 false (src a+8*3) 8 (source 3 (by decide))).io 316 true (selected a+8*2) 8 (select 2 (by decide))).io 312 false (src a+8*2) 8 (source 2 (by decide))).io 308 true (selected a+8*1) 8 (select 1 (by decide))).io 304 false (src a+8*1) 8 (source 1 (by decide))).io 300 true (selected a+8*0) 8 (select 0 (by decide))).io 296 false (src a+8*0) 8 (source 0 (by decide)))
      · exact finish.raise (by decide)
    exact ((((((((((((((((((((((choice.skip 292).skip 288).io 284 true (dst a+8*8) 8 (data 8 (by decide))).io 280 false (src a+8*8) 8 (source 8 (by decide))).io 276 true (dst a+8*7) 8 (data 7 (by decide))).io 272 false (src a+8*7) 8 (source 7 (by decide))).io 268 true (dst a+8*6) 8 (data 6 (by decide))).io 264 false (src a+8*6) 8 (source 6 (by decide))).io 260 true (dst a+8*5) 8 (data 5 (by decide))).io 256 false (src a+8*5) 8 (source 5 (by decide))).io 252 true (dst a+8*4) 8 (data 4 (by decide))).io 248 false (src a+8*4) 8 (source 4 (by decide))).io 244 true (dst a+8*3) 8 (data 3 (by decide))).io 240 false (src a+8*3) 8 (source 3 (by decide))).io 236 true (dst a+8*2) 8 (data 2 (by decide))).io 232 false (src a+8*2) 8 (source 2 (by decide))).io 228 true (dst a+8*1) 8 (data 1 (by decide))).io 224 false (src a+8*1) 8 (source 1 (by decide))).io 220 true (dst a+8*0) 8 (data 0 (by decide))).io 216 false (src a+8*0) 8 (source 0 (by decide))).io 212 true (base a+8) 8 cnt).skip 208)
  have cmp (i : Nat) (hi : i < a.count) (rest : List Event) (fuel : Nat)
      (after : Safe e a rest fuel) (n j : Nat) (size : j+n = 9) :
      Safe e a (compareLog e a i j rest n) (fuel+4+3 * n) := by
    have bump : Safe e a (bumpLog e rest) (fuel+3) := (((after.skip 204).skip 200).skip 196)
    induction n generalizing j with
    | zero => exact bump.skip 192
    | succ n ih =>
      have hj : j < 9 := by omega
      have hr := he.rowBounds hi
      have tail : Safe e a (if ProcessEth1Data.word (previous a i) j = ProcessEth1Data.word a.vote j then compareLog e a i (j+1) rest n
          else bumpLog e rest) (fuel+4+3 * n) := by
        split
        · exact ih _ (by omega)
        · exact bump.raise (by omega)
      rw [compareLog]
      exact ((((tail.skip (92+12 * j)).io (88+12 * j) false (src a+8 * j) 8 (source j hj)).io
        (84+12 * j) false (row a i+8 * j) 8 (rd _ (by omega) (by omega))).raise (by omega))
  have scan (ok : sufficient a) (n i : Nat) (count : i+n = a.count) :
      Safe e a (scanLog e a i n) (43+31 * n) := by
    induction n generalizing i with
    | zero => exact done ok
    | succ n ih =>
      rw [scanLog]
      exact (cmp i (by omega) _ _ (ih (i+1) (by omega)) 9 0 rfl).raise (by omega)
  have failed := ((nil.skip 64).skip 60)
  have ready (work : 1048576 ≤ a.work) (cap : a.count < bound a) :
      Safe e a (roomLog e a) (53+31 * a.count) := by
    have path : Safe e a (if 72 ≤ room a then beginLog e a else [quiet e 60,quiet e 64])
        (47+31 * a.count) := by
      split
      · next fit =>
        have go := scan ⟨work,cap,fit⟩ a.count 0 (by omega)
        exact ((((go.skip 80).skip 76).skip 72).skip 68).raise (by omega)
      · exact failed.raise (by omega)
    exact (((((path.skip 56).skip 52).skip 48).skip 44).skip 40).raise (by omega)
  have start (work : 1048576 ≤ a.work) : Safe e a (boundLog e a) (60+31 * a.count) := by
    have path : Safe e a (if a.count < bound a then roomLog e a else [quiet e 60,quiet e 64])
        (53+31 * a.count) := by
      split
      · exact ready work ‹_›
      · exact failed.raise (by omega)
    exact (((((((path.skip 36).skip 32).io 28 false (base a+24) 8 (rd (base a+24) (by omega) (by omega))).io 24 false (base a+8) 8 (rd (base a+8) (by omega) (by omega))).io 20 false (base a) 8 (rd (base a) (by omega) (by omega))).skip 16).skip 12).raise (by omega)
  have path : Safe e a (if 1048576 ≤ a.work then boundLog e a else [quiet e 60,quiet e 64])
      (60+31 * a.count) := by
    split
    · exact start ‹_›
    · exact failed.raise (by omega)
  exact (((path.skip 8).skip 4).io 0 false (a.scratch) 8 idx).raise (by unfold stepBound;omega)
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
  have c (i : Nat) (rest : List Event) (n j : Nat) :
      compareLog e₁ a i j rest n = compareLog e₂ a i j rest n := by
    induction n generalizing j with
    | zero => simp only [compareLog,bumpLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih => simp only [compareLog,bumpLog,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.2.1,ih]
  have scan (n i : Nat) : scanLog e₁ a i n = scanLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scanLog,commitLog,appendLog,selectLog,adoptLog,outLog,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih => rw [scanLog,scanLog,ih,c]
  simp only [footprint,boundLog,roomLog,beginLog,scan,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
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
abbrev ControlTrace := Lantern.Reference.ProcessEth1Data.ControlTrace machine controlExecution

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
private def wArgs : Args := ⟨.minimal,.phase0,0x80190000,0x80198000,0x80198200,0x801989a0,0x801989a8,0x8000,0x200,0x8,0x4000,0x0,0x8000,Vector.replicate 9 0,#[]⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 380 then linkedByte .minimal (p.toNat - 0x8018f280)
  else
  if p = 0x80190001 then 128 else
  if p = 0x80198001 then 2 else
  if p = 0x801989a0 then 8 else
  if p = 0x80191111 then 64 else
  if p = 0x80191129 then 128 else
  0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80198a00 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80198a00)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80198a10 else if i = 2 then 0x80198a00
    else if i = 10 then addr wArgs.state else if i = 11 then addr wArgs.body else
      if i = 12 then addr wArgs.config else if i = 13 then addr wArgs.scratch else if i = 14 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 380
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimal wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 380 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 380 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 380 at hq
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
  have hcode : ∀ i < 380, (wMemory) (base + addr i) = linkedByte .minimal i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 380 by omega]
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
        writePerm := ?_ }, by decide, by decide, by decide, by decide⟩
    · have h : 0x8018f280 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80198a00 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 | 4 => rfl
      | _ + 5 => change _ < 5 at hi; omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq h
      change Writable wArgs q at hq
      have hw := ent.written hq
      change Within 0x80190000 0x8000 q ∨ Within 0x801989a8 8 q at hw
      unfold Within at hw
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 380 at h
      omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq
      change Within 0x80190000 0x8000 q ∨ Within 0x80198000 512 q ∨ Within 0x801989a0 8 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change Writable wArgs q at hq
      have hw := ent.written hq
      change Within 0x80190000 0x8000 q ∨ Within 0x801989a8 8 q at hw
      unfold Within at hw
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_process_eth1_data

namespace Lantern.RISCV64.lantern_process_eth1_data

abbrev machine := Lantern.Proofs.RISCV64.lantern_process_eth1_data.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_process_eth1_data.stepBound

theorem equal : Lantern.Reference.ProcessEth1Data.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_process_eth1_data.equal

theorem publicTrace : Lantern.Reference.ProcessEth1Data.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_process_eth1_data.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ProcessEth1Data.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_process_eth1_data.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_process_eth1_data.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_process_eth1_data.controlTrace

end Lantern.RISCV64.lantern_process_eth1_data
