import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.lantern_store_payload_status.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_store_payload_status

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StorePayloadStatus
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

set_option linter.unusedSimpArgs false



private theorem withinWord {p j : Nat} (h : Fits p 8) (hj : j < 8) :
    Within p 8 (addr p + addr j) := addr_within_sub h (by decide : 0+8 ≤ 8) hj

private def Allowed (a : Args) (x : DataAccess) : Prop :=
  ∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j)

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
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


private theorem Safe.out {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) {m : Lantern.Reference.Memory} (he : Entry m a) (k : Nat) :
    Safe e a (writeLog e k a.out :: l) (fuel+1) := by
  refine h.add k _ (fun x hx => ?_)
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  change j < 8 at hj
  exact Or.inl (addr_within_sub he.outFits (by decide : 0+8 ≤ 8) hj)

private theorem Safe.node {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) {m : Lantern.Reference.Memory} (he : Entry m a) (k : Nat) :
    Safe e a (readLog e k a.node :: l) (fuel+1) := by
  refine h.add k _ (fun x hx => ?_)
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  change j < 8 at hj
  exact Or.inr (Or.inl (addr_within_sub he.nodeFit (by decide : 0+8 ≤ 8) hj))

private theorem Safe.slot {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) {m : Lantern.Reference.Memory} (he : Entry m a) (k : Nat) :
    Safe e a (readLog e k a.slot :: l) (fuel+1) := by
  refine h.add k _ (fun x hx => ?_)
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  change j < 8 at hj
  exact Or.inr (Or.inr (addr_within_sub he.slotFit (by decide : 0+8 ≤ 8) hj))

private theorem Safe.store {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) {m : Lantern.Reference.Memory} (he : Entry m a) (k : Nat) (d : Nat) (fit : d+8 ≤ a.extent) :
    Safe e a (readLog e k (a.store+d) :: l) (fuel+1) := by
  refine h.add k _ (fun x hx => ?_)
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  change j < 8 at hj
  exact Or.inl (addr_within_sub he.storeFit fit hj)

private theorem Safe.change {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) {m : Lantern.Reference.Memory} (he : Entry m a) (k : Nat) (i : Nat) (live : i < a.size) :
    Safe e a (writeLog e k (cell a i) :: l) (fuel+1) := by
  refine h.add k _ (fun x hx => ?_)
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  change j < 8 at hj
  exact Or.inr ⟨i,live,withinWord (cellFit he live) hj⟩

private theorem Safe.status {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) {m : Lantern.Reference.Memory} (he : Entry m a) (k : Nat) (i : Nat) (live : i < a.size) :
    Safe e a (readLog e k (cell a i) :: l) (fuel+1) := by
  refine h.add k _ (fun x hx => ?_)
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  change j < 8 at hj
  apply Or.inl
  change Within a.store a.extent (addr (a.store+offset a i+208) + addr j)
  rw [Nat.add_assoc]
  exact addr_within_sub he.storeFit (by have := bounds he live;omega) hj

private theorem Safe.parent {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) {m : Lantern.Reference.Memory} (he : Entry m a) (k : Nat) (i : Nat) (live : i < a.size) :
    Safe e a (readLog e k (row a i+264) :: l) (fuel+1) := by
  refine h.add k _ (fun x hx => ?_)
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  change j < 8 at hj
  apply Or.inl
  change Within a.store a.extent (addr (a.store+offset a i+264) + addr j)
  rw [Nat.add_assoc]
  exact addr_within_sub he.storeFit (by have := bounds he live;omega) hj
private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩



theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have room := he.room
  unfold offset start at room
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  refine Schedule.Rules.safe (t := plan e a) (P := Safe e a) ?_ he
  constructor
  · exact fun h => h.raise
  · exact (((nil.skip 168).skip 164).out he 160).raise (by omega)
  · exact ((((nil.skip 182).skip 180).out he 176).skip 172).raise (by omega)
  · intro x n tail
    exact ((((tail.skip 12).store he 8 272 (by omega)).slot he 4).node he 0).raise (by omega)
  · intro x n tail i live
    exact ((((((((tail.skip 44).skip 40).status he 36 i live).skip 32).skip 28).skip 24).skip 20).store he 16 264 (by omega)).raise (by omega)
  · intro x n tail
    exact (tail.skip 48).raise (by omega)
  · intro x n tail
    exact ((tail.skip 56).skip 52).raise (by omega)
  · intro x n tail
    exact tail.raise (by omega)
  · intro x n tail i live
    exact ((tail.skip 64).change he 60 i live).raise (by omega)
  · intro x n tail
    exact (tail.skip 68).raise (by omega)
  · intro x n tail i live
    exact (((((tail.skip 88).skip 84).parent he 80 i live).skip 76).skip 72).raise (by omega)
  · intro x n tail i live
    exact ((((tail.skip 104).status he 100 i live).skip 96).skip 92).raise (by omega)
  · intro x n tail i live
    exact ((tail.skip 112).status he 108 i live).raise (by omega)
  · intro x n tail i live
    exact (tail.change he 116 i live).raise (by omega)
  · intro x n tail
    exact ((tail.skip 124).skip 120).raise (by omega)
  · intro x n tail i live
    exact ((((tail.skip 140).skip 136).parent he 132 i live).change he 128 i live).raise (by omega)
  · intro x n tail i live
    exact ((((tail.skip 156).status he 152 i live).skip 148).skip 144).raise (by omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact hs.accesses _ hx j (List.mem_range.mp hj)

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  apply Schedule.same he hm
  simp only [plan,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]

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
    fun h _ _ => (h r.written.1).elim, fun _ => rfl, ?_, Nat.le_of_eq (stackZero e m a he), (safety e m a he).steps, rfl⟩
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
abbrev ControlTrace := Lantern.Reference.StorePayloadStatus.ControlTrace machine controlExecution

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
private def wArgs : Args := ⟨.minimal, .gloas, 0x80190000, 0x80192000, 0x80193000, 0x80194008, 2552, 1⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 184 then linkedByte .minimalG (p.toNat - 0x8018f280)
  else if p.toNat = 0x80190000 then 248 else
  if p.toNat = 0x80190001 then 9 else
  if p.toNat = 0x80190108 then 176 else
  if p.toNat = 0x80190109 then 8 else
  if p.toNat = 0x80190110 then 1 else
  if p.toNat = 0x80190118 then 248 else
  if p.toNat = 0x80190119 then 9 else
  if 0x801909b8 ≤ p.toNat ∧ p.toNat < 0x801909c0 then 255 else 0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80194040 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80194040)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80194050 else if i = 2 then 0x80194040
    else if i = 10 then addr wArgs.store else if i = 11 then addr wArgs.node
    else if i = 12 then addr wArgs.slot else if i = 13 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 184
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimalG wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 184 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 184 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 184 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f280 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80194040 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f280, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 184, (wMemory) (base + addr i) = linkedByte .minimalG i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 184 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi; change i < 1 at hi; have h : i = 0 := (by omega); subst i; decide +kernel)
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
    · have h : 0x8018f280 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80194040 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x80194040 - 0 ≤ q.toNat ∧ q.toNat < 0x80194040 at hq
      omega
    · intro q hq h
      have lim : 0x80190000 ≤ q.toNat ∧ q.toNat < 0x80194010 := by
        change Writable wArgs q at hq
        rcases hq with hq | ⟨i,lt,hq⟩
        · change 0x80194008 ≤ q.toNat ∧ q.toNat < 0x80194008 + 8 at hq
          omega
        · change i < 1 at lt
          have eq : i = 0 := by omega
          subst i
          change 0x80190980 ≤ q.toNat ∧ q.toNat < 0x80190980 + 8 at hq
          omega
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 184 at h
      omega
    · intro q hq
      change 0x80194040 - 0 ≤ q.toNat ∧ q.toNat < 0x80194040 at hq
      omega
    · intro q hq
      change Within 0x80190000 2552 q ∨ Within 0x80192000 8 q ∨ Within 0x80193000 8 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      have lim : 0x80190000 ≤ q.toNat ∧ q.toNat < 0x80194010 := by
        change Writable wArgs q at hq
        rcases hq with hq | ⟨i,lt,hq⟩
        · change 0x80194008 ≤ q.toNat ∧ q.toNat < 0x80194008 + 8 at hq
          omega
        · change i < 1 at lt
          have eq : i = 0 := by omega
          subst i
          change 0x80190980 ≤ q.toNat ∧ q.toNat < 0x80190980 + 8 at hq
          omega
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_store_payload_status

namespace Lantern.RISCV64.lantern_store_payload_status

abbrev machine := Lantern.Proofs.RISCV64.lantern_store_payload_status.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_store_payload_status.stepBound

theorem equal : Lantern.Reference.StorePayloadStatus.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_store_payload_status.equal

theorem publicTrace : Lantern.Reference.StorePayloadStatus.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_store_payload_status.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StorePayloadStatus.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_store_payload_status.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_store_payload_status.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_store_payload_status.controlTrace
