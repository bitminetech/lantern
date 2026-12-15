import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.NodeCustody.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeCustody

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeCustody
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

set_option linter.unusedSimpArgs false



private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.stateBytes ∧ x = ⟨false,addr (a.state+d),8⟩) ∨
      (∃ d, d+8 ≤ a.nodeBytes ∧ x = ⟨false,addr (a.node+d),8⟩) ∨ x = ⟨false,addr a.epoch,8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.stateBytes ∧ x = ⟨false,addr (a.state+d),8⟩) ∨
      (∃ d, d+8 ≤ a.nodeBytes ∧ x = ⟨false,addr (a.node+d),8⟩) ∨ x = ⟨false,addr a.epoch,8⟩) :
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


private theorem Safe.node {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.nodeBytes) :
    Safe e a (readLog e i (a.node+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem Safe.state {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.stateBytes) :
    Safe e a (readLog e i (a.state+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.epoch {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) : Safe e a (readLog e i a.epoch :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inr (List.mem_singleton.mp hx))))

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 162).skip 160
  exact tail.add 156 [⟨true,addr a.out,8⟩] (by simp)


private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

private theorem safeEmpty (e : Env) (a : Args) :
    Safe e a (emptyLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 170).skip 168
  exact tail.add 164 [⟨true,addr a.out,8⟩] (by simp)


private theorem safeEnd (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (b : Nat) (l : Bool) : Safe e a (endLog e m a b l) 14 := by
  have := he.pRoom
  have := he.pHeader
  have ok := safeFinish e a
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have cap : Safe e a (capLog e m a b) 5 := by
    unfold capLog
    split
    · exact (ok.skip 148).raise (by decide)
    · exact (ok.skip 152).skip 148
  have lower : Safe e a (lowerLog e m a b) 7 := by
    unfold lowerLog
    split
    · exact (cap.skip 140).raise (by decide)
    · exact (cap.skip 144).skip 140
  unfold endLog
  split
  · split
    · exact ((((((nil.skip 180).skip 176).skip 128).node 124 _ (by omega)).node 120 _ (by omega)).skip 116).raise (by decide)
    · exact (((((lower.node 136 _ (by omega)).skip 132).skip 128).node 124 _ (by omega)).node 120 _ (by omega)).skip 116 |>.raise (by decide)
  · exact ((safeEmpty e a).skip 116).raise (by decide)

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (i n b : Nat) (l : Bool) (fit : i+n ≤ a.count) :
    Safe e a (walkLog e m a i n b l) (14*n+15) := by
  induction n generalizing i b l with
  | zero =>
    rw [walkLog]
    exact (safeEnd e m a he b l).skip 60
  | succ n ih =>
    have := he.pRoom
    have := he.vRoom
    have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    rw [walkLog,bodyLog]
    unfold advanceLog
    rw [show proposer a i+8 = a.node+(a.proposers + i*136+8) by simp only [proposer,Nat.add_assoc]]
    split
    · rw [show proposer a i+0 = a.node+(a.proposers + i*136+0) by simp only [proposer,Nat.add_assoc]]
      split
      · rw [show row a (index m a i)+80 = a.state+(a.validators + index m a i*128+80) by simp only [row,Nat.add_assoc]]
        split
        · exact (((((((((((((((ih (i+1) _ true (by omega)).skip 112).skip 108).skip 104).skip 100).skip 96).state 92 (a.validators + index m a i*128+80) (by omega)).skip 88).skip 84).skip 80).node 76 (a.proposers + i*136+0) (by omega)).skip 72).skip 68).node 64 (a.proposers + i*136+8) (by omega)).skip 60).raise (by omega)
        · exact (((((((((((((nil.skip 174).skip 172).skip 100).skip 96).state 92 (a.validators + index m a i*128+80) (by omega)).skip 88).skip 84).skip 80).node 76 (a.proposers + i*136+0) (by omega)).skip 72).skip 68).node 64 (a.proposers + i*136+8) (by omega)).skip 60).raise (by omega)
      · exact ((((((((((ih (i+1) b true (by omega)).skip 112).skip 108).skip 104).skip 80).node 76 (a.proposers + i*136+0) (by omega)).skip 72).skip 68).node 64 (a.proposers + i*136+8) (by omega)).skip 60).raise (by omega)
    · exact (((((((ih (i+1) b l (by omega)).skip 112).skip 108).skip 104).skip 68).node 64 (a.proposers + i*136+8) (by omega)).skip 60).raise (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have := he.pRoom
  have := he.pHeader
  have := he.vRoom
  have := he.vHeader
  have h := safe e m a he 0 a.count 0 false (by omega)
  exact (((((((((((((((h.skip 56).skip 52).skip 48).state 44 (validatorsOffset a.preset) (by omega)).state 40 ((validatorsOffset a.preset+8)) (by omega)).skip 36).skip 32).skip 28).skip 24).node 20 (4240) (by omega)).node 16 (4248) (by omega)).skip 12).skip 8).skip 4).epoch 0)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | rfl
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.stateFit hd (List.mem_range.mp hj))
  · exact Or.inr (Or.inl (addr_within_sub he.nodeFit hd (List.mem_range.mp hj)))
  · exact Or.inr (Or.inr (addr_within_sub he.epochFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)))

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have hv (d : Nat) (hd : d+8 ≤ a.stateBytes) :
      u64At m₁ (a.state+d) = u64At m₂ (a.state+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.state+d+j) = addr (a.state+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (addr_within_sub he.stateFit hd hj)
  have hn (d : Nat) (hd : d+8 ≤ a.nodeBytes) :
      u64At m₁ (a.node+d) = u64At m₂ (a.node+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.node+d+j) = addr (a.node+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inl (addr_within_sub he.nodeFit hd hj))
  have hepoch (d : Nat) (hd : d+8 ≤ 8) :
      u64At m₁ (a.epoch+d) = u64At m₂ (a.epoch+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.epoch+d+j) = addr (a.epoch+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inr (addr_within_sub he.epochFit hd hj))
  have := he.pHeader
  have := he.pRoom
  have := he.vRoom
  have heq := hepoch 0 (by decide)
  rw [Nat.add_zero] at heq
  have divEq : divisor m₁ a = divisor m₂ a := hn 1112 (by omega)
  have actEq (i : Nat) (lt : i < a.count) : active m₁ a i ↔ active m₂ a i := by
    unfold active proposer
    simp only [Nat.add_assoc]
    rw [heq,hn _ (by omega)]
  have idxEq (i : Nat) (lt : i < a.count) : index m₁ a i = index m₂ a i := by
    unfold index proposer
    simp only [Nat.add_assoc]
    exact hn _ (by omega)
  have balEq (j : Nat) (lt : j < a.size) : balance m₁ a j = balance m₂ a j := by
    unfold balance row
    simp only [Nat.add_assoc]
    exact hv _ (by omega)
  have leastEq : least m₁ a = least m₂ a := hn 1104 (by omega)
  have groupsEq : groups m₁ a = groups m₂ a := hn 1024 (by omega)
  have ends (b : Nat) (l : Bool) : endLog e₁ m₁ a b l = endLog e₂ m₂ a b l := by
    simp only [endLog,lowerLog,capLog,invalidLog,divEq,leastEq,groupsEq,readLog,quiet,finishLog,emptyLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have aux (i n b : Nat) (l : Bool) (fit : i+n ≤ a.count) :
      walkLog e₁ m₁ a i n b l = walkLog e₂ m₂ a i n b l := by
    induction n generalizing i b l with
    | zero => simp only [walkLog,ends,readLog,quiet,finishLog,emptyLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih =>
      have lt : i < a.count := by omega
      have same (b : Nat) (l : Bool) := ih (i+1) b l (by omega)
      rw [walkLog,walkLog,bodyLog,bodyLog]
      have idx := idxEq i lt
      by_cases inside : index m₂ a i < a.size
      · simp only [idx,actEq i lt,balEq _ inside,advanceLog,overflowLog,same,readLog,quiet,finishLog,emptyLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
      · simp only [idx,actEq i lt,ite_eq_right inside,advanceLog,same,readLog,quiet,finishLog,emptyLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  simp only [footprint,aux 0 a.count 0 false (by omega),readLog,quiet,finishLog,emptyLog,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]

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
abbrev ControlTrace := Lantern.Reference.NodeCustody.ControlTrace machine controlExecution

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
private def wArgs : Args := ⟨.minimal, 0x80190000, 0x80192000, 0x80194000, 0x80194008, 4408, 4256, 4408, 0, 4256, 0⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 182 then linkedByte .minimal (p.toNat - 0x8018f280)
  else if p.toNat = 0x80191128 then 0x38 else if p.toNat = 0x80191129 then 0x11
  else if p.toNat = 0x80193090 then 0xa0 else if p.toNat = 0x80193091 then 0x10 else 0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80194020 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80194020)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80194030 else if i = 2 then 0x80194020
    else if i = 10 then addr wArgs.state else if i = 11 then addr wArgs.node
    else if i = 12 then addr wArgs.epoch else if i = 13 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 182
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimal wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 182 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 182 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 182 at hq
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
  have hcode : ∀ i < 182, (wMemory) (base + addr i) = linkedByte .minimal i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 182 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree (wCpu) _, hram⟩
        placed := ⟨by decide, by decide, hcode, by
          intro q hq
          change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 184 at hq
          exact decide_eq_true (by omega)⟩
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
    · have h : 0x8018f280 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80194020 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x80194020 - 0 ≤ q.toNat ∧ q.toNat < 0x80194020 at hq
      omega
    · intro q hq h
      change 0x80194008 ≤ q.toNat ∧ q.toNat < 0x80194008 + 8 at hq
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 182 at h
      omega
    · intro q hq
      change 0x80194020 - 0 ≤ q.toNat ∧ q.toNat < 0x80194020 at hq
      omega
    · intro q hq
      change Within 0x80190000 4408 q ∨ Within 0x80192000 4256 q ∨ Within 0x80194000 8 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change 0x80194008 ≤ q.toNat ∧ q.toNat < 0x80194008 + 8 at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.NodeCustody

namespace Lantern.RISCV64.NodeCustody

abbrev machine := Lantern.Proofs.RISCV64.NodeCustody.machine
abbrev stepBound := Lantern.Proofs.RISCV64.NodeCustody.stepBound
abbrev controlExecution := Lantern.Proofs.RISCV64.NodeCustody.controlExecution
export Lantern.Proofs.RISCV64.NodeCustody (equal controlTrace publicTrace nonVacuity)

end Lantern.RISCV64.NodeCustody
