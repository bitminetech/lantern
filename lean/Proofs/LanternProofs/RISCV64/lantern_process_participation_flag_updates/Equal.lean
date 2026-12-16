import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.lantern_process_participation_flag_updates.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_process_participation_flag_updates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ParticipationFlagUpdates
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

set_option linter.unusedSimpArgs false



structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ p, (p = a.out ∨ Inside a p 8) ∧ x = ⟨true,addr p,8⟩) ∨
      (∃ p, Inside a p 8 ∧ x = ⟨false,addr p,8⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ p, (p = a.out ∨ Inside a p 8) ∧ x = ⟨true,addr p,8⟩) ∨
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
    (h : Safe e a l fuel) (i : Nat) {p : Nat} (ok : p = a.out ∨ Inside a p 8) :
    Safe e a (writeLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inl ⟨p,ok,List.mem_singleton.mp hx⟩)


private theorem Safe.read {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) {p : Nat} (ok : Inside a p 8) :
    Safe e a (readLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr ⟨p,ok,List.mem_singleton.mp hx⟩)
private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩



private theorem clearSafe {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hit : Bounds m a) (j n : Nat) (lim : j+8*n = 8*blocks8 (size m a)) :
    Safe e a (clearLog e m a j n) (3+4*n) := by
  induction n generalizing j with
  | zero =>
    have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    exact (((nil.skip 144).skip 140).out 136 (.inl rfl))
  | succ n ih =>
    rw [clearLog]
    have h30 : Inside a (curr m a+j) 8 := currInside hit (.inr (by omega))
    have r := ih (j+8) (by omega)
    exact (((((r.skip 132).skip 128).skip 124).out 120 (.inr h30))).raise (by omega)

private theorem loopSafe {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (hit : Bounds m a) (j n : Nat) (lim : j+8*n = 8*blocks8 (flags m a)) :
    Safe e a (loopLog e m a j n) (6+4*blocks8 (size m a)+6*n) := by
  induction n generalizing j with
  | zero =>
    have r := clearSafe (e := e) hit 0 (blocks8 (size m a)) (by omega)
    exact ((((r.skip 116).skip 112).skip 108)).raise (by omega)
  | succ n ih =>
    rw [loopLog]
    have h21 : Inside a (curr m a+j) 8 := currInside hit (.inl (by omega))
    have h22 : Inside a (prev m a+j) 8 := prevInside hit (by omega)
    have r := ih (j+8) (by omega)
    exact (((((((r.skip 104).skip 100).skip 96).skip 92).out 88 (.inr h22)).read 84 h21)).raise (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have miss : Safe e a (missLog e) 2 := ((nil.skip 152).skip 148)
  have h2 : Inside a (a.state+head a.preset) 8 := fixedInside he (by omega)
  have h3 : Inside a (a.state+head a.preset+16) 8 := fixedInside he (by omega)
  have h4 : Inside a (a.state+head a.preset+24) 8 := fixedInside he (by omega)
  have h9 : Inside a (a.state+validators a.preset) 8 := validatorInside he
  have h10 : Inside a (a.state+head a.preset+160) 8 := fixedInside he (by omega)
  have h13 : Inside a (prevCount a) 8 := fixedInside he (by simp only [prevCount,currCount] <;> omega)
  have h14 : Inside a (currCount a) 8 := fixedInside he (by simp only [prevCount,currCount] <;> omega)
  have first : Safe e a (if currOff m a - prevOff m a < flags m a then missLog e else roomLog e m a)
      (21+6*blocks8 (flags m a)+4*blocks8 (size m a)) := by
    split
    · exact miss.raise (by omega)
    · next pr =>
      have t : Safe e a (if nextOff m a - currOff m a < size m a then missLog e else copyLog e m a)
          (15+6*blocks8 (flags m a)+4*blocks8 (size m a)) := by
        split
        · exact miss.raise (by omega)
        · next cu =>
          have hit := bounds he (show sufficient m a by unfold sufficient;omega)
          have r := loopSafe (e := e) hit 0 (blocks8 (flags m a)) (by omega)
          exact (((((((((r.skip 80).skip 76).skip 72).skip 68).skip 64).skip 60).out 56 (.inr h14)).out 52 (.inr h13))).raise (by omega)
      exact (((((((t.skip 48).skip 44).read 40 h10).read 36 h9).skip 32).skip 28)).raise (by omega)
  exact ((((((((first.skip 24).skip 20).read 16 h4).read 12 h3).read 8 h2).skip 4).skip 0)).raise (by unfold stepBound;omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · rcases hd with rfl|hd
    · exact Or.inl (addr_within_sub he.outFits (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))
    · exact Or.inr (hd.atByte he (List.mem_range.mp hj))
  · exact hd.atByte he (List.mem_range.mp hj)

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  obtain ⟨p,c,t,r,n⟩ := sameHeader he (fun q h => hm q h (fun x => x))
  have clear (j i : Nat) : clearLog e₁ m₁ a j i = clearLog e₂ m₂ a j i := by
    induction i generalizing j with
    | zero => simp only [clearLog,endLog,quiet,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ i ih => simp only [clearLog,ih,quiet,writeLog,curr,c,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have loop (j i : Nat) : loopLog e₁ m₁ a j i = loopLog e₂ m₂ a j i := by
    induction i generalizing j with
    | zero => simp only [loopLog,resetLog,clear,n,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ i ih => simp only [loopLog,ih,quiet,readLog,writeLog,prev,curr,p,c,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  simp only [footprint,roomLog,copyLog,missLog,loop,p,c,t,r,n,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1] <;> rfl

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
  have hw := r.written
  change result m a (r.final.cpu.reg 10).toNat r.final.cpu.mem at hw
  refine ⟨r.written,
    fun q hq => Or.inl (access he (safety e m a he) true q hq),
    fun q hq => Or.inl (access he (safety e m a he) false q hq), fun q hq _ _ => r.frame q hq,
    rollback (m := m) (a := a) (status := (r.final.cpu.reg 10).toNat) (f := r.final.cpu.mem) hw, fun _ => rfl, ?_, Nat.le_of_eq (stackZero e m a he), (safety e m a he).steps, rfl⟩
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
abbrev ControlTrace := Lantern.Reference.ParticipationFlagUpdates.ControlTrace machine controlExecution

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
private def wArgs : Args := ⟨.minimal,0x80190000,0x80193000,0x80193b00,0x80194008,0x3000,1928,8⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 156 then linkedByte .minimal (p.toNat - 0x8018f280)
  else if p.toNat = 0x80191b49 || p.toNat = 0x80191b59 || p.toNat = 0x80191be9 then 32 else 0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80194020 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80194020)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80194030 else if i = 2 then 0x80194020
    else if i = 10 then addr wArgs.state else if i = 11 then addr wArgs.config
    else if i = 12 then addr wArgs.scratch else if i = 13 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 156
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimal wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 156 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 156 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 156 at hq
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
  have hcode : ∀ i < 156, (wMemory) (base + addr i) = linkedByte .minimal i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 156 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    · constructor <;> (try simp only [Fits,Apart]) <;> decide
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
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x80194020 - 0 ≤ q.toNat ∧ q.toNat < 0x80194020 at hq
      omega
    · intro q hq h
      change (0x80194008 ≤ q.toNat ∧ q.toNat < 0x80194008 + 8) ∨ (0x80190000 ≤ q.toNat ∧ q.toNat < 0x80190000 + 0x3000) at hq
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 156 at h
      omega
    · intro q hq
      change 0x80194020 - 0 ≤ q.toNat ∧ q.toNat < 0x80194020 at hq
      omega
    · intro q hq
      change Within 0x80190000 0x3000 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change (0x80194008 ≤ q.toNat ∧ q.toNat < 0x80194008 + 8) ∨ (0x80190000 ≤ q.toNat ∧ q.toNat < 0x80190000 + 0x3000) at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_process_participation_flag_updates

namespace Lantern.RISCV64.lantern_process_participation_flag_updates

abbrev machine := Lantern.Proofs.RISCV64.lantern_process_participation_flag_updates.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_process_participation_flag_updates.stepBound

theorem equal : Lantern.Reference.ParticipationFlagUpdates.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_process_participation_flag_updates.equal

theorem publicTrace : Lantern.Reference.ParticipationFlagUpdates.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_process_participation_flag_updates.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ParticipationFlagUpdates.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_process_participation_flag_updates.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_process_participation_flag_updates.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_process_participation_flag_updates.controlTrace

end Lantern.RISCV64.lantern_process_participation_flag_updates
