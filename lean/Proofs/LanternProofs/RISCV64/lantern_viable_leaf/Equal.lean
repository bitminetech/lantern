import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.lantern_viable_leaf.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_viable_leaf

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ViableLeaf
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

set_option linter.unusedSimpArgs false



structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ d, d+8 ≤ 8 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.store+d),8⟩) ∨
      (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.node+d),8⟩) ∨
      (∃ d, d+8 ≤ 40 ∧ x = ⟨false,addr (a.slot+d),8⟩) ∨
      x = ⟨false,addr a.epoch,8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ d, d+8 ≤ 8 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.store+d),8⟩) ∨
      (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.node+d),8⟩) ∨
      (∃ d, d+8 ≤ 40 ∧ x = ⟨false,addr (a.slot+d),8⟩) ∨
      x = ⟨false,addr a.epoch,8⟩) :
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
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 8) :
    Safe e a (writeLog e i (a.out+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)

private theorem Safe.store {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.extent) :
    Safe e a (readLog e i (a.store+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.node {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 8) :
    Safe e a (readLog e i (a.node+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem Safe.slot {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 40) :
    Safe e a (readLog e i (a.slot+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))))

private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩


private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (fuel i : Nat) (live : i < a.size) :
    Safe e a (walkLog e m a fuel i) (7*fuel+23) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  induction fuel generalizing i with
  | zero => rw [walkLog]; exact nil.raise (by omega)
  | succ fuel ih =>
    have fit := bounds he live
    have tail : Safe e a (if parent m a i = missing then missLog e
        else walkLog e m a fuel (parent m a i)) (7*fuel+23) := by
      split
      · exact ((nil.skip 148).skip 144).raise (by omega)
      next h => exact ih _ (Nat.lt_trans ((he.order i live).resolve_left h) live)
    rw [walkLog]
    split
    · have hit : Safe e a (finishLog e a i) 23 := by
        simp only [finishLog,row,Nat.add_assoc]
        have endLog := (((((((nil.skip 246).skip 244).out 240 0 (by decide)).skip 236).skip 232).skip 228).slot 224 0 (by decide)).skip 220
        have t3 := (((endLog.skip 216).skip 212).slot 208 32 (by decide)).store 204 (offset a i+24) (by omega)
        have t2 := (((t3.skip 200).skip 196).slot 192 24 (by decide)).store 188 (offset a i+16) (by omega)
        have t1 := (((t2.skip 184).skip 180).slot 176 16 (by decide)).store 172 (offset a i+8) (by omega)
        exact ((t1.skip 168).slot 164 8 (by decide)).store 160 (offset a i) (by omega)
      rw [show row a i + 64 = a.store + (offset a i + 64) from Nat.add_assoc ..]
      exact ((((hit.skip 132).store 128 (offset a i+64) (by omega)).skip 124).skip 120).raise (by omega)
    unfold walkLogRest
    simp only [row,Nat.add_assoc]
    exact ((((((tail.skip 140).store 136 (offset a i+80) (by omega)).skip 132).store 128 (offset a i+64) (by omega)).skip 124).skip 120).raise (by omega)

private theorem tailSafe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (tailLog e m a) (7*a.size+32) := by
  have fit := bounds he he.current
  unfold offset start at fit
  have tail := safe e m a he a.size _ he.current
  unfold tailLog
  split
  · have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    exact ((((((nil.skip 156).skip 152).skip 96).skip 92).skip 88).slot 84 0 (by decide)).raise (by omega)
  · have w := ((((tail.skip 116).skip 112).node 108 0 (by decide)).skip 104).store 100 264 (by omega)
    exact ((((w.skip 96).skip 92).skip 88).slot 84 0 (by decide)).raise (by omega)


theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have fit := bounds he he.current
  have cap := fit
  unfold offset start at cap
  have pass : Safe e a (finishCheck e m a) (7*a.size+33) := (tailSafe e m a he).skip 80
  have last : Safe e a (checkLog e m a) (7*a.size+41) := by
    have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    unfold checkLog
    split
    · exact (((pass.skip 56).store 52 24 (by omega)).skip 48).raise (by omega)
    split
    · exact ((((pass.skip 60).skip 56).store 52 24 (by omega)).skip 48).raise (by omega)
    split
    · have t := (((nil.skip 156).skip 152).skip 68).skip 64
      exact ((((t.skip 60).skip 56).store 52 24 (by omega)).skip 48).raise (by omega)
    split
    · have t := ((pass.skip 72).skip 68).skip 64
      exact ((((t.skip 60).skip 56).store 52 24 (by omega)).skip 48).raise (by omega)
    have t := (((pass.skip 76).skip 72).skip 68).skip 64
    exact (((t.skip 60).skip 56).store 52 24 (by omega)).skip 48
  have w : Safe e a (if now m a ≤ blockEpoch m a then checkLog e m a else
      readLog e 44 (a.store+(offset a (index m a)+128)) :: checkLog e m a) (7*a.size+42) := by
    split
    · exact last.raise (by omega)
    exact last.store 44 _ (by omega)
  have v := (((w.skip 40).store 36 (offset a (index m a)+88) (by omega)).skip 32).store 28 (offset a (index m a)+64) (by omega)
  have u := (((((v.skip 24).skip 20).skip 16).skip 12).store 8 264 (by omega)).node 4 0 (by decide)
  simp only [footprint,row,Nat.add_assoc]
  exact u.add 0 _ (fun _ hx => Or.inr (Or.inr (Or.inr (Or.inr (List.mem_singleton.mp hx)))))
private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | rfl
  · exact addr_within_sub he.outFits hd (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.storeFit hd (List.mem_range.mp hj))
  · exact Or.inr (Or.inl (addr_within_sub he.nodeFit hd (List.mem_range.mp hj)))
  · exact Or.inr (Or.inr (Or.inl (addr_within_sub he.slotFit hd (List.mem_range.mp hj))))
  · exact Or.inr (Or.inr (Or.inr (addr_within_sub he.epochFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))))

theorem pathByWords {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hb : e₁.base = e₂.base) (hs : e₁.cpu.reg 2 = e₂.cpu.reg 2)
    (st : ∀ d, d+8 ≤ a.extent → u64At m₁ (a.store+d) = u64At m₂ (a.store+d))
    (tgt : target m₁ a = target m₂ a) (idx : index m₁ a = index m₂ a) (ep : now m₁ a = now m₂ a) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have aux (fuel i : Nat) (live : i < a.size) :
      walkLog e₁ m₁ a fuel i = walkLog e₂ m₂ a fuel i := by
    induction fuel generalizing i with
    | zero => rfl
    | succ fuel ih =>
      have fit := bounds he live
      have hgt : height m₁ a i = height m₂ a i := by
        unfold height row
        rw [Nat.add_assoc]
        exact st _ (by omega)
      have par : parent m₁ a i = parent m₂ a i := by
        unfold parent row
        rw [Nat.add_assoc]
        exact st _ (by omega)
      by_cases lost : parent m₁ a i = missing
      · simp only [walkLog,walkLogRest,← par,hgt,CheckpointBlock.scaled,tgt,ite_eq_left lost,missLog,finishLog,readLog,writeLog,quiet,pcAt,hb,hs]
      have step := ih _ (Nat.lt_trans ((he.order i live).resolve_left lost) live)
      simp only [walkLog,walkLogRest,← par,hgt,CheckpointBlock.scaled,tgt,ite_eq_right lost,step,missLog,finishLog,readLog,writeLog,quiet,pcAt,hb,hs]
  have first := aux a.size _ he.current
  have fit := bounds he he.current
  have ht : height m₁ a (index m₁ a) = height m₂ a (index m₁ a) := by
    unfold height row
    rw [Nat.add_assoc]
    exact st _ (by omega)
  have jr : realized m₁ a = realized m₂ a := by
    unfold realized row
    rw [← idx,Nat.add_assoc]
    exact st _ (by omega)
  have jp : pulled m₁ a = pulled m₂ a := by
    unfold pulled row
    rw [← idx,Nat.add_assoc]
    exact st _ (by omega)
  have jt : justified m₁ a = justified m₂ a := by
    unfold offset start at fit
    exact st _ (by omega)
  have be : blockEpoch m₁ a = blockEpoch m₂ a := by
    unfold blockEpoch
    rw [← idx,ht]
  have so : source m₁ a = source m₂ a := by rw [source,source,jp,jr,be,ep]
  simp only [footprint,checkLog,finishCheck,tailLog,jt,so,ep,be,CheckpointBlock.high,tgt,← idx,first,missLog,finishLog,readLog,writeLog,quiet,pcAt,hb,hs]

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have st (d : Nat) (hd : d+8 ≤ a.extent) :
      u64At m₁ (a.store+d) = u64At m₂ (a.store+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.store+d+j) = addr (a.store+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (addr_within_sub he.storeFit hd hj)
  have nd (d : Nat) (hd : d+8 ≤ 8) :
      u64At m₁ (a.node+d) = u64At m₂ (a.node+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.node+d+j) = addr (a.node+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inl (addr_within_sub he.nodeFit hd hj))
  have sl (d : Nat) (hd : d+8 ≤ 40) :
      u64At m₁ (a.slot+d) = u64At m₂ (a.slot+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.slot+d+j) = addr (a.slot+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inr (Or.inl (addr_within_sub he.slotFit hd hj)))
  have tgt : target m₁ a = target m₂ a := sl 0 (by decide)
  have idx : index m₁ a = index m₂ a := nd 0 (by decide)
  have ep : now m₁ a = now m₂ a := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.epoch+j) = addr a.epoch + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inr (Or.inr (addr_within_sub he.epochFit (by decide : 0+8 ≤ 8) hj)))
  exact pathByWords he hp.1 hp.2.2.2.2.2.2.1 st tgt idx ep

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
abbrev ControlTrace := Lantern.Reference.ViableLeaf.ControlTrace machine controlExecution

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
private def wArgs : Args := ⟨⟨.minimal, .gloas, 0x80190000, 0x80192000, 0x80190040, 0x80194008, 2552, 1⟩,0x80193000⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 248 then linkedByte .minimalG (p.toNat - 0x8018f280)
  else if p.toNat = 0x80190000 then 248 else
  if p.toNat = 0x80190001 then 9 else
  if p.toNat = 0x80190108 then 176 else
  if p.toNat = 0x80190109 then 8 else
  if p.toNat = 0x80190110 then 1 else
  if p.toNat = 0x80190118 then 248 else
  if p.toNat = 0x80190119 then 9 else
  if 0x80190900 ≤ p.toNat ∧ p.toNat < 0x80190908 then 255 else 0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80194020 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80194020)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80194030 else if i = 2 then 0x80194020
    else if i = 10 then addr wArgs.store else if i = 11 then addr wArgs.node
    else if i = 12 then addr wArgs.epoch else if i = 13 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 248
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimalG wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 248 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 248 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 248 at hq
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
  have hcode : ∀ i < 248, (wMemory) (base + addr i) = linkedByte .minimalG i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 248 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
    refine ⟨?_,rfl,rfl,by unfold Fits;decide,by decide,by unfold Apart;decide⟩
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
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 248 at h
      omega
    · intro q hq
      change 0x80194020 - 0 ≤ q.toNat ∧ q.toNat < 0x80194020 at hq
      omega
    · intro q hq
      change Within 0x80190000 2552 q ∨ Within 0x80192000 8 q ∨ Within 0x80190040 40 q ∨ Within 0x80193000 8 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change 0x80194008 ≤ q.toNat ∧ q.toNat < 0x80194008 + 8 at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_viable_leaf

namespace Lantern.RISCV64.lantern_viable_leaf

abbrev machine := Lantern.Proofs.RISCV64.lantern_viable_leaf.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_viable_leaf.stepBound

theorem equal : Lantern.Reference.ViableLeaf.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_viable_leaf.equal

theorem publicTrace : Lantern.Reference.ViableLeaf.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_viable_leaf.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ViableLeaf.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_viable_leaf.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_viable_leaf.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_viable_leaf.controlTrace

end Lantern.RISCV64.lantern_viable_leaf
