import LanternProofs.ARM64.SeenFindKey.Safety

namespace Lantern.ARM64.SeenFindKey

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenProbe
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry .find m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq

  exact hs.accesses _ hx j (List.mem_range.mp hj)

theorem equal : contract.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨n,_,_,p,lt⟩ := seek (show Entry .find m a from he)
  have hs := safety e he p lt
  have runOK := execution he ha p
  generalize footprint e m a n = l at hs runOK
  obtain ⟨t,walk,retOk,out,frame⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨out, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => frame q hq,
    fun bad _ _ => (bad out.1).elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)



private theorem slotsShared {m₁ m₂ : Lantern.Reference.Memory} (he : Entry .find m₁ a)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    slots m₁ a = slots m₂ a := by
  have fit := he.geom.extentFits
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  unfold Fits at fit
  apply GetMaxPayloadGasLimit.readLE_congr
  intro i hi
  apply hm _ (he.header (by decide : 88+8 ≤ 112) ?_) (by exact id)
  unfold Within addr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hp : SamePublic e₁ e₂) (sh : Shared m₁ m₂ a)
    {last : Lantern.Reference.Address} {ans : Nat} (p : Seek .find m₁ a (start m₁ a) n last ans) :
    footprint e₁ m₁ a n = footprint e₂ m₂ a n := by
  have cmp (h) (hn : pos m₁ a h ≠ 0) : compareLog e₁ m₁ a h = compareLog e₂ m₂ a h := by
    simp only [compareLog,sh.same h hn 0 (by decide),sh.same h hn 8 (by decide),
      sh.same h hn 16 (by decide),pairLog,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.1,sh.item]
  have go {h t : Lantern.Reference.Address} {j v : Nat} (w : Seek .find m₁ a h j t v) :
      loopLog e₁ m₁ a h j = loopLog e₂ m₂ a h j := by
    induction w with
    | @empty h z =>
      have z' : pos m₂ a h = 0 := by rw [← sh.pos,z]
      simp only [loopLog,z,z',↓reduceIte,probeLog,foundLog,emptyLog,publishLog,advanceLog,quiet,writeLog,readLog,shortLog,pcAt,hp.1,hp.2.2.2.2.2.1,sh.cell]
    | @found h _ hn _ =>
      have hn' : pos m₂ a h ≠ 0 := by rwa [← sh.pos]
      simp only [loopLog,hn,hn',↓reduceIte,cmp h hn,probeLog,foundLog,emptyLog,publishLog,advanceLog,quiet,writeLog,readLog,shortLog,pcAt,hp.1,hp.2.2.2.2.2.1,sh.cell]
    | @more h _ _ _ hn _ _ ih =>
      rw [loopLog,loopLog,ih,sh.next,cmp h hn]
      simp only [probeLog,foundLog,emptyLog,publishLog,advanceLog,quiet,writeLog,readLog,shortLog,pcAt,hp.1,hp.2.2.2.2.2.1,sh.cell]
  rw [footprint,footprint,go p,sh.start]
  simp only [introLog,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

private theorem publicOf {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    {f₁ f₂ : State} {r₁ r₂ : Lantern.Contract.Run} {t₁ t₂ : List Event} (hp : SamePublic e₁ e₂)
    (hx₁ : machine.exec e₁ f₁ r₁) (hx₂ : machine.exec e₂ f₂ r₂)
    (u : Runs e₁ m₁ a e₁.state t₁) (v : Runs e₂ m₂ a e₂.state t₂)
    (same : t₁ = t₂) (hs : calls e₁ t₁ = []) (ht : calls e₂ t₂ = []) :
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
    r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps := by
  obtain ⟨_,hw₁,_⟩ := u
  obtain ⟨_,hw₂,_⟩ := v
  obtain ⟨l₁, hx₁, rfl⟩ := hx₁
  obtain ⟨l₂, hx₂, rfl⟩ := hx₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have hd (w : Bool) : dataBytes e₁ w t₁ = dataBytes e₂ w t₂ := by
    simp only [same,dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1]
  exact ⟨hd false,hd true,hs.trans ht.symm,
    rfl,congrArg List.length same⟩

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨n,t,vv,p,lt⟩ := seek (show Entry .find m₁ a from he₁)
  have sh := shared (show Entry .find m₁ a from he₁) hm
  have p' := p.transfer sh
  rw [sh.start] at p'
  have lt' : n < slots m₂ a := by rw [← slotsShared he₁ hm];exact lt
  exact publicOf hp ex₁ ex₂ (execution he₁ ha₁ p) (execution he₂ ha₂ p')
    (sameLog hp sh p) (safety e₁ he₁ p lt).silent (safety e₂ he₂ p' lt').silent

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.SeenFindKey.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨n,t,vv,p,lt⟩ := seek (show Entry .find m₁ a from he₁)
  have sh := shared (show Entry .find m₁ a from he₁) hm
  have p' := p.transfer sh
  rw [sh.start] at p'
  have lt' : n < slots m₂ a := by rw [← slotsShared he₁ hm];exact lt
  obtain ⟨_, hw₁, _⟩ := execution he₁ ha₁ p
  obtain ⟨_, hw₂, _⟩ := execution he₂ ha₂ p'
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog hp sh p)

end Lantern.ARM64.SeenFindKey
