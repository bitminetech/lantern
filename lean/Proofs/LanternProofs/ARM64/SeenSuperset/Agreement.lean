import LanternProofs.ARM64.SeenSuperset.Safety

namespace Lantern.ARM64.SeenSuperset

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenSuperset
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

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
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
  obtain ⟨xs,ans,p⟩ := scan m a (Nat.zero_le _)
  have hs := safety e he p
  have runOK := execution he ha p
  generalize footprint e m a xs ans = l at hs runOK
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




attribute [local irreducible] u64At readLE same Matches in
private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hp : SamePublic e₁ e₂) (sh : Shared m₁ m₂ a)
    {xs : List Nat} {ans : Nat} (p : Scan m₁ a 0 xs ans) :
    footprint e₁ m₁ a xs ans = footprint e₂ m₂ a xs ans := by
  have cmp (i) (hi : i < count m₁ a) : compareLog e₁ m₁ a i = compareLog e₂ m₂ a i := by
    simp only [compareLog,pairLog,sh.row,quiet,readLog,writeLog,rb,pcAt,hp.1,hp.2.2.2.2.2.1,
      sh.same i hi 0 (by decide) (a.selector+0) (by omega),
      sh.same i hi 40 (by decide) (a.selector+8) (by omega),
      sh.same i hi 48 (by decide) (a.selector+16) (by omega),
      sh.same i hi 56 (by decide) (a.selector+24) (by omega),
      sh.same i hi 8 (by decide) (a.root+0) (by omega),
      sh.same i hi 16 (by decide) (a.root+8) (by omega),
      sh.same i hi 24 (by decide) (a.root+16) (by omega)]
  have bits (i v j k) : byteLog e₁ m₁ a i v j k = byteLog e₂ m₂ a i v j k := by
    induction k generalizing j with
    | zero => simp only [byteLog,checkLog,sh.row,quiet,readLog,writeLog,rb,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ k ih =>
      rw [byteLog,byteLog,ih]
      simp only [checkLog,sh.row,quiet,readLog,writeLog,rb,pcAt,hp.1,hp.2.2.2.2.2.1]
  have go {i v : Nat} {l : List Nat} (w : Scan m₁ a i l v) :
      loopLog e₁ m₁ a v i l = loopLog e₂ m₂ a v i l := by
    induction w with
    | done => simp only [loopLog,spanLog,foundLog,emptyLog,advanceLog,quiet,readLog,writeLog,rb,pcAt,hp.1,hp.2.2.2.2.2.1]
    | skip hi _ _ ih | fail hi _ _ _ ih =>
      simp only [loopLog,cmp _ hi,sh.matchEq hi,bits,ih,spanLog,foundLog,emptyLog,advanceLog,quiet,readLog,writeLog,rb,pcAt,hp.1,hp.2.2.2.2.2.1]
    | hit hi _ _ =>
      simp only [loopLog,cmp _ hi,sh.matchEq hi,bits,↓reduceIte,true_and,spanLog,foundLog,emptyLog,advanceLog,quiet,readLog,writeLog,rb,pcAt,hp.1,hp.2.2.2.2.2.1]
  rw [footprint,footprint,go p]
  simp only [introLog,quiet,readLog,writeLog,rb,pcAt,hp.1,hp.2.2.2.2.2.1]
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
  obtain ⟨xs,ans,p⟩ := scan m₁ a (Nat.zero_le _)
  have sh := shared (show Entry m₁ a from he₁) hm
  have p' := p.transfer sh
  exact publicOf hp ex₁ ex₂ (execution he₁ ha₁ p) (execution he₂ ha₂ p')
    (sameLog hp sh p) (safety e₁ he₁ p).silent (safety e₂ he₂ p').silent

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.SeenSuperset.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨xs,ans,p⟩ := scan m₁ a (Nat.zero_le _)
  have sh := shared (show Entry m₁ a from he₁) hm
  have p' := p.transfer sh
  obtain ⟨_, hw₁, _⟩ := execution he₁ ha₁ p
  obtain ⟨_, hw₂, _⟩ := execution he₂ ha₂ p'
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog hp sh p)

end Lantern.ARM64.SeenSuperset
