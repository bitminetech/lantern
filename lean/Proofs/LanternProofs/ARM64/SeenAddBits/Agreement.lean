import LanternProofs.ARM64.SeenAddBits.Safety

namespace Lantern.ARM64.SeenAddBits

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBits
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
  have hs := safety e he
  have runOK := execute he ha
  generalize footprint e m a = l at hs runOK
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





private theorem shared {m f : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (hm : ∀ p, contract.readable m a p → ¬contract.secret m a p → m p = f p) :
    dest m a = dest f a := by
  have hf := he.geom.extentFits
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  unfold Fits at hf
  have hd (j : Nat) (le : j+8 ≤ 112) : u64At m (a.seen+j) = u64At f (a.seen+j) :=
    wordCongr (by unfold Fits;omega) (fun q hq => hm _ (he.header le hq) (by exact id))
  rw [dest,dest,table,table,count,count,hd 24 (by decide),hd 32 (by decide)]

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hp : SamePublic e₁ e₂) (sh : dest m₁ a = dest m₂ a) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have go (i n : Nat) : loopLog e₁ m₁ a i n = loopLog e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [loopLog,quiet,readLog,writeLog,octetLog,pcAt,hp.1,hp.2.2.2.2.2.1,sh]
    | succ n ih =>
      rw [loopLog,loopLog,ih]
      simp only [quiet,readLog,writeLog,octetLog,pcAt,hp.1,hp.2.2.2.2.2.1,sh]
  rw [footprint,footprint,go]
  simp only [introLog,copyLog,spanLog,pairLog,quiet,readLog,writeLog,octetLog,pcAt,hp.1,hp.2.2.2.2.2.1,sh]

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
  have sh := shared (show Entry m₁ a from he₁) hm
  exact publicOf hp ex₁ ex₂ (execute he₁ ha₁) (execute he₂ ha₂)
    (sameLog hp sh) (safety e₁ he₁).silent (safety e₂ he₂).silent

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.SeenAddBits.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  have sh := shared (show Entry m₁ a from he₁) hm
  obtain ⟨_, hw₁, _⟩ := execute he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execute he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog hp sh)

end Lantern.ARM64.SeenAddBits
