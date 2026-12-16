import LanternProofs.ARM64.SidecarGloas.Execution


namespace Lantern.ARM64.SidecarGloas

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144


private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses, x = ⟨true,addr a.out,8⟩ ∨

    x = ⟨false,addr (a.sidecar+8),8⟩ ∨ x = ⟨false,addr (a.sidecar+24),8⟩ ∨
    x = ⟨false,addr (a.source+208),8⟩ ∨ x = ⟨false,addr (a.sidecar+40),8⟩
  steps : l.length ≤ fuel

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_ : contract.entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  unfold footprint
  cases route m a <;> refine ⟨?_,rfl,?_,by simp [stepBound,events,finishLog]⟩
  all_goals
    intro x hx
    simp [events,finishLog,rd,quiet] at hx
    repeat' first | (solve | simp) | (subst x; simp [rd,quiet]) | rcases hx with rfl|hx

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : contract.entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have side : sideBytes a = 48 := by simp [sideBytes,he.1]
  have src : sourceBytes a = 216 := by simp [sourceBytes,he.1]
  rcases hs.accesses _ hx with rfl|rfl|rfl|rfl|rfl
  · exact addr_within_sub he.2.outFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.2.sideFit (by omega : 8+8 ≤ sideBytes a) (List.mem_range.mp hj))
  · exact Or.inl (addr_within_sub he.2.sideFit (by omega : 24+8 ≤ sideBytes a) (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub he.2.sourceFit (by omega : 208+8 ≤ sourceBytes a) (List.mem_range.mp hj))
  · exact Or.inl (addr_within_sub he.2.sideFit (by omega : 40+8 ≤ sideBytes a) (List.mem_range.mp hj))

theorem equal : contract.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he.1 he.2 ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,status,out,frame⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨⟨status,out⟩, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : contract.entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  unfold footprint
  rw [sameRoute he.2 he.1 (fun p h => hm p h (fun z => z))]
  cases route m₂ a <;> simp only [events,rd,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁.1 he₁.2 ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂.1 he₂.2 ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have same := sameLog he₁ hp hm
  have hs := (safety e₁ m₁ a he₁).silent
  have ht := (safety e₂ m₂ a he₂).silent
  generalize footprint e₁ m₁ a = l at hs same ⊢
  generalize footprint e₂ m₂ a = t at ht same ⊢
  have hd (w : Bool) : dataBytes e₁ w l = dataBytes e₂ w t := by
    simp only [same,dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1]
  exact ⟨hd false,hd true,hs.trans ht.symm,
    rfl,congrArg List.length same⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.VerifyDataColumnSidecar.ControlTrace contract machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁.1 he₁.2 ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂.1 he₂.2 ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

end Lantern.ARM64.SidecarGloas
