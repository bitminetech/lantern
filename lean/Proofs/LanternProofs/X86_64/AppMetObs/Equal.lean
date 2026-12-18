import LanternProofs.X86_64.AppMetObs.Walk
namespace Lantern.X86_64.AppMetObs

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppMetObs Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

open Lantern.Proofs.X86_64.lantern_metrics_observe
  (linkedCode instructions Placement path footprint pathPublic footprintPublic pathNoCalls
   pathCloses pathLength chosenPublic replay footprintPermitted)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.BalanceChurn
  (bytesLoaded_of_agree readSize_q_writeN_self run_mono step_call_rel run_append closes_call_compose)



theorem dataAllowed {obs : List (Cpu × Instr)}
    (ha : admitted e m a) (he : Entry m a) (hacc : accessList obs = accesses e m a)
    (write : Bool) (q : Val) (hq : q ∈ dataBytes e write obs) :
    if write then Writable a q else Readable a q := by
  unfold dataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  rw [← hwrite]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hj' := List.mem_range.mp hj
  have member := (List.mem_filter.mp hx).1
  rw [accesses,callData,List.mem_cons,List.mem_append,List.mem_singleton] at member
  rcases member with rfl | inner | rfl
  · have hs := addrSlot e 16 j ha.1.bound (by decide) hj'
    exact (by simp [hs] at outside)
  · have allowed := footprintPermitted (view e a) m a.plan he rfl inner
    have step := allowed _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
    rcases step with ok|st
    · exact ok
    · have hs := (childStack ha (viewSp (a:=a)) st).1
      exact (by simp [hs] at outside)
  · have hs := addrSlot e 0 j ha.1.bound (by decide) hj'
    simp [slot] at hs
    exact (by simp [hs] at outside)

private theorem lengthBound (e : Env) (m : Memory) (a : Args) :
    (trace e m a).length ≤ stepBound m a := by
  have len := pathLength (view e a) m a.plan
  change (path (view e a) m a.plan).length ≤ 97 at len
  simp only [trace,callPath,leave,calleeLog,List.length_append,List.length_cons,List.length_nil,stepBound]
  omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha

  have hrun := execution e m a he ha
  have len : (trace e m a).length ≤ stepBound m a := lengthBound e m a
  generalize trace e m a = tr at hrun len
  obtain ⟨f,hr,hcl,habi,hs,mem,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f tr,⟨tr,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']

  refine ⟨{ result := hs
            writes := fun q hq => Or.inl (dataAllowed ha he hacc true q hq)
            reads := fun q hq => Or.inl (dataAllowed ha he hacc false q hq)
            unchanged := fun q hq _ => mem q hq
            rollback := fun bad => (bad hs.1).elim
            noFailedEffects := fun _ => rfl
            calls := by change ∀ _, _ ∈ calls e _ → _; rw [hc]; simp [spec]
            effects := rfl
            stack := ?_
            steps := ?_ }, habi⟩
  · exact stackUse_le_of_all e _ 24 hsp
  · exact len

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl



private theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory} (a : Args) (hp : SamePublic e₁ e₂)
    (he : Entry m₁ a) (hm : ∀ q, Readable a q → ¬Writable a q → m₁ q = m₂ q) :
    trace e₁ m₁ a = trace e₂ m₂ a ∧ accesses e₁ m₁ a = accesses e₂ m₂ a := by
  obtain ⟨hb,_,_,_,_,hs,_⟩ := hp
  have hk := chosenPublic (a:=a.plan) (m₂:=m₂) he hm
  constructor
  · have eq : calleeLog e₁ m₁ a = calleeLog e₂ m₂ a := pathPublic rfl hk
    simp only [trace,callPath,displacement,leave,eq,hb]
  · have hs' : (view e₁ a).cpu.regs.get .rsp = (view e₂ a).cpu.regs.get .rsp := by
      simp only [viewSp,slot,sp,hs]
    have eq : calleeData e₁ m₁ a = calleeData e₂ m₂ a := footprintPublic hs' hk
    simp only [accesses,callData,eq,slot,sp,hs]

theorem publicTrace : spec.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂

  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  obtain ⟨ht,hd⟩ := samePath a hpub he₁ hm
  generalize trace e₁ m₁ a = t₁ at u ht
  generalize trace e₂ m₂ a = t₂ at v ht
  generalize accesses e₁ m₁ a = x₁ at u hd
  generalize accesses e₂ m₂ a = x₂ at v hd
  obtain ⟨_,hw₁,hcl₁,_,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,_,hacc₂,hc₂,_⟩ := v
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have heq := hacc₁.trans (hd.trans hacc₂.symm)
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl,
    congrArg List.length ht⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.AppMetObs.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (samePath a hpub he₁ hm).1


end Lantern.X86_64.AppMetObs
