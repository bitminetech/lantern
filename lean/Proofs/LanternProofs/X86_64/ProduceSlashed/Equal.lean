import LanternProofs.X86_64.ProduceSlashed.Safety
namespace Lantern.X86_64.ProduceSlashed

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceSlashed Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

theorem allowed {obs : List (Cpu × Instr)} {l : Path}
    (hs : Safe e a l) (data : accessList obs = l.data) (w : Bool) (q : Val)
    (hq : q ∈ dataBytes e w obs) : Within a.out 8 q ∨ (w = false ∧ Readable a q) := by
  obtain ⟨raw,exposed⟩ := List.mem_filter.mp hq
  obtain ⟨d,belongs,inside⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd,kind⟩ := List.mem_filter.mp belongs
  rw [← beq_iff_eq.mp kind]
  rcases hs.1 d (data ▸ hd) q inside with bad | ok
  · simp [bad] at exposed
  · exact ok

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  have hrun := execution e m a he ha
  obtain ⟨safe,len⟩ := safety ha he
  generalize allPath e m a = l at hrun safe len
  obtain ⟨f,hr,hcl,habi,res,frame,hacc,hc,hsp⟩ := hrun
  refine ⟨⟨f,project e f l.ops,⟨l.ops,hr,hcl,rfl⟩⟩,?_⟩
  intro f' run ⟨tr',hr',hcl',hrun'⟩
  obtain ⟨rfl,rfl⟩ := closes_unique hr hcl hr' hcl'
  rw [hrun']
  refine ⟨⟨res,?_,?_,fun q hq _ => frame q hq,fun _ _ h => h.elim,fun _ => rfl,?_,
    stackUse_le_of_all e _ 104 hsp,len,rfl⟩,habi⟩
  · intro q hq
    rcases allowed safe hacc true q hq with ok | ⟨bad,_⟩
    · exact .inl ok
    · contradiction
  · intro q hq
    rcases allowed safe hacc false q hq with ok | ⟨_,ok⟩
    · exact .inr (.inl ok)
    · exact .inl ok
  · intro name hname
    exact List.mem_singleton.mpr (safe.2 _ (hc ▸ hname))

private theorem sameData {e₁ e₂ : Env} {l₁ l₂ : List (Cpu × Instr)}
    (hpub : SamePublic e₁ e₂) (hacc : accessList l₁ = accessList l₂) (w : Bool) :
    dataBytes e₁ w l₁ = dataBytes e₂ w l₂ := by
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  unfold dataBytes
  rw [hacc]
  simp only [stack, stackLow, code, base, text, bound, sp]
  rfl


theorem samePath {e₁ e₂ : Env} {m₁ m₂ : Memory}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ q, spec.readable m₁ a q → ¬spec.secret m₁ a q → m₁ q = m₂ q) :
    allPath e₁ m₁ a = allPath e₂ m₂ a := by
  have base := hp.1
  have rsp : sp e₁ = sp e₂ := hp.2.2.2.2.2.1
  have tr {p rs} (cur : Cursor m₁ a p rs) : trace e₁ m₁ a p rs = trace e₂ m₂ a p rs := by
    induction rs generalizing p with
    | nil => simp only [trace,zeroPath,base]
    | cons z rs ih =>
      have tst : testPath e₁ m₁ a p z = testPath e₂ m₂ a p z := by
        by_cases hk : z.kind = 6
        · have ent := (cur.invoke he (Input.initial ..) hk).1
          have eq : calleeLog e₁ m₁ a p z = calleeLog e₂ m₂ a p z ∧
              calleeData e₁ m₁ a p z = calleeData e₂ m₂ a p z := by
            apply ProduceInSlashing.samePath ent
            · change target e₁ = target e₂;unfold target;rw [base]
            · rw [viewSp,viewSp,slot,slot,rsp]
            · exact fun q hq _ => hm q (cur.covers he hk hq) (fun h => h)
          simp only [testPath,propPath,firstPath,secondPath,attPath,callPath,callData,eq.1,eq.2,slot,rsp,base]
        simp only [testPath,ite_eq_right hk,propPath,firstPath,secondPath,base]
      rw [trace,trace,tst,ih cur.next]
      simp only [advancePath,onePath,base]
  simp only [allPath,tr (Cursor.startAt he),initPath,finishPath,pushData,slot,rsp,base]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  have u := execution e₁ m₁ a he₁ ha₁
  have v := execution e₂ m₂ a he₂ ha₂
  rw [← samePath he₁ hpub hm] at v
  generalize allPath e₁ m₁ a = l at u v
  obtain ⟨_,hw₁,hcl₁,_,_,_,hacc₁,hc₁,_⟩ := u
  obtain ⟨_,hw₂,hcl₂,_,_,_,hacc₂,hc₂,_⟩ := v
  obtain ⟨l₁, hr₁, hclose₁, hp₁⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, hp₂⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  have heq := hacc₁.trans hacc₂.symm
  rw [hp₁, hp₂]
  exact ⟨sameData hpub heq false, sameData hpub heq true, hc₁.trans hc₂.symm, rfl,
    rfl⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ l, Run e.fetch e.cpu l f ∧ closes 0 l = true ∧ pcs = l.map Prod.fst

abbrev ControlTrace : Prop := Lantern.Reference.ProduceSlashed.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hm hx₁ hx₂
  obtain ⟨q₁, hw₁, hcl₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨q₂, hw₂, hcl₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨l₁, hr₁, hclose₁, rfl⟩ := hx₁
  obtain ⟨l₂, hr₂, hclose₂, rfl⟩ := hx₂
  obtain ⟨rfl, rfl⟩ := closes_unique hw₁ hcl₁ hr₁ hclose₁
  obtain ⟨rfl, rfl⟩ := closes_unique hw₂ hcl₂ hr₂ hclose₂
  exact congrArg (List.map Prod.fst) (congrArg Path.ops (samePath he₁ hpub hm))


end Lantern.X86_64.ProduceSlashed
