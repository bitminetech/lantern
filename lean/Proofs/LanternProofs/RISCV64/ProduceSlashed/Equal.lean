import LanternProofs.RISCV64.ProduceSlashed.Safety

noncomputable section
namespace Lantern.Proofs.RISCV64.ProduceSlashed

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Record} {rs : List Record}

theorem allowed {l} (hs : Safe e a l) (w : Bool) (q : Lantern.Reference.Address)
    (inside : q ∈ dataBytes e w l) : Within a.out 8 q ∨ (w = false ∧ Readable a q) := by
  obtain ⟨raw, exposed⟩ := List.mem_filter.mp inside
  obtain ⟨d, belongs, hq⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd, kind⟩ := List.mem_filter.mp belongs
  obtain ⟨ev,hev,access⟩ := List.mem_flatMap.mp hd
  rw [← beq_iff_eq.mp kind]
  rcases (hs ev hev).2.2 d access q hq with bad | ok
  · simp [bad] at exposed
  · exact ok

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hs,len⟩ := safety he ha
  obtain ⟨t,walk,retOk,res,frame⟩ := execution e m a he ha
  have ex : e.execRun e.sail e.cpu t.sail t.cpu (events e m a) := by rw [ha.1.execRun];exact walk
  refine ⟨⟨t,project e t.cpu (events e m a),events e m a,ex,rfl⟩,?_⟩
  intro f run hx
  obtain ⟨l,hw,rfl⟩ := hx
  rw [ha.1.execRun] at hw
  obtain ⟨sail,cpu,rfl⟩ := Walk.unique hw walk
  have eq : f = t := by
    change Final at f
    cases f;cases t;congr
  subst f
  refine ⟨⟨res,?_,?_,fun q hw _ ns => frame q ns hw,
    fun _ _ h => h.elim,fun _ => rfl,?_,?_,len,rfl⟩,retOk⟩
  · intro q hq
    rcases allowed hs true q hq with ok | ⟨bad,_⟩
    · exact .inl ok
    · contradiction
  · intro q hq
    rcases allowed hs false q hq with ok | ⟨_,ok⟩
    · exact .inr (.inl ok)
    · exact .inl ok
  · intro name hname
    obtain ⟨ev,hev,eq⟩ := List.mem_filterMap.mp (show name ∈ calls e (events e m a) from hname)
    rcases (hs ev hev).2.1 with h | h
    · rw [h] at eq;contradiction
    · rw [h,Option.map_some,ha.1.name] at eq
      exact List.mem_singleton.mpr (Option.some.inj eq).symm
  · apply stackUse_le_of_all
    intro ev hev
    rcases (hs ev hev).1 with h | h
    · rw [h,lowEq ha,show e.cpu.reg 2 - (e.cpu.reg 2#5-96) = 96#64 by bv_omega]
      exact Nat.le_refl _
    · rw [h,BitVec.sub_self];exact Nat.zero_le _

theorem sameEvents {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ q, spec.readable m₁ a q → ¬spec.secret m₁ a q → m₁ q = m₂ q) :
    events e₁ m₁ a = events e₂ m₂ a := by
  have base := hp.1
  have sp := hp.2.2.2.2.2.2.1
  have sp2 : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := sp
  have lo : low e₁ = low e₂ := by simp only [low,bottom,top,sp2]
  have fr : row e₁ = row e₂ := by unfold row;rw [base]
  have pa : pairEvent e₁ = pairEvent e₂ := by
    funext i w n
    simp only [pairEvent,slot,lo,fr,bottom,top,sp2]
  have call : callEvent e₁ = callEvent e₂ := by simp only [callEvent,target,lo,base]
  have tr {p rs} (cur : Cursor m₁ a p rs) : trace e₁ m₁ a p rs = trace e₂ m₂ a p rs := by
    induction rs generalizing p with
    | nil => simp only [trace,quiet,fr,lo]
    | cons z rs ih =>
      have tst : testEvents e₁ m₁ a p z = testEvents e₂ m₂ a p z := by
        by_cases hk : z.kind = 6
        · have eq : nestedLog e₁ m₁ a p z = nestedLog e₂ m₂ a p z := by
            have ent := (cur.invoke he (Input.initial ..) hk).1
            apply ProduceInSlashing.sameLogAt (e₁ := view e₁) (e₂ := view e₂) ent
              (congrArg (fun b => b + addr 240) base) ((viewSp e₁).trans (lo.trans (viewSp e₂).symm))
            exact fun q hq _ => hm q (cur.covers he hk hq) (fun h => h)
          simp only [testEvents,propEvents,attEvents,eq,quiet,rd,rwEvent,call,fr,lo]
        simp only [testEvents,ite_eq_right hk,propEvents,quiet,rd,rwEvent,fr,lo]
      rw [trace,trace,tst,ih cur.next]
      simp only [advanceEvents,quiet,rd,rwEvent,fr,lo]
  simp only [events,tr (Cursor.startAt he),prologue,restoreEvents,initEvents,finalEvents,
    quiet,rd,rwEvent,fr,pa,base,sp,lo]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_,hw₁,_⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_,hw₂,_⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁,hx₁,rfl⟩ := ex₁
  obtain ⟨t₂,hx₂,rfl⟩ := ex₂
  rw [ha₁.1.execRun] at hx₁
  rw [ha₂.1.execRun] at hx₂
  rw [(Walk.unique hx₁ hw₁).2.2,(Walk.unique hx₂ hw₂).2.2]
  have hs := (safety he₁ ha₁).1
  rw [← sameEvents he₁ hp hm]
  generalize events e₁ m₁ a = l at hs ⊢
  have hd (w : Bool) : dataBytes e₁ w l = dataBytes e₂ w l := by
    simp only [dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.2.1]
  refine ⟨hd false,hd true,?_,rfl,rfl⟩
  change calls e₁ l = calls e₂ l
  clear hd
  unfold calls
  induction l with
  | nil => rfl
  | cons ev tail ih =>
    obtain ⟨hv,ht⟩ := safeCons.mp hs
    rw [List.filterMap_cons,List.filterMap_cons,ih ht]
    rcases hv.2.1 with eq | eq
    · rw [eq];rfl
    · have h : target e₁ = target e₂ := by unfold target;rw [hp.1]
      simp only [eq,Option.map_some,ha₁.1.name,show e₂.calleeName (target e₁) = "lantern_produce_in_slashing" by rw [h,ha₂.1.name]]

def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace := Lantern.Reference.ProduceSlashed.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem hex₁ hex₂
  obtain ⟨es₁, hw₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, rfl⟩ := hex₂
  obtain ⟨_,w₁,_⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_,w₂,_⟩ := execution e₂ m₂ a he₂ ha₂
  rw [ha₁.1.execRun] at hw₁
  rw [ha₂.1.execRun] at hw₂
  have h₁ := (Walk.unique hw₁ w₁).2.2
  have h₂ := (Walk.unique hw₂ w₂).2.2
  change Env at e₁ e₂
  rw [h₁, h₂]
  exact congrArg (List.map Event.pc) (sameEvents he₁ hpub hmem)

end Lantern.Proofs.RISCV64.ProduceSlashed
