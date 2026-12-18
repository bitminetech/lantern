import LanternProofs.ARM64.ProduceSlashed.Safety

namespace Lantern.ARM64.ProduceSlashed

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem stackBase low wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz saveFirst setFp savePair loadPair loadFirst iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i p : Nat}
  {z : Record} {rs : List Record}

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

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨hs,len⟩ := safety he ha
  obtain ⟨t,walk,retOk,status,mem⟩ := execution e m a he ha
  refine ⟨⟨t,project e t (events e m a),events e m a,walk,rfl⟩,?_⟩
  intro f run ex
  obtain ⟨l,hw,rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨⟨?_,mem.correct⟩,?_,?_,fun q hw _ ns => mem.outside q ns hw,
    fun _ _ h => h.elim,fun _ => rfl,?_,?_,len,rfl⟩,retOk⟩
  · change (value f 0).toNat = _
    rw [status];rfl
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
    · rw [h,lowEq ha,show e.state.sp - (e.state.sp-96) = 96#64 by bv_omega]
      exact Nat.le_refl _
    · rw [h,BitVec.sub_self];exact Nat.zero_le _

theorem sameEvents {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ q, spec.readable m₁ a q → ¬spec.secret m₁ a q → m₁ q = m₂ q) :
    events e₁ m₁ a = events e₂ m₂ a := by
  have base := hp.1
  have sp := hp.2.2.2.2.2.1
  have lo : low e₁ = low e₂ := by simp only [low,stackBase,sp]
  have fr : frameEvent e₁ = frameEvent e₂ := by unfold frameEvent;rw [base,lo]
  have pa : pairAccess e₁ = pairAccess e₂ := by funext w n;simp only [pairAccess,slot,stackBase,sp]
  have call : callEvent e₁ = callEvent e₂ := by simp only [callEvent,target,lo,base]
  have tr {p rs} (cur : Cursor m₁ a p rs) : trace e₁ m₁ a p rs = trace e₂ m₂ a p rs := by
    induction rs generalizing p with
    | nil => simp only [trace,quiet,fr]
    | cons z rs ih =>
      have tst : testEvents e₁ m₁ a p z = testEvents e₂ m₂ a p z := by
        by_cases hk : z.kind = 6
        · have eq : nestedLog e₁ m₁ a p z = nestedLog e₂ m₂ a p z := by
            have ent := (cur.invoke he (Input.initial ..) hk).1
            apply ProduceInSlashing.sameLogAt ent (congrArg (fun b => b+192) base) lo
            exact fun q hq _ => hm q (cur.covers he hk hq) (fun h => h)
          simp only [testEvents,propEvents,attEvents,eq,quiet,rd,rwEvent,call,fr]
        simp only [testEvents,ite_eq_right hk,propEvents,quiet,rd,rwEvent,fr]
      rw [trace,trace,tst,ih cur.next]
      simp only [advanceEvents,quiet,rd,rwEvent,fr]
  simp only [events,tr (Cursor.startAt he),saveEvents,restoreEvents,initEvents,finalEvents,
    quiet,rd,rwEvent,fr,pa,base,sp]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_,hw₁,_⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_,hw₂,_⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁,hx₁,rfl⟩ := ex₁
  obtain ⟨t₂,hx₂,rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2,(DWalk.unique hx₂ hw₂).2]
  have hs := (safety he₁ ha₁).1
  rw [← sameEvents he₁ hp hm]
  generalize events e₁ m₁ a = l at hs ⊢
  have hd (w : Bool) : dataBytes e₁ w l = dataBytes e₂ w l := by
    simp only [dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1]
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

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.ProduceSlashed.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameEvents he₁ hp hm)

end Lantern.ARM64.ProduceSlashed
