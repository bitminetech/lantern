import LanternProofs.ARM64.SidecarFulu.Scope

namespace Lantern.Proofs.ARM64.SidecarFulu

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false


variable {e : Env} {a : Args} {m : Lantern.Reference.Memory}
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (get r put getPutSame getPutOther getNext getPc regOp cmpStep subC subZ movZ movZStep)
open Lantern.ARM64.SidecarGloas (field loadField getPS apartReg)


def stepBound (_ : Lantern.Reference.Memory) (_ : Args) := 244

def machine : Lantern.Contract.Machine Args where
  Env := Env × BitVec 64
  Final := State
  admissible z m a := Admit z.1 m a ∧ Layout z.1 a z.2
  stack z := stack z.1
  exec z := Exec z.1
  returned z f := Returned z.1 f ∧ floatingState f = floatingState z.1.state
  samePublic z w := SamePublic z.1 w.1 ∧ z.2 = w.2

theorem lengthBound {o : Outcome} {c : BitVec 64} {xs : List Event}
    (obs : o ≠ .high → o ≠ .empty → Observed e m a c xs) :
    (trace e a c xs o).length ≤ stepBound m a := by
  cases o <;> simp [trace,startTrace,saveTrace,endTrace,restoreTrace,returnTrace,checks,
    setupTrace,postTrace,stepBound]
  all_goals have := (obs (by decide) (by decide)).bound;omega

theorem equal : contract.Equal .arm64 stepBound machine := by
  intro z m a entry adm
  obtain ⟨ha,l⟩ : Admit z.1 m a ∧ Layout z.1 a z.2 := adm
  obtain ⟨hf,he⟩ := entry
  obtain ⟨xs,obs,f,walk,ret,fp,status,val,frame⟩ := execution ha l hf he
  have hk := traceOk ha he hf l (outcome m a) obs
  have len := lengthBound obs
  generalize trace z.1 a z.2 xs (outcome m a) = ev at walk hk len
  let e := z.1
  refine ⟨⟨f,project e f ev,ev,walk,rfl⟩,?_⟩
  intro t run ex
  obtain ⟨tr,hw,rfl⟩ := ex
  obtain ⟨te,heq⟩ := DWalk.unique hw walk
  subst t
  subst tr
  have hdata (write : Bool) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e write ev) :
      if write then Within a.out 8 p else readable m a p := by
    unfold dataBytes at hp
    obtain ⟨hin, hskip⟩ := List.mem_filter.mp hp
    obtain ⟨d, hds, hdp⟩ := List.mem_flatMap.mp hin
    obtain ⟨hd, hdw⟩ := List.mem_filter.mp hds
    have hn : ¬stack e p := by
      intro h
      simp [h] at hskip
    have dw : d.write = write := beq_iff_eq.mp hdw
    simpa only [dw] using (hk.2 d hd p hdp).resolve_left hn

  refine ⟨⟨⟨status,val⟩, fun p hp => .inl (hdata true p hp), fun p hp => .inl (hdata false p hp),
    fun p hw _ ns => frame p hw ns,fun _ _ h => h.elim,fun _ => rfl,?_,?_,len,rfl⟩,ret,fp⟩
  · intro c hc
    change c ∈ calls e ev at hc
    obtain ⟨x,hx,hname⟩ := List.mem_filterMap.mp hc
    rcases (hk.1 x hx).2 with hnone | hsome
    · simp [hnone] at hname
    · exact List.mem_singleton.mpr (Option.some.inj (hname.symm.trans hsome))
  · change stackUse e ev ≤ 128
    apply stackUse_le_of_all
    intro x hx
    rcases (hk.1 x hx).1 with h₀ | h₁
    · rw [h₀, BitVec.sub_self]
      decide
    · rw [h₁, ← initialFrameAddress ha]
      have he : e.state.sp - (e.state.sp + (-128#64)) = 128#64 := by bv_omega
      rw [he]
      decide

end Lantern.Proofs.ARM64.SidecarFulu
