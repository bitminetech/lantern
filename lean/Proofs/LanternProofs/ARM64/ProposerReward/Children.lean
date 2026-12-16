import LanternProofs.ARM64.ProposerReward.Enter

namespace Lantern.Proofs.ARM64.ProposerReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetProposerReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s : State}

theorem enter (h : Layout e a l) (v : Admit e m a) (ent : Entry m a) (pre : Pre e m a l s) :
    GetBaseReward.Entry s.mem.read8 (args e a) ∧
    ValidatorReward.Admit (child e l s) s.mem.read8 (args e a) ∧
    ValidatorReward.Layout (child e l s) (args e a) l.base := by
  have old : GetBaseReward.early (args e a) = true := by
    change decide (a.fork = .phase0) = true
    exact decide_eq_true ent.fork
  have eq : (args e a).preset = l.preset := h.preset.symm
  have lim : own a + (child e l s).stackBytes ≤ bound a := Nat.le_refl _
  have sub := stackSub (c:=child e l s) v pre lim
  have load : (child e l s).prog.CodeLoaded s.mem := by
    apply migrate (e:=e) (n:=4 * ValidatorReward.count true l.preset) h.loaded _ h.fits
      (fun p hp => (h.apart p hp).1) v pre
    simp only [ValidatorReward.linkedWords,Array.length_toList,ValidatorReward.callerLinkedArr_size]
  obtain ⟨ce,adm,sep,st,sc⟩ := admitCall h v ent (child e l s) pre rfl rfl lim load h.fits
    (fun q hq => (h.apart q hq).1)
  have bd : ValidatorReward.bound (args e a) = (child e l s).stackBytes := by
    rw [ValidatorReward.bound,old];rfl
  have link : (child e l s).prog = Program.ofWords (child e l s).base
      (ValidatorReward.linkedWords (GetBaseReward.early (args e a)) (args e a).preset
        (child e l s).base (ValidatorReward.target (args e a) l.base) l.root) := by
    rw [ValidatorReward.target,old,eq];rfl
  refine ⟨ce,⟨⟨rfl,rfl,_,_,link⟩,?_,bd.symm ▸ adm⟩,?_⟩
  · change 4 * ValidatorReward.count true l.preset = (Program.ofWords l.target
      (ValidatorReward.linkedWords true l.preset l.target l.callee l.root)).code.length
    rw [ofWords_code_length,ValidatorReward.linkedWords,Array.length_toList,ValidatorReward.callerLinkedArr_size]
  have ch := h.chain
  have noInc : GetBaseReward.early (args e a) = false → False := by rw [old];decide
  have early : GetBaseReward.early a = true := old
  refine ⟨h.preset,link,?_,fun _ => ch.rootReach early,
    fun k => (noInc k).elim,fun k => (noInc k).elim,fun k => (noInc k).elim,
    fun k => (noInc k).elim,fun k => (noInc k).elim,ch.rootName,?_,ch.rootFits,?_,
    ch.name,?_,ch.fits,ch.current,ch.atSlot,ch.n1,ch.n3,?_,?_,ch.fit1,ch.fit3,
    ch.sep1,ch.sep3,ch.sep13,?_,sep,st,sc⟩
  · exact ch.reach
  · exact migrate (e:=e) ch.rootLoaded rfl ch.rootFits
      (fun p hp => (h.rest p (.inr (.inr (.inr hp)))).1) v pre
  · intro p hp
    have away := (h.rest p (.inr (.inr (.inr hp)))).1
    exact ⟨fun z => away (sub p z),fun z => away (tmpIn v p z),(ch.rootApart p hp).2.2⟩
  · apply migrate (e:=e) (n:=l.toSite.extent) ch.loaded _ ch.fits
      (fun p hp => (h.rest p (.inl hp)).1) v pre
    unfold BaseReward.Site.extent lantern_get_total_active_balance.linkedWords lantern_get_total_active_balance.linkedArr
    simp [Array.set!]
  · exact migrate (e:=e) ch.l1 rfl ch.fit1 (fun p hp => (h.rest p (.inr (.inl hp))).1) v pre
  · exact migrate (e:=e) ch.l3 (by cases l.preset <;> rfl) ch.fit3
      (fun p hp => (h.rest p (.inr (.inr (.inl hp)))).1) v pre
  · intro p hp
    have away : ¬stack e p := by
      apply (h.rest p _).1
      rcases hp with u|u|u
      · exact .inl u
      · exact .inr (.inl u)
      · exact .inr (.inr (.inl u))
    exact ⟨fun z => away (sub p z),fun z => away (tmpIn v p z),(ch.images p hp).2.2⟩

end Lantern.Proofs.ARM64.ProposerReward
