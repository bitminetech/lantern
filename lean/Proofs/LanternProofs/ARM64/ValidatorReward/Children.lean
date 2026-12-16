import LanternProofs.ARM64.ValidatorReward.Enter

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s : State}

theorem balanceLoaded (h : Layout e a l) (v : Admit e m a) (pre : Pre e m a l s) :
    (child e l s).prog.CodeLoaded s.mem := by
  apply migrate (e := e) (n := l.toSite.extent) h.loaded _ h.fits
    (fun p hp => (h.images p (.inl hp)).1) v pre
  unfold BaseReward.Site.extent lantern_get_total_active_balance.linkedWords lantern_get_total_active_balance.linkedArr
  simp [Array.set!]

theorem childBound (a : Args) : own a + 64 ≤ bound a := by
  unfold own bound;cases early a <;> decide

theorem incBound (a : Args) (late : early a = false) : own a + 112 ≤ bound a := by
  unfold own bound;rw [late];decide

theorem enterBalance (h : Layout e a l) (v : Admit e m a) (ent : Entry m a) (pre : Pre e m a l s)
    (old : early a = true) :
    GetTotalActiveBalance.entry s.mem.read8 (args e a) ∧
    lantern_get_total_active_balance.machine.admissible (child e l s) s.mem.read8 (args e a) ∧
    lantern_get_total_active_balance.LinkedAt (child e l s) (args e a).preset l.epoch l.slot := by

  have sub := stackSub (c:=child e l s) v pre (childBound a)
  obtain ⟨ce,adm,sep,st,sc⟩ := admitCall h v ent (child e l s) pre
    (by rw [target,ite_eq_left old];rfl) rfl (childBound a) (balanceLoaded h v pre) h.fits
    (fun q hq => (h.images q (.inl hq)).1)
  have c1 := migrate (e := e) h.l1 (by rfl) h.fit1
    (fun p hp => (h.images p (.inr (.inl hp))).1) v pre
  have c3 := migrate (e := e) h.l3 (by cases l.preset <;> rfl) h.fit3
    (fun p hp => (h.images p (.inr (.inr hp))).1) v pre
  have eq : (args e a).preset = l.preset := h.preset.symm
  have lk : lantern_get_total_active_balance.LinkedAt (child e l s) (args e a).preset l.epoch l.slot := by
    rw [eq]
    exact ⟨rfl,h.current,h.atSlot,h.n1,h.n3,c1,c3,
      fun p hp hs => (h.images p (.inr (.inl hp))).1 (sub p hs),
      fun p hp hs => (h.images p (.inr (.inr hp))).1 (sub p hs),
      h.fit1,h.fit3,h.sep1,h.sep3,h.sep13⟩
  have cp : lantern_get_total_active_balance.HasCalleePreset (child e l s) (args e a).preset :=
    ⟨by rw [eq]; rfl,rfl,rfl,l.epoch,l.slot,lk⟩

  exact ⟨ce,⟨⟨⟨_,cp⟩,adm⟩,cp,sep,st,sc⟩,lk⟩

theorem enterInc (h : Layout e a l) (v : Admit e m a) (ent : Entry m a) (pre : Pre e m a l s)
    (late : early a = false) :
    GetBaseRewardPerIncrement.Entry s.mem.read8 (args e a) ∧
    BaseReward.Valid (incEnv e l s) s.mem.read8 (args e a) ∧
    BaseReward.Layout (incEnv e l s) (args e a) l.toSite := by
  have sub := stackSub (c:=incEnv e l s) v pre (incBound a late)
  have ready : (incEnv e l s).prog.CodeLoaded s.mem :=
    migrate (e:=e) (h.incLoaded late) rfl (h.incFits late) (fun q hq => (h.incApart late q hq).1) v pre
  obtain ⟨ce,adm,sep,st,sc⟩ := admitCall h v ent (incEnv e l s) pre
    (by simp [target,late,incEnv]) rfl (incBound a late) ready (h.incFits late)
    (fun q hq => (h.incApart late q hq).1)
  have root := migrate (e:=e) h.rootLoaded rfl h.rootFits (fun q hq => (h.rootApart q hq).1) v pre
  have fork : a.fork ≠ .phase0 := by simpa [early] using late
  refine ⟨⟨fork,ce⟩,adm,h.preset,rfl,rfl,rfl,rfl,(h.incReach late).1,(h.incReach late).2,
    h.rootName,root,h.rootFits,?_,h.name,balanceLoaded (e:=e) (a:=a) h v pre,h.fits,h.current,h.atSlot,h.n1,h.n3,
    ?_,?_,h.fit1,h.fit3,h.sep1,h.sep3,h.sep13,?_,sep,st,sc⟩
  · intro q hq
    have apart := h.rootApart q hq
    exact ⟨fun hs => apart.1 (sub _ hs),fun ht => apart.1 (tmpIn v q ht),
      fun hi => (h.incApart late q hi).2.2.1 hq,apart.2.2.2⟩
  · exact migrate (e:=e) h.l1 rfl h.fit1 (fun q hq => (h.images q (.inr (.inl hq))).1) v pre
  · exact migrate (e:=e) h.l3 (by cases l.preset <;> rfl) h.fit3
      (fun q hq => (h.images q (.inr (.inr hq))).1) v pre
  · intro q hq
    have apart := (h.images q hq).1
    refine ⟨fun hs => apart (sub _ hs),fun ht => apart (tmpIn v q ht),?_⟩
    intro hi
    obtain ⟨nc,ne,ns⟩ := (h.incApart late q hi).2.2.2
    exact hq.elim nc (fun h' => h'.elim ne ns)

end Lantern.Proofs.ARM64.ValidatorReward
