import LanternProofs.X86_64.ValidatorReward.Enter

namespace Lantern.Proofs.X86_64.ValidatorReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


def canonicalInc (e : Contract.Env) (l : Site) :=
  incEnv e l { e.cpu with regs := e.cpu.regs.set .rsp (callAddr e l) }

theorem enterInc (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (pre : Pre e viewer a l s) (late : l.k = false) :
    GetBaseRewardPerIncrement.Entry s.mem.read (args e l a) ∧
    BaseReward.Valid (incEnv e l s) s.mem.read (args e l a) ∧
    BaseReward.Layout (incEnv e l s) (args e l a) l.toSite := by
  have dim := dims l
  let c := incEnv e l s
  have lim : own l + c.bound = low l := by unfold own low;rw [late];rfl
  have sub : ∀ p, stack c p → stack e p ∧ p.toNat < (rsp e).toNat - own l := subStack (c:=c) h v pre lim
  have inp := inputEq v ent pre
  have fork : a.fork ≠ .phase0 := by simpa [h.fork,early] using late
  have hl := v.loaded
  rw [h.loaded] at hl
  have loaded : c.loaded c.cpu.mem := by
    refine ⟨bytesLoaded_of_agree (hl.2.2.2 late) ?_,transport h v pre,bytesLoaded_of_agree hl.2.2.1 ?_⟩
    · intro i
      apply pre.outside
      intro st
      apply (h.incPerm late _ ?_).2.2 (v.stackPerm _ st).2
      apply offset_lt (by decide)
      exact Nat.lt_of_lt_of_eq i.isLt (BaseReward.linkedBytes_size _ _)
    · intro i
      apply pre.outside
      intro st
      apply (h.rootPerm _ ?_).2.2 (v.stackPerm _ st).2
      exact offset_lt (by decide) i.isLt
  refine ⟨⟨fork,inp.enter ent.balance (tmpSlot h v ent)⟩,
    enter (c:=c) h v ent pre lim (by unfold target;rw [late];rfl) rfl trivial loaded rfl (h.incPerm late),
    h.preset,rfl,(h.incReach late).2,h.rootName,h.rootCanon,h.rootPerm,?_,rfl,rfl,rfl,
    h.link,(h.incReach late).1,h.name,h.canon,h.perm,?_,rfl,rfl,?_,h.state,h.scratch⟩
  · intro p hp
    exact ⟨fun inc => (h.incApart late p inc).2.2 hp,(h.rootApart p hp).2⟩
  · exact fun p hp => (h.incApart late p hp).2.1
  · intro p hp st
    rcases hp with u|u|u
    · exact h.separate _ (.inl (.inl u)) (sub p st).1
    · exact h.separate _ (.inl (.inr (.inl u))) (sub p st).1
    · change Within (tmp e l) 8 p at u
      unfold Within tmp at u
      rw [slotNat h v _ (by omega)] at u
      have := (sub p st).2
      omega

theorem matchInc (pre : Pre e viewer a l s) :
    BaseReward.args (incEnv e l s) (args e l a) =
      BaseReward.args (canonicalInc e l) (args e l a) := by
  have sp : rsp (incEnv e l s) = rsp (canonicalInc e l) := pre.sp
  simp only [BaseReward.args,BaseReward.tmp,slot,sp]

end Lantern.Proofs.X86_64.ValidatorReward
