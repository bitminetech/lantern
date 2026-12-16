import LanternProofs.X86_64.ProposerReward.Resume

namespace Lantern.Proofs.X86_64.ProposerReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetProposerReward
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

open Lantern.Reference (Memory)

open BaseReward (c_step_test_self c_step_jcc)

structure Ready (e : Contract.Env) (_l : Site) (s : Cpu) (pc : Nat) : Prop where
  live : s.ms = none
  ip : s.rip = e.base + BitVec.ofNat 64 pc
  sp : s.regs.get .rsp = frame e
  df : s.flags.df = false
  saved : Saved e s
  clean : Clean e s.mem

def good (m : Memory) (a : Args) := Lantern.Reference.BalanceCall.status m a.toArgs = Status.OK
instance (m : Memory) (a : Args) : Decidable (good m a) := by unfold good; infer_instance

def branchTrace (e : Contract.Env) (_l : Site) : Trace :=
  [(e.base + 18#64, i18),
    (e.base + 21#64, i21)]

theorem branch (h : Layout e a l) (v : Valid e m a) (s18 : Cpu) (r : Resume e m a l s18) :
    ∃ u, Chunk e viewer s18 u (branchTrace e l) [] [] [] ∧
      Ready e l u (if good m a then 23 else 47) ∧ u.mem = s18.mem ∧ u.regs = s18.regs := by
  have live18 := r.live
  have pc18 := r.pc
  have sp18 := r.sp
  have cl18 := cleanStack v r.outside
  obtain ⟨s21,eq18⟩ : ∃ t, t = X86.step i18 s18 := ⟨_,rfl⟩
  have facts18 := c_step_test_self s18 .rax 3 live18
  try dsimp only at facts18
  have st18 := eq18.symm
  dsimp only [i18,BaseReward.i18] at st18
  erw [st18] at facts18
  obtain ⟨live21,mem21,ip21,df21,zf21,regs21⟩ := facts18
  have pc21 : s21.rip = e.base + 21#64 := by rw [ip21,pc18,BitVec.add_assoc] <;> rfl
  have c18 := single (viewer := viewer) (off := 18) (i := i18) h v cl18 pc18 rfl (by change 18 + 3 ≤ 52;decide)
    live18 eq18 (depthLocal h sp18) [] [] [] rfl rfl rfl

  have cl21 : Clean e s21.mem := mem21.symm ▸ cl18
  have sp21 : s21.regs.get .rsp = frame e := by rw [regs21,sp18]
  have sel : (if Cc.eval .ne s21.flags then s21.rip + 2#64 + 24#64 else s21.rip + 2#64) =
      e.base + BitVec.ofNat 64 (if good m a then 23 else 47) := by
    have cc : Cc.eval .ne s21.flags = !decide (good m a) := by
      change (!Cc.eval .e s21.flags) = _
      rw [zf21,r.status]
      rfl
    rw [cc,pc21]
    by_cases hg : good m a
    · simp only [hg,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      rw [BitVec.add_assoc]; rfl
    · simp only [hg,decide_false,Bool.not_false,↓reduceIte]
      rw [BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (if Cc.eval .ne s21.flags then s21.rip + 2#64 + 24#64 else s21.rip + 2#64) = true := by
    rw [sel]
    apply bytesLoaded_canonical_at (loadParent h v cl21)
    rw [linkedBytes_size]
    split <;> decide
  obtain ⟨s23,eq21⟩ : ∃ t, t = X86.step i21 s21 := ⟨_,rfl⟩
  have facts21 := c_step_jcc s21 .ne 24#64 2 live21 can
  try dsimp only at facts21
  have st21 := eq21.symm
  dsimp only [i21] at st21
  erw [st21] at facts21
  obtain ⟨live23,mem23,ip23,df23,regs23⟩ := facts21
  have c21 := single (viewer := viewer) (off := 21) (i := i21) h v cl21 pc21 rfl (by change 21 + 2 ≤ 52;decide)
    live21 eq21 (depthLocal h sp21) [] [] [] rfl rfl rfl

  rw [regs21] at regs23
  refine ⟨s23,c18.join c21,⟨live23,ip23.trans sel,?_,?_,?_,?_⟩,mem23.trans mem21,regs23⟩
  · rw [regs23,sp18]
  · rw [df23,df21,r.df]
  · intro g hg; rw [regs23]; exact r.saved g hg
  · rw [mem23]; exact cl21

end Lantern.Proofs.X86_64.ProposerReward
