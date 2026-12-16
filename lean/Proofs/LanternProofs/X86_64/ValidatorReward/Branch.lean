import LanternProofs.X86_64.ValidatorReward.Invoke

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


open BaseReward (c_step_test_self c_step_jcc)

def endPC (l : Site) := if l.k then 107 else 95
def jump (l : Site) : Val := if l.k then 71 else 59
structure Ready (e : Contract.Env) (l : Site) (s : Cpu) (pc : Nat) : Prop where
  live : s.ms = none
  ip : s.rip = e.base + BitVec.ofNat 64 pc
  sp : s.regs.get .rsp = frame e l
  df : s.flags.df = false
  saved : Saved e s
  clean : Clean e s.mem

def good (m : Memory) (a : Args) := Lantern.Reference.BalanceCall.status m a.toArgs = Status.OK
instance (m : Memory) (a : Args) : Decidable (good m a) := by unfold good; infer_instance

def branchTrace (e : Contract.Env) (l : Site) : Trace :=
  [(e.base + 31#64, i31),
    (e.base + 34#64, (i34 l.k))]

theorem branch (h : Layout e a l) (v : Valid e m a) (s31 : Cpu) (r : Resume e m a l s31) :
    ∃ u, Chunk e viewer s31 u (branchTrace e l) [] [] [] ∧
      Ready e l u (if good m a then 36 else endPC l) ∧ u.mem = s31.mem ∧ u.regs = s31.regs := by
  have live31 := r.live
  have pc31 := r.pc
  have sp31 := r.sp
  have cl31 := cleanStack v r.outside
  obtain ⟨s34,eq31⟩ : ∃ t, t = X86.step i31 s31 := ⟨_,rfl⟩
  have facts31 := c_step_test_self s31 .rax 3 live31
  try dsimp only at facts31
  have st31 := eq31.symm
  dsimp only [i31,BaseReward.i18] at st31
  erw [st31] at facts31
  obtain ⟨live34,mem34,ip34,df34,zf34,regs34⟩ := facts31
  have pc34 : s34.rip = e.base + 34#64 := by rw [ip34,pc31,BitVec.add_assoc] <;> rfl
  have c31 := single (viewer := viewer) (off := 31) (i := i31) h v cl31 pc31 rfl (by change 31 + 3 ≤ len l.k;cases l.k <;> decide)
    live31 eq31 (depthLocal h sp31) [] [] [] rfl rfl rfl

  have cl34 : Clean e s34.mem := mem34.symm ▸ cl31
  have sp34 : s34.regs.get .rsp = frame e l := by rw [regs34,sp31]
  have sel : (if Cc.eval .ne s34.flags then s34.rip + 2#64 + (jump l) else s34.rip + 2#64) =
      e.base + BitVec.ofNat 64 (if good m a then 36 else endPC l) := by
    have cc : Cc.eval .ne s34.flags = !decide (good m a) := by
      change (!Cc.eval .e s34.flags) = _
      rw [zf34,r.status]
      rfl
    rw [cc,pc34]
    by_cases hg : good m a
    · simp only [hg,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      rw [BitVec.add_assoc]; rfl
    · simp only [hg,decide_false,Bool.not_false,↓reduceIte]
      rw [BitVec.add_assoc,BitVec.add_assoc];unfold jump endPC;cases l.k <;> rfl
  have can : canonical (if Cc.eval .ne s34.flags then s34.rip + 2#64 + (jump l) else s34.rip + 2#64) = true := by
    rw [sel]
    apply bytesLoaded_canonical_at (loadParent h v cl34)
    rw [linkedBytes_size]
    split <;> unfold len <;> first | (unfold endPC;cases l.k <;> decide) | (cases l.k <;> decide)
  obtain ⟨s36,eq34⟩ : ∃ t, t = X86.step (i34 l.k) s34 := ⟨_,rfl⟩
  have facts34 := c_step_jcc s34 .ne (jump l) 2 live34 can
  try dsimp only at facts34
  have st34 := eq34.symm
  dsimp only [i34,jump] at st34
  erw [st34] at facts34
  obtain ⟨live36,mem36,ip36,df36,regs36⟩ := facts34
  have c34 := single (viewer := viewer) (off := 34) (i := (i34 l.k)) h v cl34 pc34 rfl (by change 34 + 2 ≤ len l.k;cases l.k <;> decide)
    live34 eq34 (depthLocal h sp34) [] [] [] rfl rfl rfl

  rw [regs34] at regs36
  refine ⟨s36,c31.join c34,⟨live36,ip36.trans sel,?_,?_,?_,?_⟩,mem36.trans mem34,regs36⟩
  · rw [regs36,sp31]
  · rw [df36,df34,r.df]
  · intro g hg; rw [regs36]; exact r.saved g hg
  · rw [mem36]; exact cl34

end Lantern.Proofs.X86_64.ValidatorReward
