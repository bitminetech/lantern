import LanternProofs.X86_64.BaseReward.Resume

namespace Lantern.Proofs.X86_64.BaseReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseRewardPerIncrement
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


structure Ready (e : Contract.Env) (s : Cpu) (pc : Nat) : Prop where
  live : s.ms = none
  ip : s.rip = e.base + BitVec.ofNat 64 pc
  sp : s.regs.get .rsp = rsp e - 40#64
  df : s.flags.df = false
  saved : Saved e s
  clean : Clean e s.mem

def good (m : Memory) (a : Args) := Lantern.Reference.BalanceCall.status m a = Status.OK
instance (m : Memory) (a : Args) : Decidable (good m a) := by unfold good; infer_instance

def branchTrace (e : Contract.Env) : Trace :=
  [(e.base + 18#64, i18),
    (e.base + 21#64, i21)]

theorem branch (h : Layout e a l) (v : Valid e m a) (s18 : Cpu) (r : Resume e m a s18) :
    ∃ u, Chunk e viewer s18 u (branchTrace e) [] [] [] ∧
      Ready e u (if good m a then 23 else 64) ∧ u.mem = s18.mem ∧ u.regs = s18.regs := by
  have live18 := r.live
  have pc18 := r.pc
  have sp18 := r.sp
  have cl18 := cleanStack v r.outside
  obtain ⟨s21,eq18⟩ : ∃ t, t = X86.step i18 s18 := ⟨_,rfl⟩
  have facts18 := c_step_test_self s18 .rax 3 live18
  try dsimp only at facts18
  have st18 := eq18.symm
  dsimp only [i18] at st18
  erw [st18] at facts18
  obtain ⟨live21,mem21,ip21,df21,zf21,regs21⟩ := facts18
  have pc21 : s21.rip = e.base + 21#64 := by rw [ip21,pc18,BitVec.add_assoc] <;> rfl
  have c18 := single (viewer := viewer) (off := 18) (i := i18) h v cl18 pc18 rfl (by change 18 + 3 ≤ 69; decide)
    live18 eq18 (depth40 sp18) [] [] [] rfl rfl rfl

  have cl21 : Clean e s21.mem := mem21.symm ▸ cl18
  have sp21 : s21.regs.get .rsp = rsp e - 40#64 := by rw [regs21,sp18]
  have sel : (if Cc.eval .ne s21.flags then s21.rip + 2#64 + 41#64 else s21.rip + 2#64) =
      e.base + BitVec.ofNat 64 (if good m a then 23 else 64) := by
    have cc : Cc.eval .ne s21.flags = !decide (good m a) := by
      change (!Cc.eval .e s21.flags) = _
      rw [zf21,r.status]
      rfl
    rw [cc,pc21]
    by_cases hg : good m a
    · simp only [hg,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      rw [BitVec.add_assoc]; rfl
    · simp only [hg,decide_false,Bool.not_false,↓reduceIte]
      rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
  have can : canonical (if Cc.eval .ne s21.flags then s21.rip + 2#64 + 41#64 else s21.rip + 2#64) = true := by
    rw [sel]
    apply bytesLoaded_canonical_at (loadParent h v cl21)
    rw [linkedBytes_size]
    split <;> decide
  obtain ⟨s23,eq21⟩ : ∃ t, t = X86.step i21 s21 := ⟨_,rfl⟩
  have facts21 := c_step_jcc s21 .ne 41#64 2 live21 can
  try dsimp only at facts21
  have st21 := eq21.symm
  dsimp only [i21] at st21
  erw [st21] at facts21
  obtain ⟨live23,mem23,ip23,df23,regs23⟩ := facts21
  have c21 := single (viewer := viewer) (off := 21) (i := i21) h v cl21 pc21 rfl (by change 21 + 2 ≤ 69; decide)
    live21 eq21 (depth40 sp21) [] [] [] rfl rfl rfl

  rw [regs21] at regs23
  refine ⟨s23,c18.join c21,⟨live23,ip23.trans sel,?_,?_,?_,?_⟩,mem23.trans mem21,regs23⟩
  · rw [regs23,sp18]
  · rw [df23,df21,r.df]
  · intro g hg; rw [regs23]; exact r.saved g hg
  · rw [mem23]; exact cl21

end Lantern.Proofs.X86_64.BaseReward
