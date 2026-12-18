import LanternProofs.X86_64.EarlierConsolidation.Resume

namespace Lantern.Proofs.X86_64.EarlierConsolidation

open X86
open Lantern.Proofs.X86_64.BalanceChurn (c_step_jcc c_step_test_self)
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.EarlierConsolidation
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

def good (m : Memory) (a : Args) := Lantern.Reference.BalanceCall.status m a.toBalance = Status.OK
instance (m : Memory) (a : Args) : Decidable (good m a) := by unfold good; infer_instance

def branchTrace (e : Contract.Env) : Trace :=
  [(e.base + 23#64, i23),
    (e.base + 26#64, i26)]

theorem branch (h : Layout e a l) (v : Valid e m a)
    (_inc : ∀ p, stack e p → stack viewer p) (s23 : Cpu) (r : Resume e m a s23) :
    ∃ u, Chunk e viewer s23 u (branchTrace e) [] [] [] ∧
      Ready e u (if good m a then 28 else 64) ∧ u.mem = s23.mem ∧ u.regs = s23.regs := by
  have live23 := r.live
  have pc23 := r.pc
  have sp23 := r.sp
  have cl23 := cleanStack v r.outside
  obtain ⟨s26,eq23⟩ : ∃ t, t = X86.step i23 s23 := ⟨_,rfl⟩
  have facts23 := c_step_test_self s23 .rax 3 live23
  try dsimp only at facts23
  have st23 := eq23.symm
  dsimp only [i23] at st23
  erw [st23] at facts23
  obtain ⟨live26,mem26,ip26,df26,zf26,regs26⟩ := facts23
  have pc26 : s26.rip = e.base + 26#64 := by rw [ip26,pc23,BitVec.add_assoc] <;> rfl
  have c23 := single (viewer:=viewer) (off := 23) (i := i23) h v cl23 pc23 rfl (by change 23 + 3 ≤ 69; decide)
    live23 eq23 (depth40 sp23) [] [] [] rfl rfl rfl

  have cl26 : Clean e s26.mem := mem26.symm ▸ cl23
  have sp26 : s26.regs.get .rsp = rsp e - 40#64 := by rw [regs26,sp23]
  have sel : (if Cc.eval .ne s26.flags then s26.rip + 2#64 + 36#64 else s26.rip + 2#64) =
      e.base + BitVec.ofNat 64 (if good m a then 28 else 64) := by
    have cc : Cc.eval .ne s26.flags = !decide (good m a) := by
      change (!Cc.eval .e s26.flags) = _
      rw [zf26,r.status]
      rfl
    rw [cc,pc26]
    by_cases hg : good m a
    · simp only [hg,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      rw [BitVec.add_assoc]; rfl
    · simp only [hg,decide_false,Bool.not_false,↓reduceIte]
      rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
  have can : canonical (if Cc.eval .ne s26.flags then s26.rip + 2#64 + 36#64 else s26.rip + 2#64) = true := by
    rw [sel]
    apply bytesLoaded_canonical_at (loadParent h v cl26)
    rw [linkedBytes_size]
    split <;> decide
  obtain ⟨s28,eq26⟩ : ∃ t, t = X86.step i26 s26 := ⟨_,rfl⟩
  have facts26 := c_step_jcc s26 .ne 36#64 2 live26 can
  try dsimp only at facts26
  have st26 := eq26.symm
  dsimp only [i26] at st26
  erw [st26] at facts26
  obtain ⟨live28,mem28,ip28,df28,regs28⟩ := facts26
  have c26 := single (viewer:=viewer) (off := 26) (i := i26) h v cl26 pc26 rfl (by change 26 + 2 ≤ 69; decide)
    live26 eq26 (depth40 sp26) [] [] [] rfl rfl rfl

  rw [regs26] at regs28
  refine ⟨s28,c23.join c26,⟨live28,ip28.trans sel,?_,?_,?_,?_⟩,mem28.trans mem26,regs28⟩
  · rw [regs28,sp23]
  · rw [df28,df26,r.df]
  · intro g hg; rw [regs28]; exact r.saved g hg
  · rw [mem28]; exact cl26

end Lantern.Proofs.X86_64.EarlierConsolidation
