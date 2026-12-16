import LanternProofs.X86_64.GloasConsolidation.Resume

namespace Lantern.Proofs.X86_64.GloasConsolidation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GloasConsolidation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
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
  [(e.base + 26#64, i26),
    (e.base + 29#64, i29)]

theorem branch (h : Layout k e a l) (v : Valid k e m a) (s26 : Cpu) (r : Resume e m a s26) :
    ∃ u, Chunk e viewer s26 u (branchTrace e) [] [] [] ∧
      Ready e u (if good m a then 31 else 75) ∧ u.mem = s26.mem ∧ u.regs = s26.regs := by
  have live26 := r.live
  have pc26 := r.pc
  have sp26 := r.sp
  have cl26 := cleanStack v r.outside
  obtain ⟨s29,eq26⟩ : ∃ t, t = X86.step i26 s26 := ⟨_,rfl⟩
  have facts26 := c_step_test_self s26 .rax 3 live26
  try dsimp only at facts26
  have st26 := eq26.symm
  dsimp only [i26] at st26
  erw [st26] at facts26
  obtain ⟨live29,mem29,ip29,df29,zf29,regs29⟩ := facts26
  have pc29 : s29.rip = e.base + 29#64 := by rw [ip29,pc26,BitVec.add_assoc] <;> rfl
  have c26 := single (viewer := viewer) (off := 26) (i := i26) h v cl26 pc26 rfl (by change 26 + 3 ≤ 80; decide)
    live26 eq26 (depth40 sp26) [] [] [] rfl rfl rfl

  have cl29 : Clean e s29.mem := mem29.symm ▸ cl26
  have sp29 : s29.regs.get .rsp = rsp e - 40#64 := by rw [regs29,sp26]
  have sel : (if Cc.eval .ne s29.flags then s29.rip + 2#64 + 44#64 else s29.rip + 2#64) =
      e.base + BitVec.ofNat 64 (if good m a then 31 else 75) := by
    have cc : Cc.eval .ne s29.flags = !decide (good m a) := by
      change (!Cc.eval .e s29.flags) = _
      rw [zf29,r.status]
      rfl
    rw [cc,pc29]
    by_cases hg : good m a
    · simp only [hg,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      rw [BitVec.add_assoc]; rfl
    · simp only [hg,decide_false,Bool.not_false,↓reduceIte]
      rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
  have can : canonical (if Cc.eval .ne s29.flags then s29.rip + 2#64 + 44#64 else s29.rip + 2#64) = true := by
    rw [sel]
    apply bytesLoaded_canonical_at (loadParent h v cl29)
    rw [linkedBytes_size]
    split <;> decide
  obtain ⟨s31,eq29⟩ : ∃ t, t = X86.step i29 s29 := ⟨_,rfl⟩
  have facts29 := c_step_jcc s29 .ne 44#64 2 live29 can
  try dsimp only at facts29
  have st29 := eq29.symm
  dsimp only [i29] at st29
  erw [st29] at facts29
  obtain ⟨live31,mem31,ip31,df31,regs31⟩ := facts29
  have c29 := single (viewer := viewer) (off := 29) (i := i29) h v cl29 pc29 rfl (by change 29 + 2 ≤ 80; decide)
    live29 eq29 (depth40 sp29) [] [] [] rfl rfl rfl

  rw [regs29] at regs31
  refine ⟨s31,c26.join c29,⟨live31,ip31.trans sel,?_,?_,?_,?_⟩,mem31.trans mem29,regs31⟩
  · rw [regs31,sp26]
  · rw [df31,df29,r.df]
  · intro g hg; rw [regs31]; exact r.saved g hg
  · rw [mem31]; exact cl29

end Lantern.Proofs.X86_64.GloasConsolidation
