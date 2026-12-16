import LanternProofs.X86_64.BuilderPaymentQuorum.Resume

namespace Lantern.Proofs.X86_64.BuilderPaymentQuorum

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.BuilderPaymentQuorum
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Preset} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


structure Ready (e : Contract.Env) (s : Cpu) (pc : Nat) : Prop where
  live : s.ms = none
  ip : s.rip = e.base + BitVec.ofNat 64 pc
  sp : s.regs.get .rsp = rsp e - 104#64
  df : s.flags.df = false
  clean : Clean e s.mem

def good (m : Memory) (a : Args) := Lantern.Reference.BalanceCall.status m a = Status.OK
instance (m : Memory) (a : Args) : Decidable (good m a) := by unfold good; infer_instance

def branchTrace (e : Contract.Env) : Trace :=
  [(e.base + 27#64, i27),
    (e.base + 30#64, i30)]

theorem branch (h : Layout k e a l) (v : Valid k e m a) (s27 : Cpu) (r : Resume e m a s27) :
    ∃ u, Chunk e viewer s27 u (branchTrace e) [] [] [] ∧
      Ready e u (if good m a then 32 else 67) ∧ u.mem = s27.mem ∧ u.regs = s27.regs := by
  have live27 := r.live
  have pc27 := r.pc
  have sp27 := r.sp
  have cl27 := cleanStack v r.outside
  obtain ⟨s30,eq27⟩ : ∃ t, t = X86.step i27 s27 := ⟨_,rfl⟩
  have facts27 := c_step_test_self s27 .rax 3 live27
  try dsimp only at facts27
  have st27 := eq27.symm
  dsimp only [i27] at st27
  erw [st27] at facts27
  obtain ⟨live30,mem30,ip30,df30,zf29,regs30⟩ := facts27
  have pc30 : s30.rip = e.base + 30#64 := by rw [ip30,pc27,BitVec.add_assoc] <;> rfl
  have c27 := single (viewer := viewer) (off := 27) (i := i27) h v cl27 pc27 rfl (by change 27 + 3 ≤ 102; decide)
    live27 eq27 (depth104 sp27) [] [] [] rfl rfl rfl

  have cl30 : Clean e s30.mem := mem30.symm ▸ cl27
  have sp30 : s30.regs.get .rsp = rsp e - 104#64 := by rw [regs30,sp27]
  have sel : (if Cc.eval .ne s30.flags then s30.rip + 2#64 + 35#64 else s30.rip + 2#64) =
      e.base + BitVec.ofNat 64 (if good m a then 32 else 67) := by
    have cc : Cc.eval .ne s30.flags = !decide (good m a) := by
      change (!Cc.eval .e s30.flags) = _
      rw [zf29,r.status]
      rfl
    rw [cc,pc30]
    by_cases hg : good m a
    · simp only [hg,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      rw [BitVec.add_assoc]; rfl
    · simp only [hg,decide_false,Bool.not_false,↓reduceIte]
      rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
  have can : canonical (if Cc.eval .ne s30.flags then s30.rip + 2#64 + 35#64 else s30.rip + 2#64) = true := by
    rw [sel]
    apply bytesLoaded_canonical_at (loadParent h v cl30)
    rw [linkedBytes_size]
    split <;> decide
  obtain ⟨s32,eq30⟩ : ∃ t, t = X86.step i30 s30 := ⟨_,rfl⟩
  have facts30 := c_step_jcc s30 .ne 35#64 2 live30 can
  try dsimp only at facts30
  have st30 := eq30.symm
  dsimp only [i30] at st30
  erw [st30] at facts30
  obtain ⟨live32,mem32,ip32,df32,regs32⟩ := facts30
  have c30 := single (viewer := viewer) (off := 30) (i := i30) h v cl30 pc30 rfl (by change 30 + 2 ≤ 102; decide)
    live30 eq30 (depth104 sp30) [] [] [] rfl rfl rfl

  rw [regs30] at regs32
  refine ⟨s32,c27.join c30,⟨live32,ip32.trans sel,?_,?_,?_⟩,mem32.trans mem30,regs32⟩
  · rw [regs32,sp27]
  · rw [df32,df30,r.df]
  · rw [mem32]; exact cl30

end Lantern.Proofs.X86_64.BuilderPaymentQuorum
