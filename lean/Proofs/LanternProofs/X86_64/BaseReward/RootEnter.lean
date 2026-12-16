import LanternProofs.X86_64.BaseReward.Root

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

def rootTrace (e : Contract.Env) (l : Site) : Trace :=
  [(e.base+23#64,i23),(e.base+28#64,i28),(e.base+33#64,i33 (rootDisp e l))]

theorem callRoot (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) (ready : Ready e s 23) :
    ∃ u, Chunk e viewer s u (rootTrace e l) [] [] ["lantern_integer_squareroot"] ∧ AtRoot e viewer l s u := by
  let s23 := s
  have live23 := ready.live
  have pc23 : s23.rip = e.base + 23#64 := ready.ip
  have sp23 := ready.sp
  have cl23 := ready.clean
  have save23 := ready.saved
  obtain ⟨s28,eq23⟩ : ∃ t, t = X86.step i23 s23 := ⟨_,rfl⟩
  have facts23 := step_lea_rdi_rsp8 s23 live23
  try dsimp only at facts23
  have st23 := eq23.symm
  dsimp only [i23] at st23
  erw [st23] at facts23
  obtain ⟨live28,mem28,ip28,df28,val28,reg28⟩ := facts23
  have pc28 : s28.rip = e.base + 28#64 := by rw [ip28,pc23,BitVec.add_assoc] <;> rfl
  have c23 := single (viewer := viewer) (off := 23) (i := i23) h v cl23 pc23 rfl (by change 23 + 5 ≤ 69; decide)
    live23 eq23 (depth40 sp23) [] [] [] rfl rfl rfl

  have sp28 : s28.regs.get .rsp = rsp e - 40#64 := by rw [reg28 _ (by decide),sp23]
  have cl28 : Clean e s28.mem := mem28.symm ▸ cl23
  have save28 := keep (r := .rdi) (by simp [sysvCalleeSaved]) save23 reg28
  obtain ⟨s33,eq28⟩ : ∃ t, t = X86.step i28 s28 := ⟨_,rfl⟩
  have facts28 := step_lea_rsi_rsp16 s28 live28
  try dsimp only at facts28
  have st28 := eq28.symm
  dsimp only [i28] at st28
  erw [st28] at facts28
  obtain ⟨live33,mem33,ip33,df33,val33,reg33⟩ := facts28
  have pc33 : s33.rip = e.base + 33#64 := by rw [ip33,pc28,BitVec.add_assoc] <;> rfl
  have c28 := single (viewer := viewer) (off := 28) (i := i28) h v cl28 pc28 rfl (by change 28 + 5 ≤ 69; decide)
    live28 eq28 (depth40 sp28) [] [] [] rfl rfl rfl

  have sp33 : s33.regs.get .rsp = rsp e - 40#64 := by rw [reg33 _ (by decide),sp28]
  have cl33 : Clean e s33.mem := mem33.symm ▸ cl28
  have save33 := keep (r := .rsi) (by simp [sysvCalleeSaved]) save28 reg33
  have ret : s33.rip + 5#64 = e.base + 38#64 := by rw [pc33,BitVec.add_assoc]; rfl
  have target : s33.rip + 5#64 + rootDisp e l = l.root := by rw [ret]; unfold rootDisp; bv_omega
  have callAddr : s33.regs.get .rsp - 8#64 = rsp e - 48#64 := by rw [sp33]; bv_omega
  obtain ⟨s38,eq33⟩ : ∃ t, t = X86.step (i33 (rootDisp e l)) s33 := ⟨_,rfl⟩
  have facts33 := step_call_rel s33 (rootDisp e l) live33 (by rw [target]; exact h.rootCanon)
  try dsimp only at facts33
  have st33 := eq33.symm
  dsimp only [i33] at st33
  erw [st33] at facts33
  obtain ⟨live38,mem38,ip38,df38,val38,reg38⟩ := facts33
  have c33 := single (viewer := viewer) (off := 33) (i := (i33 (rootDisp e l))) h v cl33 pc33 rfl (by change 33 + 5 ≤ 69; decide)
    live33 eq33 (depth40 sp33) [] [] ["lantern_integer_squareroot"] rfl (by
      rw [visibleOne (b := s33.regs.get .rsp - 8#64) (by rfl)]
      rw [callAddr]; exact masked h v incl 48 (by decide)) (by
      change [e.calleeName (s33.rip + 5#64 + rootDisp e l)] = _
      rw [target,h.rootName])

  rw [callAddr,ret] at mem38
  refine ⟨s38,(c23.join c28).join c33,live38,ip38.trans target,val38.trans callAddr,?_,
    keep (r := .rsp) (by simp [sysvCalleeSaved]) save33 reg38,?_,?_,?_,?_⟩
  · rw [df38,df33,df28]; exact ready.df
  · rw [reg38 _ (by decide),reg33 _ (by decide),val28,sp23]
    simp only [tmp,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]; bv_omega
  · rw [reg38 _ (by decide),val33,sp28]
    simp only [rootSlot,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]; bv_omega
  · rw [mem38,readSize_q_writeN_self _ _ _ (slotFits h v 48 (by decide))]
  · rw [mem38,mem33,mem28]

end Lantern.Proofs.X86_64.BaseReward
