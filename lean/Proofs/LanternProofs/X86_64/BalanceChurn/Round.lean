import LanternProofs.X86_64.BalanceChurn.Load

namespace Lantern.Proofs.X86_64.BalanceChurn

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.BalanceChurn
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


def roundTrace (e : Contract.Env) : Trace :=
  [(e.base + 63#64, i63),
    (e.base + 70#64, i70),
    (e.base + 72#64, i72),
    (e.base + 75#64, i75)]

theorem roundDown (h : Layout k e a l) (v : Valid k e m a)
    (s63 : Cpu) (start : Ready e s63 63) (amt : (s63.regs.get .rax).toNat = amount k m a) :
    ∃ u, Chunk e viewer s63 u (roundTrace e) [] [] [] ∧ Ready e u 79 ∧
      u.mem = s63.mem ∧ (u.regs.get .rax).toNat = rounded k m a := by
  have live63 := start.live
  have sp63 := start.sp
  have pc63 := start.ip
  have cl63 := start.clean
  have save63 := start.saved
  obtain ⟨s70,eq63⟩ : ∃ t, t = X86.step i63 s63 := ⟨_,rfl⟩
  have facts63 := step_billion s63 live63
  try dsimp only at facts63
  have st63 := eq63.symm
  dsimp only [i63] at st63
  erw [st63] at facts63
  obtain ⟨live70,mem70,ip70,df70,val70,reg70⟩ := facts63
  have pc70 : s70.rip = e.base + 70#64 := by rw [ip70,pc63,BitVec.add_assoc] <;> rfl
  have sp70 : s70.regs.get .rsp = rsp e - 40#64 := by rw [reg70 _ (by decide),sp63]
  have cl70 : Clean e s70.mem := mem70.symm ▸ cl63
  have save70 := keep (r := .rcx) (by simp [sysvCalleeSaved]) save63 reg70
  have c63 := single (viewer := viewer) (off := 63) (i := i63) h v cl63 pc63 rfl (by change 63 + 7 ≤ 94; decide)
    live63 eq63 (depth40 sp63) [] [] [] rfl rfl rfl
  obtain ⟨s72,eq70⟩ : ∃ t, t = X86.step i70 s70 := ⟨_,rfl⟩
  have facts70 := c_step_xor_d_self s70 .rdx 2 live70
  try dsimp only at facts70
  have st70 := eq70.symm
  dsimp only [i70] at st70
  erw [st70] at facts70
  obtain ⟨live72,mem72,ip72,df72,val72,reg72⟩ := facts70
  have pc72 : s72.rip = e.base + 72#64 := by rw [ip72,pc70,BitVec.add_assoc] <;> rfl
  have sp72 : s72.regs.get .rsp = rsp e - 40#64 := by rw [reg72 _ (by decide),sp70]
  have cl72 : Clean e s72.mem := mem72.symm ▸ cl70
  have save72 := keep (r := .rdx) (by simp [sysvCalleeSaved]) save70 reg72
  have c70 := single (viewer := viewer) (off := 70) (i := i70) h v cl70 pc70 rfl (by change 70 + 2 ≤ 94; decide)
    live70 eq70 (depth40 sp70) [] [] [] rfl rfl rfl

  have scale : s72.regs.get .rcx = 1000000000#64 := by rw [reg72 _ (by decide),val70]
  obtain ⟨s75,eq72⟩ : ∃ t, t = X86.step i72 s72 := ⟨_,rfl⟩
  have facts72 := step_div_rcx s72 live72 val72 (by rw [scale]; decide)
  try dsimp only at facts72
  have st72 := eq72.symm
  dsimp only [i72] at st72
  erw [st72] at facts72
  obtain ⟨live75,mem75,ip75,df75,val75,reg75⟩ := facts72
  have pc75 : s75.rip = e.base + 75#64 := by rw [ip75,pc72,BitVec.add_assoc] <;> rfl
  have sp75 : s75.regs.get .rsp = rsp e - 40#64 := by rw [reg75 _ (by decide) (by decide),sp72]
  have cl75 : Clean e s75.mem := mem75.symm ▸ cl72
  have save75 := keepPair save72 reg75
  have c72 := single (viewer := viewer) (off := 72) (i := i72) h v cl72 pc72 rfl (by change 72 + 3 ≤ 94; decide)
    live72 eq72 (depth40 sp72) [] [] [] rfl rfl rfl
  obtain ⟨s79,eq75⟩ : ∃ t, t = X86.step i75 s75 := ⟨_,rfl⟩
  have facts75 := step_product s75 live75
  try dsimp only at facts75
  have st75 := eq75.symm
  dsimp only [i75] at st75
  erw [st75] at facts75
  obtain ⟨live79,mem79,ip79,df79,val79,reg79⟩ := facts75
  have pc79 : s79.rip = e.base + 79#64 := by rw [ip79,pc75,BitVec.add_assoc] <;> rfl
  have sp79 : s79.regs.get .rsp = rsp e - 40#64 := by rw [reg79 _ (by decide),sp75]
  have cl79 : Clean e s79.mem := mem79.symm ▸ cl75
  have save79 := keep (r := .rax) (by simp [sysvCalleeSaved]) save75 reg79
  have c75 := single (viewer := viewer) (off := 75) (i := i75) h v cl75 pc75 rfl (by change 75 + 4 ≤ 94; decide)
    live75 eq75 (depth40 sp75) [] [] [] rfl rfl rfl
  have same : s79.mem = s63.mem := by rw [mem79,mem75,mem72,mem70]
  have finish : Ready e s79 79 :=
    ⟨live79,pc79,sp79,by rw [df79,df75,df72,df70,start.df],save79,cl79⟩

  refine ⟨s79,(((c63.join c70).join c72).join c75),finish,same,?_⟩
  have lim : amount k m a < 2^64 := amt ▸ (s63.regs.get .rax).isLt
  have small : amount k m a / 1000000000 < 2^63 := by omega
  have fits : rounded k m a < 2^64 := by unfold rounded; omega
  rw [val79,val75,reg75 _ (by decide) (by decide),scale,reg72 _ (by decide),reg70 _ (by decide),amt]
  change (Value.imulPair .q (BitVec.ofNat 64 (amount k m a / 1000000000))
    (BitVec.ofNat 64 1000000000)).1.toNat = _
  rw [imulPair_q_of_small _ _ small (by decide),BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt fits

end Lantern.Proofs.X86_64.BalanceChurn
