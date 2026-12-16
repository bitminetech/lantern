import LanternProofs.X86_64.GloasConsolidation.Load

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


def roundTrace (e : Contract.Env) : Trace :=
  [(e.base + 49#64, i49),
    (e.base + 56#64, i56),
    (e.base + 58#64, i58),
    (e.base + 61#64, i61)]

theorem roundDown (h : Layout k e a l) (v : Valid k e m a)
    (s49 : Cpu) (start : Ready e s49 49) (amt : (s49.regs.get .rax).toNat = amount k m a) :
    ∃ u, Chunk e viewer s49 u (roundTrace e) [] [] [] ∧ Ready e u 65 ∧
      u.mem = s49.mem ∧ (u.regs.get .rax).toNat = rounded k m a := by
  have live49 := start.live
  have sp49 := start.sp
  have pc49 := start.ip
  have cl49 := start.clean
  have save49 := start.saved
  obtain ⟨s56,eq49⟩ : ∃ t, t = X86.step i49 s49 := ⟨_,rfl⟩
  have facts49 := step_billion s49 live49
  try dsimp only at facts49
  have st49 := eq49.symm
  dsimp only [i49] at st49
  erw [st49] at facts49
  obtain ⟨live56,mem56,ip56,df56,val56,reg56⟩ := facts49
  have pc56 : s56.rip = e.base + 56#64 := by rw [ip56,pc49,BitVec.add_assoc] <;> rfl
  have sp56 : s56.regs.get .rsp = rsp e - 40#64 := by rw [reg56 _ (by decide),sp49]
  have cl56 : Clean e s56.mem := mem56.symm ▸ cl49
  have save56 := keep (r := .rcx) (by simp [sysvCalleeSaved]) save49 reg56
  have c49 := single (viewer := viewer) (off := 49) (i := i49) h v cl49 pc49 rfl (by change 49 + 7 ≤ 80; decide)
    live49 eq49 (depth40 sp49) [] [] [] rfl rfl rfl
  obtain ⟨s58,eq56⟩ : ∃ t, t = X86.step i56 s56 := ⟨_,rfl⟩
  have facts56 := c_step_xor_d_self s56 .rdx 2 live56
  try dsimp only at facts56
  have st56 := eq56.symm
  dsimp only [i56] at st56
  erw [st56] at facts56
  obtain ⟨live58,mem58,ip58,df58,val58,reg58⟩ := facts56
  have pc58 : s58.rip = e.base + 58#64 := by rw [ip58,pc56,BitVec.add_assoc] <;> rfl
  have sp58 : s58.regs.get .rsp = rsp e - 40#64 := by rw [reg58 _ (by decide),sp56]
  have cl58 : Clean e s58.mem := mem58.symm ▸ cl56
  have save58 := keep (r := .rdx) (by simp [sysvCalleeSaved]) save56 reg58
  have c56 := single (viewer := viewer) (off := 56) (i := i56) h v cl56 pc56 rfl (by change 56 + 2 ≤ 80; decide)
    live56 eq56 (depth40 sp56) [] [] [] rfl rfl rfl

  have scale : s58.regs.get .rcx = 1000000000#64 := by rw [reg58 _ (by decide),val56]
  obtain ⟨s61,eq58⟩ : ∃ t, t = X86.step i58 s58 := ⟨_,rfl⟩
  have facts58 := step_div_rcx s58 live58 val58 (by rw [scale]; decide)
  try dsimp only at facts58
  have st58 := eq58.symm
  dsimp only [i58] at st58
  erw [st58] at facts58
  obtain ⟨live61,mem61,ip61,df61,val61,reg61⟩ := facts58
  have pc61 : s61.rip = e.base + 61#64 := by rw [ip61,pc58,BitVec.add_assoc] <;> rfl
  have sp61 : s61.regs.get .rsp = rsp e - 40#64 := by rw [reg61 _ (by decide) (by decide),sp58]
  have cl61 : Clean e s61.mem := mem61.symm ▸ cl58
  have save61 := keepPair save58 reg61
  have c58 := single (viewer := viewer) (off := 58) (i := i58) h v cl58 pc58 rfl (by change 58 + 3 ≤ 80; decide)
    live58 eq58 (depth40 sp58) [] [] [] rfl rfl rfl
  obtain ⟨s65,eq61⟩ : ∃ t, t = X86.step i61 s61 := ⟨_,rfl⟩
  have facts61 := step_product s61 live61
  try dsimp only at facts61
  have st61 := eq61.symm
  dsimp only [i61] at st61
  erw [st61] at facts61
  obtain ⟨live65,mem65,ip65,df65,val65,reg65⟩ := facts61
  have pc65 : s65.rip = e.base + 65#64 := by rw [ip65,pc61,BitVec.add_assoc] <;> rfl
  have sp65 : s65.regs.get .rsp = rsp e - 40#64 := by rw [reg65 _ (by decide),sp61]
  have cl65 : Clean e s65.mem := mem65.symm ▸ cl61
  have save65 := keep (r := .rax) (by simp [sysvCalleeSaved]) save61 reg65
  have c61 := single (viewer := viewer) (off := 61) (i := i61) h v cl61 pc61 rfl (by change 61 + 4 ≤ 80; decide)
    live61 eq61 (depth40 sp61) [] [] [] rfl rfl rfl
  have same : s65.mem = s49.mem := by rw [mem65,mem61,mem58,mem56]
  have finish : Ready e s65 65 :=
    ⟨live65,pc65,sp65,by rw [df65,df61,df58,df56,start.df],save65,cl65⟩

  refine ⟨s65,(((c49.join c56).join c58).join c61),finish,same,?_⟩
  have lim : amount k m a < 2^64 := amt ▸ (s49.regs.get .rax).isLt
  have small : amount k m a / 1000000000 < 2^63 := by omega
  have fits : rounded k m a < 2^64 := by unfold rounded; omega
  rw [val65,val61,reg61 _ (by decide) (by decide),scale,reg58 _ (by decide),reg56 _ (by decide),amt]
  change (Value.imulPair .q (BitVec.ofNat 64 (amount k m a / 1000000000))
    (BitVec.ofNat 64 1000000000)).1.toNat = _
  rw [imulPair_q_of_small _ _ small (by decide),BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt fits

end Lantern.Proofs.X86_64.GloasConsolidation
