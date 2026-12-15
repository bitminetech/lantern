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


def calcTrace (k : Kind) (e : Contract.Env) : Trace :=
  [(e.base + 42#64, (i42 k)),
    (e.base + 49#64, i49),
    (e.base + 56#64, i56),
    (e.base + 59#64, i59)]

def extraReads (viewer : Contract.Env) (k : Kind) (a : Args) :=
  visible viewer (addr (a.config + divisorOffset k)) ++ visible viewer (addr (a.config + 176))

theorem compute (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a) (r : Resume e m a t)
    (s42 : Cpu) (start : Ready e s42 42) (mem : s42.mem = t.mem)
    (cfg : s42.regs.get .rsi = addr a.config) (zero : s42.regs.get .rdx = 0#64)
    (total : (s42.regs.get .rax).toNat = Lantern.Reference.GetTotalActiveBalance.expectedTotalActiveBalance m a.toBalance) :
    ∃ u, Chunk e viewer s42 u (calcTrace k e) (extraReads viewer k a) [] [] ∧ Ready e u 63 ∧
      u.mem = t.mem ∧ (u.regs.get .rax).toNat = amount k m a := by
  have live42 := start.live
  have sp42 := start.sp
  have pc42 := start.ip
  have cl42 := start.clean
  have save42 := start.saved

  let ea : Ea := { base := some .rsi, disp := BitVec.ofNat 64 (divisorOffset k) }
  have ad : Ea.addr ea s42 (s42.rip + 7#64) = addr (a.config + divisorOffset k) := by
    simp [ea,Ea.addr,Ea.offset,cfg,addr,← BitVec.ofNat_add]
  have nz : s42.mem.readSize .q (Ea.addr ea s42 (s42.rip + 7#64)) ≠ 0#64 := by
    intro bad
    have vz := readConfig v ent r _ (.inl rfl)
    rw [ad,mem] at bad
    rw [bad] at vz
    exact (Nat.ne_of_gt ent.positive) vz.symm
  obtain ⟨s49,eq42⟩ : ∃ t, t = X86.step (i42 k) s42 := ⟨_,rfl⟩
  have facts42 := quotient s42 ea live42 rfl zero nz
  try dsimp only at facts42
  have st42 := eq42.symm
  dsimp only [i42] at st42
  erw [st42] at facts42
  obtain ⟨live49,mem49,ip49,df49,val49,reg49⟩ := facts42
  have pc49 : s49.rip = e.base + 49#64 := by rw [ip49,pc42,BitVec.add_assoc] <;> rfl
  have sp49 : s49.regs.get .rsp = rsp e - 40#64 := by rw [reg49 _ (by decide) (by decide),sp42]
  have cl49 : Clean e s49.mem := mem49.symm ▸ cl42
  have save49 := keepPair save42 reg49
  have c42 := single (viewer := viewer) (off := 42) (i := (i42 k)) h v cl42 pc42 rfl (by change 42 + 7 ≤ 94; decide)
    live42 eq42 (depth40 sp42) (visible viewer (addr (a.config + divisorOffset k))) [] [] (by
      apply visibleOne
      rw [← ad]
      rfl) rfl rfl
  obtain ⟨s56,eq49⟩ : ∃ t, t = X86.step i49 s49 := ⟨_,rfl⟩
  have facts49 := step_mov_load_rsi s49 176#64 .rcx 7 live49
  try dsimp only at facts49
  have st49 := eq49.symm
  dsimp only [i49] at st49
  erw [st49] at facts49
  obtain ⟨live56,mem56,ip56,df56,val56,reg56⟩ := facts49
  have pc56 : s56.rip = e.base + 56#64 := by rw [ip56,pc49,BitVec.add_assoc] <;> rfl
  have sp56 : s56.regs.get .rsp = rsp e - 40#64 := by rw [reg56 _ (by decide),sp49]
  have cl56 : Clean e s56.mem := mem56.symm ▸ cl49
  have save56 := keep (r := .rcx) (by simp [sysvCalleeSaved]) save49 reg56

  have ad49 : s49.regs.get .rsi + 176#64 = addr (a.config + 176) := by
    rw [reg49 _ (by decide) (by decide),cfg]
    exact (BitVec.ofNat_add _ _).symm
  have c49 := single (viewer := viewer) (off := 49) (i := i49) h v cl49 pc49 rfl (by change 49 + 7 ≤ 94; decide)
    live49 eq49 (depth40 sp49) (visible viewer (addr (a.config + 176))) [] [] (by
      apply visibleOne
      rw [← ad49]
      simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]) rfl rfl
  obtain ⟨s59,eq56⟩ : ∃ t, t = X86.step i56 s56 := ⟨_,rfl⟩
  have facts56 := step_cmp_q_rax_rcx s56 live56
  try dsimp only at facts56
  have st56 := eq56.symm
  dsimp only [i56] at st56
  erw [st56] at facts56
  obtain ⟨live59,mem59,ip59,df59,flags59,regs59⟩ := facts56
  have pc59 : s59.rip = e.base + 59#64 := by rw [ip59,pc56,BitVec.add_assoc] <;> rfl
  have sp59 : s59.regs.get .rsp = rsp e - 40#64 := by rw [regs59,sp56]
  have cl59 : Clean e s59.mem := mem59.symm ▸ cl56
  have save59 : Saved e s59 := by intro g hg; rw [regs59]; exact save56 g hg
  have c56 := single (viewer := viewer) (off := 56) (i := i56) h v cl56 pc56 rfl (by change 56 + 3 ≤ 94; decide)
    live56 eq56 (depth40 sp56) [] [] [] rfl rfl rfl
  obtain ⟨s63,eq59⟩ : ∃ t, t = X86.step i59 s59 := ⟨_,rfl⟩
  have facts59 := selectMax s59 .rax .rcx 4 live59
  try dsimp only at facts59
  have st59 := eq59.symm
  dsimp only [i59] at st59
  erw [st59] at facts59
  obtain ⟨live63,mem63,ip63,df63,val63,reg63⟩ := facts59
  have pc63 : s63.rip = e.base + 63#64 := by rw [ip63,pc59,BitVec.add_assoc] <;> rfl
  have sp63 : s63.regs.get .rsp = rsp e - 40#64 := by rw [reg63 _ (by decide),sp59]
  have cl63 : Clean e s63.mem := mem63.symm ▸ cl59
  have save63 := keep (r := .rax) (by simp [sysvCalleeSaved]) save59 reg63
  have c59 := single (viewer := viewer) (off := 59) (i := i59) h v cl59 pc59 rfl (by change 59 + 4 ≤ 94; decide)
    live59 eq59 (depth40 sp59) [] [] [] rfl rfl rfl
  have same : s63.mem = s42.mem := by rw [mem63,mem59,mem56,mem49]
  have finish : Ready e s63 63 :=
    ⟨live63,pc63,sp63,by rw [df63,df59,df56,df49,start.df],save63,cl63⟩

  have amountEq : (s63.regs.get .rax).toNat = amount k m a := by
    rw [val63,flags59,regs59,chosen,val56,ad49,mem49,mem,
      readConfig v ent r _ (.inr rfl),reg56 _ (by decide),val49,ad,mem,
      readConfig v ent r _ (.inl rfl)]
    have lt := Nat.lt_of_le_of_lt (Nat.div_le_self _ (u64At m (a.config + divisorOffset k)))
      (s42.regs.get .rax).isLt
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,total]
    rfl
  refine ⟨s63,?_,finish,same.trans mem,amountEq⟩
  simpa only [List.append_nil,extraReads,calcTrace,List.cons_append,List.nil_append] using
    (((c42.join c49).join c56).join c59)

end Lantern.Proofs.X86_64.BalanceChurn
