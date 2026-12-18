import LanternProofs.X86_64.ActivationChurn.Calculate

namespace Lantern.Proofs.X86_64.ActivationChurn

open X86
open Lantern.Proofs.X86_64.BalanceChurn (readSize_eq_of_agree step_mov_load_rsp step_mov_store_rcx step_xor_eax)
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ActivationChurn
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


def storeTrace (e : Contract.Env) : Trace :=
  [(e.base + 51#64, i51),
    (e.base + 56#64, i56),
    (e.base + 59#64, i59)]

def Stable (e : Contract.Env) (m : Memory) (a : Args) (f : Cpu) :=
  ∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read p = m p

theorem write (h : Layout k e a l) (v : Valid k e m a)
    (inc : ∀ p, stack e p → stack viewer p) (ent : Entry k m a)
    (r : Resume k e m a t) (s51 : Cpu) (start : Ready e s51 51)
    (mem : s51.mem = t.mem) (value : (s51.regs.get .rax).toNat = limit k m a) :
    ∃ u, Chunk e viewer s51 u (storeTrace e) [] (visible viewer (addr a.out)) [] ∧ Ready e u 61 ∧
      (u.regs.get .rax).toNat = Status.OK ∧ Stable e m a u ∧
      u.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e) ∧
      HoldsU64 u.mem.read a.out (limit k m a) := by
  have live51 := start.live
  have sp51 := start.sp
  have pc51 := start.ip
  have cl51 := start.clean
  have save51 := start.saved
  obtain ⟨s56,eq51⟩ : ∃ t, t = X86.step i51 s51 := ⟨_,rfl⟩
  have facts51 := step_mov_load_rsp s51 .rcx 8#64 5 live51
  try dsimp only at facts51
  have st51 := eq51.symm
  dsimp only [i51] at st51
  erw [st51] at facts51
  obtain ⟨live56,mem56,ip56,df56,val56,reg56⟩ := facts51
  have pc56 : s56.rip = e.base + 56#64 := by rw [ip56,pc51,BitVec.add_assoc] <;> rfl
  have sp56 : s56.regs.get .rsp = rsp e - 40#64 := by rw [reg56 _ (by decide),sp51]
  have cl56 : Clean e s56.mem := mem56.symm ▸ cl51
  have save56 := keep (r := .rcx) (by simp [sysvCalleeSaved]) save51 reg56
  have addr51 : s51.regs.get .rsp + 8#64 = rsp e - 32#64 := by rw [sp51]; bv_omega
  rw [addr51] at val56
  have c51 := single (viewer:=viewer) (off := 51) (i := i51) h v cl51 pc51 rfl (by change 51 + 5 ≤ 66; decide)
    live51 eq51 (depth40 sp51) [] [] [] (by
      rw [visibleOne (b := s51.regs.get .rsp + 8#64)
        (by simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr51]; exact masked h v inc 32 (by decide)) rfl rfl

  rw [mem,r.out] at val56
  have fit : Fits a.out 8 := ent.balance.2.2.2.2.2.2.2.1
  obtain ⟨s59,eq56⟩ : ∃ t, t = X86.step i56 s56 := ⟨_,rfl⟩
  have facts56 := step_mov_store_rcx s56 live56
  try dsimp only at facts56
  have st56 := eq56.symm
  dsimp only [i56] at st56
  erw [st56] at facts56
  obtain ⟨live59,mem59,ip59,df59,regs59⟩ := facts56
  have pc59 : s59.rip = e.base + 59#64 := by rw [ip59,pc56,BitVec.add_assoc] <;> rfl
  have sp59 : s59.regs.get .rsp = rsp e - 40#64 := by rw [regs59,sp56]
  have save59 : Saved e s59 := by intro g hg; rw [regs59]; exact save56 g hg
  have c56 := single (viewer:=viewer) (off := 56) (i := i56) h v cl56 pc56 rfl (by change 56 + 3 ≤ 66; decide)
    live56 eq56 (depth40 sp56) [] (visible viewer (addr a.out)) [] rfl (by
      apply visibleOne
      simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,val56]) rfl

  rw [val56,reg56 _ (by decide),mem56,mem] at mem59
  have kept (p : Val) (no : ¬Within a.out 8 p) : s59.mem.read p = t.mem.read p := by
    rw [mem59]
    exact writeSize_q_unchanged _ _ _ fit p no
  have cl59 : Clean e s59.mem := fun p cp =>
    (kept p (fun hw => v.dataApart p hw cp)).trans (cleanStack v r.outside p cp)
  obtain ⟨s61,eq59⟩ : ∃ t, t = X86.step i59 s59 := ⟨_,rfl⟩
  have facts59 := step_xor_eax s59 live59
  try dsimp only at facts59
  have st59 := eq59.symm
  dsimp only [i59] at st59
  erw [st59] at facts59
  obtain ⟨live61,mem61,ip61,df61,val61,reg61⟩ := facts59
  have pc61 : s61.rip = e.base + 61#64 := by rw [ip61,pc59,BitVec.add_assoc] <;> rfl
  have sp61 : s61.regs.get .rsp = rsp e - 40#64 := by rw [reg61 _ (by decide),sp59]
  have cl61 : Clean e s61.mem := mem61.symm ▸ cl59
  have save61 := keep (r := .rax) (by simp [sysvCalleeSaved]) save59 reg61
  have c59 := single (viewer:=viewer) (off := 59) (i := i59) h v cl59 pc59 rfl (by change 59 + 2 ≤ 66; decide)
    live59 eq59 (depth40 sp59) [] [] [] rfl rfl rfl

  refine ⟨s61,?_,⟨live61,pc61,sp61,by rw [df61,df59,df56,start.df],save61,cl61⟩,?_,?_,?_,?_⟩
  · simpa only [storeTrace,List.nil_append,List.cons_append,List.append_nil] using ((c51.join c56).join c59)
  · rw [val61]; rfl
  · intro p nw ns
    rw [mem61,kept p nw,r.outside p ns,v.memory]
  · rw [mem61,← r.caller]
    apply readSize_eq_of_agree
    intro i hi
    apply kept
    have hp := slotByte h v 0 (by decide) i hi
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] at hp
    exact (v.stackApart _ (slotIn h v 0 (by decide) _ hp)).2.2
  · rw [mem61,mem59,← value]
    exact ⟨BitVec.isLt _,readLE_write8 _ _ _ fit⟩

end Lantern.Proofs.X86_64.ActivationChurn
