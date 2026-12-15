import LanternProofs.X86_64.BalanceChurn.Round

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


def storeTrace (e : Contract.Env) : Trace :=
  [(e.base + 79#64, i79),
    (e.base + 84#64, i84),
    (e.base + 87#64, i87)]

def Stable (e : Contract.Env) (m : Memory) (a : Args) (f : Cpu) :=
  ∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read p = m p

theorem write (h : Layout k e a l) (v : Valid k e m a)
    (incl : ∀ p, stack e p → stack viewer p) (ent : Entry k m a)
    (r : Resume e m a t) (s79 : Cpu) (start : Ready e s79 79)
    (mem : s79.mem = t.mem) (value : (s79.regs.get .rax).toNat = rounded k m a) :
    ∃ u, Chunk e viewer s79 u (storeTrace e) [] (visible viewer (addr a.out)) [] ∧ Ready e u 89 ∧
      (u.regs.get .rax).toNat = Status.OK ∧ Stable e m a u ∧
      u.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e) ∧
      HoldsU64 u.mem.read a.out (rounded k m a) := by
  have live79 := start.live
  have sp79 := start.sp
  have pc79 := start.ip
  have cl79 := start.clean
  have save79 := start.saved
  obtain ⟨s84,eq79⟩ : ∃ t, t = X86.step i79 s79 := ⟨_,rfl⟩
  have facts79 := step_mov_load_rsp s79 .rcx 8#64 5 live79
  try dsimp only at facts79
  have st79 := eq79.symm
  dsimp only [i79] at st79
  erw [st79] at facts79
  obtain ⟨live84,mem84,ip84,df84,val84,reg84⟩ := facts79
  have pc84 : s84.rip = e.base + 84#64 := by rw [ip84,pc79,BitVec.add_assoc] <;> rfl
  have sp84 : s84.regs.get .rsp = rsp e - 40#64 := by rw [reg84 _ (by decide),sp79]
  have cl84 : Clean e s84.mem := mem84.symm ▸ cl79
  have save84 := keep (r := .rcx) (by simp [sysvCalleeSaved]) save79 reg84
  have addr79 : s79.regs.get .rsp + 8#64 = rsp e - 32#64 := by rw [sp79]; bv_omega
  rw [addr79] at val84
  have c79 := single (viewer := viewer) (off := 79) (i := i79) h v cl79 pc79 rfl (by change 79 + 5 ≤ 94; decide)
    live79 eq79 (depth40 sp79) [] [] [] (by
      rw [visibleOne (b := s79.regs.get .rsp + 8#64)
        (by simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr79]; exact masked h v incl 32 (by decide)) rfl rfl

  rw [mem,r.out] at val84
  have fit : Fits a.out 8 := ent.balance.2.2.2.2.2.2.2.1
  obtain ⟨s87,eq84⟩ : ∃ t, t = X86.step i84 s84 := ⟨_,rfl⟩
  have facts84 := step_mov_store_rcx s84 live84
  try dsimp only at facts84
  have st84 := eq84.symm
  dsimp only [i84] at st84
  erw [st84] at facts84
  obtain ⟨live87,mem87,ip87,df87,regs87⟩ := facts84
  have pc87 : s87.rip = e.base + 87#64 := by rw [ip87,pc84,BitVec.add_assoc] <;> rfl
  have sp87 : s87.regs.get .rsp = rsp e - 40#64 := by rw [regs87,sp84]
  have save87 : Saved e s87 := by intro g hg; rw [regs87]; exact save84 g hg
  have c84 := single (viewer := viewer) (off := 84) (i := i84) h v cl84 pc84 rfl (by change 84 + 3 ≤ 94; decide)
    live84 eq84 (depth40 sp84) [] (visible viewer (addr a.out)) [] rfl (by
      apply visibleOne
      simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,val84]) rfl

  rw [val84,reg84 _ (by decide),mem84,mem] at mem87
  have kept (p : Val) (no : ¬Within a.out 8 p) : s87.mem.read p = t.mem.read p := by
    rw [mem87]
    exact writeSize_q_unchanged _ _ _ fit p no
  have cl87 : Clean e s87.mem := fun p cp =>
    (kept p (fun hw => v.dataApart p hw cp)).trans (cleanStack v r.outside p cp)
  obtain ⟨s89,eq87⟩ : ∃ t, t = X86.step i87 s87 := ⟨_,rfl⟩
  have facts87 := step_xor_eax s87 live87
  try dsimp only at facts87
  have st87 := eq87.symm
  dsimp only [i87] at st87
  erw [st87] at facts87
  obtain ⟨live89,mem89,ip89,df89,val89,reg89⟩ := facts87
  have pc89 : s89.rip = e.base + 89#64 := by rw [ip89,pc87,BitVec.add_assoc] <;> rfl
  have sp89 : s89.regs.get .rsp = rsp e - 40#64 := by rw [reg89 _ (by decide),sp87]
  have cl89 : Clean e s89.mem := mem89.symm ▸ cl87
  have save89 := keep (r := .rax) (by simp [sysvCalleeSaved]) save87 reg89
  have c87 := single (viewer := viewer) (off := 87) (i := i87) h v cl87 pc87 rfl (by change 87 + 2 ≤ 94; decide)
    live87 eq87 (depth40 sp87) [] [] [] rfl rfl rfl

  refine ⟨s89,?_,⟨live89,pc89,sp89,by rw [df89,df87,df84,start.df],save89,cl89⟩,?_,?_,?_,?_⟩
  · simpa only [storeTrace,List.nil_append,List.cons_append,List.append_nil] using ((c79.join c84).join c87)
  · rw [val89]; rfl
  · intro p nw ns
    rw [mem89,kept p nw,r.outside p ns,v.memory]
  · rw [mem89,← r.caller]
    apply readSize_eq_of_agree
    intro i hi
    apply kept
    have hp := slotByte h v 0 (by decide) i hi
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] at hp
    exact (v.stackApart _ (slotIn h v 0 (by decide) _ hp)).2.2
  · rw [mem89,mem87,← value]
    exact ⟨BitVec.isLt _,readLE_write8 _ _ _ fit⟩

end Lantern.Proofs.X86_64.BalanceChurn
