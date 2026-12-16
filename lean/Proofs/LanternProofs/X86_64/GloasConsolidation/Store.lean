import LanternProofs.X86_64.GloasConsolidation.Round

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


def storeTrace (e : Contract.Env) : Trace :=
  [(e.base + 65#64, i65),
    (e.base + 70#64, i70),
    (e.base + 73#64, i73)]

def Stable (e : Contract.Env) (m : Memory) (a : Args) (f : Cpu) :=
  ∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read p = m p

theorem write (h : Layout k e a l) (v : Valid k e m a)
    (incl : ∀ p, stack e p → stack viewer p) (ent : Entry k m a)
    (r : Resume e m a t) (s65 : Cpu) (start : Ready e s65 65)
    (mem : s65.mem = t.mem) (value : (s65.regs.get .rax).toNat = rounded k m a) :
    ∃ u, Chunk e viewer s65 u (storeTrace e) [] (visible viewer (addr a.out)) [] ∧ Ready e u 75 ∧
      (u.regs.get .rax).toNat = Status.OK ∧ Stable e m a u ∧
      u.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e) ∧
      HoldsU64 u.mem.read a.out (rounded k m a) := by
  have live65 := start.live
  have sp65 := start.sp
  have pc65 := start.ip
  have cl65 := start.clean
  have save65 := start.saved
  obtain ⟨s70,eq65⟩ : ∃ t, t = X86.step i65 s65 := ⟨_,rfl⟩
  have facts65 := step_mov_load_rsp s65 .rcx 8#64 5 live65
  try dsimp only at facts65
  have st65 := eq65.symm
  dsimp only [i65] at st65
  erw [st65] at facts65
  obtain ⟨live70,mem70,ip70,df70,val70,reg70⟩ := facts65
  have pc70 : s70.rip = e.base + 70#64 := by rw [ip70,pc65,BitVec.add_assoc] <;> rfl
  have sp70 : s70.regs.get .rsp = rsp e - 40#64 := by rw [reg70 _ (by decide),sp65]
  have cl70 : Clean e s70.mem := mem70.symm ▸ cl65
  have save70 := keep (r := .rcx) (by simp [sysvCalleeSaved]) save65 reg70
  have addr65 : s65.regs.get .rsp + 8#64 = rsp e - 32#64 := by rw [sp65]; bv_omega
  rw [addr65] at val70
  have c65 := single (viewer := viewer) (off := 65) (i := i65) h v cl65 pc65 rfl (by change 65 + 5 ≤ 80; decide)
    live65 eq65 (depth40 sp65) [] [] [] (by
      rw [visibleOne (b := s65.regs.get .rsp + 8#64)
        (by simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr65]; exact masked h v incl 32 (by decide)) rfl rfl

  rw [mem,r.out] at val70
  have fit : Fits a.out 8 := ent.balance.2.2.2.2.2.2.2.1
  obtain ⟨s73,eq70⟩ : ∃ t, t = X86.step i70 s70 := ⟨_,rfl⟩
  have facts70 := step_mov_store_rcx s70 live70
  try dsimp only at facts70
  have st70 := eq70.symm
  dsimp only [i70] at st70
  erw [st70] at facts70
  obtain ⟨live73,mem73,ip73,df73,regs73⟩ := facts70
  have pc73 : s73.rip = e.base + 73#64 := by rw [ip73,pc70,BitVec.add_assoc] <;> rfl
  have sp73 : s73.regs.get .rsp = rsp e - 40#64 := by rw [regs73,sp70]
  have save73 : Saved e s73 := by intro g hg; rw [regs73]; exact save70 g hg
  have c70 := single (viewer := viewer) (off := 70) (i := i70) h v cl70 pc70 rfl (by change 70 + 3 ≤ 80; decide)
    live70 eq70 (depth40 sp70) [] (visible viewer (addr a.out)) [] rfl (by
      apply visibleOne
      simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,val70]) rfl

  rw [val70,reg70 _ (by decide),mem70,mem] at mem73
  have kept (p : Val) (no : ¬Within a.out 8 p) : s73.mem.read p = t.mem.read p := by
    rw [mem73]
    exact writeSize_q_unchanged _ _ _ fit p no
  have cl73 : Clean e s73.mem := fun p cp =>
    (kept p (fun hw => v.dataApart p hw cp)).trans (cleanStack v r.outside p cp)
  obtain ⟨s75,eq73⟩ : ∃ t, t = X86.step i73 s73 := ⟨_,rfl⟩
  have facts73 := step_xor_eax s73 live73
  try dsimp only at facts73
  have st73 := eq73.symm
  dsimp only [i73] at st73
  erw [st73] at facts73
  obtain ⟨live75,mem75,ip75,df75,val75,reg75⟩ := facts73
  have pc75 : s75.rip = e.base + 75#64 := by rw [ip75,pc73,BitVec.add_assoc] <;> rfl
  have sp75 : s75.regs.get .rsp = rsp e - 40#64 := by rw [reg75 _ (by decide),sp73]
  have cl75 : Clean e s75.mem := mem75.symm ▸ cl73
  have save75 := keep (r := .rax) (by simp [sysvCalleeSaved]) save73 reg75
  have c73 := single (viewer := viewer) (off := 73) (i := i73) h v cl73 pc73 rfl (by change 73 + 2 ≤ 80; decide)
    live73 eq73 (depth40 sp73) [] [] [] rfl rfl rfl

  refine ⟨s75,?_,⟨live75,pc75,sp75,by rw [df75,df73,df70,start.df],save75,cl75⟩,?_,?_,?_,?_⟩
  · simpa only [storeTrace,List.nil_append,List.cons_append,List.append_nil] using ((c65.join c70).join c73)
  · rw [val75]; rfl
  · intro p nw ns
    rw [mem75,kept p nw,r.outside p ns,v.memory]
  · rw [mem75,← r.caller]
    apply readSize_eq_of_agree
    intro i hi
    apply kept
    have hp := slotByte h v 0 (by decide) i hi
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] at hp
    exact (v.stackApart _ (slotIn h v 0 (by decide) _ hp)).2.2
  · rw [mem75,mem73,← value]
    exact ⟨BitVec.isLt _,readLE_write8 _ _ _ fit⟩

end Lantern.Proofs.X86_64.GloasConsolidation
