import LanternProofs.X86_64.EarlierConsolidation.Calculate

namespace Lantern.Proofs.X86_64.EarlierConsolidation

open X86
open Lantern.Proofs.X86_64.BalanceChurn (readSize_eq_of_agree step_mov_load_rsp step_mov_store_rcx step_xor_eax)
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


def storeTrace (e : Contract.Env) : Trace :=
  [(e.base + 54#64, i54),
    (e.base + 59#64, i59),
    (e.base + 62#64, i62)]

def Stable (e : Contract.Env) (m : Memory) (a : Args) (f : Cpu) :=
  ∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read p = m p

theorem write (h : Layout e a l) (v : Valid e m a)
    (inc : ∀ p, stack e p → stack viewer p) (ent : Entry m a)
    (r : Resume e m a t) (s54 : Cpu) (start : Ready e s54 54)
    (mem : s54.mem = t.mem) (value : (s54.regs.get .rax).toNat = difference m a) :
    ∃ u, Chunk e viewer s54 u (storeTrace e) [] (visible viewer (addr a.out)) [] ∧ Ready e u 64 ∧
      (u.regs.get .rax).toNat = Status.OK ∧ Stable e m a u ∧
      u.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e) ∧
      HoldsU64 u.mem.read a.out (difference m a) := by
  have live54 := start.live
  have sp54 := start.sp
  have pc54 := start.ip
  have cl54 := start.clean
  have save54 := start.saved
  obtain ⟨s59,eq54⟩ : ∃ t, t = X86.step i54 s54 := ⟨_,rfl⟩
  have facts54 := step_mov_load_rsp s54 .rcx 8#64 5 live54
  try dsimp only at facts54
  have st54 := eq54.symm
  dsimp only [i54] at st54
  erw [st54] at facts54
  obtain ⟨live59,mem59,ip59,df59,val59,reg59⟩ := facts54
  have pc59 : s59.rip = e.base + 59#64 := by rw [ip59,pc54,BitVec.add_assoc] <;> rfl
  have sp59 : s59.regs.get .rsp = rsp e - 40#64 := by rw [reg59 _ (by decide),sp54]
  have cl59 : Clean e s59.mem := mem59.symm ▸ cl54
  have save59 := keep (r := .rcx) (by simp [sysvCalleeSaved]) save54 reg59
  have addr54 : s54.regs.get .rsp + 8#64 = rsp e - 32#64 := by rw [sp54]; bv_omega
  rw [addr54] at val59
  have c54 := single (viewer:=viewer) (off := 54) (i := i54) h v cl54 pc54 rfl (by change 54 + 5 ≤ 69; decide)
    live54 eq54 (depth40 sp54) [] [] [] (by
      rw [visibleOne (b := s54.regs.get .rsp + 8#64)
        (by simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr54]; exact masked h v inc 32 (by decide)) rfl rfl

  rw [mem,r.out] at val59
  have fit : Fits a.out 8 := ent.balance.2.2.2.2.2.2.2.1
  obtain ⟨s62,eq59⟩ : ∃ t, t = X86.step i59 s59 := ⟨_,rfl⟩
  have facts59 := step_mov_store_rcx s59 live59
  try dsimp only at facts59
  have st59 := eq59.symm
  dsimp only [i59] at st59
  erw [st59] at facts59
  obtain ⟨live62,mem62,ip62,df62,regs62⟩ := facts59
  have pc62 : s62.rip = e.base + 62#64 := by rw [ip62,pc59,BitVec.add_assoc] <;> rfl
  have sp62 : s62.regs.get .rsp = rsp e - 40#64 := by rw [regs62,sp59]
  have save62 : Saved e s62 := by intro g hg; rw [regs62]; exact save59 g hg
  have c59 := single (viewer:=viewer) (off := 59) (i := i59) h v cl59 pc59 rfl (by change 59 + 3 ≤ 69; decide)
    live59 eq59 (depth40 sp59) [] (visible viewer (addr a.out)) [] rfl (by
      apply visibleOne
      simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,val59]) rfl

  rw [val59,reg59 _ (by decide),mem59,mem] at mem62
  have kept (p : Val) (no : ¬Within a.out 8 p) : s62.mem.read p = t.mem.read p := by
    rw [mem62]
    exact writeSize_q_unchanged _ _ _ fit p no
  have cl62 : Clean e s62.mem := fun p cp =>
    (kept p (fun hw => v.dataApart p hw cp)).trans (cleanStack v r.outside p cp)
  obtain ⟨s64,eq62⟩ : ∃ t, t = X86.step i62 s62 := ⟨_,rfl⟩
  have facts62 := step_xor_eax s62 live62
  try dsimp only at facts62
  have st62 := eq62.symm
  dsimp only [i62] at st62
  erw [st62] at facts62
  obtain ⟨live64,mem64,ip64,df64,val64,reg64⟩ := facts62
  have pc64 : s64.rip = e.base + 64#64 := by rw [ip64,pc62,BitVec.add_assoc] <;> rfl
  have sp64 : s64.regs.get .rsp = rsp e - 40#64 := by rw [reg64 _ (by decide),sp62]
  have cl64 : Clean e s64.mem := mem64.symm ▸ cl62
  have save64 := keep (r := .rax) (by simp [sysvCalleeSaved]) save62 reg64
  have c62 := single (viewer:=viewer) (off := 62) (i := i62) h v cl62 pc62 rfl (by change 62 + 2 ≤ 69; decide)
    live62 eq62 (depth40 sp62) [] [] [] rfl rfl rfl

  refine ⟨s64,?_,⟨live64,pc64,sp64,by rw [df64,df62,df59,start.df],save64,cl64⟩,?_,?_,?_,?_⟩
  · simpa only [storeTrace,List.nil_append,List.cons_append,List.append_nil] using ((c54.join c59).join c62)
  · rw [val64]; rfl
  · intro p nw ns
    rw [mem64,kept p nw,r.outside p ns,v.memory]
  · rw [mem64,← r.caller]
    apply readSize_eq_of_agree
    intro i hi
    apply kept
    have hp := slotByte h v 0 (by decide) i hi
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] at hp
    exact (v.stackApart _ (slotIn h v 0 (by decide) _ hp)).2.2
  · rw [mem64,mem62,← value]
    exact ⟨BitVec.isLt _,readLE_write8 _ _ _ fit⟩

end Lantern.Proofs.X86_64.EarlierConsolidation
