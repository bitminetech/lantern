import LanternProofs.X86_64.ValidatorReward.Compute

namespace Lantern.Proofs.X86_64.ValidatorReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


open BaseReward (i59 i62 step_mov_load_rsp step_mov_store_rcx step_xor_eax)

def storeTrace (e : Contract.Env) (l : Site) : Trace :=
  [word e (storePC l) destination,word e (storePC l+5) i59,word e (storePC l+8) i62]

def Stable (e : Contract.Env) (m : Memory) (a : Args) (f : Cpu) :=
  ∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read p = m p

theorem write (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) (ent : Entry m a)
    (r : RootDone e m a l t) (s55 : Cpu) (start : Ready e l s55 (storePC l))
    (mem : s55.mem = t.mem) (value : (s55.regs.get .rax).toNat = reward m a) :
    ∃ u, Chunk e viewer s55 u (storeTrace e l) [] (visible viewer (addr a.out)) [] ∧ Ready e l u (endPC l) ∧
      (u.regs.get .rax).toNat = Status.OK ∧ Stable e m a u ∧
      u.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e) ∧
      HoldsU64 u.mem.read a.out (reward m a) := by
  have live55 := start.live
  have sp55 := start.sp
  have pc55 := start.ip
  have cl55 := start.clean
  have save55 := start.saved
  obtain ⟨s59,eq55⟩ : ∃ t, t = X86.step destination s55 := ⟨_,rfl⟩
  have facts55 := step_mov_load_rsp s55 .rcx 16#64 5 live55
  try dsimp only at facts55
  have st55 := eq55.symm
  dsimp only [destination] at st55
  erw [st55] at facts55
  obtain ⟨live59,mem59,ip59,df59,val59,reg59⟩ := facts55
  have pc59 : s59.rip = e.base + addr (storePC l+5) := by rw [ip59,pc55,BitVec.add_assoc];unfold storePC;cases l.k <;> rfl
  have sp59 : s59.regs.get .rsp = frame e l := by rw [reg59 _ (by decide),sp55]
  have cl59 : Clean e s59.mem := mem59.symm ▸ cl55
  have save59 := keep (r := .rcx) (by simp [sysvCalleeSaved]) save55 reg59
  have addr55 : s55.regs.get .rsp + 16#64 = localAddr e l 16 := by rw [sp55];exact fadd e l 16 (by have := dims l;omega)
  rw [addr55] at val59
  have c55 := single (viewer := viewer) (off := storePC l) (i := destination) h v cl55 pc55 (by unfold storePC;cases l.k <;> rfl) (by unfold storePC;cases l.k <;> decide)
    live55 eq55 (depthLocal h sp55) [] [] [] (by
      rw [visibleOne (b := s55.regs.get .rsp + 16#64)
        (by simp [destination,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr55]; exact masked h v incl (own l-16) (by have := dims l;omega)) rfl rfl

  rw [mem,r.out] at val59
  have fit : Fits a.out 8 := ent.balance.2.2.2.2.2.2.2.1
  obtain ⟨s62,eq59⟩ : ∃ t, t = X86.step i59 s59 := ⟨_,rfl⟩
  have facts59 := step_mov_store_rcx s59 live59
  try dsimp only at facts59
  have st59 := eq59.symm
  dsimp only [i59] at st59
  erw [st59] at facts59
  obtain ⟨live62,mem62,ip62,df62,regs62⟩ := facts59
  have pc62 : s62.rip = e.base + addr (storePC l+8) := by rw [ip62,pc59,BitVec.add_assoc];unfold storePC;cases l.k <;> rfl
  have sp62 : s62.regs.get .rsp = frame e l := by rw [regs62,sp59]
  have save62 : Saved e s62 := by intro g hg; rw [regs62]; exact save59 g hg
  have c59 := single (viewer := viewer) (off := storePC l+5) (i := i59) h v cl59 pc59 (by unfold storePC;cases l.k <;> rfl) (by unfold storePC;cases l.k <;> decide)
    live59 eq59 (depthLocal h sp59) [] (visible viewer (addr a.out)) [] rfl (by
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
  have pc64 : s64.rip = e.base + addr (endPC l) := by rw [ip64,pc62,BitVec.add_assoc];unfold storePC endPC;cases l.k <;> rfl
  have sp64 : s64.regs.get .rsp = frame e l := by rw [reg64 _ (by decide),sp62]
  have cl64 : Clean e s64.mem := mem64.symm ▸ cl62
  have save64 := keep (r := .rax) (by simp [sysvCalleeSaved]) save62 reg64
  have c62 := single (viewer := viewer) (off := storePC l+8) (i := i62) h v cl62 pc62 (by unfold storePC;cases l.k <;> rfl) (by unfold storePC;cases l.k <;> decide)
    live62 eq62 (depthLocal h sp62) [] [] [] rfl rfl rfl

  refine ⟨s64,?_,⟨live64,pc64,sp64,by rw [df64,df62,df59,start.df],save64,cl64⟩,?_,?_,?_,?_⟩
  · simpa only [storeTrace,word,addr,List.nil_append,List.cons_append,List.append_nil] using ((c55.join c59).join c62)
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

end Lantern.Proofs.X86_64.ValidatorReward
