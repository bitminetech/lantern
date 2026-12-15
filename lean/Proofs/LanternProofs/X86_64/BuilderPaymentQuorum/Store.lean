import LanternProofs.X86_64.BuilderPaymentQuorum.Calculate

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


def storeTrace (e : Contract.Env) : Trace :=
  [(e.base + 62#64,i62),(e.base + 65#64,i65)]

def Stable (e : Contract.Env) (m : Memory) (a : Args) (f : Cpu) :=
  ∀ p, ¬Within a.out 8 p → ¬stack e p → f.mem.read p = m p

theorem write (h : Layout k e a l) (v : Valid k e m a)
    (ent : Entry m a)
    (r : Resume e m a t) (s62 : Cpu) (start : Ready e s62 62)
    (mem : s62.mem = t.mem) (val62 : s62.regs.get .rbx = addr a.out)
    (value : (s62.regs.get .rax).toNat = quorum a.preset (GetTotalActiveBalance.expectedTotalActiveBalance m a)) :
    ∃ u, Chunk e viewer s62 u (storeTrace e) [] (visible viewer (addr a.out)) [] ∧ Ready e u 67 ∧
      (u.regs.get .rax).toNat = Status.OK ∧ Stable e m a u ∧
      u.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e) ∧
      Spills e u.mem ∧ HoldsU64 u.mem.read a.out (quorum a.preset (GetTotalActiveBalance.expectedTotalActiveBalance m a)) := by
  have live62 := start.live
  have sp62 := start.sp
  have pc62 := start.ip
  have cl62 := start.clean
  have fit : Fits a.out 8 := ent.balance.2.2.2.2.2.2.2.1
  obtain ⟨s65,eq62⟩ : ∃ t, t = X86.step i62 s62 := ⟨_,rfl⟩
  have facts62 := step_mov_store_rbx s62 live62
  try dsimp only at facts62
  have st62 := eq62.symm
  dsimp only [i62] at st62
  erw [st62] at facts62
  obtain ⟨live65,mem65,ip65,df65,regs65⟩ := facts62
  have pc65 : s65.rip = e.base + 65#64 := by rw [ip65,pc62,BitVec.add_assoc] <;> rfl
  have sp65 : s65.regs.get .rsp = rsp e - 104#64 := by rw [regs65,sp62]
  have c62 := single (viewer := viewer) (off := 62) (i := i62) h v cl62 pc62 rfl (by change 62 + 3 ≤ 102; decide)
    live62 eq62 (depth104 sp62) [] (visible viewer (addr a.out)) [] rfl (by
      apply visibleOne
      simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,val62]) rfl

  rw [val62,mem] at mem65
  have kept (p : Val) (no : ¬Within a.out 8 p) : s65.mem.read p = t.mem.read p := by
    rw [mem65]
    exact writeSize_q_unchanged _ _ _ fit p no
  have cl65 : Clean e s65.mem := fun p cp =>
    (kept p (fun hw => v.dataApart p hw cp)).trans (cleanStack v r.outside p cp)
  obtain ⟨s67,eq65⟩ : ∃ t, t = X86.step i65 s65 := ⟨_,rfl⟩
  have facts65 := step_xor_eax s65 live65
  try dsimp only at facts65
  have st65 := eq65.symm
  dsimp only [i65] at st65
  erw [st65] at facts65
  obtain ⟨live67,mem67,ip67,df67,val67,reg67⟩ := facts65
  have pc67 : s67.rip = e.base + 67#64 := by rw [ip67,pc65,BitVec.add_assoc] <;> rfl
  have sp67 : s67.regs.get .rsp = rsp e - 104#64 := by rw [reg67 _ (by decide),sp65]
  have cl67 : Clean e s67.mem := mem67.symm ▸ cl65
  have c65 := single (viewer := viewer) (off := 65) (i := i65) h v cl65 pc65 rfl (by change 65 + 2 ≤ 102; decide)
    live65 eq65 (depth104 sp65) [] [] [] rfl rfl rfl

  refine ⟨s67,?_,⟨live67,pc67,sp67,by rw [df67,df65,start.df],cl67⟩,?_,?_,?_,?_,?_⟩
  · simpa only [storeTrace,List.nil_append,List.cons_append,List.append_nil] using (c62.join c65)
  · rw [val67]; rfl
  · intro p nw ns
    rw [mem67,kept p nw,r.outside p ns,v.memory]
  · rw [mem67,← r.caller]
    apply readSize_eq_of_agree
    intro i hi
    apply kept
    have hp := slotByte h v 0 (by decide) i hi
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.sub_zero] at hp
    exact (v.stackApart _ (slotIn h v 0 (by decide) _ hp)).2.2

  · have safe (b : Nat) (hb : b ≤ 48) :
        s67.mem.readSize .q (rsp e - BitVec.ofNat 64 b) = t.mem.readSize .q (rsp e - BitVec.ofNat 64 b) := by
      rw [mem67]
      apply readSize_eq_of_agree
      intro i hi
      apply kept
      exact (v.stackApart _ (slotIn h v b (by omega) _ (slotByte h v b (by omega) i hi))).2.2
    constructor
    · exact (safe 8 (by decide)).trans r.spills.rbx
    · exact (safe 16 (by decide)).trans r.spills.rbp
    · exact (safe 24 (by decide)).trans r.spills.r12
    · exact (safe 32 (by decide)).trans r.spills.r13
    · exact (safe 40 (by decide)).trans r.spills.r14
    · exact (safe 48 (by decide)).trans r.spills.r15
  · rw [mem67,mem65,← value]
    exact ⟨BitVec.isLt _,readLE_write8 _ _ _ fit⟩

end Lantern.Proofs.X86_64.BuilderPaymentQuorum
