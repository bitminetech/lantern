import LanternProofs.X86_64.BuilderPaymentQuorum.Branch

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


def lastTrace (e : Contract.Env) : Trace :=
  [(e.base + 67#64,i67),
   (e.base + 71#64,i71),
   (e.base + 73#64,i73),
   (e.base + 75#64,i75),
   (e.base + 77#64,i77),
   (e.base + 79#64,i79),
   (e.base + 80#64,i80),
   (e.base + 81#64,i81)]


theorem slotNext (v : Val) (a b : Nat) (h : b+8 = a) :
    v - BitVec.ofNat 64 a + 8#64 = v - BitVec.ofNat 64 b := by
  rw [← h,BitVec.ofNat_add]
  bv_omega

theorem initialPop (v : Val) : v - 104#64 + 56#64 = v - 48#64 := by bv_omega

theorem leave (h : Layout k e a l) (v : Valid k e m a)
    (incl : ∀ p, stack e p → stack viewer p)
    (s67 : Cpu) (start : Ready e s67 67)
    (saved : Spills e s67.mem)
    (caller : s67.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)) :
    ∃ f, Chunk e viewer s67 f (lastTrace e) [] [] [] ∧ Returned e f ∧ f.ms = none ∧
      f.mem = s67.mem ∧ f.regs.get .rax = s67.regs.get .rax := by
  have live67 := start.live
  have sp67 := start.sp
  have pc67 := start.ip
  have cl67 := start.clean
  obtain ⟨s71,eq67⟩ : ∃ t, t = X86.step i67 s67 := ⟨_,rfl⟩
  have facts67 := step_add_rsp s67 live67
  try dsimp only at facts67
  have st67 := eq67.symm
  dsimp only [i67] at st67
  erw [st67] at facts67
  obtain ⟨live71,mem71,ip71,df71,val71,reg71⟩ := facts67
  have pc71 : s71.rip = e.base + 71#64 := by rw [ip71,pc67,BitVec.add_assoc] <;> rfl
  have c67 := single (viewer := viewer) (off := 67) (i := i67) h v cl67 pc67 rfl (by change 67 + 4 ≤ 102; decide)
    live67 eq67 (depth104 sp67) [] [] [] rfl rfl rfl

  have sp71 : s71.regs.get .rsp = rsp e - 48#64 := by rw [val71,sp67];exact initialPop _
  have cl71 : Clean e s71.mem := mem71.symm ▸ cl67
  have same71 := mem71

  obtain ⟨s73,eq71⟩ : ∃ t, t = X86.step i71 s71 := ⟨_,rfl⟩
  have facts71 := step_pop_q s71 .r15 2 live71 (by decide)
  try dsimp only at facts71
  have st71 := eq71.symm
  dsimp only [i71] at st71
  erw [st71] at facts71
  obtain ⟨live73,mem73,ip73,df73,val73,pop73,reg73⟩ := facts71
  have pc73 : s73.rip = e.base + 73#64 := by rw [ip73,pc71,BitVec.add_assoc] <;> rfl
  have c71 := single (viewer := viewer) (off := 71) (i := i71) h v cl71 pc71 rfl (by decide)
    live71 eq71 (depthSlot (d := 48) (by decide) sp71) [] [] [] (by
      rw [visibleOne (b := s71.regs.get .rsp) (by rfl),sp71]
      exact masked h v incl 48 (by decide)) rfl rfl
  have sp73 : s73.regs.get .rsp = rsp e - 40#64 := by
    rw [val73,sp71]; exact slotNext _ 48 40 rfl
  have same73 := mem73.trans same71
  have cl73 : Clean e s73.mem := mem73.symm ▸ cl71
  rw [sp71,same71,saved.r15] at pop73

  obtain ⟨s75,eq73⟩ : ∃ t, t = X86.step i73 s73 := ⟨_,rfl⟩
  have facts73 := step_pop_q s73 .r14 2 live73 (by decide)
  try dsimp only at facts73
  have st73 := eq73.symm
  dsimp only [i73] at st73
  erw [st73] at facts73
  obtain ⟨live75,mem75,ip75,df75,val75,pop75,reg75⟩ := facts73
  have pc75 : s75.rip = e.base + 75#64 := by rw [ip75,pc73,BitVec.add_assoc] <;> rfl
  have c73 := single (viewer := viewer) (off := 73) (i := i73) h v cl73 pc73 rfl (by decide)
    live73 eq73 (depthSlot (d := 40) (by decide) sp73) [] [] [] (by
      rw [visibleOne (b := s73.regs.get .rsp) (by rfl),sp73]
      exact masked h v incl 40 (by decide)) rfl rfl
  have sp75 : s75.regs.get .rsp = rsp e - 32#64 := by
    rw [val75,sp73]; exact slotNext _ 40 32 rfl
  have same75 := mem75.trans same73
  have cl75 : Clean e s75.mem := mem75.symm ▸ cl73
  rw [sp73,same73,saved.r14] at pop75

  obtain ⟨s77,eq75⟩ : ∃ t, t = X86.step i75 s75 := ⟨_,rfl⟩
  have facts75 := step_pop_q s75 .r13 2 live75 (by decide)
  try dsimp only at facts75
  have st75 := eq75.symm
  dsimp only [i75] at st75
  erw [st75] at facts75
  obtain ⟨live77,mem77,ip77,df77,val77,pop77,reg77⟩ := facts75
  have pc77 : s77.rip = e.base + 77#64 := by rw [ip77,pc75,BitVec.add_assoc] <;> rfl
  have c75 := single (viewer := viewer) (off := 75) (i := i75) h v cl75 pc75 rfl (by decide)
    live75 eq75 (depthSlot (d := 32) (by decide) sp75) [] [] [] (by
      rw [visibleOne (b := s75.regs.get .rsp) (by rfl),sp75]
      exact masked h v incl 32 (by decide)) rfl rfl
  have sp77 : s77.regs.get .rsp = rsp e - 24#64 := by
    rw [val77,sp75]; exact slotNext _ 32 24 rfl
  have same77 := mem77.trans same75
  have cl77 : Clean e s77.mem := mem77.symm ▸ cl75
  rw [sp75,same75,saved.r13] at pop77

  obtain ⟨s79,eq77⟩ : ∃ t, t = X86.step i77 s77 := ⟨_,rfl⟩
  have facts77 := step_pop_q s77 .r12 2 live77 (by decide)
  try dsimp only at facts77
  have st77 := eq77.symm
  dsimp only [i77] at st77
  erw [st77] at facts77
  obtain ⟨live79,mem79,ip79,df79,val79,pop79,reg79⟩ := facts77
  have pc79 : s79.rip = e.base + 79#64 := by rw [ip79,pc77,BitVec.add_assoc] <;> rfl
  have c77 := single (viewer := viewer) (off := 77) (i := i77) h v cl77 pc77 rfl (by decide)
    live77 eq77 (depthSlot (d := 24) (by decide) sp77) [] [] [] (by
      rw [visibleOne (b := s77.regs.get .rsp) (by rfl),sp77]
      exact masked h v incl 24 (by decide)) rfl rfl
  have sp79 : s79.regs.get .rsp = rsp e - 16#64 := by
    rw [val79,sp77]; exact slotNext _ 24 16 rfl
  have same79 := mem79.trans same77
  have cl79 : Clean e s79.mem := mem79.symm ▸ cl77
  rw [sp77,same77,saved.r12] at pop79

  obtain ⟨s80,eq79⟩ : ∃ t, t = X86.step i79 s79 := ⟨_,rfl⟩
  have facts79 := step_pop_q s79 .rbp 1 live79 (by decide)
  try dsimp only at facts79
  have st79 := eq79.symm
  dsimp only [i79] at st79
  erw [st79] at facts79
  obtain ⟨live80,mem80,ip80,df80,val80,pop80,reg80⟩ := facts79
  have pc80 : s80.rip = e.base + 80#64 := by rw [ip80,pc79,BitVec.add_assoc] <;> rfl
  have c79 := single (viewer := viewer) (off := 79) (i := i79) h v cl79 pc79 rfl (by decide)
    live79 eq79 (depthSlot (d := 16) (by decide) sp79) [] [] [] (by
      rw [visibleOne (b := s79.regs.get .rsp) (by rfl),sp79]
      exact masked h v incl 16 (by decide)) rfl rfl
  have sp80 : s80.regs.get .rsp = rsp e - 8#64 := by
    rw [val80,sp79]; exact slotNext _ 16 8 rfl
  have same80 := mem80.trans same79
  have cl80 : Clean e s80.mem := mem80.symm ▸ cl79
  rw [sp79,same79,saved.rbp] at pop80

  obtain ⟨s81,eq80⟩ : ∃ t, t = X86.step i80 s80 := ⟨_,rfl⟩
  have facts80 := step_pop_q s80 .rbx 1 live80 (by decide)
  try dsimp only at facts80
  have st80 := eq80.symm
  dsimp only [i80] at st80
  erw [st80] at facts80
  obtain ⟨live81,mem81,ip81,df81,val81,pop81,reg81⟩ := facts80
  have pc81 : s81.rip = e.base + 81#64 := by rw [ip81,pc80,BitVec.add_assoc] <;> rfl
  have c80 := single (viewer := viewer) (off := 80) (i := i80) h v cl80 pc80 rfl (by decide)
    live80 eq80 (depthSlot (d := 8) (by decide) sp80) [] [] [] (by
      rw [visibleOne (b := s80.regs.get .rsp) (by rfl),sp80]
      exact masked h v incl 8 (by decide)) rfl rfl
  have sp81 : s81.regs.get .rsp = rsp e - 0#64 := by
    rw [val81,sp80]; exact slotNext _ 8 0 rfl
  have same81 := mem81.trans same80
  have cl81 : Clean e s81.mem := mem81.symm ▸ cl80
  rw [sp80,same80,saved.rbx] at pop81
  rw [BitVec.sub_zero] at sp81
  have can : canonical (s81.mem.readSize .q (s81.regs.get .rsp)) = true := by
    rw [same81,sp81,caller]
    exact v.returnCanonical
  obtain ⟨s82,eq81⟩ : ∃ t, t = X86.step i81 s81 := ⟨_,rfl⟩
  have facts81 := step_ret_q s81 live81 can
  try dsimp only at facts81
  have st81 := eq81.symm
  dsimp only [i81] at st81
  erw [st81] at facts81
  obtain ⟨live82,mem82,ip82,df82,val82,reg82⟩ := facts81
  have c81 := single (viewer := viewer) (off := 81) (i := i81) h v cl81 pc81 rfl (by change 81 + 1 ≤ 102; decide)
    live81 eq81 (depth0 sp81) [] [] [] (by
      rw [visibleOne (b := s81.regs.get .rsp) (by rfl),sp81]
      simpa using masked h v incl 0 (by decide)) rfl rfl
  refine ⟨s82,(((((((c67.join c71).join c73).join c75).join c77).join c79).join c80).join c81),⟨?_,?_,?_,?_⟩,live82,mem82.trans same81,?_⟩

  · rw [ip82,same81,sp81,caller] <;> rfl
  · rw [val82,sp81] <;> rfl
  · intro g hg
    simp only [sysvCalleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [reg82 _ (by decide),pop81]
    · rw [reg82 _ (by decide),reg81 _ (by decide) (by decide),pop80]
    · rw [reg82 _ (by decide),reg81 _ (by decide) (by decide),reg80 _ (by decide) (by decide),pop79]
    · rw [reg82 _ (by decide),reg81 _ (by decide) (by decide),reg80 _ (by decide) (by decide),reg79 _ (by decide) (by decide),pop77]
    · rw [reg82 _ (by decide),reg81 _ (by decide) (by decide),reg80 _ (by decide) (by decide),reg79 _ (by decide) (by decide),reg77 _ (by decide) (by decide),pop75]
    · rw [reg82 _ (by decide),reg81 _ (by decide) (by decide),reg80 _ (by decide) (by decide),reg79 _ (by decide) (by decide),reg77 _ (by decide) (by decide),reg75 _ (by decide) (by decide),pop73]
  · rw [df82,df81,df80,df79,df77,df75,df73,df71,start.df]
  · rw [reg82 _ (by decide),reg81 _ (by decide) (by decide),reg80 _ (by decide) (by decide),reg79 _ (by decide) (by decide),reg77 _ (by decide) (by decide),reg75 _ (by decide) (by decide),reg73 _ (by decide) (by decide),reg71 _ (by decide)]

end Lantern.Proofs.X86_64.BuilderPaymentQuorum
