import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Tests


namespace Lantern.Proofs.X86_64.SidecarFulu

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000


open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}


open Lantern.X86_64.SidecarGloas (storeStep setStep)
theorem start (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) :
    ∃ t, Ready g e m a t 21 (saved a) 0 ∧ t.regs.get .rdi = addr a.sidecar ∧
      t.regs.get .rsi = addr a.source ∧
      Chunk e e e.cpu t [row e 0 f0, row e 4 f4, row e 9 f9, row e 14 f14] [] (visible e (addr a.out)) [] := by
  let s0 := e.cpu
  have pc0 : s0.rip = e.base + addr 0 := by simpa [s0,h.entry] using v.pc
  have side : s0.regs.get .rdi = addr a.sidecar := v.argValues 0 (by simp [argsList])
  have cfg : s0.regs.get .rsi = addr a.source := v.argValues 1 (by simp [argsList])
  have out : s0.regs.get .rdx = addr a.out := v.argValues 2 (by simp [argsList])
  obtain ⟨s4,q0⟩ : ∃ t, t = X86.step f0 s0 := ⟨_,rfl⟩

  have facts := step_sub_rsp s0 v.live
  dsimp only at facts
  erw [← q0] at facts
  obtain ⟨l4,p4,m4,ip4,df4,sp,reg4⟩ := facts
  have pc4 := ip4.trans (pcAdd pc0 4)
  have sp4 : s4.regs.get .rsp = bp g e := sp.trans (bpSub _ _).symm
  have fr4 : Frame g e a m s4.mem [] := m4.symm ▸ Frame.start h v
  have c0 := single (viewer := e) (off := 0) (i := f0) h v (fun _ _ => rfl) pc0
    (by cases g <;> rfl) (by change 4 ≤ 110;decide) v.live q0 (depth0 rfl)
    [] [] [] rfl rfl rfl
  obtain ⟨s9,q4⟩ : ∃ t, t = X86.step f4 s4 := ⟨_,rfl⟩

  have facts := saveReg s4 (addr 24) 5 .rdi l4
  dsimp only at facts
  erw [← q4] at facts
  obtain ⟨l9,p9,m9,ip9,df9,reg9⟩ := facts
  have pc9 := ip9.trans (pcAdd pc4 5)
  have sp9 : s9.regs.get .rsp = bp g e := by rw [reg9,sp4]
  have val : s4.regs.get .rdi = addr a.sidecar := by rw [reg4 _ (by decide),side]
  rw [sp4,lowAdd,val] at m9
  have fr9 := Frame.write h v fr4 32 (by change 48 ≤ 72;decide)
    (addr a.sidecar) (by simp [depth])
  erw [← m9] at fr9
  have c4 := single (viewer := e) (off := 4) (i := f4) h v (Frame.clean v fr4) pc4
    (by cases g <;> rfl) (by change 9 ≤ 110;decide) l4 q4 (depth56 (sp4.trans (bpSub _ _)))
    [] [] [] rfl (by rw [visibleOne (b := s4.regs.get .rsp + addr 24) (by simp [addr,accessOf,dataAccesses,operandAccess,f4,Ea.addr,Ea.offset]),sp4,lowAdd]; exact masked h v 32 (by change 40 ≤ 72;decide)) rfl
  obtain ⟨s14,q9⟩ : ∃ t, t = X86.step f9 s9 := ⟨_,rfl⟩

  have facts := saveReg s9 (addr 32) 5 .rdx l9
  dsimp only at facts
  erw [← q9] at facts
  obtain ⟨l14,p14,m14,ip14,df14,reg14⟩ := facts
  have pc14 := ip14.trans (pcAdd pc9 5)
  have sp14 : s14.regs.get .rsp = bp g e := by rw [reg14,sp9]
  have val : s9.regs.get .rdx = addr a.out := by rw [reg9,reg4 _ (by decide),out]
  rw [sp9,lowAdd,val] at m14
  have fr14 := Frame.write h v fr9 40 (by change 56 ≤ 72;decide)
    (addr a.out) (by simp [depth])
  erw [← m14] at fr14
  have c9 := single (viewer := e) (off := 9) (i := f9) h v (Frame.clean v fr9) pc9
    (by cases g <;> rfl) (by change 14 ≤ 110;decide) l9 q9 (depth56 (sp9.trans (bpSub _ _)))
    [] [] [] rfl (by rw [visibleOne (b := s9.regs.get .rsp + addr 32) (by simp [addr,accessOf,dataAccesses,operandAccess,f9,Ea.addr,Ea.offset]),sp9,lowAdd]; exact masked h v 40 (by change 48 ≤ 72;decide)) rfl
  obtain ⟨s21,q14⟩ : ∃ t, t = X86.step f14 s14 := ⟨_,rfl⟩

  have rdx : s14.regs.get .rdx = addr a.out := by rw [reg14,reg9,reg4 _ (by decide),out]
  have c14 := single (viewer := e) (off := 14) (i := f14) h v (Frame.clean v fr14) pc14
    (by cases g <;> rfl) (by change 21 ≤ 110;decide) l14 q14 (depth56 (sp14.trans (bpSub _ _)))
    [] (visible e (addr a.out)) [] rfl (by rw [visibleOne (b := s14.regs.get .rdx) (by simp [addr,accessOf,dataAccesses,operandAccess,f14,Ea.addr,Ea.offset]),rdx]) rfl
  obtain ⟨fr,held⟩ := Frame.store h v he fr14 (by simp [depth]) 0
  refine ⟨s21,?_,?_,?_,?_⟩
  · erw [q14,storeStep l14,rdx]
    refine ⟨l14,pcAdd pc14 7,sp14,df14.trans (df9.trans (df4.trans v.direction)),
      p14.trans (p9.trans p4),?_,fr,held⟩
    intro j hj
    change s14.regs.get j = _
    rw [reg14,reg9]
    exact reg4 _ (by rintro rfl;simp [sysvCalleeSaved] at hj)
  · erw [q14,storeStep l14];change s14.regs.get .rdi = _
    rw [reg14,reg9,reg4 _ (by decide),side]
  · erw [q14,storeStep l14];change s14.regs.get .rsi = _
    rw [reg14,reg9,reg4 _ (by decide),cfg]
  simpa only [List.append_nil,List.cons_append,List.nil_append,row] using c0.join (c4.join (c9.join (c14)))

end Lantern.Proofs.X86_64.SidecarFulu
