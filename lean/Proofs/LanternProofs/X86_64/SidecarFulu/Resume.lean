import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Setup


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


theorem reload (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    {s63 : Cpu} (u63 : Ready g e m a s63 63 (restored m a) 0) :
    ∃ t, Ready g e m a t 72 (restored m a) 0 ∧ t.regs.get .rdi = addr a.sidecar ∧
      t.regs.get .rax = addr (commits m a) ∧
      Chunk e e s63 t [row e 63 f63, row e 68 f68] (visible e (addr a.sidecar + addr 40)) [] [] := by
  obtain ⟨s68,q63⟩ : ∃ t, t = X86.step f63 s63 := ⟨_,rfl⟩

  have facts := loadBase s63 .rdi .rsp (addr 24) 5 u63.live
  dsimp only at facts
  erw [← q63] at facts
  obtain ⟨l68,p68,m68,ip68,df68,val68,reg68⟩ := facts
  have u68 := u63.move 5 .rdi (by simp [sysvCalleeSaved]) (by decide)
    l68 p68 m68 ip68 df68 reg68
  have c63 := single (viewer := e) (off := 63) (i := f63) h v (Frame.clean v u63.cells) u63.pc
    (by cases g <;> rfl) (by change 68 ≤ 110;decide) u63.live q63 (Visible.bound u63)
    [] [] [] (by rw [visibleOne (b := s63.regs.get .rsp + addr 24) (by simp [addr,accessOf,dataAccesses,operandAccess,f63,Ea.addr,Ea.offset]),u63.sp,lowAdd]; exact masked h v 32 (by change 40 ≤ 72;decide)) rfl rfl

  have side : s68.regs.get .rdi = addr a.sidecar := by
    rw [val68,u63.sp,lowAdd]
    exact slotRead (lowFit h v) (by change 40 ≤ 72;decide) u63.cells.saved (by simp [restored,saved])
  obtain ⟨s72,q68⟩ : ∃ t, t = X86.step f68 s68 := ⟨_,rfl⟩

  have facts := loadBase s68 .rax .rdi (addr 40) 4 u68.live
  dsimp only at facts
  erw [← q68] at facts
  obtain ⟨l72,p72,m72,ip72,df72,val72,reg72⟩ := facts
  have u72 := u68.move 4 .rax (by simp [sysvCalleeSaved]) (by decide)
    l72 p72 m72 ip72 df72 reg72
  have c68 := single (viewer := e) (off := 68) (i := f68) h v (Frame.clean v u68.cells) u68.pc
    (by cases g <;> rfl) (by change 72 ≤ 110;decide) u68.live q68 (Visible.bound u68)
    (visible e (addr a.sidecar + addr 40)) [] [] (by rw [visibleOne (b := s68.regs.get .rdi + addr 40) (by simp [addr,accessOf,dataAccesses,operandAccess,f68,Ea.addr,Ea.offset]),side]) rfl rfl

  refine ⟨s72,u72,(reg72 _ (by decide)).trans side,?_,?_⟩
  · rw [val72,side,u68.cells.field v he hf 40 (by decide)];simp [commits,hf]
  simpa only [List.append_nil,List.cons_append,List.nil_append,row] using c63.join (c68)

theorem publish (h : Layout g e a c) (v : Valid e m a) (he : Entry m a)
    {s91 : Cpu} (u91 : Ready g e m a s91 91 (restored m a) 0) :
    ∃ t, Ready g e m a t 103 (restored m a) 1 ∧
      Chunk e e s91 t [row e 91 f91, row e 96 f96] [] (visible e (addr a.out)) [] := by
  obtain ⟨s96,q91⟩ : ∃ t, t = X86.step f91 s91 := ⟨_,rfl⟩

  have facts := loadBase s91 .rdx .rsp (addr 32) 5 u91.live
  dsimp only at facts
  erw [← q91] at facts
  obtain ⟨l96,p96,m96,ip96,df96,val96,reg96⟩ := facts
  have u96 := u91.move 5 .rdx (by simp [sysvCalleeSaved]) (by decide)
    l96 p96 m96 ip96 df96 reg96
  have c91 := single (viewer := e) (off := 91) (i := f91) h v (Frame.clean v u91.cells) u91.pc
    (by cases g <;> rfl) (by change 96 ≤ 110;decide) u91.live q91 (Visible.bound u91)
    [] [] [] (by rw [visibleOne (b := s91.regs.get .rsp + addr 32) (by simp [addr,accessOf,dataAccesses,operandAccess,f91,Ea.addr,Ea.offset]),u91.sp,lowAdd]; exact masked h v 40 (by change 48 ≤ 72;decide)) rfl rfl

  have out : s96.regs.get .rdx = addr a.out := by
    rw [val96,u91.sp,lowAdd]
    exact slotRead (lowFit h v) (by change 48 ≤ 72;decide) u91.cells.saved (by simp [restored,saved])
  obtain ⟨s103,q96⟩ : ∃ t, t = X86.step f96 s96 := ⟨_,rfl⟩

  have c96 := single (viewer := e) (off := 96) (i := f96) h v (Frame.clean v u96.cells) u96.pc
    (by cases g <;> rfl) (by change 103 ≤ 110;decide) u96.live q96 (Visible.bound u96)
    [] (visible e (addr a.out)) [] rfl (by rw [visibleOne (b := s96.regs.get .rdx) (by simp [addr,accessOf,dataAccesses,operandAccess,f96,Ea.addr,Ea.offset]),out]) rfl
  obtain ⟨fr,held⟩ := Frame.store h v he u96.cells (by simp [restored,saved,depth]) 1
  refine ⟨s103,?_,?_⟩
  · erw [q96,Lantern.X86_64.SidecarGloas.setStep u96.live,out]
    exact ⟨u96.live,pcAdd u96.pc 7,u96.sp,u96.df,u96.keep,u96.save,fr,held⟩
  simpa only [List.append_nil,List.cons_append,List.nil_append,row] using c91.join (c96)

end Lantern.Proofs.X86_64.SidecarFulu
