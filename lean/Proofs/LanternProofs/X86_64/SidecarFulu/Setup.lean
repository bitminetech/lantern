import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Start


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


theorem Ready.move {i : Nat} (u : Ready g e m a s i xs 0) (n : Nat) (r : GPR)
    (ex : r ∉ sysvCalleeSaved) (ns : r ≠ .rsp)
    (live : t.ms = none) (keep : fp t = fp s) (mem : t.mem = s.mem)
    (ip : t.rip = s.rip + addr n) (df : t.flags.df = s.flags.df)
    (same : ∀ j, j ≠ r → t.regs.get j = s.regs.get j) :
    Ready g e m a t (i+n) xs 0 :=
  ⟨live,ip.trans (pcAdd u.pc _),(same .rsp (Ne.symm ns)).trans u.sp,df.trans u.df,
    keep.trans u.keep,saveOther ex u.save same,by rw [mem];exact u.cells,by rw [mem];exact u.held⟩

theorem setup (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    {s38 : Cpu} (u38 : Ready g e m a s38 38 (saved a) 0) (side : s38.regs.get .rdi = addr a.sidecar)
    (src : s38.regs.get .rsi = addr a.source) :
    ∃ t, Pre g e m a c t ∧ Chunk e e s38 t [row e 38 f38, row e 42 (shrSlot a.preset), row e 46 f46, row e 50 f50, row e 53 f53, row e 58 (f58 (disp g e c))]
      (visible e (addr a.sidecar + addr 64)) [] ["lantern_get_blob_parameters"] := by
  obtain ⟨s42,q38⟩ : ∃ t, t = X86.step f38 s38 := ⟨_,rfl⟩

  have facts := loadBase s38 .rax .rdi (addr 64) 4 u38.live
  dsimp only at facts
  erw [← q38] at facts
  obtain ⟨l42,p42,m42,ip42,df42,val42,reg42⟩ := facts
  have u42 := u38.move 4 .rax (by simp [sysvCalleeSaved]) (by decide)
    l42 p42 m42 ip42 df42 reg42
  have c38 := single (viewer := e) (off := 38) (i := f38) h v (Frame.clean v u38.cells) u38.pc
    (by cases g <;> rfl) (by change 42 ≤ 110;decide) u38.live q38 (Visible.bound u38)
    (visible e (addr a.sidecar + addr 64)) [] [] (by rw [visibleOne (b := s38.regs.get .rdi + addr 64) (by simp [addr,accessOf,dataAccesses,operandAccess,f38,Ea.addr,Ea.offset]),side]) rfl rfl

  have got : s42.regs.get .rax = addr (slot m a) := by
    rw [val42,side,u38.cells.field v he hf 64 (by decide)];rfl
  have enc : instrAt g (disp g e c) 42 = some (shrSlot a.preset) := by
    rw [h.chosen];cases a.preset <;> rfl
  obtain ⟨s46,q42⟩ : ∃ t, t = X86.step (shrSlot a.preset) s42 := ⟨_,rfl⟩

  have facts := step_shrSlot a.preset s42 u42.live
  dsimp only at facts
  erw [← q42] at facts
  obtain ⟨l46,p46,m46,ip46,df46,_,val46,reg46⟩ := facts
  have u46 := u42.move 4 .rax (by simp [sysvCalleeSaved]) (by decide)
    l46 p46 m46 ip46 df46 reg46
  have c42 := single (viewer := e) (off := 42) (i := (shrSlot a.preset)) h v (Frame.clean v u42.cells) u42.pc
    enc (by change 46 ≤ 110;decide) u42.live q42 (Visible.bound u42)
    [] [] [] rfl rfl rfl

  have arg : s46.regs.get .rax = addr (epoch m a) := by rw [val46,got,epochShift]
  obtain ⟨s50,q46⟩ : ∃ t, t = X86.step f46 s46 := ⟨_,rfl⟩

  have facts := saveReg s46 (addr 0) 4 .rax u46.live
  dsimp only at facts
  erw [← q46] at facts
  obtain ⟨l50,p50,m50,ip50,df50,reg50⟩ := facts
  rw [u46.sp,lowAdd,arg] at m50
  have u50 : Ready g e m a s50 50 ((8,addr (epoch m a))::saved a) 0 := by
    refine ⟨l50,ip50.trans (pcAdd u46.pc 4),by rw [reg50,u46.sp],df50.trans u46.df,
      p50.trans u46.keep,fun j hj => by rw [reg50];exact u46.save j hj,?_,?_⟩
    · rw [m50]
      exact Frame.write h v u46.cells 8 (by change 24 ≤ 72;decide) _ (by simp [saved,depth])
    · rw [m50]
      exact holdPush h v he u46.held 8 (by change 16 ≤ 72;decide) _
  have c46 := single (viewer := e) (off := 46) (i := f46) h v (Frame.clean v u46.cells) u46.pc
    (by cases g <;> rfl) (by change 50 ≤ 110;decide) u46.live q46 (Visible.bound u46)
    [] [] [] rfl (by rw [visibleOne (b := s46.regs.get .rsp + addr 0) (by simp [addr,accessOf,dataAccesses,operandAccess,f46,Ea.addr,Ea.offset]),u46.sp,lowAdd]; exact masked h v 8 (by change 16 ≤ 72;decide)) rfl
  obtain ⟨s53,q50⟩ : ∃ t, t = X86.step f50 s50 := ⟨_,rfl⟩

  have facts := step_f50 s50 u50.live
  dsimp only at facts
  erw [← q50] at facts
  obtain ⟨l53,p53,m53,ip53,df53,val53,reg53⟩ := facts
  have u53 := u50.move 3 .rdi (by simp [sysvCalleeSaved]) (by decide)
    l53 p53 m53 ip53 df53 reg53
  have c50 := single (viewer := e) (off := 50) (i := f50) h v (Frame.clean v u50.cells) u50.pc
    (by cases g <;> rfl) (by change 53 ≤ 110;decide) u50.live q50 (Visible.bound u50)
    [] [] [] rfl rfl rfl
  obtain ⟨s58,q53⟩ : ∃ t, t = X86.step f53 s53 := ⟨_,rfl⟩

  have facts := step_lea_rdx_rsp8 s53 u53.live
  dsimp only at facts
  erw [← q53] at facts
  obtain ⟨l58,p58,m58,ip58,df58,val58,reg58⟩ := facts
  have u58 := u53.move 5 .rdx (by simp [sysvCalleeSaved]) (by decide)
    l58 p58 m58 ip58 df58 reg58
  have c53 := single (viewer := e) (off := 53) (i := f53) h v (Frame.clean v u53.cells) u53.pc
    (by cases g <;> rfl) (by change 58 ≤ 110;decide) u53.live q53 (Visible.bound u53)
    [] [] [] rfl rfl rfl

  have dest : s58.rip + 5#64 + disp g e c = c := by
    rw [pcAdd u58.pc 5,disp];change e.base + addr 63 + (c - (e.base + addr 63)) = c;bv_omega
  have below : s58.regs.get .rsp - 8#64 = low g e + addr 0 := by
    rw [u58.sp,bp];simp [addr];bv_omega
  obtain ⟨s63,q58⟩ : ∃ t, t = X86.step (f58 (disp g e c)) s58 := ⟨_,rfl⟩

  have facts := step_call_rel s58 (disp g e c) u58.live (by rw [dest];exact h.canon)
  dsimp only at facts
  erw [← q58] at facts
  obtain ⟨l63,p63,m63,ip63,df63,val63,reg63⟩ := facts
  have c58 := single (viewer := e) (off := 58) (i := (f58 (disp g e c))) h v (Frame.clean v u58.cells) u58.pc
    (by cases g <;> rfl) (by change 63 ≤ 110;decide) u58.live q58 (Visible.bound u58)
    [] [] ["lantern_get_blob_parameters"] rfl (by rw [visibleOne (b := s58.regs.get .rsp - 8#64) (by rfl),below];exact masked h v 0 (by change 8 ≤ 72;decide)) (callNameOk _ _ _ _ dest h.name)
  erw [below,pcAdd u58.pc 5] at m63
  refine ⟨s63,⟨l63,ip63.trans dest,?_,df63.trans u58.df,p63.trans u58.keep,
    saveOther (r := .rsp) (by simp [sysvCalleeSaved]) u58.save reg63,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [val63,below];simp [addr]
  · rw [m63]
    exact Frame.write h v u58.cells 0 (by change 16 ≤ 72;decide) _ (by simp [saved,depth])
  · rw [m63];exact holdPush h v he u58.held 0 (by change 8 ≤ 72;decide) _
  · rw [reg63 _ (by decide),reg58 _ (by decide),val53,u50.sp,tmp,address];rfl
  · rw [reg63 _ (by decide),reg58 _ (by decide),reg53 _ (by decide),reg50,
      reg46 _ (by decide),reg42 _ (by decide),src]
  · rw [reg63 _ (by decide),val58,u53.sp,show tmp g e+8 = loc (low g e) 16 from rfl,address]
    exact lowAdd g e 8
  simpa only [List.append_nil,List.cons_append,List.nil_append,row] using c38.join (c42.join (c46.join (c50.join (c53.join (c58)))))

end Lantern.Proofs.X86_64.SidecarFulu
