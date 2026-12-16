import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Compare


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

theorem visibleOne {i : Instr} {w : Bool} {b : Val}
    (access : accessOf i s = [⟨w,b,8⟩]) :
    dataBytes e w [(s,i)] = visible e b := by
  simp only [dataBytes,accessList,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    access,List.filter_cons,beq_self_eq_true,↓reduceIte,List.filter_nil]
  rfl


open Lantern.X86_64.SidecarGloas (flagBelow flagNe)

theorem test21 (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (u : Ready g e m a s 21 (saved a) 0) (side : s.regs.get .rdi = addr a.sidecar) :
    ∃ t, Ready g e m a t (if ¬index m a < 128 then 103 else 31) (saved a) 0 ∧ t.regs = s.regs ∧
      Chunk e e s t [row e 21 f21, row e 29 f29] (visible e (addr a.sidecar + addr 8)) [] [] := by
  obtain ⟨b,bq⟩ : ∃ b, b = step f21 s := ⟨_,rfl⟩
  have w : Ready g e m a b 29 (saved a) 0 := by
    rw [bq,cmp21 s u.live]
    exact ⟨u.live,pcAdd u.pc 8,u.sp,u.df,u.keep,u.save,u.cells,u.held⟩
  have value : s.mem.readSize .q (s.regs.get .rdi + addr 8) = addr (index m a) := by
    rw [side,u.cells.field v he hf 8 (by decide)]
    simp [index,hf]
  have flag : Cc.eval .ae b.flags = decide (¬index m a < 128) := by
    rw [bq,cmp21 s u.live]
    change Cc.eval .ae (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdi + addr 8)) 128 s.flags) = _
    rw [value]
    exact flagBelow _ (GetBlobParameters.u64At_lt _ _) _
  obtain ⟨t,tq⟩ : ∃ t, t = step f29 b := ⟨_,rfl⟩
  obtain ⟨st,reg⟩ := branch h v w .ae 72 tq (by decide) _ flag
  have c1 := single (viewer := e) (off := 21) (i := f21) h v (Frame.clean v u.cells) u.pc
    (by cases g <;> rfl) (by change 29 ≤ 110;decide) u.live bq (Visible.bound u)
    (visible e (addr a.sidecar + addr 8)) [] [] (by rw [visibleOne (b := s.regs.get .rdi + addr 8) (by simp [addr,accessOf,dataAccesses,operandAccess,f21,Ea.addr,Ea.offset]),side]) rfl rfl
  have c2 := single (viewer := e) (off := 29) (i := f29) h v (Frame.clean v w.cells) w.pc
    (by cases g <;> rfl) (by change 31 ≤ 110;decide) w.live tq (Visible.bound w)
    [] [] [] rfl rfl rfl
  refine ⟨t,st,reg.trans (by rw [bq,cmp21 s u.live];rfl),?_⟩
  simpa only [List.append_nil,List.cons_append,List.nil_append,row] using c1.join c2

theorem test31 (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (u : Ready g e m a s 31 (saved a) 0) (side : s.regs.get .rdi = addr a.sidecar) :
    ∃ t, Ready g e m a t (if commits m a = 0 then 103 else 38) (saved a) 0 ∧ t.regs = s.regs ∧
      Chunk e e s t [row e 31 f31, row e 36 f36] (visible e (addr a.sidecar + addr 40)) [] [] := by
  obtain ⟨b,bq⟩ : ∃ b, b = step f31 s := ⟨_,rfl⟩
  have w : Ready g e m a b 36 (saved a) 0 := by
    rw [bq,cmp31 s u.live]
    exact ⟨u.live,pcAdd u.pc 5,u.sp,u.df,u.keep,u.save,u.cells,u.held⟩
  have value : s.mem.readSize .q (s.regs.get .rdi + addr 40) = addr (commits m a) := by
    rw [side,u.cells.field v he hf 40 (by decide)]
    simp [commits,hf]
  have flag : Cc.eval .e b.flags = decide (commits m a = 0) := by
    rw [bq,cmp31 s u.live]
    change Cc.eval .e (Flags.sub .q (s.mem.readSize .q (s.regs.get .rdi + addr 40)) 0 s.flags) = _
    rw [value]
    exact flagZero _ (by have := he.commitsBound;omega) _
  obtain ⟨t,tq⟩ : ∃ t, t = step f36 b := ⟨_,rfl⟩
  obtain ⟨st,reg⟩ := branch h v w .e 65 tq (by decide) _ flag
  have c1 := single (viewer := e) (off := 31) (i := f31) h v (Frame.clean v u.cells) u.pc
    (by cases g <;> rfl) (by change 36 ≤ 110;decide) u.live bq (Visible.bound u)
    (visible e (addr a.sidecar + addr 40)) [] [] (by rw [visibleOne (b := s.regs.get .rdi + addr 40) (by simp [addr,accessOf,dataAccesses,operandAccess,f31,Ea.addr,Ea.offset]),side]) rfl rfl
  have c2 := single (viewer := e) (off := 36) (i := f36) h v (Frame.clean v w.cells) w.pc
    (by cases g <;> rfl) (by change 38 ≤ 110;decide) w.live tq (Visible.bound w)
    [] [] [] rfl rfl rfl
  refine ⟨t,st,reg.trans (by rw [bq,cmp31 s u.live];rfl),?_⟩
  simpa only [List.append_nil,List.cons_append,List.nil_append,row] using c1.join c2

theorem test72 (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) (_hf : a.era = .fulu)
    (u : Ready g e m a s 72 (restored m a) 0) (_side : s.regs.get .rdi = addr a.sidecar) (rax : s.regs.get .rax = addr (commits m a)) :
    ∃ t, Ready g e m a t (if ¬commits m a ≤ limit m a then 103 else 79) (restored m a) 0 ∧ t.regs = s.regs ∧
      Chunk e e s t [row e 72 f72, row e 77 f77] [] [] [] := by
  obtain ⟨b,bq⟩ : ∃ b, b = step f72 s := ⟨_,rfl⟩
  have w : Ready g e m a b 77 (restored m a) 0 := by
    rw [bq,cmp72 s u.live]
    exact ⟨u.live,pcAdd u.pc 5,u.sp,u.df,u.keep,u.save,u.cells,u.held⟩
  have value : s.mem.readSize .q (s.regs.get .rsp + addr 16) = addr (limit m a) := by

    rw [u.sp,lowAdd]
    exact slotRead (lowFit h v) (by change 32 ≤ 72;decide) u.cells.saved (by simp [restored])
  have flag : Cc.eval .a b.flags = decide (¬commits m a ≤ limit m a) := by
    rw [bq,cmp72 s u.live]
    change Cc.eval .a (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsp + addr 16)) s.flags) = _
    rw [value,rax]
    exact flagAbove _ _ (by have := he.commitsBound;omega) (limit_lt _ _) _
  obtain ⟨t,tq⟩ : ∃ t, t = step f77 b := ⟨_,rfl⟩
  obtain ⟨st,reg⟩ := branch h v w .a 24 tq (by decide) _ flag
  have c1 := single (viewer := e) (off := 72) (i := f72) h v (Frame.clean v u.cells) u.pc
    (by cases g <;> rfl) (by change 77 ≤ 110;decide) u.live bq (Visible.bound u)
    [] [] [] (by rw [visibleOne (b := s.regs.get .rsp + addr 16) (by simp [addr,accessOf,dataAccesses,operandAccess,f72,Ea.addr,Ea.offset]),u.sp,lowAdd];exact masked h v 24 (by change 32 ≤ 72;decide)) rfl rfl
  have c2 := single (viewer := e) (off := 77) (i := f77) h v (Frame.clean v w.cells) w.pc
    (by cases g <;> rfl) (by change 79 ≤ 110;decide) w.live tq (Visible.bound w)
    [] [] [] rfl rfl rfl
  refine ⟨t,st,reg.trans (by rw [bq,cmp72 s u.live];rfl),?_⟩
  simpa only [List.append_nil,List.cons_append,List.nil_append,row] using c1.join c2

theorem test79 (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (u : Ready g e m a s 79 (restored m a) 0) (side : s.regs.get .rdi = addr a.sidecar) (rax : s.regs.get .rax = addr (commits m a)) :
    ∃ t, Ready g e m a t (if ¬cells m a = commits m a then 103 else 85) (restored m a) 0 ∧ t.regs = s.regs ∧
      Chunk e e s t [row e 79 f79, row e 83 f83] (visible e (addr a.sidecar + addr 24)) [] [] := by
  obtain ⟨b,bq⟩ : ∃ b, b = step f79 s := ⟨_,rfl⟩
  have w : Ready g e m a b 83 (restored m a) 0 := by
    rw [bq,cmp79 s u.live]
    exact ⟨u.live,pcAdd u.pc 4,u.sp,u.df,u.keep,u.save,u.cells,u.held⟩
  have value : s.mem.readSize .q (s.regs.get .rdi + addr 24) = addr (cells m a) := by
    rw [side,u.cells.field v he hf 24 (by decide)]
    simp [cells,hf]
  have flag : Cc.eval .ne b.flags = decide (¬cells m a = commits m a) := by
    rw [bq,cmp79 s u.live]
    change Cc.eval .ne (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi + addr 24)) s.flags) = _
    rw [value,rax]
    simp only [show (cells m a = commits m a) = (commits m a = cells m a) from propext eq_comm]
    exact flagNe _ _ (by have := he.commitsBound;omega) (by have := he.cellsBound;omega) _
  obtain ⟨t,tq⟩ : ∃ t, t = step f83 b := ⟨_,rfl⟩
  obtain ⟨st,reg⟩ := branch h v w .ne 18 tq (by decide) _ flag
  have c1 := single (viewer := e) (off := 79) (i := f79) h v (Frame.clean v u.cells) u.pc
    (by cases g <;> rfl) (by change 83 ≤ 110;decide) u.live bq (Visible.bound u)
    (visible e (addr a.sidecar + addr 24)) [] [] (by rw [visibleOne (b := s.regs.get .rdi + addr 24) (by simp [addr,accessOf,dataAccesses,operandAccess,f79,Ea.addr,Ea.offset]),side]) rfl rfl
  have c2 := single (viewer := e) (off := 83) (i := f83) h v (Frame.clean v w.cells) w.pc
    (by cases g <;> rfl) (by change 85 ≤ 110;decide) w.live tq (Visible.bound w)
    [] [] [] rfl rfl rfl
  refine ⟨t,st,reg.trans (by rw [bq,cmp79 s u.live];rfl),?_⟩
  simpa only [List.append_nil,List.cons_append,List.nil_append,row] using c1.join c2

theorem test85 (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) (hf : a.era = .fulu)
    (u : Ready g e m a s 85 (restored m a) 0) (side : s.regs.get .rdi = addr a.sidecar) (rax : s.regs.get .rax = addr (commits m a)) :
    ∃ t, Ready g e m a t (if ¬proofs m a = commits m a then 103 else 91) (restored m a) 0 ∧ t.regs = s.regs ∧
      Chunk e e s t [row e 85 f85, row e 89 f89] (visible e (addr a.sidecar + addr 56)) [] [] := by
  obtain ⟨b,bq⟩ : ∃ b, b = step f85 s := ⟨_,rfl⟩
  have w : Ready g e m a b 89 (restored m a) 0 := by
    rw [bq,cmp85 s u.live]
    exact ⟨u.live,pcAdd u.pc 4,u.sp,u.df,u.keep,u.save,u.cells,u.held⟩
  have value : s.mem.readSize .q (s.regs.get .rdi + addr 56) = addr (proofs m a) := by
    rw [side,u.cells.field v he hf 56 (by decide)]
    simp [proofs,hf]
  have flag : Cc.eval .ne b.flags = decide (¬proofs m a = commits m a) := by
    rw [bq,cmp85 s u.live]
    change Cc.eval .ne (Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi + addr 56)) s.flags) = _
    rw [value,rax]
    simp only [show (proofs m a = commits m a) = (commits m a = proofs m a) from propext eq_comm]
    exact flagNe _ _ (by have := he.commitsBound;omega) (by have := he.proofsBound;omega) _
  obtain ⟨t,tq⟩ : ∃ t, t = step f89 b := ⟨_,rfl⟩
  obtain ⟨st,reg⟩ := branch h v w .ne 12 tq (by decide) _ flag
  have c1 := single (viewer := e) (off := 85) (i := f85) h v (Frame.clean v u.cells) u.pc
    (by cases g <;> rfl) (by change 89 ≤ 110;decide) u.live bq (Visible.bound u)
    (visible e (addr a.sidecar + addr 56)) [] [] (by rw [visibleOne (b := s.regs.get .rdi + addr 56) (by simp [addr,accessOf,dataAccesses,operandAccess,f85,Ea.addr,Ea.offset]),side]) rfl rfl
  have c2 := single (viewer := e) (off := 89) (i := f89) h v (Frame.clean v w.cells) w.pc
    (by cases g <;> rfl) (by change 91 ≤ 110;decide) w.live tq (Visible.bound w)
    [] [] [] rfl rfl rfl
  refine ⟨t,st,reg.trans (by rw [bq,cmp85 s u.live];rfl),?_⟩
  simpa only [List.append_nil,List.cons_append,List.nil_append,row] using c1.join c2

end Lantern.Proofs.X86_64.SidecarFulu
