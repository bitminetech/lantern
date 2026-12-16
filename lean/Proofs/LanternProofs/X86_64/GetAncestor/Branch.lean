import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.X86_64.GetAncestor.Finish


namespace Lantern.Proofs.X86_64.GetAncestor

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetAncestor
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Reference.Ancestor (index target)
open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
open Lantern.X86_64.Ancestor (floatingState)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}

theorem oldWrite (h : Layout false e a c) (v : Valid e m a) (he : Entry m a)
    (pre : Pre false e m a c s) (res : Resume false e m a s t)
    (zero : (t.regs.get .rax).toNat = 0)
    (wr : f.mem = t.mem.writeN (addr a.out)
      (t.mem.readSize .q (low false e + addr 32)) 8) :
    result m a (t.regs.get .rax).toNat f.mem.read ∧
    (∀ p, ¬Writable a p → ¬stack e p → f.mem.read p = m p) ∧
    f.mem.readSize .q (caller e) = e.cpu.mem.readSize .q (caller e) := by
  have ng : a.fork ≠ .gloas := by simpa using h.chosen.symm
  have widthEq : width a = 8 := by simp [width,ng]
  have out := he.outFits
  rw [widthEq] at out
  have inp := (prepared h.chosen h v he pre.cells).1
  rw [wr]
  let value := t.mem.readSize .q (low false e + addr 32)
  have no := writeSize_q_unchanged t.mem a.out value out
  refine ⟨inp.early he ng res.post.1 ?_ (fun nz => (nz zero).elim),?_,?_⟩
  · intro _
    have eq := readLE_write8 t.mem a.out value out
    have fit := (location (lowFit h v) (d := 32) (by decide)).2
    refine Eq.trans eq ?_
    unfold value
    rw [← address (low false e) 32,BuilderPaymentQuorum.u64At_eq_readSize_q_toNat _ _ fit]
    rfl
  · intro x nw ns
    exact (no x (by simpa [Writable,widthEq] using nw)).trans (res.frame x nw ns)
  · refine Eq.trans (BuilderPaymentQuorum.readSize_eq_of_agree ?_) res.ret
    intro j hj
    have st := cellIn h v 64 (by decide) j hj
    rw [show low false e + addr 64 = caller e from topLoc false e] at st
    exact no _ (by simpa [Writable,widthEq] using (v.stackApart _ st).2.2)

theorem branchEq {fl : Flags} {x pc u : Val} (d n : Nat)
    (cc : Cc.eval .e fl = decide (x.toNat = 0)) (p : pc = u + addr n) :
    (if Cc.eval .ne fl then pc + 2#64 + addr d else pc + 2#64) =
      u + addr (if x.toNat = 0 then n+2 else n+2+d) := by
  have neq : Cc.eval .ne fl = !(Cc.eval .e fl) := rfl
  rw [neq,cc,p]
  by_cases z : x.toNat = 0 <;> simp [z,addr,BitVec.ofNat_add,BitVec.add_assoc]

def hitLog (e : Contract.Env) : Log :=
  [(e.base + addr 52,f52), (e.base + addr 55,f55), (e.base + addr 57,f57), (e.base + addr 62,f62), (e.base + addr 67,f67), (e.base + addr 70,f70), (e.base + addr 72,f72), (e.base + addr 77,f77)]
def hitData (e : Contract.Env) (a : Args) : List DataAccess :=
  [⟨false,low false e + addr 32,8⟩,⟨false,low false e + addr 40,8⟩,
    ⟨false,low false e + addr 48,8⟩,⟨true,addr a.out,8⟩]

theorem hit (h : Layout false e a c) (v : Valid e m a) (he : Entry m a)
    (pre : Pre false e m a c s) (res : Resume false e m a s t)
    (hz : (t.regs.get .rax).toNat = 0) :
    ∃ f, Ready false e m a f ∧ Chunk false e t f (hitLog e) (hitData e a) [] := by
  let s52 := t
  have keep52 : Saved e s52 := res.save
  have live52 := res.live
  have pc52 : s52.rip = e.base + addr 52 := res.pc
  have sp52 : s52.regs.get .rsp = bp false e := res.sp
  have ax52 : s52.regs.get .rax = t.regs.get .rax := rfl
  have mh52 : s52.mem = t.mem := rfl
  have cl := intact v res.frame
  obtain ⟨s55,eq52⟩ : ∃ t, t = X86.step (f52) s52 := ⟨_,rfl⟩
  have facts52 := c_step_test_self s52 .rax 3 live52
  try dsimp only at facts52
  erw [← eq52] at facts52
  obtain ⟨live55,fp55,mem55,ip55,df55,cc55,reg55⟩ := facts52
  have keep55 : Saved e s55 := by intro r hr; rw [reg55]; exact keep52 r hr
  have c52 := single (off := 52) (i := f52) (s := s52) h v (by rw [mh52];exact cl) pc52
    rfl (by decide) live52 eq52 (by rw [sp52];exact atFrame _ _) [] [] rfl rfl
  have pc55 : s55.rip = e.base + addr 55 := ip55.trans (pcAdd pc52 3)
  have sp55 : s55.regs.get .rsp = bp false e := by rw [reg55,sp52]
  have ax55 : s55.regs.get .rax = t.regs.get .rax := by rw [reg55,ax52]
  have mh55 := mem55.trans mh52
  rw [ax52] at cc55
  have jump55 : (if Cc.eval .ne s55.flags then s55.rip + 2#64 + 10#64 else s55.rip + 2#64) =
      e.base + addr 57 := by
    have eq := branchEq 10 55 cc55 pc55
    simp only [hz,↓reduceIte] at eq
    exact eq
  have can55 := bytesLoaded_canonical_at (loadParent h v (mem := t.mem) cl) 57
    (by rw [linkedSize];decide)
  obtain ⟨s57,eq55⟩ : ∃ t, t = X86.step (f55) s55 := ⟨_,rfl⟩
  have facts55 := c_step_jcc s55 .ne 10#64 2 live55 (by erw [jump55];exact can55)
  try dsimp only at facts55
  erw [← eq55] at facts55
  obtain ⟨live57,fp57,mem57,ip57,df57,reg57⟩ := facts55
  have keep57 : Saved e s57 := by intro r hr; rw [reg57]; exact keep55 r hr
  have c55 := single (off := 55) (i := f55) (s := s55) h v (by rw [mh55];exact cl) pc55
    rfl (by decide) live55 eq55 (by rw [sp55];exact atFrame _ _) [] [] rfl rfl
  have pc57 : s57.rip = e.base + addr 57 := ip57.trans jump55
  have sp57 : s57.regs.get .rsp = bp false e := by rw [reg57,sp55]
  have ax57 : s57.regs.get .rax = t.regs.get .rax := by rw [reg57,ax55]
  have mh57 := mem57.trans mh55
  obtain ⟨s62,eq57⟩ : ∃ t, t = X86.step (f57) s57 := ⟨_,rfl⟩
  have facts57 := step_mov_load_rsp s57 .rdx 24#64 5 live57
  try dsimp only at facts57
  erw [← eq57] at facts57
  obtain ⟨live62,fp62,mem62,ip62,df62,val62,reg62⟩ := facts57
  have keep62 : Saved e s62 := saveOther (r := .rdx) (by simp [sysvCalleeSaved]) keep57 reg62
  have c57 := single (off := 57) (i := f57) (s := s57) h v (by rw [mh57];exact cl) pc57
    rfl (by decide) live57 eq57 (by rw [sp57];exact atFrame _ _) [⟨false,low false e + addr 32,8⟩] [] (by simp [accessList,accessOf,dataAccesses,operandAccess,f57,Ea.addr,Ea.offset,sp57];exact lowAdd false e 24) rfl
  have pc62 : s62.rip = e.base + addr 62 := ip62.trans (pcAdd pc57 5)
  have sp62 : s62.regs.get .rsp = bp false e := by rw [reg62 .rsp (by decide),sp57]
  have ax62 : s62.regs.get .rax = t.regs.get .rax := by rw [reg62 .rax (by decide),ax57]
  have mh62 := mem62.trans mh57
  obtain ⟨s67,eq62⟩ : ∃ t, t = X86.step (f62) s62 := ⟨_,rfl⟩
  have facts62 := step_mov_load_rsp s62 .r9 32#64 5 live62
  try dsimp only at facts62
  erw [← eq62] at facts62
  obtain ⟨live67,fp67,mem67,ip67,df67,val67,reg67⟩ := facts62
  have keep67 : Saved e s67 := saveOther (r := .r9) (by simp [sysvCalleeSaved]) keep62 reg67
  have c62 := single (off := 62) (i := f62) (s := s62) h v (by rw [mh62];exact cl) pc62
    rfl (by decide) live62 eq62 (by rw [sp62];exact atFrame _ _) [⟨false,low false e + addr 40,8⟩] [] (by simp [accessList,accessOf,dataAccesses,operandAccess,f62,Ea.addr,Ea.offset,sp62];exact lowAdd false e 32) rfl
  have pc67 : s67.rip = e.base + addr 67 := ip67.trans (pcAdd pc62 5)
  have sp67 : s67.regs.get .rsp = bp false e := by rw [reg67 .rsp (by decide),sp62]
  have ax67 : s67.regs.get .rax = t.regs.get .rax := by rw [reg67 .rax (by decide),ax62]
  have mh67 := mem67.trans mh62
  obtain ⟨s70,eq67⟩ : ∃ t, t = X86.step (f67) s67 := ⟨_,rfl⟩
  have facts67 := c_step_test_self s67 .rax 3 live67
  try dsimp only at facts67
  erw [← eq67] at facts67
  obtain ⟨live70,fp70,mem70,ip70,df70,cc70,reg70⟩ := facts67
  have keep70 : Saved e s70 := by intro r hr; rw [reg70]; exact keep67 r hr
  have c67 := single (off := 67) (i := f67) (s := s67) h v (by rw [mh67];exact cl) pc67
    rfl (by decide) live67 eq67 (by rw [sp67];exact atFrame _ _) [] [] rfl rfl
  have pc70 : s70.rip = e.base + addr 70 := ip70.trans (pcAdd pc67 3)
  have sp70 : s70.regs.get .rsp = bp false e := by rw [reg70,sp67]
  have ax70 : s70.regs.get .rax = t.regs.get .rax := by rw [reg70,ax67]
  have mh70 := mem70.trans mh67
  rw [ax67] at cc70
  have jump70 : (if Cc.eval .ne s70.flags then s70.rip + 2#64 + 8#64 else s70.rip + 2#64) =
      e.base + addr 72 := by
    have eq := branchEq 8 70 cc70 pc70
    simp only [hz,↓reduceIte] at eq
    exact eq
  have can70 := bytesLoaded_canonical_at (loadParent h v (mem := t.mem) cl) 72
    (by rw [linkedSize];decide)
  obtain ⟨s72,eq70⟩ : ∃ t, t = X86.step (f70) s70 := ⟨_,rfl⟩
  have facts70 := c_step_jcc s70 .ne 8#64 2 live70 (by erw [jump70];exact can70)
  try dsimp only at facts70
  erw [← eq70] at facts70
  obtain ⟨live72,fp72,mem72,ip72,df72,reg72⟩ := facts70
  have keep72 : Saved e s72 := by intro r hr; rw [reg72]; exact keep70 r hr
  have c70 := single (off := 70) (i := f70) (s := s70) h v (by rw [mh70];exact cl) pc70
    rfl (by decide) live70 eq70 (by rw [sp70];exact atFrame _ _) [] [] rfl rfl
  have pc72 : s72.rip = e.base + addr 72 := ip72.trans jump70
  have sp72 : s72.regs.get .rsp = bp false e := by rw [reg72,sp70]
  have ax72 : s72.regs.get .rax = t.regs.get .rax := by rw [reg72,ax70]
  have mh72 := mem72.trans mh70
  obtain ⟨s77,eq72⟩ : ∃ t, t = X86.step (f72) s72 := ⟨_,rfl⟩
  have facts72 := step_mov_load_rsp s72 .rcx 40#64 5 live72
  try dsimp only at facts72
  erw [← eq72] at facts72
  obtain ⟨live77,fp77,mem77,ip77,df77,val77,reg77⟩ := facts72
  have keep77 : Saved e s77 := saveOther (r := .rcx) (by simp [sysvCalleeSaved]) keep72 reg77
  have c72 := single (off := 72) (i := f72) (s := s72) h v (by rw [mh72];exact cl) pc72
    rfl (by decide) live72 eq72 (by rw [sp72];exact atFrame _ _) [⟨false,low false e + addr 48,8⟩] [] (by simp [accessList,accessOf,dataAccesses,operandAccess,f72,Ea.addr,Ea.offset,sp72];exact lowAdd false e 40) rfl
  have pc77 : s77.rip = e.base + addr 77 := ip77.trans (pcAdd pc72 5)
  have sp77 : s77.regs.get .rsp = bp false e := by rw [reg77 .rsp (by decide),sp72]
  have ax77 : s77.regs.get .rax = t.regs.get .rax := by rw [reg77 .rax (by decide),ax72]
  have mh77 := mem77.trans mh72
  have out77 : s77.regs.get .rcx = addr a.out := by
    rw [val77,mh72,sp72]
    erw [lowAdd false e 40]
    exact savedOut h v pre res.post
  have value77 : s77.regs.get .rdx = t.mem.readSize .q (low false e + addr 32) := by
    rw [reg77 .rdx (by decide),reg72,reg70,reg67 .rdx (by decide),val62,mh57,sp57]
    erw [lowAdd false e 24]
  obtain ⟨s80,eq77⟩ : ∃ t, t = X86.step (f77) s77 := ⟨_,rfl⟩
  have facts77 := publish s77 live77
  try dsimp only at facts77
  erw [← eq77] at facts77
  obtain ⟨live80,fp80,mem80,ip80,df80,reg80⟩ := facts77
  have keep80 : Saved e s80 := by intro r hr; rw [reg80]; exact keep77 r hr
  have c77 := single (off := 77) (i := f77) (s := s77) h v (by rw [mh77];exact cl) pc77
    rfl (by decide) live77 eq77 (by rw [sp77];exact atFrame _ _) [⟨true,addr a.out,8⟩] [] (by simp [accessList,accessOf,dataAccesses,operandAccess,f77,Ea.addr,Ea.offset,out77]) rfl
  have pc80 : s80.rip = e.base + addr 80 := ip80.trans (pcAdd pc77 3)
  have sp80 : s80.regs.get .rsp = bp false e := by rw [reg80,sp77]
  have ax80 : s80.regs.get .rax = t.regs.get .rax := by rw [reg80,ax77]
  rw [out77,value77,mh77] at mem80
  obtain ⟨ok,fr,ret⟩ := oldWrite h v he pre res hz mem80
  have trace := c52.join (c55.join (c57.join (c62.join (c67.join (c70.join (c72.join (c77)))))))
  refine ⟨s80,⟨live80,pc80,sp80,?_,?_,keep80,?_,?_,?_⟩,trace⟩
  · rw [df80,df77,df72,df70,df67,df62,df57,df55];exact res.df
  · rw [fp80,fp77,fp72,fp70,fp67,fp62,fp57,fp55];exact res.fp
  · exact ret
  · exact fr
  · rw [ax80];exact ok

def missLog (e : Contract.Env) : Log :=
  [(e.base + addr 52,f52), (e.base + addr 55,f55), (e.base + addr 67,f67), (e.base + addr 70,f70)]
def missData (_e : Contract.Env) (_a : Args) : List DataAccess :=
  []

theorem miss (h : Layout false e a c) (v : Valid e m a) (he : Entry m a)
    (pre : Pre false e m a c s) (res : Resume false e m a s t)
    (hz : (t.regs.get .rax).toNat ≠ 0) :
    ∃ f, Ready false e m a f ∧ Chunk false e t f (missLog e) (missData e a) [] := by
  let s52 := t
  have keep52 : Saved e s52 := res.save
  have live52 := res.live
  have pc52 : s52.rip = e.base + addr 52 := res.pc
  have sp52 : s52.regs.get .rsp = bp false e := res.sp
  have ax52 : s52.regs.get .rax = t.regs.get .rax := rfl
  have mh52 : s52.mem = t.mem := rfl
  have cl := intact v res.frame
  obtain ⟨s55,eq52⟩ : ∃ t, t = X86.step (f52) s52 := ⟨_,rfl⟩
  have facts52 := c_step_test_self s52 .rax 3 live52
  try dsimp only at facts52
  erw [← eq52] at facts52
  obtain ⟨live55,fp55,mem55,ip55,df55,cc55,reg55⟩ := facts52
  have keep55 : Saved e s55 := by intro r hr; rw [reg55]; exact keep52 r hr
  have c52 := single (off := 52) (i := f52) (s := s52) h v (by rw [mh52];exact cl) pc52
    rfl (by decide) live52 eq52 (by rw [sp52];exact atFrame _ _) [] [] rfl rfl
  have pc55 : s55.rip = e.base + addr 55 := ip55.trans (pcAdd pc52 3)
  have sp55 : s55.regs.get .rsp = bp false e := by rw [reg55,sp52]
  have ax55 : s55.regs.get .rax = t.regs.get .rax := by rw [reg55,ax52]
  have mh55 := mem55.trans mh52
  rw [ax52] at cc55
  have jump55 : (if Cc.eval .ne s55.flags then s55.rip + 2#64 + 10#64 else s55.rip + 2#64) =
      e.base + addr 67 := by
    have eq := branchEq 10 55 cc55 pc55
    simp only [hz,↓reduceIte] at eq
    exact eq
  have can55 := bytesLoaded_canonical_at (loadParent h v (mem := t.mem) cl) 67
    (by rw [linkedSize];decide)
  obtain ⟨s67,eq55⟩ : ∃ t, t = X86.step (f55) s55 := ⟨_,rfl⟩
  have facts55 := c_step_jcc s55 .ne 10#64 2 live55 (by erw [jump55];exact can55)
  try dsimp only at facts55
  erw [← eq55] at facts55
  obtain ⟨live67,fp67,mem67,ip67,df67,reg67⟩ := facts55
  have keep67 : Saved e s67 := by intro r hr; rw [reg67]; exact keep55 r hr
  have c55 := single (off := 55) (i := f55) (s := s55) h v (by rw [mh55];exact cl) pc55
    rfl (by decide) live55 eq55 (by rw [sp55];exact atFrame _ _) [] [] rfl rfl
  have pc67 : s67.rip = e.base + addr 67 := ip67.trans jump55
  have sp67 : s67.regs.get .rsp = bp false e := by rw [reg67,sp55]
  have ax67 : s67.regs.get .rax = t.regs.get .rax := by rw [reg67,ax55]
  have mh67 := mem67.trans mh55
  obtain ⟨s70,eq67⟩ : ∃ t, t = X86.step (f67) s67 := ⟨_,rfl⟩
  have facts67 := c_step_test_self s67 .rax 3 live67
  try dsimp only at facts67
  erw [← eq67] at facts67
  obtain ⟨live70,fp70,mem70,ip70,df70,cc70,reg70⟩ := facts67
  have keep70 : Saved e s70 := by intro r hr; rw [reg70]; exact keep67 r hr
  have c67 := single (off := 67) (i := f67) (s := s67) h v (by rw [mh67];exact cl) pc67
    rfl (by decide) live67 eq67 (by rw [sp67];exact atFrame _ _) [] [] rfl rfl
  have pc70 : s70.rip = e.base + addr 70 := ip70.trans (pcAdd pc67 3)
  have sp70 : s70.regs.get .rsp = bp false e := by rw [reg70,sp67]
  have ax70 : s70.regs.get .rax = t.regs.get .rax := by rw [reg70,ax67]
  have mh70 := mem70.trans mh67
  rw [ax67] at cc70
  have jump70 : (if Cc.eval .ne s70.flags then s70.rip + 2#64 + 8#64 else s70.rip + 2#64) =
      e.base + addr 80 := by
    have eq := branchEq 8 70 cc70 pc70
    simp only [hz,↓reduceIte] at eq
    exact eq
  have can70 := bytesLoaded_canonical_at (loadParent h v (mem := t.mem) cl) 80
    (by rw [linkedSize];decide)
  obtain ⟨s80,eq70⟩ : ∃ t, t = X86.step (f70) s70 := ⟨_,rfl⟩
  have facts70 := c_step_jcc s70 .ne 8#64 2 live70 (by erw [jump70];exact can70)
  try dsimp only at facts70
  erw [← eq70] at facts70
  obtain ⟨live80,fp80,mem80,ip80,df80,reg80⟩ := facts70
  have keep80 : Saved e s80 := by intro r hr; rw [reg80]; exact keep70 r hr
  have c70 := single (off := 70) (i := f70) (s := s70) h v (by rw [mh70];exact cl) pc70
    rfl (by decide) live70 eq70 (by rw [sp70];exact atFrame _ _) [] [] rfl rfl
  have pc80 : s80.rip = e.base + addr 80 := ip80.trans jump70
  have sp80 : s80.regs.get .rsp = bp false e := by rw [reg80,sp70]
  have ax80 : s80.regs.get .rax = t.regs.get .rax := by rw [reg80,ax70]
  have mh80 := mem80.trans mh70
  have trace := c52.join (c55.join (c67.join (c70)))
  refine ⟨s80,⟨live80,pc80,sp80,?_,?_,keep80,?_,?_,?_⟩,trace⟩
  · rw [df80,df70,df67,df55];exact res.df
  · rw [fp80,fp70,fp67,fp55];exact res.fp
  · rw [mh80];exact res.ret
  · rw [mh80];exact res.frame
  · rw [mh80,ax80]
    have ng : a.fork ≠ .gloas := by simpa using h.chosen.symm
    refine (prepared h.chosen h v he pre.cells).1.early he ng res.post.1
      (fun eq => (hz eq).elim) ?_
    intro _ x w
    have ns : ¬stack e x := fun st => (v.stackApart _ st).2.2 w
    refine (res.post.2 _ ?_).trans (pre.cells.outside _ ns)
    intro ww
    simp only [Ancestor.Writable,inner,ite_eq_right ng,tmp,loc,Within] at ww
    exact ns (lowStack h v (by simp [Within,depth];omega))

end Lantern.Proofs.X86_64.GetAncestor
