import LanternProofs.X86_64.MerkleBranch.Pop

namespace Lantern.X86_64.MerkleBranch

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

def back (e : Env) := restoreLog e ++ [entry e 288 i288]
def retAcc (e : Env) : List DataAccess := restoreAcc e ++ [⟨false,e.cpu.regs.get .rsp,8⟩]
theorem finish (ha : admitted e m a) (h : Ready e a s 271) (saved : Saved e s.mem.read) :
    ∃ f, Run e.fetch s (back e) f ∧ closes 0 (back e) = true ∧ machine.returned e f ∧
      Frame e a f ∧ f.mem = s.mem ∧ f.regs.get .rax = s.regs.get .rax ∧
      accessList (obs s (back e)) = retAcc e ∧ calls e (obs s (back e)) = [] ∧
      ∀ x ∈ obs s (back e), shallow e x.1 := by
  obtain ⟨t,g,path,mem,rax,held⟩ := restore ha h saved
  have top : t.regs.get .rsp = e.cpu.regs.get .rsp := g.slot
  have same : t.mem.readSize .q (t.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [top]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro j hj
    have small : j < 8 := hj
    have z := room ha
    have addrEq : (e.cpu.regs.get .rsp + addr j).toNat = (e.cpu.regs.get .rsp).toNat + j := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),Nat.mod_eq_of_lt (by omega)]
    have within : stack e (e.cpu.regs.get .rsp + addr j) := by rw [stackWithin ha,Within,addrEq];omega
    exact g.frame _ (ha.2.1.stackApart _ within).2.2 (by rw [localArea,Within,addrEq];omega)
  have can : canonical (t.mem.readSize .q (t.regs.get .rsp)) = true := by rw [same];exact ha.2.1.returnCanonical
  let f := step i288 t
  have last : Run e.fetch t [entry e 288 i288] f := by
    unfold entry
    rw [← g.pc]
    exact .step g.live (getOp ha.1 (g.loaded ha).1 g.pc rfl (by decide)) (.nil _)
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 t g.live can
  have plat : platform f = platform t := by
    have hlive : t.stopped = false := by simp [Cpu.stopped,g.live]
    simp [f,i288,X86.step,Op.lockIllegal,Cpu.readMem,hlive,can]
    rfl

  have ret : Returned e f := by
    refine ⟨pcf.trans same,spf.trans (congrArg (· + 8) top),?_,dff.trans g.df⟩
    intro r hr
    exact (gf r (by intro eq;subst r;simp [sysvCalleeSaved] at hr)).trans (held r hr)
  have observed : obs s (back e) = obs s (restoreLog e) ++ [(t,i288)] := path.observed [entry e 288 i288]
  refine ⟨f,path.run.append last,rfl,⟨ret,plat.trans g.fp⟩,
    by unfold Frame;rw [show f.mem = t.mem from mf];exact g.frame,
    (show f.mem = t.mem from mf).trans mem,(gf .rax (by decide)).trans rax,?_,rfl,?_⟩
  · rw [observed]
    have eq := path.accesses
    unfold accessList at *
    rw [List.flatMap_append,eq,retAcc,← top]
    rfl
  · rw [observed]
    intro x hx
    rcases List.mem_append.mp hx with pre|last
    · exact path.sp x pre
    · obtain rfl := List.mem_singleton.mp last
      exact g.shallow ha


variable {idx cur : Nat} {v : Reference.MerkleBranch.Root}
def outputLog (e : Env) := comparison e ++ [entry e 266 i266,entry e 269 i269]
def outputAcc (a : Args) (cur : Nat) := cmpAcc a cur ++ [wr a.out 8]

theorem output (he : Entry m a) (ha : admitted e m a) (h : Loop e m a s p idx 0 cur v) :
    ∃ t, Ready e a t 271 ∧ Segment e s t (outputLog e) (outputAcc a cur) ∧
      Saved e t.mem.read ∧ t.regs.get .rax = 0 ∧
      HoldsU64 t.mem.read a.out (v == rootAt m a.root).toNat := by
  obtain ⟨s266,h266,path,mem,out,val⟩ := finalCompare he ha h
  generalize st266 : step i266 s266 = s269
  obtain ⟨pc266,l266,fp266,df266,m266,r266⟩ := exec266 h266.live st266.symm
  have p266 := single ha h266 i266 rfl (by decide) (by decide) st266.symm (xs := [wr a.out 8]) (by simp [accessOf,dataAccesses,operandAccess,i266,Ea.addr,Ea.offset,wr,Size.bytes,out])
  rw [out,val] at m266
  have same (q) (nw : ¬Writable a q) : s269.mem.read q = s266.mem.read q := by
    rw [m266];exact writeSize_q_unchanged _ _ _ he.outFit _ nw
  have fr : Frame e a s269 := fun q nw ns => (same q nw).trans (h266.frame q nw ns)
  have h269 : Ready e a s269 269 := h266.store pc266 l266 fp266 df266 r266 fr rfl
  generalize st269 : step i269 s269 = s271
  obtain ⟨pc269,l269,fp269,df269,m269,x269,r269⟩ := exec269 h269.live st269.symm
  have p269 := single ha h269 i269 rfl (by decide) (by decide) st269.symm (xs := []) (rfl)
  have h271 : Ready e a s271 271 := h269.move pc269 l269 fp269 df269 m269 .rax r269 ((r269 _ (by decide)).trans h269.slot)
  have small : (v == rootAt m a.root).toNat < 2^64 := by cases (v == rootAt m a.root) <;> decide
  refine ⟨_,h271,path.join (p266.join p269),?_,x269,small,?_⟩
  · rw [m269]
    apply h.saved.keep ha
    intro q hq
    rw [same q (ha.2.1.stackApart q (inStack ha (localByte ha (by decide) hq))).2.2,mem]
  · rw [m269,m266]
    exact (readLE_write8 _ _ _ he.outFit).trans (Nat.mod_eq_of_lt small)

end Lantern.X86_64.MerkleBranch
