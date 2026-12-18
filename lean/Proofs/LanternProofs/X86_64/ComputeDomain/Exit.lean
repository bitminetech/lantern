import LanternProofs.X86_64.ComputeDomain.Resume

namespace Lantern.X86_64.ComputeDomain

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

theorem closePrefix (l r : List (Val × Instr))
    (hl : ∀ p ∈ l, isReturn p.2 = false ∧ isCall p.2 = false) (hr : closes 0 r = true) :
    closes 0 (l ++ r) = true := by
  induction l with
  | nil => exact hr
  | cons hd tl ih =>
    have hhd := hl hd (by simp)
    simp [closes, hhd.1, hhd.2]
    exact ih (fun p hp => hl p (by simp [hp]))


variable {l : Log} {xs : List DataAccess}

theorem Segment.close (h : Segment e s t l xs) {r : Log} (c : closes 0 r = true) :
    closes 0 (l++r) = true :=
  closePrefix l r (fun p hp => (h.flat p hp).symm) c

theorem Segment.silent (h : Segment e s t l xs) : calls e (obs s l) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp (observe_mem_snd hx)
  rw [← eq]
  exact (h.flat p hp).1


def testLog (e : Env) := [entry e 32 i32,entry e 35 i35]
theorem branch (ha : admitted e m a) (h : Resume e m a s) :
    ∃ t, Ready e a t (if required ≤ a.capacity then 37 else 86) ∧
      Segment e s t (testLog e) [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  generalize st : step i32 s = b
  obtain ⟨pc,l,fp,df,mem,regs,zf⟩ := exec32 h.ready.live st.symm
  have pre := single ha h.ready i32 rfl (by decide) (by decide) st.symm (xs := []) rfl
  have g : Ready e a b 35 := h.ready.store pc l fp df regs (by unfold Frame;rw [mem];exact h.ready.frame) rfl
  have flag : Cc.eval .ne b.flags = decide (¬required ≤ a.capacity) := by
    by_cases ok : required ≤ a.capacity
    · simp [Cc.eval,zf,(h.enough ok).1,ok]
    · simp [Cc.eval,zf,(h.short ok).1,ok]
  have jump : b.rip + addr 2 + 49 = origin e + addr 86 := by rw [g.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have fall : b.rip + addr 2 = origin e + addr 37 := by rw [g.pc,BitVec.add_assoc];rfl
  have can : canonical (b.rip + addr 2 + 49) = true := by
    rw [jump]
    exact ((initial ha).1.2 ⟨86,by decide⟩).1
  generalize ht : step i35 b = t
  have path := single ha g i35 rfl (by decide) (by decide) ht.symm (xs := []) rfl
  have eq : t = {b with rip := origin e + addr (if required ≤ a.capacity then 37 else 86)} := by
    rw [← ht,i35,step_jcc .ne _ g.live (fun _ => can),flag]
    change b.setRip (if decide (¬required ≤ a.capacity) then b.rip + addr 2 + 49 else b.rip + addr 2) = _
    rw [jump,fall]
    by_cases ok : required ≤ a.capacity <;> simp [ok] <;> rfl
  refine ⟨t,?_,pre.join path,by rw [eq];exact mem,by rw [eq];exact regs⟩
  rw [eq]
  refine ⟨rfl,g.live,?_,g.fp,g.df,g.regs,g.frame⟩
  split <;> exact g.slot

def back (e : Env) := [entry e 86 i86,entry e 90 i90]
def retAcc (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
theorem finish (ha : admitted e m a) (h : Ready e a s 86) :
    ∃ f, Run e.fetch s (back e) f ∧ closes 0 (back e) = true ∧ machine.returned e f ∧
      f.mem = s.mem ∧ f.regs.get .rax = s.regs.get .rax ∧
      accessList (obs s (back e)) = retAcc e ∧ calls e (obs s (back e)) = [] ∧
      ∀ x ∈ obs s (back e), shallow e x.1 := by
  generalize st : step i86 s = t
  obtain ⟨pc,l,fp,df,mem,slot,regs⟩ := exec86 h.live st.symm
  have path := single ha h i86 rfl (by decide) (by decide) st.symm (xs := []) rfl
  have top : t.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [slot,show s.regs.get .rsp = addr (low e+8) from h.slot,lowAddr ha,addr,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  have g : Ready e a t 90 := h.move pc l fp df mem .rsp (by simp [sysvCalleeSaved]) regs top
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
  let f := step i90 t
  have last : Run e.fetch t [entry e 90 i90] f := by
    unfold entry
    rw [← g.pc]
    exact .step g.live (getOp ha.1 (g.loaded ha).1 g.pc rfl (by decide)) (.nil _)
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 t g.live can
  have plat : platform f = platform t := by
    have hlive : t.stopped = false := by simp [Cpu.stopped,g.live]
    simp [f,i90,X86.step,Op.lockIllegal,Cpu.readMem,hlive,can]
    rfl

  have ret : Returned e f := by
    refine ⟨pcf.trans same,spf.trans (congrArg (· + 8) top),?_,dff.trans g.df⟩
    intro r hr
    exact (gf r (by intro eq;subst r;simp [sysvCalleeSaved] at hr)).trans (g.regs r hr)
  have observed : obs s (back e) = obs s [entry e 86 i86] ++ [(t,i90)] := path.observed [entry e 90 i90]
  refine ⟨f,path.run.append last,rfl,⟨ret,plat.trans g.fp⟩,
    (show f.mem = t.mem from mf).trans mem,(gf .rax (by decide)).trans (regs _ (by decide)),?_,rfl,?_⟩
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

end Lantern.X86_64.ComputeDomain
