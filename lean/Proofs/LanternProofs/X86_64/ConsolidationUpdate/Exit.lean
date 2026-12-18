import LanternProofs.X86_64.ConsolidationUpdate.Output

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


def recover (e : Env) := [entry e 205 i205,entry e 209 i209]
def retAcc (e : Env) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]
theorem finish (ha : admitted e m a) (h : Ready e a s 205) :
    ∃ f, Run e.fetch s (recover e) f ∧ closes 0 (recover e) = true ∧ Returned e f ∧ f.ms = none ∧
      Frame e a f ∧ f.mem = s.mem ∧ f.regs.get .rax = s.regs.get .rax ∧
      accessList (obs s (recover e)) = retAcc e ∧ calls e (obs s (recover e)) = [] ∧
      ∀ x ∈ obs s (recover e), shallow e x.1 := by
  let s205 := s
  have h205 : Ready e a s205 205 := h
  generalize st205 : step i205 s205 = s209
  obtain ⟨pc205,l205,df205,m205,x205,r205⟩ := exec205 h205.live st205.symm
  have p205 := single ha h205 i205 rfl (by decide) (by decide) st205.symm (xs:=[]) rfl
  have h209 : Ready e a s209 209 := h205.move pc205 l205 df205 m205 .rsp (by simp [sysvCalleeSaved]) r205 (by rw [x205,h205.slot];change addr (low e+8)+56#64 = e.cpu.regs.get .rsp;rw [lowAddr ha,addr,addr,BitVec.ofNat_add];bv_omega)

  let t := s209
  have g : Ready e a t 209 := h209
  have mem : t.mem = s.mem := m205
  have path : Segment e s t [entry e 205 i205] [] := p205
  have rax : t.regs.get .rax = s.regs.get .rax := r205 .rax (by decide)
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
  let f := step i209 t
  have last : Run e.fetch t [entry e 209 i209] f := by
    unfold entry
    rw [← g.pc]
    exact .step g.live (getOp ha (g.loaded ha) g.pc rfl (by decide)) (.nil _)
  obtain ⟨live,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.BalanceChurn.step_ret_q t g.live can

  have ret : Returned e f := by
    refine ⟨pcf.trans same,spf.trans (congrArg (· + 8) top),?_,dff.trans g.df⟩
    intro r hr
    exact (gf r (by intro eq;subst r;simp [sysvCalleeSaved] at hr)).trans (g.kept r hr)
  have observed : obs s (recover e) = obs s [entry e 205 i205] ++ [(t,i209)] := path.observed [entry e 209 i209]
  refine ⟨f,path.run.append last,rfl,ret,live,
    by unfold Frame;rw [show f.mem = t.mem from mf];exact g.frame,
    (show f.mem = t.mem from mf).trans mem,(gf .rax (by decide)).trans rax,?_,rfl,?_⟩
  · rw [observed]
    have eq := path.accesses
    unfold accessList at *
    rw [retAcc,← top]
    rfl
  · rw [observed]
    intro x hx
    rcases List.mem_append.mp hx with pre|last
    · exact path.sp x pre
    · obtain rfl := List.mem_singleton.mp last
      exact g.shallow ha





end Lantern.Proofs.X86_64.ConsolidationUpdate
