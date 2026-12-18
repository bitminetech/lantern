import LanternProofs.X86_64.ShuffledPermutation.PopShort
import LanternProofs.X86_64.ShuffledPermutation.ExitOk

namespace Lantern.X86_64.ShuffledPermutation

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

def returnShort (e : Env) := restoreLogShort e ++ [entry e 447 i447]
theorem finishShort (ha : admitted e m a) (h : Ready e a s 433) (saved : Saved e s.mem.read) :
    ∃ f, Run e.fetch s (returnShort e) f ∧ closes 0 (returnShort e) = true ∧ machine.returned e f ∧
      Frame e a f ∧ f.mem = s.mem ∧ f.regs.get .rax = s.regs.get .rax ∧
      accessList (obs s (returnShort e)) = retAcc e ∧ calls e (obs s (returnShort e)) = [] ∧
      ∀ x ∈ obs s (returnShort e), shallow e x.1 := by
  obtain ⟨t,g,path,mem,rax,held⟩ := restoreShort ha h saved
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
  let f := step i447 t
  have last : Run e.fetch t [entry e 447 i447] f := by
    unfold entry
    rw [← g.pc]
    exact .step g.live (getOp ha.1 (g.loaded ha).1 g.pc rfl (by decide)) (.nil _)
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := Lantern.Proofs.X86_64.lantern_app_fork.step_i36 t g.live can
  have plat : platform f = platform t := by
    have hlive : t.stopped = false := by simp [Cpu.stopped,g.live]
    simp [f,i447,X86.step,Op.lockIllegal,Cpu.readMem,hlive,can]
    rfl

  have ret : Returned e f := by
    refine ⟨pcf.trans same,spf.trans (congrArg (· + 8) top),?_,dff.trans g.df⟩
    intro r hr
    exact (gf r (by intro eq;subst r;simp [sysvCalleeSaved] at hr)).trans (held r hr)
  have observed : obs s (returnShort e) = obs s (restoreLogShort e) ++ [(t,i447)] := path.observed [entry e 447 i447]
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



end Lantern.X86_64.ShuffledPermutation
