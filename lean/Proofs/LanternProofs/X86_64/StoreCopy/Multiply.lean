import LanternProofs.StoreResizeArithmetic
import LanternProofs.X86_64.StoreCopy.CpuLemmas

namespace Lantern.Proofs.X86_64.StoreCopy

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.StoreCopy
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def multiplyLog (e : Env) (a : Args) : Log := [
    entry e 39 (i39 a.preset),
    entry e 44 i44,
    entry e 47 i47]

def multiplyData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runMultiply (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 39)
    (gr9 : s.regs.get .r9 = addr (a.store))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (a.validators))
    (grax : s.regs.get .rax = addr (a.nodes)) :
    ∃ t, Ready e a t (if 2^64 ≤ allocated a then 250 else 53) ∧
      Segment e s t (multiplyLog e a) (multiplyData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .r9 = addr (a.store) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (a.validators) ∧
      t.regs.get .rax = addr (allocated a) := by
  let s39 := s
  have h39 : Ready e a s39 39 := h
  have b39 : s39.mem.read = s.mem.read := rfl
  generalize st39 : step (i39 a.preset) s39 = s44
  obtain ⟨pc39,l39,df39,m39,d39,r39⟩ := exec39 a.preset h39.live st39.symm
  have p39 := single ha h39 (i39 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st39.symm (xs:=[]) rfl
  have h44 : Ready e a s44 44 := h39.move pc39 l39 df39 m39 .rcx (by simp [sysvCalleeSaved])
    r39 (by rw [r39 _ (by decide)];exact h39.slot)
  have x39 : s44.regs.get .rcx = addr (nodeStride a.preset) := by rw [d39];generalize a.preset = pr;cases pr <;> rfl
  have b44 : s44.mem.read = s.mem.read := by rw [m39]

  have step44 := step_mul_reg .rcx 3 s44 h44.live
  dsimp only at step44
  have shape44 : step (⟨.muldiv .mul .q (.reg .rcx),3⟩) s44 = step i44 s44 := rfl
  rw [shape44] at step44
  generalize st44 : step i44 s44 = s47 at step44
  obtain ⟨l44,m44,pc44,df44,cf44,d44,hi44,r44⟩ := step44
  have p44 := single ha h44 i44 rfl (by decide) (by decide) st44.symm (xs:=[]) rfl
  have h47 : Ready e a s47 47 := by
    refine ⟨?_,l44,(r44 .rsp (by decide) (by decide)).trans h44.slot,?_,df44.trans h44.df,?_⟩
    · rw [pc44,h44.pc,BitVec.add_assoc];rfl
    · intro g hg
      exact (r44 g (by intro e;subst g;contradiction) (by intro e;subst g;contradiction)).trans (h44.kept _ hg)
    · unfold Frame;rw [m44];exact h44.frame
  have x44 : s47.regs.get .rax = addr (allocated a) := by
    rw [d44,r39 .rax (by decide),grax,x39,Value.mulPair,uval_q,uval_q,addrVal (by have := bounds he;omega : a.nodes < 2^64),addrVal (strideLt a)]
    change BitVec.ofNat 64 ((allocated a) % 2^64) = _
    apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_ofNat,Nat.mod_mod,BitVec.toNat_ofNat]
  have high44 : s47.regs.get .rdx = addr ((allocated a) / 2^64) := by
    rw [hi44,r39 .rax (by decide),grax,x39,Value.mulPair,uval_q,uval_q,addrVal (by have := bounds he;omega : a.nodes < 2^64),addrVal (strideLt a)]
    rfl
  have b47 : s47.mem.read = s.mem.read := by rw [m44];exact b44
  obtain ⟨s53,h53,p47,m47,r47⟩ := branch47 ha h47 (2^64 ≤ allocated a) (by
      simp only [Cc.eval,cf44,Value.mulOverflow, bne_iff_ne];rw [← hi44,high44];exact highZero he)
  have b53 : s53.mem.read = s.mem.read := by rw [m47];exact b47
  exact ⟨_,
    h53,
    ((p39.join p44).join p47),
    b53,
    (by rw [r47, r44 .r9 (by decide) (by decide), r39 .r9 (by decide), gr9]),
    (by rw [r47, r44 .r8 (by decide) (by decide), r39 .r8 (by decide), gr8]),
    (by rw [r47, r44 .r10 (by decide) (by decide), r39 .r10 (by decide), gr10]),
    (by rw [r47, x44])⟩

end Lantern.Proofs.X86_64.StoreCopy
