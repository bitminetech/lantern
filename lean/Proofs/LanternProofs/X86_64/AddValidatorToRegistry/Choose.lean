import LanternProofs.AddValidatorToRegistry.Checks
import LanternProofs.X86_64.AddValidatorToRegistry.Scalar2
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.X86_64.AddValidatorToRegistry.Octet

namespace Lantern.Proofs.X86_64.AddValidatorToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

open Lantern.Reference.ForkDataRoot (Wrote)

def pathChooseLog (e : Env) (a : Args) : Log := [
    entry e 77 i77,
    entry e 80 i80,
    entry e 84 (i84 (profile a)),
    entry e 89 i89,
    entry e 92 i92]

def pathChooseData (_e : Env) (_a : Args) : List DataAccess := [
    ]

theorem runChoose (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 77)
    (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count)) :
    ∃ t, Ready e a t (if failed a 3 then 250 else 98) ∧
      Segment e s t (pathChooseLog e a) (pathChooseData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.key) ∧
      t.regs.get .rdx = addr (a.credentials) ∧
      t.regs.get .rcx = addr (a.amount) ∧
      t.regs.get .r8 = addr (a.count) ∧
      t.regs.get .r9 = addr (a.count+1) := by
  let s0 := s
  have h0 : Ready e a s0 77 := h
  have b0 : s0.mem.read = m := orig
  generalize st0 : step i77 s0 = s1
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec77 h0.live st0.symm
  have p0 := single ha h0 i77 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[]) rfl
  have h1 : Ready e a s1 80 := h0.move pc0 l0 df0 m0 .r9 (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s1.regs.get .r9 = addr (a.count) := by rw [d0,gr8]
  have b1 : s1.mem.read = m := by rw [m0];exact b0
  generalize st1 : step i80 s1 = s2
  obtain ⟨pc1,l1,df1,m1,d1,r1⟩ := exec80 h1.live st1.symm
  have p1 := single ha h1 i80 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st1.symm
    (xs:=[]) rfl
  have h2 : Ready e a s2 84 := h1.move pc1 l1 df1 m1 .r9 (by simp [sysvCalleeSaved])
    r1 (by rw [r1 _ (by decide)];exact h1.slot)
  have x1 : s2.regs.get .r9 = addr (a.count+1) := by rw [d1,x0];exact plusAddr _ 1 _ rfl
  have b2 : s2.mem.read = m := by rw [m1];exact b1
  generalize st2 : step (i84 (profile a)) s2 = s3
  obtain ⟨pc2,l2,df2,m2,d2,r2⟩ := exec84 (profile a) h2.live st2.symm
  have p2 := single ha h2 (i84 (profile a)) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st2.symm
    (xs:=[]) rfl
  have h3 : Ready e a s3 89 := h2.move pc2 l2 df2 m2 .rax (by simp [sysvCalleeSaved])
    r2 (by rw [r2 _ (by decide)];exact h2.slot)
  have x2 : s3.regs.get .rax = addr (gate a) := by rw [d2];unfold gate;unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
  have b3 : s3.mem.read = m := by rw [m2];exact b2
  generalize st3 : step i89 s3 = s4
  obtain ⟨pc3,l3,df3,m3,fl3,r3⟩ := exec89 h3.live st3.symm
  have p3 := single ha h3 i89 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st3.symm
    (xs:=[]) rfl
  have h4 : Ready e a s4 92 := h3.store pc3 l3 df3 r3 (by unfold Frame;rw [m3];exact h3.frame) rfl
  have b4 : s4.mem.read = m := by rw [m3];exact b3
  obtain ⟨s5,h5,p4,m4,r4⟩ := branch92 ha h4 (failed a 3) (by
    simp only [Cc.eval,fl3,beq_iff_eq];rw [x2];exact gateTest a)
  have b5 : s5.mem.read = m := by rw [m4];exact b4
  exact ⟨_,
    h5,
    ((((p0.join p1).join p2).join p3).join p4),
    b5,
    by rw [r4,r3,r2 .rdi (by decide),r1 .rdi (by decide),r0 .rdi (by decide),grdi],
    by rw [r4,r3,r2 .rsi (by decide),r1 .rsi (by decide),r0 .rsi (by decide),grsi],
    by rw [r4,r3,r2 .rdx (by decide),r1 .rdx (by decide),r0 .rdx (by decide),grdx],
    by rw [r4,r3,r2 .rcx (by decide),r1 .rcx (by decide),r0 .rcx (by decide),grcx],
    by rw [r4,r3,r2 .r8 (by decide),r1 .r8 (by decide),r0 .r8 (by decide),gr8],
    by rw [r4,r3,r2 .r9 (by decide),x1]⟩

end Lantern.Proofs.X86_64.AddValidatorToRegistry
