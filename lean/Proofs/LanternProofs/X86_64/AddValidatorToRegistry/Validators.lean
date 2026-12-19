import LanternProofs.AddValidatorToRegistry.Checks
import LanternProofs.X86_64.AddValidatorToRegistry.Scalar0
import LanternProofs.X86_64.AddValidatorToRegistry.Scalar1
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

def pathValidatorsLog (e : Env) (a : Args) : Log := [
    entry e 23 (i23 (profile a)),
    entry e 30 (i30 (profile a)),
    entry e 37 i37,
    entry e 41 i41,
    entry e 44 i44]

def pathValidatorsData (_e : Env) (a : Args) : List DataAccess := [
    rd (vh a+16) 8,
    rd (vh a) 8]

theorem runValidators (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 23)
    (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count)) :
    ∃ t, Ready e a t (if failed a 1 then 471 else 50) ∧
      Segment e s t (pathValidatorsLog e a) (pathValidatorsData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.key) ∧
      t.regs.get .rdx = addr (a.credentials) ∧
      t.regs.get .rcx = addr (a.amount) ∧
      t.regs.get .r8 = addr (a.count) := by
  let s0 := s
  have h0 : Ready e a s0 23 := h
  have b0 : s0.mem.read = m := orig
  generalize st0 : step (i23 (profile a)) s0 = s1
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec23 (profile a) h0.live st0.symm
  have loc0 : s0.regs.get .rdi + (match profile a with | .mainPhase => 524600 | .mainAltair => 524600 | .mainBellatrix => 524600 | .mainElectra => 524600 | .mainGloas => 524600 | .miniPhase => 4408 | .miniAltair => 4408 | .miniBellatrix => 4408 | .miniElectra => 4408 | .miniGloas => 4408) = addr (vh a+16) := by
    rw [grdi];have disp : ((match profile a with | .mainPhase => 524600 | .mainAltair => 524600 | .mainBellatrix => 524600 | .mainElectra => 524600 | .mainGloas => 524600 | .miniPhase => 4408 | .miniAltair => 4408 | .miniBellatrix => 4408 | .miniElectra => 4408 | .miniGloas => 4408) : Val) = addr (validators a.preset+16) := by unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
    rw [disp];exact plusAddr _ _ _ (by unfold vh;omega)
  have read0 := readWord (s:=s0) (balLoc he).fit (show u64At s0.mem.read (vh a+16) = a.bal from (by rw [b0];exact he.balEq))
  erw [loc0,read0] at d0
  have p0 := single ha h0 (i23 (profile a)) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[rd (vh a+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i23,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc0 ⊢ <;> exact loc0)
  have h1 : Ready e a s1 30 := h0.move pc0 l0 df0 m0 .rax (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s1.regs.get .rax = addr (a.bal) := by exact d0
  have b1 : s1.mem.read = m := by rw [m0];exact b0
  generalize st1 : step (i30 (profile a)) s1 = s2
  obtain ⟨pc1,l1,df1,m1,d1,r1⟩ := exec30 (profile a) h1.live st1.symm
  have loc1 : s1.regs.get .rdi + (match profile a with | .mainPhase => 524584 | .mainAltair => 524584 | .mainBellatrix => 524584 | .mainElectra => 524584 | .mainGloas => 524584 | .miniPhase => 4392 | .miniAltair => 4392 | .miniBellatrix => 4392 | .miniElectra => 4392 | .miniGloas => 4392) = addr (vh a) := by
    rw [r0 .rdi (by decide),grdi];have disp : ((match profile a with | .mainPhase => 524584 | .mainAltair => 524584 | .mainBellatrix => 524584 | .mainElectra => 524584 | .mainGloas => 524584 | .miniPhase => 4392 | .miniAltair => 4392 | .miniBellatrix => 4392 | .miniElectra => 4392 | .miniGloas => 4392) : Val) = addr (validators a.preset) := by unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
    rw [disp];exact plusAddr _ _ _ (by unfold vh;omega)
  have read1 := readWord (s:=s1) (valLoc he).fit (show u64At s1.mem.read (vh a) = a.val from (by rw [b1];exact he.valEq))
  erw [loc1,read1] at d1
  have p1 := single ha h1 (i30 (profile a)) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st1.symm
    (xs:=[rd (vh a) 8]) (by simp [accessOf,dataAccesses,operandAccess,i30,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc1 ⊢ <;> exact loc1)
  have h2 : Ready e a s2 37 := h1.move pc1 l1 df1 m1 .rax (by simp [sysvCalleeSaved])
    r1 (by rw [r1 _ (by decide)];exact h1.slot)
  have x1 : s2.regs.get .rax = addr ((a.bal-a.val)) := by rw [d1,x0];exact minusAddr (by have := bounds he;omega)
  have b2 : s2.mem.read = m := by rw [m1];exact b1
  generalize st2 : step i37 s2 = s3
  obtain ⟨pc2,l2,df2,m2,d2,r2⟩ := exec37 h2.live st2.symm
  have p2 := single ha h2 i37 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st2.symm
    (xs:=[]) rfl
  have h3 : Ready e a s3 41 := h2.move pc2 l2 df2 m2 .rax (by simp [sysvCalleeSaved])
    r2 (by rw [r2 _ (by decide)];exact h2.slot)
  have x2 : s3.regs.get .rax = addr ((a.bal-a.val)/128) := by rw [d2,x1];exact divAddr 7 (by have := bounds he;omega)
  have b3 : s3.mem.read = m := by rw [m2];exact b2
  generalize st3 : step i41 s3 = s4
  obtain ⟨pc3,l3,df3,m3,fl3,r3⟩ := exec41 h3.live st3.symm
  have p3 := single ha h3 i41 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st3.symm
    (xs:=[]) rfl
  have h4 : Ready e a s4 44 := h3.store pc3 l3 df3 r3 (by unfold Frame;rw [m3];exact h3.frame) rfl
  have b4 : s4.mem.read = m := by rw [m3];exact b3
  obtain ⟨s5,h5,p4,m4,r4⟩ := branch44 ha h4 (failed a 1) (by
    simp only [Cc.eval,fl3,Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_lt];rw [r2 .r8 (by decide),r1 .r8 (by decide),r0 .r8 (by decide),gr8,x2,ltAddr he.countLt,ltAddr (by have := bounds he;omega)];rfl)
  have b5 : s5.mem.read = m := by rw [m4];exact b4
  exact ⟨_,
    h5,
    ((((p0.join p1).join p2).join p3).join p4),
    b5,
    by rw [r4,r3,r2 .rdi (by decide),r1 .rdi (by decide),r0 .rdi (by decide),grdi],
    by rw [r4,r3,r2 .rsi (by decide),r1 .rsi (by decide),r0 .rsi (by decide),grsi],
    by rw [r4,r3,r2 .rdx (by decide),r1 .rdx (by decide),r0 .rdx (by decide),grdx],
    by rw [r4,r3,r2 .rcx (by decide),r1 .rcx (by decide),r0 .rcx (by decide),grcx],
    by rw [r4,r3,r2 .r8 (by decide),r1 .r8 (by decide),r0 .r8 (by decide),gr8]⟩

end Lantern.Proofs.X86_64.AddValidatorToRegistry
