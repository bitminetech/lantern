import LanternProofs.AddValidatorToRegistry.Checks
import LanternProofs.X86_64.AddValidatorToRegistry.Scalar2
import LanternProofs.X86_64.AddValidatorToRegistry.Scalar3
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

def pathPreviousLog (e : Env) (a : Args) : Log := [
    entry e 98 (i98 (profile a)),
    entry e 105 (i105 (profile a)),
    entry e 112 i112,
    entry e 115 i115]

def pathPreviousData (_e : Env) (a : Args) : List DataAccess := [
    rd (ph a+16) 8,
    rd (ph a) 8]

theorem runPrevious (ha : admitted e m a) (he : Entry m a)
    (hf : flags a)
    (h : Ready e a s 98)
    (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (gr9 : s.regs.get .r9 = addr (a.count+1)) :
    ∃ t, Ready e a t (if failed a 4 then 471 else 121) ∧
      Segment e s t (pathPreviousLog e a) (pathPreviousData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.key) ∧
      t.regs.get .rdx = addr (a.credentials) ∧
      t.regs.get .rcx = addr (a.amount) ∧
      t.regs.get .r8 = addr (a.count) ∧
      t.regs.get .r9 = addr (a.count+1) := by
  let s0 := s
  have h0 : Ready e a s0 98 := h
  have b0 : s0.mem.read = m := orig
  generalize st0 : step (i98 (profile a)) s0 = s1
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec98 (profile a) h0.live st0.symm
  have loc0 : s0.regs.get .rdi + (match profile a with | .mainPhase => 2687320 | .mainAltair => 2687320 | .mainBellatrix => 2687320 | .mainElectra => 2687320 | .mainGloas => 2687320 | .miniPhase => 7000 | .miniAltair => 7000 | .miniBellatrix => 7000 | .miniElectra => 7000 | .miniGloas => 7000) = addr (ph a+16) := by
    rw [grdi];have disp : ((match profile a with | .mainPhase => 2687320 | .mainAltair => 2687320 | .mainBellatrix => 2687320 | .mainElectra => 2687320 | .mainGloas => 2687320 | .miniPhase => 7000 | .miniAltair => 7000 | .miniBellatrix => 7000 | .miniElectra => 7000 | .miniGloas => 7000) : Val) = addr (participation a.preset+16) := by unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
    rw [disp];exact plusAddr _ _ _ (by unfold ph;omega)
  have read0 := readWord (s:=s0) (currLoc he hf).fit (show u64At s0.mem.read (ph a+16) = a.curr from (by rw [b0];exact (he.extra hf).currEq))
  erw [loc0,read0] at d0
  have p0 := single ha h0 (i98 (profile a)) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[rd (ph a+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i98,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc0 ⊢ <;> exact loc0)
  have h1 : Ready e a s1 105 := h0.move pc0 l0 df0 m0 .rax (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s1.regs.get .rax = addr (a.curr) := by exact d0
  have b1 : s1.mem.read = m := by rw [m0];exact b0
  generalize st1 : step (i105 (profile a)) s1 = s2
  obtain ⟨pc1,l1,df1,m1,d1,r1⟩ := exec105 (profile a) h1.live st1.symm
  have loc1 : s1.regs.get .rdi + (match profile a with | .mainPhase => 2687304 | .mainAltair => 2687304 | .mainBellatrix => 2687304 | .mainElectra => 2687304 | .mainGloas => 2687304 | .miniPhase => 6984 | .miniAltair => 6984 | .miniBellatrix => 6984 | .miniElectra => 6984 | .miniGloas => 6984) = addr (ph a) := by
    rw [r0 .rdi (by decide),grdi];have disp : ((match profile a with | .mainPhase => 2687304 | .mainAltair => 2687304 | .mainBellatrix => 2687304 | .mainElectra => 2687304 | .mainGloas => 2687304 | .miniPhase => 6984 | .miniAltair => 6984 | .miniBellatrix => 6984 | .miniElectra => 6984 | .miniGloas => 6984) : Val) = addr (participation a.preset) := by unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
    rw [disp];exact plusAddr _ _ _ (by unfold ph;omega)
  have read1 := readWord (s:=s1) (prevLoc he).fit (show u64At s1.mem.read (ph a) = a.prev from (by rw [b1];exact he.prevEq))
  erw [loc1,read1] at d1
  have p1 := single ha h1 (i105 (profile a)) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st1.symm
    (xs:=[rd (ph a) 8]) (by simp [accessOf,dataAccesses,operandAccess,i105,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc1 ⊢ <;> exact loc1)
  have h2 : Ready e a s2 112 := h1.move pc1 l1 df1 m1 .rax (by simp [sysvCalleeSaved])
    r1 (by rw [r1 _ (by decide)];exact h1.slot)
  have x1 : s2.regs.get .rax = addr ((a.curr-a.prev)) := by rw [d1,x0];exact minusAddr (by have := bounds he;have := extraBounds he hf;omega)
  have b2 : s2.mem.read = m := by rw [m1];exact b1
  generalize st2 : step i112 s2 = s3
  obtain ⟨pc2,l2,df2,m2,fl2,r2⟩ := exec112 h2.live st2.symm
  have p2 := single ha h2 i112 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st2.symm
    (xs:=[]) rfl
  have h3 : Ready e a s3 115 := h2.store pc2 l2 df2 r2 (by unfold Frame;rw [m2];exact h2.frame) rfl
  have b3 : s3.mem.read = m := by rw [m2];exact b2
  obtain ⟨s4,h4,p3,m3,r3⟩ := branch115 ha h3 (failed a 4) (by
    simp only [Cc.eval,fl2,Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_lt];rw [r1 .r8 (by decide),r0 .r8 (by decide),gr8,x1,ltAddr he.countLt,ltAddr (by have := bounds he;have := extraBounds he hf;omega)];rfl)
  have b4 : s4.mem.read = m := by rw [m3];exact b3
  exact ⟨_,
    h4,
    (((p0.join p1).join p2).join p3),
    b4,
    by rw [r3,r2,r1 .rdi (by decide),r0 .rdi (by decide),grdi],
    by rw [r3,r2,r1 .rsi (by decide),r0 .rsi (by decide),grsi],
    by rw [r3,r2,r1 .rdx (by decide),r0 .rdx (by decide),grdx],
    by rw [r3,r2,r1 .rcx (by decide),r0 .rcx (by decide),grcx],
    by rw [r3,r2,r1 .r8 (by decide),r0 .r8 (by decide),gr8],
    by rw [r3,r2,r1 .r9 (by decide),r0 .r9 (by decide),gr9]⟩

end Lantern.Proofs.X86_64.AddValidatorToRegistry
