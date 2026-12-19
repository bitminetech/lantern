import LanternProofs.AddValidatorToRegistry.Checks
import LanternProofs.X86_64.AddValidatorToRegistry.Scalar3
import LanternProofs.X86_64.AddValidatorToRegistry.Scalar4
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

def pathScoresLog (e : Env) (a : Args) : Log := [
    entry e 144 (i144 (profile a)),
    entry e 149 i149,
    entry e 152 i152,
    entry e 155 (i155 (profile a)),
    entry e 162 i162,
    entry e 166 i166,
    entry e 169 i169]

def pathScoresData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.state+boundary a.preset a.fork) 8,
    rd (ph a+160) 8]

theorem runScores (ha : admitted e m a) (he : Entry m a)
    (hf : flags a)
    (h : Ready e a s 144)
    (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (gr9 : s.regs.get .r9 = addr (a.count+1)) :
    ∃ t, Ready e a t (if failed a 6 then 471 else 175) ∧
      Segment e s t (pathScoresLog e a) (pathScoresData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.key) ∧
      t.regs.get .rdx = addr (a.credentials) ∧
      t.regs.get .rcx = addr (a.amount) ∧
      t.regs.get .r8 = addr (a.count) ∧
      t.regs.get .r9 = addr (a.count+1) := by
  let s0 := s
  have h0 : Ready e a s0 144 := h
  have b0 : s0.mem.read = m := orig
  generalize st0 : step (i144 (profile a)) s0 = s1
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec144 (profile a) h0.live st0.symm
  have p0 := single ha h0 (i144 (profile a)) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[]) rfl
  have h1 : Ready e a s1 149 := h0.move pc0 l0 df0 m0 .rax (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s1.regs.get .rax = addr (boundary a.preset a.fork) := by rw [d0];unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
  have b1 : s1.mem.read = m := by rw [m0];exact b0
  generalize st1 : step i149 s1 = s2
  obtain ⟨pc1,l1,df1,m1,d1,r1⟩ := exec149 h1.live st1.symm
  have p1 := single ha h1 i149 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st1.symm
    (xs:=[]) rfl
  have h2 : Ready e a s2 152 := h1.move pc1 l1 df1 m1 .rax (by simp [sysvCalleeSaved])
    r1 (by rw [r1 _ (by decide)];exact h1.slot)
  have x1 : s2.regs.get .rax = addr (boundary a.preset a.fork+a.state) := by rw [d1,x0,r0 .rdi (by decide),grdi];exact plusAddr _ _ _ rfl
  have b2 : s2.mem.read = m := by rw [m1];exact b1
  generalize st2 : step i152 s2 = s3
  obtain ⟨pc2,l2,df2,m2,d2,r2⟩ := exec152 h2.live st2.symm
  have loc2 : s2.regs.get .rax + 0 = addr (a.state+boundary a.preset a.fork) := by
    rw [x1];erw [BitVec.add_zero];apply congrArg addr;omega
  have read2 := readWord (s:=s2) (stopLoc he hf).fit (show u64At s2.mem.read (a.state+boundary a.preset a.fork) = a.stop from (by rw [b2];exact (he.extra hf).stopEq))
  erw [loc2,read2] at d2
  have p2 := single ha h2 i152 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st2.symm
    (xs:=[rd (a.state+boundary a.preset a.fork) 8]) (by simp [accessOf,dataAccesses,operandAccess,i152,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc2 ⊢ <;> exact loc2)
  have h3 : Ready e a s3 155 := h2.move pc2 l2 df2 m2 .rax (by simp [sysvCalleeSaved])
    r2 (by rw [r2 _ (by decide)];exact h2.slot)
  have x2 : s3.regs.get .rax = addr (a.stop) := by exact d2
  have b3 : s3.mem.read = m := by rw [m2];exact b2
  generalize st3 : step (i155 (profile a)) s3 = s4
  obtain ⟨pc3,l3,df3,m3,d3,r3⟩ := exec155 (profile a) h3.live st3.symm
  have loc3 : s3.regs.get .rdi + (match profile a with | .mainPhase => 2687464 | .mainAltair => 2687464 | .mainBellatrix => 2687464 | .mainElectra => 2687464 | .mainGloas => 2687464 | .miniPhase => 7144 | .miniAltair => 7144 | .miniBellatrix => 7144 | .miniElectra => 7144 | .miniGloas => 7144) = addr (ph a+160) := by
    rw [r2 .rdi (by decide),r1 .rdi (by decide),r0 .rdi (by decide),grdi];have disp : ((match profile a with | .mainPhase => 2687464 | .mainAltair => 2687464 | .mainBellatrix => 2687464 | .mainElectra => 2687464 | .mainGloas => 2687464 | .miniPhase => 7144 | .miniAltair => 7144 | .miniBellatrix => 7144 | .miniElectra => 7144 | .miniGloas => 7144) : Val) = addr (participation a.preset+160) := by unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
    rw [disp];exact plusAddr _ _ _ (by unfold ph;omega)
  have read3 := readWord (s:=s3) (scoreLoc he hf).fit (show u64At s3.mem.read (ph a+160) = a.scores from (by rw [b3];exact (he.extra hf).scoresEq))
  erw [loc3,read3] at d3
  have p3 := single ha h3 (i155 (profile a)) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st3.symm
    (xs:=[rd (ph a+160) 8]) (by simp [accessOf,dataAccesses,operandAccess,i155,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc3 ⊢ <;> exact loc3)
  have h4 : Ready e a s4 162 := h3.move pc3 l3 df3 m3 .rax (by simp [sysvCalleeSaved])
    r3 (by rw [r3 _ (by decide)];exact h3.slot)
  have x3 : s4.regs.get .rax = addr ((a.stop-a.scores)) := by rw [d3,x2];exact minusAddr (by have := bounds he;have := extraBounds he hf;omega)
  have b4 : s4.mem.read = m := by rw [m3];exact b3
  generalize st4 : step i162 s4 = s5
  obtain ⟨pc4,l4,df4,m4,d4,r4⟩ := exec162 h4.live st4.symm
  have p4 := single ha h4 i162 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st4.symm
    (xs:=[]) rfl
  have h5 : Ready e a s5 166 := h4.move pc4 l4 df4 m4 .rax (by simp [sysvCalleeSaved])
    r4 (by rw [r4 _ (by decide)];exact h4.slot)
  have x4 : s5.regs.get .rax = addr ((a.stop-a.scores)/8) := by rw [d4,x3];exact divAddr 3 (by have := bounds he;have := extraBounds he hf;omega)
  have b5 : s5.mem.read = m := by rw [m4];exact b4
  generalize st5 : step i166 s5 = s6
  obtain ⟨pc5,l5,df5,m5,fl5,r5⟩ := exec166 h5.live st5.symm
  have p5 := single ha h5 i166 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st5.symm
    (xs:=[]) rfl
  have h6 : Ready e a s6 169 := h5.store pc5 l5 df5 r5 (by unfold Frame;rw [m5];exact h5.frame) rfl
  have b6 : s6.mem.read = m := by rw [m5];exact b5
  obtain ⟨s7,h7,p6,m6,r6⟩ := branch169 ha h6 (failed a 6) (by
    simp only [Cc.eval,fl5,Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_lt];rw [r4 .r8 (by decide),r3 .r8 (by decide),r2 .r8 (by decide),r1 .r8 (by decide),r0 .r8 (by decide),gr8,x4,ltAddr he.countLt,ltAddr (by have := bounds he;have := extraBounds he hf;omega)];rfl)
  have b7 : s7.mem.read = m := by rw [m6];exact b6
  exact ⟨_,
    h7,
    ((((((p0.join p1).join p2).join p3).join p4).join p5).join p6),
    b7,
    by rw [r6,r5,r4 .rdi (by decide),r3 .rdi (by decide),r2 .rdi (by decide),r1 .rdi (by decide),r0 .rdi (by decide),grdi],
    by rw [r6,r5,r4 .rsi (by decide),r3 .rsi (by decide),r2 .rsi (by decide),r1 .rsi (by decide),r0 .rsi (by decide),grsi],
    by rw [r6,r5,r4 .rdx (by decide),r3 .rdx (by decide),r2 .rdx (by decide),r1 .rdx (by decide),r0 .rdx (by decide),grdx],
    by rw [r6,r5,r4 .rcx (by decide),r3 .rcx (by decide),r2 .rcx (by decide),r1 .rcx (by decide),r0 .rcx (by decide),grcx],
    by rw [r6,r5,r4 .r8 (by decide),r3 .r8 (by decide),r2 .r8 (by decide),r1 .r8 (by decide),r0 .r8 (by decide),gr8],
    by rw [r6,r5,r4 .r9 (by decide),r3 .r9 (by decide),r2 .r9 (by decide),r1 .r9 (by decide),r0 .r9 (by decide),gr9]⟩

end Lantern.Proofs.X86_64.AddValidatorToRegistry
