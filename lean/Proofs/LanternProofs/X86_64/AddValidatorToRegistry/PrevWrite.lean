import LanternProofs.AddValidatorToRegistry.Checks
import LanternProofs.X86_64.AddValidatorToRegistry.Scalar4
import LanternProofs.X86_64.AddValidatorToRegistry.Scalar5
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

def pathPrevWriteLog (e : Env) (a : Args) : Log := [
    entry e 175 i175,
    entry e 177 (i177 (profile a)),
    entry e 184 i184,
    entry e 187 i187,
    entry e 190 i190,
    entry e 193 (i193 (profile a))]

def pathPrevWriteData (_e : Env) (a : Args) : List DataAccess := [
    rd (ph a) 8,
    wr (previousEnd a) 1,
    wr (ph a+8) 8]

theorem runPrevWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 175)
    (bank : Bank m a 0 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (gr9 : s.regs.get .r9 = addr (a.count+1)) :
    ∃ t, Ready e a t 200 ∧
      Segment e s t (pathPrevWriteLog e a) (pathPrevWriteData e a) ∧
      Bank m a 2 t.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.key) ∧
      t.regs.get .rdx = addr (a.credentials) ∧
      t.regs.get .rcx = addr (a.amount) ∧
      t.regs.get .r8 = addr (a.count) ∧
      t.regs.get .r9 = addr (a.count+1) ∧
      t.regs.get .rax = addr (0) := by
  let s0 := s
  have h0 : Ready e a s0 175 := h
  have b0 : Bank m a 0 s0.mem.read := bank
  have hs := bank.ok
  have hf := bank.start (by decide)
  generalize st0 : step i175 s0 = s1
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec175 h0.live st0.symm
  have p0 := single ha h0 i175 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[]) rfl
  have h1 : Ready e a s1 177 := h0.move pc0 l0 df0 m0 .rax (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s1.regs.get .rax = addr (0) := by rw [d0];rfl
  have b1 : Bank m a 0 s1.mem.read := by rw [m0];exact b0
  generalize st1 : step (i177 (profile a)) s1 = s2
  obtain ⟨pc1,l1,df1,m1,d1,r1⟩ := exec177 (profile a) h1.live st1.symm
  have loc1 : s1.regs.get .rdi + (match profile a with | .mainPhase => 2687304 | .mainAltair => 2687304 | .mainBellatrix => 2687304 | .mainElectra => 2687304 | .mainGloas => 2687304 | .miniPhase => 6984 | .miniAltair => 6984 | .miniBellatrix => 6984 | .miniElectra => 6984 | .miniGloas => 6984) = addr (ph a) := by
    rw [r0 .rdi (by decide),grdi];have disp : ((match profile a with | .mainPhase => 2687304 | .mainAltair => 2687304 | .mainBellatrix => 2687304 | .mainElectra => 2687304 | .mainGloas => 2687304 | .miniPhase => 6984 | .miniAltair => 6984 | .miniBellatrix => 6984 | .miniElectra => 6984 | .miniGloas => 6984) : Val) = addr (participation a.preset) := by unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
    rw [disp];exact plusAddr _ _ _ (by unfold ph;omega)
  have read1 := readWord (s:=s1) (prevLoc he).fit (show u64At s1.mem.read (ph a) = a.prev from (by exact (b1.headers he).2.2 hf |>.1))
  erw [loc1,read1] at d1
  have p1 := single ha h1 (i177 (profile a)) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st1.symm
    (xs:=[rd (ph a) 8]) (by simp [accessOf,dataAccesses,operandAccess,i177,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc1 ⊢ <;> exact loc1)
  have h2 : Ready e a s2 184 := h1.move pc1 l1 df1 m1 .r10 (by simp [sysvCalleeSaved])
    r1 (by rw [r1 _ (by decide)];exact h1.slot)
  have x1 : s2.regs.get .r10 = addr (a.prev) := by exact d1
  have b2 : Bank m a 0 s2.mem.read := by rw [m1];exact b1
  generalize st2 : step i184 s2 = s3
  obtain ⟨pc2,l2,df2,m2,d2,r2⟩ := exec184 h2.live st2.symm
  have p2 := single ha h2 i184 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st2.symm
    (xs:=[]) rfl
  have h3 : Ready e a s3 187 := h2.move pc2 l2 df2 m2 .r10 (by simp [sysvCalleeSaved])
    r2 (by rw [r2 _ (by decide)];exact h2.slot)
  have x2 : s3.regs.get .r10 = addr (a.prev+a.state) := by rw [d2,x1,r1 .rdi (by decide),r0 .rdi (by decide),grdi];exact plusAddr _ _ _ rfl
  have b3 : Bank m a 0 s3.mem.read := by rw [m2];exact b2
  generalize st3 : step i187 s3 = s4
  obtain ⟨pc3,l3,df3,m3,d3,r3⟩ := exec187 h3.live st3.symm
  have p3 := single ha h3 i187 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st3.symm
    (xs:=[]) rfl
  have h4 : Ready e a s4 190 := h3.move pc3 l3 df3 m3 .r10 (by simp [sysvCalleeSaved])
    r3 (by rw [r3 _ (by decide)];exact h3.slot)
  have x3 : s4.regs.get .r10 = addr (a.prev+a.state+a.count) := by rw [d3,x2,r2 .r8 (by decide),r1 .r8 (by decide),r0 .r8 (by decide),gr8];exact plusAddr _ _ _ rfl
  have b4 : Bank m a 0 s4.mem.read := by rw [m3];exact b3
  generalize st4 : step i190 s4 = s5
  obtain ⟨pc4,l4,df4,m4,r4⟩ := exec190 h4.live st4.symm
  have loc4 : s4.regs.get .r10 + 0 = addr (previousEnd a) := by
    rw [x3];erw [BitVec.add_zero];apply congrArg addr;unfold previousEnd;omega
  have p4 := single ha h4 i190 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st4.symm
    (xs:=[wr (previousEnd a) 1]) (by simp [accessOf,dataAccesses,operandAccess,i190,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc4 ⊢ <;> exact loc4)
  obtain ⟨fr4,w4⟩ := zeroByte (t:=s5) h4 (previousLoc he hs hf) (by rw [m4];erw [loc4,r3 .rax (by decide),r2 .rax (by decide),r1 .rax (by decide),x0];rfl)
  have h5 : Ready e a s5 193 := h4.store pc4 l4 df4 r4 fr4 rfl
  have b5 : Bank m a 1 s5.mem.read := b4.next he (by decide) w4
  generalize st5 : step (i193 (profile a)) s5 = s6
  obtain ⟨pc5,l5,df5,m5,r5⟩ := exec193 (profile a) h5.live st5.symm
  have loc5 : s5.regs.get .rdi + (match profile a with | .mainPhase => 2687312 | .mainAltair => 2687312 | .mainBellatrix => 2687312 | .mainElectra => 2687312 | .mainGloas => 2687312 | .miniPhase => 6992 | .miniAltair => 6992 | .miniBellatrix => 6992 | .miniElectra => 6992 | .miniGloas => 6992) = addr (ph a+8) := by
    rw [r4,r3 .rdi (by decide),r2 .rdi (by decide),r1 .rdi (by decide),r0 .rdi (by decide),grdi];have disp : ((match profile a with | .mainPhase => 2687312 | .mainAltair => 2687312 | .mainBellatrix => 2687312 | .mainElectra => 2687312 | .mainGloas => 2687312 | .miniPhase => 6992 | .miniAltair => 6992 | .miniBellatrix => 6992 | .miniElectra => 6992 | .miniGloas => 6992) : Val) = addr (participation a.preset+8) := by unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
    rw [disp];exact plusAddr _ _ _ (by unfold ph;omega)
  have p5 := single ha h5 (i193 (profile a)) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st5.symm
    (xs:=[wr (ph a+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i193,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc5 ⊢ <;> exact loc5)
  obtain ⟨fr5,data5,same5⟩ := publish (t:=s6) h5.frame (prevCountLoc he hf).fit (prevCountLoc he hf).wr (n:=a.count+1) (by have := bounds he;omega) (by rw [m5];erw [loc5,r4,r3 .r9 (by decide),r2 .r9 (by decide),r1 .r9 (by decide),r0 .r9 (by decide),gr9])
  have w5 : Wrote s5.mem.read s6.mem.read (ph a+8) 8 (a.count+1) := ⟨data5.2,same5⟩
  have h6 : Ready e a s6 200 := h5.store pc5 l5 df5 r5 fr5 rfl
  have b6 : Bank m a 2 s6.mem.read := b5.next he (by decide) w5
  exact ⟨_,
    h6,
    (((((p0.join p1).join p2).join p3).join p4).join p5),
    b6,
    by rw [r5,r4,r3 .rdi (by decide),r2 .rdi (by decide),r1 .rdi (by decide),r0 .rdi (by decide),grdi],
    by rw [r5,r4,r3 .rsi (by decide),r2 .rsi (by decide),r1 .rsi (by decide),r0 .rsi (by decide),grsi],
    by rw [r5,r4,r3 .rdx (by decide),r2 .rdx (by decide),r1 .rdx (by decide),r0 .rdx (by decide),grdx],
    by rw [r5,r4,r3 .rcx (by decide),r2 .rcx (by decide),r1 .rcx (by decide),r0 .rcx (by decide),grcx],
    by rw [r5,r4,r3 .r8 (by decide),r2 .r8 (by decide),r1 .r8 (by decide),r0 .r8 (by decide),gr8],
    by rw [r5,r4,r3 .r9 (by decide),r2 .r9 (by decide),r1 .r9 (by decide),r0 .r9 (by decide),gr9],
    by rw [r5,r4,r3 .rax (by decide),r2 .rax (by decide),r1 .rax (by decide),x0]⟩

end Lantern.Proofs.X86_64.AddValidatorToRegistry
