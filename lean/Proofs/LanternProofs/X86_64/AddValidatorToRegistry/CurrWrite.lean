import LanternProofs.AddValidatorToRegistry.Checks
import LanternProofs.X86_64.AddValidatorToRegistry.Scalar5
import LanternProofs.X86_64.AddValidatorToRegistry.Scalar6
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

def pathCurrWriteLog (e : Env) (a : Args) : Log := [
    entry e 200 (i200 (profile a)),
    entry e 207 i207,
    entry e 210 i210,
    entry e 213 i213,
    entry e 216 (i216 (profile a))]

def pathCurrWriteData (_e : Env) (a : Args) : List DataAccess := [
    rd (ph a+16) 8,
    wr (currentEnd a) 1,
    wr (ph a+24) 8]

theorem runCurrWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 200)
    (bank : Bank m a 2 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (gr9 : s.regs.get .r9 = addr (a.count+1))
    (grax : s.regs.get .rax = addr (0)) :
    ∃ t, Ready e a t 223 ∧
      Segment e s t (pathCurrWriteLog e a) (pathCurrWriteData e a) ∧
      Bank m a 4 t.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.key) ∧
      t.regs.get .rdx = addr (a.credentials) ∧
      t.regs.get .rcx = addr (a.amount) ∧
      t.regs.get .r8 = addr (a.count) ∧
      t.regs.get .r9 = addr (a.count+1) ∧
      t.regs.get .rax = addr (0) := by
  let s0 := s
  have h0 : Ready e a s0 200 := h
  have b0 : Bank m a 2 s0.mem.read := bank
  have hs := bank.ok
  have hf := bank.start (by decide)
  generalize st0 : step (i200 (profile a)) s0 = s1
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec200 (profile a) h0.live st0.symm
  have loc0 : s0.regs.get .rdi + (match profile a with | .mainPhase => 2687320 | .mainAltair => 2687320 | .mainBellatrix => 2687320 | .mainElectra => 2687320 | .mainGloas => 2687320 | .miniPhase => 7000 | .miniAltair => 7000 | .miniBellatrix => 7000 | .miniElectra => 7000 | .miniGloas => 7000) = addr (ph a+16) := by
    rw [grdi];have disp : ((match profile a with | .mainPhase => 2687320 | .mainAltair => 2687320 | .mainBellatrix => 2687320 | .mainElectra => 2687320 | .mainGloas => 2687320 | .miniPhase => 7000 | .miniAltair => 7000 | .miniBellatrix => 7000 | .miniElectra => 7000 | .miniGloas => 7000) : Val) = addr (participation a.preset+16) := by unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
    rw [disp];exact plusAddr _ _ _ (by unfold ph;omega)
  have read0 := readWord (s:=s0) (currLoc he hf).fit (show u64At s0.mem.read (ph a+16) = a.curr from (by exact (b0.headers he).2.2 hf |>.2.1))
  erw [loc0,read0] at d0
  have p0 := single ha h0 (i200 (profile a)) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[rd (ph a+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i200,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc0 ⊢ <;> exact loc0)
  have h1 : Ready e a s1 207 := h0.move pc0 l0 df0 m0 .r10 (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s1.regs.get .r10 = addr (a.curr) := by exact d0
  have b1 : Bank m a 2 s1.mem.read := by rw [m0];exact b0
  generalize st1 : step i207 s1 = s2
  obtain ⟨pc1,l1,df1,m1,d1,r1⟩ := exec207 h1.live st1.symm
  have p1 := single ha h1 i207 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st1.symm
    (xs:=[]) rfl
  have h2 : Ready e a s2 210 := h1.move pc1 l1 df1 m1 .r10 (by simp [sysvCalleeSaved])
    r1 (by rw [r1 _ (by decide)];exact h1.slot)
  have x1 : s2.regs.get .r10 = addr (a.curr+a.state) := by rw [d1,x0,r0 .rdi (by decide),grdi];exact plusAddr _ _ _ rfl
  have b2 : Bank m a 2 s2.mem.read := by rw [m1];exact b1
  generalize st2 : step i210 s2 = s3
  obtain ⟨pc2,l2,df2,m2,d2,r2⟩ := exec210 h2.live st2.symm
  have p2 := single ha h2 i210 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st2.symm
    (xs:=[]) rfl
  have h3 : Ready e a s3 213 := h2.move pc2 l2 df2 m2 .r10 (by simp [sysvCalleeSaved])
    r2 (by rw [r2 _ (by decide)];exact h2.slot)
  have x2 : s3.regs.get .r10 = addr (a.curr+a.state+a.count) := by rw [d2,x1,r1 .r8 (by decide),r0 .r8 (by decide),gr8];exact plusAddr _ _ _ rfl
  have b3 : Bank m a 2 s3.mem.read := by rw [m2];exact b2
  generalize st3 : step i213 s3 = s4
  obtain ⟨pc3,l3,df3,m3,r3⟩ := exec213 h3.live st3.symm
  have loc3 : s3.regs.get .r10 + 0 = addr (currentEnd a) := by
    rw [x2];erw [BitVec.add_zero];apply congrArg addr;unfold currentEnd;omega
  have p3 := single ha h3 i213 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st3.symm
    (xs:=[wr (currentEnd a) 1]) (by simp [accessOf,dataAccesses,operandAccess,i213,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc3 ⊢ <;> exact loc3)
  obtain ⟨fr3,w3⟩ := zeroByte (t:=s4) h3 (currentLoc he hs hf) (by rw [m3];erw [loc3,r2 .rax (by decide),r1 .rax (by decide),r0 .rax (by decide),grax];rfl)
  have h4 : Ready e a s4 216 := h3.store pc3 l3 df3 r3 fr3 rfl
  have b4 : Bank m a 3 s4.mem.read := b3.next he (by decide) w3
  generalize st4 : step (i216 (profile a)) s4 = s5
  obtain ⟨pc4,l4,df4,m4,r4⟩ := exec216 (profile a) h4.live st4.symm
  have loc4 : s4.regs.get .rdi + (match profile a with | .mainPhase => 2687328 | .mainAltair => 2687328 | .mainBellatrix => 2687328 | .mainElectra => 2687328 | .mainGloas => 2687328 | .miniPhase => 7008 | .miniAltair => 7008 | .miniBellatrix => 7008 | .miniElectra => 7008 | .miniGloas => 7008) = addr (ph a+24) := by
    rw [r3,r2 .rdi (by decide),r1 .rdi (by decide),r0 .rdi (by decide),grdi];have disp : ((match profile a with | .mainPhase => 2687328 | .mainAltair => 2687328 | .mainBellatrix => 2687328 | .mainElectra => 2687328 | .mainGloas => 2687328 | .miniPhase => 7008 | .miniAltair => 7008 | .miniBellatrix => 7008 | .miniElectra => 7008 | .miniGloas => 7008) : Val) = addr (participation a.preset+24) := by unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
    rw [disp];exact plusAddr _ _ _ (by unfold ph;omega)
  have p4 := single ha h4 (i216 (profile a)) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st4.symm
    (xs:=[wr (ph a+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i216,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc4 ⊢ <;> exact loc4)
  obtain ⟨fr4,data4,same4⟩ := publish (t:=s5) h4.frame (currCountLoc he hf).fit (currCountLoc he hf).wr (n:=a.count+1) (by have := bounds he;omega) (by rw [m4];erw [loc4,r3,r2 .r9 (by decide),r1 .r9 (by decide),r0 .r9 (by decide),gr9])
  have w4 : Wrote s4.mem.read s5.mem.read (ph a+24) 8 (a.count+1) := ⟨data4.2,same4⟩
  have h5 : Ready e a s5 223 := h4.store pc4 l4 df4 r4 fr4 rfl
  have b5 : Bank m a 4 s5.mem.read := b4.next he (by decide) w4
  exact ⟨_,
    h5,
    ((((p0.join p1).join p2).join p3).join p4),
    b5,
    by rw [r4,r3,r2 .rdi (by decide),r1 .rdi (by decide),r0 .rdi (by decide),grdi],
    by rw [r4,r3,r2 .rsi (by decide),r1 .rsi (by decide),r0 .rsi (by decide),grsi],
    by rw [r4,r3,r2 .rdx (by decide),r1 .rdx (by decide),r0 .rdx (by decide),grdx],
    by rw [r4,r3,r2 .rcx (by decide),r1 .rcx (by decide),r0 .rcx (by decide),grcx],
    by rw [r4,r3,r2 .r8 (by decide),r1 .r8 (by decide),r0 .r8 (by decide),gr8],
    by rw [r4,r3,r2 .r9 (by decide),r1 .r9 (by decide),r0 .r9 (by decide),gr9],
    by rw [r4,r3,r2 .rax (by decide),r1 .rax (by decide),r0 .rax (by decide),grax]⟩

end Lantern.Proofs.X86_64.AddValidatorToRegistry
