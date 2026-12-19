import LanternProofs.AddValidatorToRegistry.Checks
import LanternProofs.X86_64.AddValidatorToRegistry.Scalar7
import LanternProofs.X86_64.AddValidatorToRegistry.Scalar8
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

def pathBalanceWriteLog (e : Env) (a : Args) : Log := [
    entry e 250 i250,
    entry e 253 i253,
    entry e 257 (i257 (profile a)),
    entry e 264 i264,
    entry e 267 i267,
    entry e 270 i270,
    entry e 273 (i273 (profile a))]

def pathBalanceWriteData (_e : Env) (a : Args) : List DataAccess := [
    rd (vh a+16) 8,
    rd (a.amount) 8,
    wr (bhEnd a) 8,
    wr (vh a+24) 8]

theorem runBalanceWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 250)
    (bank : Bank m a 6 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (gr9 : s.regs.get .r9 = addr (a.count+1)) :
    ∃ t, Ready e a t 280 ∧
      Segment e s t (pathBalanceWriteLog e a) (pathBalanceWriteData e a) ∧
      Bank m a 8 t.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.key) ∧
      t.regs.get .rdx = addr (a.credentials) ∧
      t.regs.get .rcx = addr (a.amount) ∧
      t.regs.get .r8 = addr (a.count) ∧
      t.regs.get .r9 = addr (a.count+1) := by
  let s0 := s
  have h0 : Ready e a s0 250 := h
  have b0 : Bank m a 6 s0.mem.read := bank
  have hs := bank.ok
  generalize st0 : step i250 s0 = s1
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec250 h0.live st0.symm
  have p0 := single ha h0 i250 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[]) rfl
  have h1 : Ready e a s1 253 := h0.move pc0 l0 df0 m0 .r10 (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s1.regs.get .r10 = addr (a.count) := by rw [d0,gr8]
  have b1 : Bank m a 6 s1.mem.read := by rw [m0];exact b0
  generalize st1 : step i253 s1 = s2
  obtain ⟨pc1,l1,df1,m1,d1,r1⟩ := exec253 h1.live st1.symm
  have p1 := single ha h1 i253 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st1.symm
    (xs:=[]) rfl
  have h2 : Ready e a s2 257 := h1.move pc1 l1 df1 m1 .r10 (by simp [sysvCalleeSaved])
    r1 (by rw [r1 _ (by decide)];exact h1.slot)
  have x1 : s2.regs.get .r10 = addr (a.count*8) := by rw [d1,x0];exact timesAddr _ 3
  have b2 : Bank m a 6 s2.mem.read := by rw [m1];exact b1
  generalize st2 : step (i257 (profile a)) s2 = s3
  obtain ⟨pc2,l2,df2,m2,d2,r2⟩ := exec257 (profile a) h2.live st2.symm
  have loc2 : s2.regs.get .rdi + (match profile a with | .mainPhase => 524600 | .mainAltair => 524600 | .mainBellatrix => 524600 | .mainElectra => 524600 | .mainGloas => 524600 | .miniPhase => 4408 | .miniAltair => 4408 | .miniBellatrix => 4408 | .miniElectra => 4408 | .miniGloas => 4408) = addr (vh a+16) := by
    rw [r1 .rdi (by decide),r0 .rdi (by decide),grdi];have disp : ((match profile a with | .mainPhase => 524600 | .mainAltair => 524600 | .mainBellatrix => 524600 | .mainElectra => 524600 | .mainGloas => 524600 | .miniPhase => 4408 | .miniAltair => 4408 | .miniBellatrix => 4408 | .miniElectra => 4408 | .miniGloas => 4408) : Val) = addr (validators a.preset+16) := by unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
    rw [disp];exact plusAddr _ _ _ (by unfold vh;omega)
  have read2 := readWord (s:=s2) (balLoc he).fit (show u64At s2.mem.read (vh a+16) = a.bal from (by exact (b2.headers he).2.1))
  erw [loc2,read2] at d2
  have p2 := single ha h2 (i257 (profile a)) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st2.symm
    (xs:=[rd (vh a+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i257,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc2 ⊢ <;> exact loc2)
  have h3 : Ready e a s3 264 := h2.move pc2 l2 df2 m2 .r10 (by simp [sysvCalleeSaved])
    r2 (by rw [r2 _ (by decide)];exact h2.slot)
  have x2 : s3.regs.get .r10 = addr (a.count*8+a.bal) := by rw [d2,x1];exact plusAddr _ _ _ rfl
  have b3 : Bank m a 6 s3.mem.read := by rw [m2];exact b2
  generalize st3 : step i264 s3 = s4
  obtain ⟨pc3,l3,df3,m3,d3,r3⟩ := exec264 h3.live st3.symm
  have p3 := single ha h3 i264 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st3.symm
    (xs:=[]) rfl
  have h4 : Ready e a s4 267 := h3.move pc3 l3 df3 m3 .r10 (by simp [sysvCalleeSaved])
    r3 (by rw [r3 _ (by decide)];exact h3.slot)
  have x3 : s4.regs.get .r10 = addr (a.count*8+a.bal+a.state) := by rw [d3,x2,r2 .rdi (by decide),r1 .rdi (by decide),r0 .rdi (by decide),grdi];exact plusAddr _ _ _ rfl
  have b4 : Bank m a 6 s4.mem.read := by rw [m3];exact b3
  generalize st4 : step i267 s4 = s5
  obtain ⟨pc4,l4,df4,m4,d4,r4⟩ := exec267 h4.live st4.symm
  have loc4 : s4.regs.get .rcx + 0 = addr (a.amount) := by
    rw [r3 .rcx (by decide),r2 .rcx (by decide),r1 .rcx (by decide),r0 .rcx (by decide),grcx];erw [BitVec.add_zero]
  have read4 := readWord (s:=s4) he.amountFit (show u64At s4.mem.read (a.amount) = u64At m a.amount from (by exact b4.amount he))
  erw [loc4,read4] at d4
  have p4 := single ha h4 i267 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st4.symm
    (xs:=[rd (a.amount) 8]) (by simp [accessOf,dataAccesses,operandAccess,i267,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc4 ⊢ <;> exact loc4)
  have h5 : Ready e a s5 270 := h4.move pc4 l4 df4 m4 .rax (by simp [sysvCalleeSaved])
    r4 (by rw [r4 _ (by decide)];exact h4.slot)
  have x4 : s5.regs.get .rax = addr (u64At m a.amount) := by exact d4
  have b5 : Bank m a 6 s5.mem.read := by rw [m4];exact b4
  generalize st5 : step i270 s5 = s6
  obtain ⟨pc5,l5,df5,m5,r5⟩ := exec270 h5.live st5.symm
  have loc5 : s5.regs.get .r10 + 0 = addr (bhEnd a) := by
    rw [r4 .r10 (by decide),x3];erw [BitVec.add_zero];apply congrArg addr;unfold bhEnd;omega
  have p5 := single ha h5 i270 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st5.symm
    (xs:=[wr (bhEnd a) 8]) (by simp [accessOf,dataAccesses,operandAccess,i270,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc5 ⊢ <;> exact loc5)
  obtain ⟨fr5,data5,same5⟩ := publish (t:=s6) h5.frame (balanceLoc he hs).fit (balanceLoc he hs).wr (n:=u64At m a.amount) (ComputeForkVersion.u64At_lt _ _) (by rw [m5];erw [loc5,x4])
  have w5 : Wrote s5.mem.read s6.mem.read (bhEnd a) 8 (u64At m a.amount) := ⟨data5.2,same5⟩
  have h6 : Ready e a s6 273 := h5.store pc5 l5 df5 r5 fr5 rfl
  have b6 : Bank m a 7 s6.mem.read := b5.next he (by decide) w5
  generalize st6 : step (i273 (profile a)) s6 = s7
  obtain ⟨pc6,l6,df6,m6,r6⟩ := exec273 (profile a) h6.live st6.symm
  have loc6 : s6.regs.get .rdi + (match profile a with | .mainPhase => 524608 | .mainAltair => 524608 | .mainBellatrix => 524608 | .mainElectra => 524608 | .mainGloas => 524608 | .miniPhase => 4416 | .miniAltair => 4416 | .miniBellatrix => 4416 | .miniElectra => 4416 | .miniGloas => 4416) = addr (vh a+24) := by
    rw [r5,r4 .rdi (by decide),r3 .rdi (by decide),r2 .rdi (by decide),r1 .rdi (by decide),r0 .rdi (by decide),grdi];have disp : ((match profile a with | .mainPhase => 524608 | .mainAltair => 524608 | .mainBellatrix => 524608 | .mainElectra => 524608 | .mainGloas => 524608 | .miniPhase => 4416 | .miniAltair => 4416 | .miniBellatrix => 4416 | .miniElectra => 4416 | .miniGloas => 4416) : Val) = addr (validators a.preset+24) := by unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
    rw [disp];exact plusAddr _ _ _ (by unfold vh;omega)
  have p6 := single ha h6 (i273 (profile a)) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st6.symm
    (xs:=[wr (vh a+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i273,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc6 ⊢ <;> exact loc6)
  obtain ⟨fr6,data6,same6⟩ := publish (t:=s7) h6.frame (balCountLoc he).fit (balCountLoc he).wr (n:=a.count+1) (by have := bounds he;omega) (by rw [m6];erw [loc6,r5,r4 .r9 (by decide),r3 .r9 (by decide),r2 .r9 (by decide),r1 .r9 (by decide),r0 .r9 (by decide),gr9])
  have w6 : Wrote s6.mem.read s7.mem.read (vh a+24) 8 (a.count+1) := ⟨data6.2,same6⟩
  have h7 : Ready e a s7 280 := h6.store pc6 l6 df6 r6 fr6 rfl
  have b7 : Bank m a 8 s7.mem.read := b6.next he (by decide) w6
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
