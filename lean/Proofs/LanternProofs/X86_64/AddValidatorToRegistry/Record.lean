import LanternProofs.AddValidatorToRegistry.Checks
import LanternProofs.X86_64.AddValidatorToRegistry.Scalar8
import LanternProofs.X86_64.AddValidatorToRegistry.Scalar9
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

def pathRecordLog (e : Env) (a : Args) : Log := [
    entry e 280 i280,
    entry e 284 (i284 (profile a)),
    entry e 291 i291,
    entry e 294 (i294 (profile a)),
    entry e 301 i301,
    entry e 304 i304,
    entry e 307 i307,
    entry e 310 i310]

def pathRecordData (_e : Env) (a : Args) : List DataAccess := [
    rd (vh a) 8,
    wr (vh a+8) 8]

theorem runRecord (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 280)
    (bank : Bank m a 8 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (gr9 : s.regs.get .r9 = addr (a.count+1)) :
    ∃ t, Ready e a t 313 ∧
      Segment e s t (pathRecordLog e a) (pathRecordData e a) ∧
      Bank m a 9 t.mem.read ∧
      t.regs.get .rdi = addr (a.key) ∧
      t.regs.get .rsi = addr (a.credentials) ∧
      t.regs.get .rdx = addr (a.amount) ∧
      t.regs.get .rcx = addr (vhEnd a) := by
  let s0 := s
  have h0 : Ready e a s0 280 := h
  have b0 : Bank m a 8 s0.mem.read := bank
  generalize st0 : step i280 s0 = s1
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec280 h0.live st0.symm
  have p0 := single ha h0 i280 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[]) rfl
  have h1 : Ready e a s1 284 := h0.move pc0 l0 df0 m0 .r8 (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s1.regs.get .r8 = addr (a.count*128) := by rw [d0,gr8];exact timesAddr _ 7
  have b1 : Bank m a 8 s1.mem.read := by rw [m0];exact b0
  generalize st1 : step (i284 (profile a)) s1 = s2
  obtain ⟨pc1,l1,df1,m1,d1,r1⟩ := exec284 (profile a) h1.live st1.symm
  have loc1 : s1.regs.get .rdi + (match profile a with | .mainPhase => 524584 | .mainAltair => 524584 | .mainBellatrix => 524584 | .mainElectra => 524584 | .mainGloas => 524584 | .miniPhase => 4392 | .miniAltair => 4392 | .miniBellatrix => 4392 | .miniElectra => 4392 | .miniGloas => 4392) = addr (vh a) := by
    rw [r0 .rdi (by decide),grdi];have disp : ((match profile a with | .mainPhase => 524584 | .mainAltair => 524584 | .mainBellatrix => 524584 | .mainElectra => 524584 | .mainGloas => 524584 | .miniPhase => 4392 | .miniAltair => 4392 | .miniBellatrix => 4392 | .miniElectra => 4392 | .miniGloas => 4392) : Val) = addr (validators a.preset) := by unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
    rw [disp];exact plusAddr _ _ _ (by unfold vh;omega)
  have read1 := readWord (s:=s1) (valLoc he).fit (show u64At s1.mem.read (vh a) = a.val from (by exact (b1.headers he).1))
  erw [loc1,read1] at d1
  have p1 := single ha h1 (i284 (profile a)) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st1.symm
    (xs:=[rd (vh a) 8]) (by simp [accessOf,dataAccesses,operandAccess,i284,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc1 ⊢ <;> exact loc1)
  have h2 : Ready e a s2 291 := h1.move pc1 l1 df1 m1 .r8 (by simp [sysvCalleeSaved])
    r1 (by rw [r1 _ (by decide)];exact h1.slot)
  have x1 : s2.regs.get .r8 = addr (a.count*128+a.val) := by rw [d1,x0];exact plusAddr _ _ _ rfl
  have b2 : Bank m a 8 s2.mem.read := by rw [m1];exact b1
  generalize st2 : step i291 s2 = s3
  obtain ⟨pc2,l2,df2,m2,d2,r2⟩ := exec291 h2.live st2.symm
  have p2 := single ha h2 i291 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st2.symm
    (xs:=[]) rfl
  have h3 : Ready e a s3 294 := h2.move pc2 l2 df2 m2 .r8 (by simp [sysvCalleeSaved])
    r2 (by rw [r2 _ (by decide)];exact h2.slot)
  have x2 : s3.regs.get .r8 = addr (a.count*128+a.val+a.state) := by rw [d2,x1,r1 .rdi (by decide),r0 .rdi (by decide),grdi];exact plusAddr _ _ _ rfl
  have b3 : Bank m a 8 s3.mem.read := by rw [m2];exact b2
  generalize st3 : step (i294 (profile a)) s3 = s4
  obtain ⟨pc3,l3,df3,m3,r3⟩ := exec294 (profile a) h3.live st3.symm
  have loc3 : s3.regs.get .rdi + (match profile a with | .mainPhase => 524592 | .mainAltair => 524592 | .mainBellatrix => 524592 | .mainElectra => 524592 | .mainGloas => 524592 | .miniPhase => 4400 | .miniAltair => 4400 | .miniBellatrix => 4400 | .miniElectra => 4400 | .miniGloas => 4400) = addr (vh a+8) := by
    rw [r2 .rdi (by decide),r1 .rdi (by decide),r0 .rdi (by decide),grdi];have disp : ((match profile a with | .mainPhase => 524592 | .mainAltair => 524592 | .mainBellatrix => 524592 | .mainElectra => 524592 | .mainGloas => 524592 | .miniPhase => 4400 | .miniAltair => 4400 | .miniBellatrix => 4400 | .miniElectra => 4400 | .miniGloas => 4400) : Val) = addr (validators a.preset+8) := by unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
    rw [disp];exact plusAddr _ _ _ (by unfold vh;omega)
  have p3 := single ha h3 (i294 (profile a)) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st3.symm
    (xs:=[wr (vh a+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i294,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes] at loc3 ⊢ <;> exact loc3)
  obtain ⟨fr3,data3,same3⟩ := publish (t:=s4) h3.frame (countLoc he).fit (countLoc he).wr (n:=a.count+1) (by have := bounds he;omega) (by rw [m3];erw [loc3,r2 .r9 (by decide),r1 .r9 (by decide),r0 .r9 (by decide),gr9])
  have w3 : Wrote s3.mem.read s4.mem.read (vh a+8) 8 (a.count+1) := ⟨data3.2,same3⟩
  have h4 : Ready e a s4 301 := h3.store pc3 l3 df3 r3 fr3 rfl
  have b4 : Bank m a 9 s4.mem.read := b3.next he (by decide) w3
  generalize st4 : step i301 s4 = s5
  obtain ⟨pc4,l4,df4,m4,d4,r4⟩ := exec301 h4.live st4.symm
  have p4 := single ha h4 i301 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st4.symm
    (xs:=[]) rfl
  have h5 : Ready e a s5 304 := h4.move pc4 l4 df4 m4 .rdi (by simp [sysvCalleeSaved])
    r4 (by rw [r4 _ (by decide)];exact h4.slot)
  have x4 : s5.regs.get .rdi = addr (a.key) := by rw [d4,r3,r2 .rsi (by decide),r1 .rsi (by decide),r0 .rsi (by decide),grsi]
  have b5 : Bank m a 9 s5.mem.read := by rw [m4];exact b4
  generalize st5 : step i304 s5 = s6
  obtain ⟨pc5,l5,df5,m5,d5,r5⟩ := exec304 h5.live st5.symm
  have p5 := single ha h5 i304 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st5.symm
    (xs:=[]) rfl
  have h6 : Ready e a s6 307 := h5.move pc5 l5 df5 m5 .rsi (by simp [sysvCalleeSaved])
    r5 (by rw [r5 _ (by decide)];exact h5.slot)
  have x5 : s6.regs.get .rsi = addr (a.credentials) := by rw [d5,r4 .rdx (by decide),r3,r2 .rdx (by decide),r1 .rdx (by decide),r0 .rdx (by decide),grdx]
  have b6 : Bank m a 9 s6.mem.read := by rw [m5];exact b5
  generalize st6 : step i307 s6 = s7
  obtain ⟨pc6,l6,df6,m6,d6,r6⟩ := exec307 h6.live st6.symm
  have p6 := single ha h6 i307 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st6.symm
    (xs:=[]) rfl
  have h7 : Ready e a s7 310 := h6.move pc6 l6 df6 m6 .rdx (by simp [sysvCalleeSaved])
    r6 (by rw [r6 _ (by decide)];exact h6.slot)
  have x6 : s7.regs.get .rdx = addr (a.amount) := by rw [d6,r5 .rcx (by decide),r4 .rcx (by decide),r3,r2 .rcx (by decide),r1 .rcx (by decide),r0 .rcx (by decide),grcx]
  have b7 : Bank m a 9 s7.mem.read := by rw [m6];exact b6
  generalize st7 : step i310 s7 = s8
  obtain ⟨pc7,l7,df7,m7,d7,r7⟩ := exec310 h7.live st7.symm
  have p7 := single ha h7 i310 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st7.symm
    (xs:=[]) rfl
  have h8 : Ready e a s8 313 := h7.move pc7 l7 df7 m7 .rcx (by simp [sysvCalleeSaved])
    r7 (by rw [r7 _ (by decide)];exact h7.slot)
  have x7 : s8.regs.get .rcx = addr (a.count*128+a.val+a.state) := by rw [d7,r6 .r8 (by decide),r5 .r8 (by decide),r4 .r8 (by decide),r3,x2]
  have b8 : Bank m a 9 s8.mem.read := by rw [m7];exact b7
  exact ⟨_,
    h8,
    (((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7),
    b8,
    by rw [r7 .rdi (by decide),r6 .rdi (by decide),r5 .rdi (by decide),x4],
    by rw [r7 .rsi (by decide),r6 .rsi (by decide),x5],
    by rw [r7 .rdx (by decide),x6],
    by rw [x7];apply congrArg addr;unfold vhEnd;omega⟩

end Lantern.Proofs.X86_64.AddValidatorToRegistry
