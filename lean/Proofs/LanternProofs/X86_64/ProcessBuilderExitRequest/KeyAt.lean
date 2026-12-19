import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.X86_64.ProcessBuilderExitRequest.Extra

namespace Lantern.Proofs.X86_64.ProcessBuilderExitRequest

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderExitRequest
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def keyatLog (e : Env) (_a : Args) (_idx : Nat) (_k : Nat) : Log := [
    entry e 32 i32,
    entry e 36 i36,
    entry e 41 i41]

def keyatData (_e : Env) (a : Args) (idx : Nat) (k : Nat) : List DataAccess := [
    rd (record a idx+k) 4,
    rd (a.request+20+k) 4]


theorem runKeyAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.keyAt idx k))
    (orig : s.mem.read = m)
    (h : Ready e a s 32)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.request))
    (grdx : s.regs.get .rdx = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.size - idx))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (k)) :
    ∃ t, Ready e a t (if key a idx k ≠ want a k then 55 else 43) ∧
      Segment e s t (keyatLog e a idx k) (keyatData e a idx k) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.request) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .rcx = addr (a.size - idx) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (k) := by
  let s32 := s
  have h32 : Ready e a s32 32 := h
  have b32 : s32.mem.read = s.mem.read := rfl
  obtain ⟨hi,hk,le⟩ := hp
  generalize st32 : step i32 s32 = s36
  obtain ⟨pc32,l32,df32,m32,d32,r32⟩ := exec32 h32.live st32.symm
  have loc32 : s32.regs.get .r9 + s32.regs.get .r11 = addr (record a idx+k) := by rw [gr9,gr11];rw [plusAddr _ _ _ rfl]
  erw [loc32] at d32
  have p32 := single ha h32 i32 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st32.symm
    (xs:=[rd (record a idx+k) 4]) (by simp [accessOf,dataAccesses,operandAccess,i32,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes];exact loc32)
  have h36 : Ready e a s36 36 := h32.move pc32 l32 df32 m32 .rax (by simp [sysvCalleeSaved])
    r32 (by rw [r32 _ (by decide)];exact h32.slot)
  have x32 : s36.regs.get .rax = addr (key a idx k) := by exact d32.trans (readPart (s:=s32) (keySpan he hi hk le).fit (show readLE s32.mem.read (record a idx+k) 4 = key a idx k from by rw [b32,orig];exact readKey (he.keys idx hi) le))
  have b36 : s36.mem.read = s.mem.read := by rw [m32]
  generalize st36 : step i36 s36 = s41
  obtain ⟨pc36,l36,df36,m36,zf36,r36⟩ := exec36 h36.live st36.symm
  have loc36 : s36.regs.get .rsi + s36.regs.get .r11 + 20 = addr (a.request+20+k) := by rw [r32 .rsi (by decide),grsi,r32 .r11 (by decide),gr11];rw [plusAddr _ _ _ rfl];exact plusAddr _ 20 _ (by omega)

  have p36 := single ha h36 i36 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st36.symm
    (xs:=[rd (a.request+20+k) 4]) (by simp [accessOf,dataAccesses,operandAccess,i36,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes];exact loc36)
  have load36 := load32 (s:=s36) (wantSpan he hk le).fit (show readLE s36.mem.read (a.request+20+k) 4 = want a k from by rw [b36,orig];exact readKey he.key le)
  have h41 : Ready e a s41 41 := h36.store pc36 l36 df36 r36 (by unfold Frame;rw [m36];exact h36.frame) rfl
  have b41 : s41.mem.read = s.mem.read := by rw [m36];exact b36
  obtain ⟨s43,h43,p41,m41,r41⟩ := branch41 ha h41 (key a idx k ≠ want a k) (by
      simp only [Cc.eval,zf36];erw [loc36,load36,x32];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact narrow32 (packLt _ _) (packLt _ _))
  have b43 : s43.mem.read = s.mem.read := by rw [m41];exact b41
  exact ⟨_,
    h43,
    ((p32.join p36).join p41),
    b43,
    (by rw [r41, r36, r32 .rdi (by decide), grdi]),
    (by rw [r41, r36, r32 .rsi (by decide), grsi]),
    (by rw [r41, r36, r32 .rdx (by decide), grdx]),
    (by rw [r41, r36, r32 .rcx (by decide), grcx]),
    (by rw [r41, r36, r32 .r8 (by decide), gr8]),
    (by rw [r41, r36, r32 .r9 (by decide), gr9]),
    (by rw [r41, r36, r32 .r10 (by decide), gr10]),
    (by rw [r41, r36, r32 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
