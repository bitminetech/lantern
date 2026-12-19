import LanternProofs.GetBuilderWithdrawals
import LanternProofs.X86_64.GetBuilderWithdrawals.Branches

namespace Lantern.Proofs.X86_64.GetBuilderWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuilderWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

def checkLog (e : Env) (_a : Args) : Log := [
    entry e 38 i38,
    entry e 41 i41,
    entry e 48 i48,
    entry e 51 i51,
    entry e 54 i54]

def checkData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.number) 8]


theorem runCheck (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 38) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.number))
    (grcx : s.regs.get .rcx = addr (a.out))
    (grdx : s.regs.get .rdx = addr (count a)) :
    ∃ t, Ready e a t (if room a < count a then 191 else 60) ∧
      Segment e s t (checkLog e a) (checkData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.first) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rdx = addr (count a) := by
  let s38 := s
  have h38 : Ready e a s38 38 := h
  have b38 : s38.mem.read = m := orig
  generalize st38 : step i38 s38 = s41
  obtain ⟨pc38,l38,df38,m38,d38,r38⟩ := exec38 h38.live st38.symm
  have loc38 : s38.regs.get .rsi = addr (a.number) := by rw [grsi]
  rw [loc38] at d38
  have p38 := single ha h38 i38 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st38.symm
    (xs:=[rd (a.number) 8]) (by simp [accessOf,dataAccesses,operandAccess,i38,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc38)
  have h41 : Ready e a s41 41 := h38.move pc38 l38 df38 m38 .rsi (by simp [sysvCalleeSaved])
    r38 (by rw [r38 _ (by decide)];exact h38.slot)
  have x38 : s41.regs.get .rsi = addr (a.first) := by exact d38.trans (readWord (s:=s38) (indexSpan he).fit (show u64At s38.mem.read (a.number) = a.first from by rw [b38];exact he.index))
  have b41 : s41.mem.read = m := by rw [m38];exact b38
  generalize st41 : step i41 s41 = s48
  obtain ⟨pc41,l41,df41,m41,d41,r41⟩ := exec41 h41.live st41.symm
  have p41 := single ha h41 i41 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st41.symm (xs:=[]) rfl
  have h48 : Ready e a s48 48 := h41.move pc41 l41 df41 m41 .r8 (by simp [sysvCalleeSaved])
    r41 (by rw [r41 _ (by decide)];exact h41.slot)
  have x41 : s48.regs.get .r8 = addr (2^64-1) := by exact d41
  have b48 : s48.mem.read = m := by rw [m41];exact b41
  generalize st48 : step i48 s48 = s51
  obtain ⟨pc48,l48,df48,m48,d48,r48⟩ := exec48 h48.live st48.symm
  have p48 := single ha h48 i48 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st48.symm (xs:=[]) rfl
  have h51 : Ready e a s51 51 := h48.move pc48 l48 df48 m48 .r8 (by simp [sysvCalleeSaved])
    r48 (by rw [r48 _ (by decide)];exact h48.slot)
  have x48 : s51.regs.get .r8 = addr (room a) := by rw [d48,x41,r41 .rsi (by decide),x38,roomEq he]
  have b51 : s51.mem.read = m := by rw [m48];exact b48
  generalize st51 : step i51 s51 = s54
  obtain ⟨pc51,l51,df51,m51,zf51,r51⟩ := exec51 h51.live st51.symm
  have p51 := single ha h51 i51 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st51.symm (xs:=[]) rfl
  have h54 : Ready e a s54 54 := h51.store pc51 l51 df51 r51 (by unfold Frame;rw [m51];exact h51.frame) rfl
  have b54 : s54.mem.read = m := by rw [m51];exact b51
  obtain ⟨s60,h60,p54,m54,r54⟩ := branch54 ha h54 (room a < count a) (by
      simp only [Cc.eval,zf51,decide_eq_true_eq];rw [x48,r48 .rdx (by decide),r41 .rdx (by decide),r38 .rdx (by decide),grdx,AddBuilderToRegistry.addrVal (roomLt a),AddBuilderToRegistry.addrVal (countLt a)])
  have b60 : s60.mem.read = m := by rw [m54];exact b54
  exact ⟨_,
    h60,
    ((((p38.join p41).join p48).join p51).join p54),
    b60,
    (by rw [r54, r51, r48 .rdi (by decide), r41 .rdi (by decide), r38 .rdi (by decide), grdi]),
    (by rw [r54, r51, r48 .rsi (by decide), r41 .rsi (by decide), x38]),
    (by rw [r54, r51, r48 .rcx (by decide), r41 .rcx (by decide), r38 .rcx (by decide), grcx]),
    (by rw [r54, r51, r48 .rdx (by decide), r41 .rdx (by decide), r38 .rdx (by decide), grdx])⟩

end Lantern.Proofs.X86_64.GetBuilderWithdrawals
