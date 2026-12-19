import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderPendingPayments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def exitLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 126 i126,
    entry e 130 i130,
    entry e 133 i133]

def exitData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (record a idx+112) 8]


theorem runExit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (hi : idx < a.validators)
    (h : Ready e a s 126)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (entryAt a a.count))
    (gr10 : s.regs.get .r10 = addr (a.count))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (grdx : s.regs.get .rdx = addr (current a))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if (a.exitEpoch idx).toNat ≤ current a then 148 else 135) ∧
      Segment e s t (exitLog e a idx) (exitData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r9 = addr (entryAt a a.count) ∧
      t.regs.get .r10 = addr (a.count) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .rdx = addr (current a) ∧
      t.regs.get .r11 = addr (acc) := by
  let s126 := s
  have h126 : Ready e a s126 126 := h
  have b126 : s126.mem.read = s.mem.read := rfl
  generalize st126 : step i126 s126 = s130
  obtain ⟨pc126,l126,df126,m126,d126,r126⟩ := exec126 h126.live st126.symm
  have loc126 : s126.regs.get .rsi + 112 = addr (record a idx+112) := by rw [grsi];apply plusAddr (y:=112);omega
  erw [loc126] at d126
  have p126 := single ha h126 i126 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st126.symm
    (xs:=[rd (record a idx+112) 8]) (by simp [accessOf,dataAccesses,operandAccess,i126,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc126)
  have h130 : Ready e a s130 130 := h126.move pc126 l126 df126 m126 .rax (by simp [sysvCalleeSaved])
    r126 (by rw [r126 _ (by decide)];exact h126.slot)
  have x126 : s130.regs.get .rax = addr ((a.exitEpoch idx).toNat) := by exact d126.trans (readWord (s:=s126) (itemSpan he hi (off:=112) (by decide) (by decide)).fit (show u64At s126.mem.read (record a idx+112) = (a.exitEpoch idx).toNat from by rw [b126,orig];exact he.exitEpoch idx hi))
  have b130 : s130.mem.read = s.mem.read := by rw [m126]
  generalize st130 : step i130 s130 = s133
  obtain ⟨pc130,l130,df130,m130,cf130,zf130,r130⟩ := exec130 h130.live st130.symm
  have p130 := single ha h130 i130 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st130.symm (xs:=[]) rfl
  have h133 : Ready e a s133 133 := h130.store pc130 l130 df130 r130 (by unfold Frame;rw [m130];exact h130.frame) rfl
  have b133 : s133.mem.read = s.mem.read := by rw [m130];exact b130
  obtain ⟨s135,h135,p133,m133,r133⟩ := branch133 ha h133 ((a.exitEpoch idx).toNat ≤ current a) (by
      simp [Cc.eval,cf130];rw [r126 .rdx (by decide),grdx,x126,addrVal (currentLt a),addrVal (a.exitEpoch idx).toNat_lt])
  have b135 : s135.mem.read = s.mem.read := by rw [m133];exact b133
  exact ⟨_,
    h135,
    ((p126.join p130).join p133),
    b135,
    (by rw [r133, r130, r126 .rdi (by decide), grdi]),
    (by rw [r133, r130, r126 .rcx (by decide), grcx]),
    (by rw [r133, r130, r126 .r9 (by decide), gr9]),
    (by rw [r133, r130, r126 .r10 (by decide), gr10]),
    (by rw [r133, r130, r126 .r8 (by decide), gr8]),
    (by rw [r133, r130, r126 .rsi (by decide), grsi]),
    (by rw [r133, r130, r126 .rdx (by decide), grdx]),
    (by rw [r133, r130, r126 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
