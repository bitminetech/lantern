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
def sumLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 135 i135,
    entry e 139 i139,
    entry e 142 i142]

def sumData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (record a idx+80) 8]


theorem runSum (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (hi : idx < a.validators)
    (small : acc < 2^64)
    (h : Ready e a s 135)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (entryAt a a.count))
    (gr10 : s.regs.get .r10 = addr (a.count))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (grdx : s.regs.get .rdx = addr (current a))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if 2^64 ≤ acc+(a.effective idx).toNat then 341 else 148) ∧
      Segment e s t (sumLog e a idx) (sumData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r9 = addr (entryAt a a.count) ∧
      t.regs.get .r10 = addr (a.count) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .rdx = addr (current a) ∧
      t.regs.get .r11 = addr (acc+(a.effective idx).toNat) := by
  let s135 := s
  have h135 : Ready e a s135 135 := h
  have b135 : s135.mem.read = s.mem.read := rfl
  generalize st135 : step i135 s135 = s139
  obtain ⟨pc135,l135,df135,m135,d135,r135⟩ := exec135 h135.live st135.symm
  have loc135 : s135.regs.get .rsi + 80 = addr (record a idx+80) := by rw [grsi];apply plusAddr (y:=80);omega
  erw [loc135] at d135
  have p135 := single ha h135 i135 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st135.symm
    (xs:=[rd (record a idx+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i135,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc135)
  have h139 : Ready e a s139 139 := h135.move pc135 l135 df135 m135 .rax (by simp [sysvCalleeSaved])
    r135 (by rw [r135 _ (by decide)];exact h135.slot)
  have x135 : s139.regs.get .rax = addr ((a.effective idx).toNat) := by exact d135.trans (readWord (s:=s135) (itemSpan he hi (off:=80) (by decide) (by decide)).fit (show u64At s135.mem.read (record a idx+80) = (a.effective idx).toNat from by rw [b135,orig];exact he.effective idx hi))
  have b139 : s139.mem.read = s.mem.read := by rw [m135]
  generalize st139 : step i139 s139 = s142
  obtain ⟨pc139,l139,df139,m139,cf139,d139,r139⟩ := exec139 h139.live st139.symm
  have p139 := single ha h139 i139 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st139.symm (xs:=[]) rfl
  have h142 : Ready e a s142 142 := h139.move pc139 l139 df139 m139 .r11 (by simp [sysvCalleeSaved])
    r139 (by rw [r139 _ (by decide)];exact h139.slot)
  have x139 : s142.regs.get .r11 = addr (acc+(a.effective idx).toNat) := by rw [d139,r135 .r11 (by decide),gr11,x135];exact plusAddr (acc) ((a.effective idx).toNat) (acc+(a.effective idx).toNat) (by omega)
  have b142 : s142.mem.read = s.mem.read := by rw [m139];exact b139
  obtain ⟨s148,h148,p142,m142,r142⟩ := branch142 ha h142 (2^64 ≤ acc+(a.effective idx).toNat) (by
      simp only [Cc.eval,cf139,decide_eq_true_eq];rw [r135 .r11 (by decide),gr11,x135,addrVal small,addrVal (a.effective idx).toNat_lt])
  have b148 : s148.mem.read = s.mem.read := by rw [m142];exact b142
  exact ⟨_,
    h148,
    ((p135.join p139).join p142),
    b148,
    (by rw [r142, r139 .rdi (by decide), r135 .rdi (by decide), grdi]),
    (by rw [r142, r139 .rcx (by decide), r135 .rcx (by decide), grcx]),
    (by rw [r142, r139 .r9 (by decide), r135 .r9 (by decide), gr9]),
    (by rw [r142, r139 .r10 (by decide), r135 .r10 (by decide), gr10]),
    (by rw [r142, r139 .r8 (by decide), r135 .r8 (by decide), gr8]),
    (by rw [r142, r139 .rsi (by decide), r135 .rsi (by decide), grsi]),
    (by rw [r142, r139 .rdx (by decide), r135 .rdx (by decide), grdx]),
    (by rw [r142, x139])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
