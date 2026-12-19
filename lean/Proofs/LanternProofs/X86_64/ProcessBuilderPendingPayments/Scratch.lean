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
def scratchLog (e : Env) (a : Args) : Log := [
    entry e 58 i58,
    entry e 61 (i61 a.preset),
    entry e 68 i68,
    entry e 71 i71,
    entry e 75 i75,
    entry e 79 i79,
    entry e 82 i82,
    entry e 85 i85]

def scratchData (_e : Env) (a : Args) : List DataAccess := [
    rd (field a+8) 8,
    rd (a.scratch) 8]


theorem runScratch (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 58)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (used a))
    (gr10 : s.regs.get .r10 = addr (a.count))
    (grdx : s.regs.get .rdx = addr (a.scratch)) :
    ∃ t, Ready e a t (if a.capacity < need a then 352 else 91) ∧
      Segment e s t (scratchLog e a) (scratchData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r9 = addr (entryAt a a.count) ∧
      t.regs.get .r10 = addr (a.count) ∧
      t.regs.get .r8 = addr (a.validators) := by
  let s58 := s
  have h58 : Ready e a s58 58 := h
  have b58 : s58.mem.read = s.mem.read := rfl
  generalize st58 : step i58 s58 = s61
  obtain ⟨pc58,l58,df58,m58,d58,r58⟩ := exec58 h58.live st58.symm
  have p58 := single ha h58 i58 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st58.symm (xs:=[]) rfl
  have h61 : Ready e a s61 61 := h58.move pc58 l58 df58 m58 .r9 (by simp [sysvCalleeSaved])
    r58 (by rw [r58 _ (by decide)];exact h58.slot)
  have x58 : s61.regs.get .r9 = addr (entryAt a a.count) := by rw [d58,gr9,grdi];exact plusAddr (used a) (a.state) (entryAt a a.count) (by unfold entryAt used;omega)
  have b61 : s61.mem.read = s.mem.read := by rw [m58]
  generalize st61 : step (i61 a.preset) s61 = s68
  obtain ⟨pc61,l61,df61,m61,d61,r61⟩ := exec61 a.preset h61.live st61.symm
  have loc61 : s61.regs.get .rdi + addr (GetTotalActiveBalance.validatorsOffset a.preset + 8) = addr (field a+8) := by rw [r58 .rdi (by decide),grdi];apply plusAddr;unfold field;omega
  erw [loc61] at d61
  have p61 := single ha h61 (i61 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st61.symm
    (xs:=[rd (field a+8) 8]) (by generalize a.preset = pr at loc61 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i61,Ea.addr,Ea.offset,rd,wr,Size.bytes,payOffset,GetTotalActiveBalance.validatorsOffset,BuilderPaymentQuorum.slots,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc61 ⊢ <;> exact loc61)
  have h68 : Ready e a s68 68 := h61.move pc61 l61 df61 m61 .r8 (by simp [sysvCalleeSaved])
    r61 (by rw [r61 _ (by decide)];exact h61.slot)
  have x61 : s68.regs.get .r8 = addr (a.validators) := by exact d61.trans (readWord (s:=s61) (fieldSpan he (off:=8) (by decide)).fit (show u64At s61.mem.read (field a+8) = a.validators from by rw [b61,orig];exact he.countValidators))
  have b68 : s68.mem.read = s.mem.read := by rw [m61];exact b61
  generalize st68 : step i68 s68 = s71
  obtain ⟨pc68,l68,df68,m68,d68,r68⟩ := exec68 h68.live st68.symm
  have p68 := single ha h68 i68 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st68.symm (xs:=[]) rfl
  have h71 : Ready e a s71 71 := h68.move pc68 l68 df68 m68 .rax (by simp [sysvCalleeSaved])
    r68 (by rw [r68 _ (by decide)];exact h68.slot)
  have x68 : s71.regs.get .rax = addr (a.validators) := by rw [d68,x61]
  have b71 : s71.mem.read = s.mem.read := by rw [m68];exact b68
  generalize st71 : step i71 s71 = s75
  obtain ⟨pc71,l71,df71,m71,d71,r71⟩ := exec71 h71.live st71.symm
  have p71 := single ha h71 i71 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st71.symm (xs:=[]) rfl
  have h75 : Ready e a s75 75 := h71.move pc71 l71 df71 m71 .rax (by simp [sysvCalleeSaved])
    r71 (by rw [r71 _ (by decide)];exact h71.slot)
  have x71 : s75.regs.get .rax = addr (8*(a.validators)) := by rw [d71,x68,leftShift,Nat.mul_comm]
  have b75 : s75.mem.read = s.mem.read := by rw [m71];exact b71
  generalize st75 : step i75 s75 = s79
  obtain ⟨pc75,l75,df75,m75,d75,r75⟩ := exec75 h75.live st75.symm
  have p75 := single ha h75 i75 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st75.symm (xs:=[]) rfl
  have h79 : Ready e a s79 79 := h75.move pc75 l75 df75 m75 .rax (by simp [sysvCalleeSaved])
    r75 (by rw [r75 _ (by decide)];exact h75.slot)
  have x75 : s79.regs.get .rax = addr (need a) := by rw [d75,x71];exact plusAddr (8*(a.validators)) (32) (need a) (by unfold need;omega)
  have b79 : s79.mem.read = s.mem.read := by rw [m75];exact b75
  generalize st79 : step i79 s79 = s82
  obtain ⟨pc79,l79,df79,m79,d79,r79⟩ := exec79 h79.live st79.symm
  have loc79 : s79.regs.get .rdx = addr (a.scratch) := by rw [r75 .rdx (by decide),r71 .rdx (by decide),r68 .rdx (by decide),r61 .rdx (by decide),r58 .rdx (by decide),grdx]
  erw [loc79] at d79
  have p79 := single ha h79 i79 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st79.symm
    (xs:=[rd (a.scratch) 8]) (by simp [accessOf,dataAccesses,operandAccess,i79,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc79)
  have h82 : Ready e a s82 82 := h79.move pc79 l79 df79 m79 .r11 (by simp [sysvCalleeSaved])
    r79 (by rw [r79 _ (by decide)];exact h79.slot)
  have x79 : s82.regs.get .r11 = addr (a.capacity) := by exact d79.trans (readWord (s:=s79) (scratchSpan he).fit (show u64At s79.mem.read (a.scratch) = a.capacity from by rw [b79,orig];exact he.capacity))
  have b82 : s82.mem.read = s.mem.read := by rw [m79];exact b79
  generalize st82 : step i82 s82 = s85
  obtain ⟨pc82,l82,df82,m82,cf82,zf82,r82⟩ := exec82 h82.live st82.symm
  have p82 := single ha h82 i82 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st82.symm (xs:=[]) rfl
  have h85 : Ready e a s85 85 := h82.store pc82 l82 df82 r82 (by unfold Frame;rw [m82];exact h82.frame) rfl
  have b85 : s85.mem.read = s.mem.read := by rw [m82];exact b82
  obtain ⟨s91,h91,p85,m85,r85⟩ := branch85 ha h85 (a.capacity < need a) (by
      simp only [Cc.eval,cf82,decide_eq_true_eq];erw [x79,r79 .rax (by decide),x75,addrVal (capLt he),addrVal (needLt he)])
  have b91 : s91.mem.read = s.mem.read := by rw [m85];exact b85
  exact ⟨_,
    h91,
    (((((((p58.join p61).join p68).join p71).join p75).join p79).join p82).join p85),
    b91,
    (by rw [r85, r82, r79 .rdi (by decide), r75 .rdi (by decide), r71 .rdi (by decide), r68 .rdi (by decide), r61 .rdi (by decide), r58 .rdi (by decide), grdi]),
    (by rw [r85, r82, r79 .rcx (by decide), r75 .rcx (by decide), r71 .rcx (by decide), r68 .rcx (by decide), r61 .rcx (by decide), r58 .rcx (by decide), grcx]),
    (by rw [r85, r82, r79 .r9 (by decide), r75 .r9 (by decide), r71 .r9 (by decide), r68 .r9 (by decide), r61 .r9 (by decide), x58]),
    (by rw [r85, r82, r79 .r10 (by decide), r75 .r10 (by decide), r71 .r10 (by decide), r68 .r10 (by decide), r61 .r10 (by decide), r58 .r10 (by decide), gr10]),
    (by rw [r85, r82, r79 .r8 (by decide), r75 .r8 (by decide), r71 .r8 (by decide), r68 .r8 (by decide), x61])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
