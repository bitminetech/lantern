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
def initLog (e : Env) (a : Args) : Log := [
    entry e 91 (i91 a.preset),
    entry e 98 i98,
    entry e 101 i101,
    entry e 105 (i105 a.preset),
    entry e 109 i109]

def initData (_e : Env) (a : Args) : List DataAccess := [
    rd (field a) 8,
    rd (a.state+48) 8]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 91)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (entryAt a a.count))
    (gr10 : s.regs.get .r10 = addr (a.count))
    (gr8 : s.regs.get .r8 = addr (a.validators)) :
    ∃ t, Ready e a t 112 ∧
      Segment e s t (initLog e a) (initData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r9 = addr (entryAt a a.count) ∧
      t.regs.get .r10 = addr (a.count) ∧
      t.regs.get .r8 = addr (a.validators-0) ∧
      t.regs.get .rsi = addr (record a 0) ∧
      t.regs.get .rdx = addr (current a) ∧
      t.regs.get .r11 = addr (0) := by
  let s91 := s
  have h91 : Ready e a s91 91 := h
  have b91 : s91.mem.read = s.mem.read := rfl
  generalize st91 : step (i91 a.preset) s91 = s98
  obtain ⟨pc91,l91,df91,m91,d91,r91⟩ := exec91 a.preset h91.live st91.symm
  have loc91 : s91.regs.get .rdi + addr (GetTotalActiveBalance.validatorsOffset a.preset) = addr (field a) := by rw [grdi];apply plusAddr;unfold field;omega
  erw [loc91] at d91
  have p91 := single ha h91 (i91 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st91.symm
    (xs:=[rd (field a) 8]) (by generalize a.preset = pr at loc91 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i91,Ea.addr,Ea.offset,rd,wr,Size.bytes,payOffset,GetTotalActiveBalance.validatorsOffset,BuilderPaymentQuorum.slots,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc91 ⊢ <;> exact loc91)
  have h98 : Ready e a s98 98 := h91.move pc91 l91 df91 m91 .rsi (by simp [sysvCalleeSaved])
    r91 (by rw [r91 _ (by decide)];exact h91.slot)
  have x91 : s98.regs.get .rsi = addr (a.offset) := by exact d91.trans (readWord (s:=s91) (fieldSpan he (off:=0) (by decide)).fit (show u64At s91.mem.read (field a) = a.offset from by rw [b91,orig];exact he.offset))
  have b98 : s98.mem.read = s.mem.read := by rw [m91]
  generalize st98 : step i98 s98 = s101
  obtain ⟨pc98,l98,df98,m98,d98,r98⟩ := exec98 h98.live st98.symm
  have p98 := single ha h98 i98 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st98.symm (xs:=[]) rfl
  have h101 : Ready e a s101 101 := h98.move pc98 l98 df98 m98 .rsi (by simp [sysvCalleeSaved])
    r98 (by rw [r98 _ (by decide)];exact h98.slot)
  have x98 : s101.regs.get .rsi = addr (record a 0) := by rw [d98,x91,r91 .rdi (by decide),grdi];exact plusAddr (a.offset) (a.state) (record a 0) (by unfold record;omega)
  have b101 : s101.mem.read = s.mem.read := by rw [m98];exact b98
  generalize st101 : step i101 s101 = s105
  obtain ⟨pc101,l101,df101,m101,d101,r101⟩ := exec101 h101.live st101.symm
  have loc101 : s101.regs.get .rdi + 48 = addr (a.state+48) := by rw [r98 .rdi (by decide),r91 .rdi (by decide),grdi];apply plusAddr (y:=48);omega
  erw [loc101] at d101
  have p101 := single ha h101 i101 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st101.symm
    (xs:=[rd (a.state+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i101,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc101)
  have h105 : Ready e a s105 105 := h101.move pc101 l101 df101 m101 .rdx (by simp [sysvCalleeSaved])
    r101 (by rw [r101 _ (by decide)];exact h101.slot)
  have x101 : s105.regs.get .rdx = addr (a.slot.toNat) := by exact d101.trans (readWord (s:=s101) (slotSpan he).fit (show u64At s101.mem.read (a.state+48) = a.slot.toNat from by rw [b101,orig];exact he.slot))
  have b105 : s105.mem.read = s.mem.read := by rw [m101];exact b101
  generalize st105 : step (i105 a.preset) s105 = s109
  obtain ⟨pc105,l105,df105,m105,d105,r105⟩ := exec105 a.preset h105.live st105.symm
  have p105 := single ha h105 (i105 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st105.symm (xs:=[]) rfl
  have h109 : Ready e a s109 109 := h105.move pc105 l105 df105 m105 .rdx (by simp [sysvCalleeSaved])
    r105 (by rw [r105 _ (by decide)];exact h105.slot)
  have x105 : s109.regs.get .rdx = addr (current a) := by rw [d105,x101,unitShift a a.slot.toNat_lt];rfl
  have b109 : s109.mem.read = s.mem.read := by rw [m105];exact b105
  generalize st109 : step i109 s109 = s112
  obtain ⟨pc109,l109,df109,m109,d109,r109⟩ := exec109 h109.live st109.symm
  have p109 := single ha h109 i109 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st109.symm (xs:=[]) rfl
  have h112 : Ready e a s112 112 := h109.move pc109 l109 df109 m109 .r11 (by simp [sysvCalleeSaved])
    r109 (by rw [r109 _ (by decide)];exact h109.slot)
  have x109 : s112.regs.get .r11 = addr (0) := by exact d109
  have b112 : s112.mem.read = s.mem.read := by rw [m109];exact b109
  exact ⟨_,
    h112,
    ((((p91.join p98).join p101).join p105).join p109),
    b112,
    (by rw [r109 .rdi (by decide), r105 .rdi (by decide), r101 .rdi (by decide), r98 .rdi (by decide), r91 .rdi (by decide), grdi]),
    (by rw [r109 .rcx (by decide), r105 .rcx (by decide), r101 .rcx (by decide), r98 .rcx (by decide), r91 .rcx (by decide), grcx]),
    (by rw [r109 .r9 (by decide), r105 .r9 (by decide), r101 .r9 (by decide), r98 .r9 (by decide), r91 .r9 (by decide), gr9]),
    (by rw [r109 .r10 (by decide), r105 .r10 (by decide), r101 .r10 (by decide), r98 .r10 (by decide), r91 .r10 (by decide), gr10]),
    (by rw [r109 .r8 (by decide),r105 .r8 (by decide),r101 .r8 (by decide),r98 .r8 (by decide),r91 .r8 (by decide),gr8] <;> rfl),
    (by rw [r109 .rsi (by decide), r105 .rsi (by decide), r101 .rsi (by decide), x98]),
    (by rw [r109 .rdx (by decide), x105]),
    x109⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
