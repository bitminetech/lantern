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
def scaleLog (e : Env) (a : Args) : Log := [
    entry e 174 (i174 a.preset),
    entry e 178 i178,
    entry e 181 i181,
    entry e 184 i184,
    entry e 188 i188,
    entry e 191 i191,
    entry e 193 i193]

def scaleData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runScale (ha : admitted e m a) (_he : Entry m a)
    (small : acc < 2^64)
    (h : Ready e a s 174)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (entryAt a a.count))
    (gr10 : s.regs.get .r10 = addr (a.count))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t 199 ∧
      Segment e s t (scaleLog e a) (scaleData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r9 = addr (entryAt a a.count) ∧
      t.regs.get .r10 = addr (a.count) ∧
      t.regs.get .rax = addr (scaled a acc) ∧
      t.regs.get .r8 = addr (10) ∧
      t.regs.get .rdx = addr (0) := by
  let s174 := s
  have h174 : Ready e a s174 174 := h
  have b174 : s174.mem.read = s.mem.read := rfl
  generalize st174 : step (i174 a.preset) s174 = s178
  obtain ⟨pc174,l174,df174,m174,d174,r174⟩ := exec174 a.preset h174.live st174.symm
  have p174 := single ha h174 (i174 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st174.symm (xs:=[]) rfl
  have h178 : Ready e a s178 178 := h174.move pc174 l174 df174 m174 .r11 (by simp [sysvCalleeSaved])
    r174 (by rw [r174 _ (by decide)];exact h174.slot)
  have x174 : s178.regs.get .r11 = addr (unit a acc) := by rw [d174,gr11,unitShift a small]
  have b178 : s178.mem.read = s.mem.read := by rw [m174]
  generalize st178 : step i178 s178 = s181
  obtain ⟨pc178,l178,df178,m178,d178,r178⟩ := exec178 h178.live st178.symm
  have p178 := single ha h178 i178 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st178.symm (xs:=[]) rfl
  have h181 : Ready e a s181 181 := h178.move pc178 l178 df178 m178 .rax (by simp [sysvCalleeSaved])
    r178 (by rw [r178 _ (by decide)];exact h178.slot)
  have x178 : s181.regs.get .rax = addr (unit a acc) := by rw [d178,x174]
  have b181 : s181.mem.read = s.mem.read := by rw [m178];exact b178
  generalize st181 : step i181 s181 = s184
  obtain ⟨pc181,l181,df181,m181,d181,r181⟩ := exec181 h181.live st181.symm
  have p181 := single ha h181 i181 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st181.symm (xs:=[]) rfl
  have h184 : Ready e a s184 184 := h181.move pc181 l181 df181 m181 .rax (by simp [sysvCalleeSaved])
    r181 (by rw [r181 _ (by decide)];exact h181.slot)
  have x181 : s184.regs.get .rax = addr (2*(unit a acc)) := by rw [d181,x178,leftShift,Nat.mul_comm]
  have b184 : s184.mem.read = s.mem.read := by rw [m181];exact b181
  generalize st184 : step i184 s184 = s188
  obtain ⟨pc184,l184,df184,m184,d184,r184⟩ := exec184 h184.live st184.symm
  have p184 := single ha h184 i184 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st184.symm (xs:=[]) rfl
  have h188 : Ready e a s188 188 := h184.move pc184 l184 df184 m184 .r11 (by simp [sysvCalleeSaved])
    r184 (by rw [r184 _ (by decide)];exact h184.slot)
  have x184 : s188.regs.get .r11 = addr (4*(unit a acc)) := by rw [d184,r181 .r11 (by decide),r178 .r11 (by decide),x174,leftShift,Nat.mul_comm]
  have b188 : s188.mem.read = s.mem.read := by rw [m184];exact b184
  generalize st188 : step i188 s188 = s191
  obtain ⟨pc188,l188,df188,m188,d188,r188⟩ := exec188 h188.live st188.symm
  have p188 := single ha h188 i188 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st188.symm (xs:=[]) rfl
  have h191 : Ready e a s191 191 := h188.move pc188 l188 df188 m188 .rax (by simp [sysvCalleeSaved])
    r188 (by rw [r188 _ (by decide)];exact h188.slot)
  have x188 : s191.regs.get .rax = addr (scaled a acc) := by rw [d188,r184 .rax (by decide),x181,x184];exact plusAddr (2*(unit a acc)) (4*(unit a acc)) (scaled a acc) (by unfold scaled;omega)
  have b191 : s191.mem.read = s.mem.read := by rw [m188];exact b188
  generalize st191 : step i191 s191 = s193
  obtain ⟨pc191,l191,df191,m191,d191,r191⟩ := exec191 h191.live st191.symm
  have p191 := single ha h191 i191 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st191.symm (xs:=[]) rfl
  have h193 : Ready e a s193 193 := h191.move pc191 l191 df191 m191 .rdx (by simp [sysvCalleeSaved])
    r191 (by rw [r191 _ (by decide)];exact h191.slot)
  have x191 : s193.regs.get .rdx = addr (0) := by exact d191
  have b193 : s193.mem.read = s.mem.read := by rw [m191];exact b191
  generalize st193 : step i193 s193 = s199
  obtain ⟨pc193,l193,df193,m193,d193,r193⟩ := exec193 h193.live st193.symm
  have p193 := single ha h193 i193 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st193.symm (xs:=[]) rfl
  have h199 : Ready e a s199 199 := h193.move pc193 l193 df193 m193 .r8 (by simp [sysvCalleeSaved])
    r193 (by rw [r193 _ (by decide)];exact h193.slot)
  have x193 : s199.regs.get .r8 = addr (10) := by exact d193
  have b199 : s199.mem.read = s.mem.read := by rw [m193];exact b193
  exact ⟨_,
    h199,
    ((((((p174.join p178).join p181).join p184).join p188).join p191).join p193),
    b199,
    (by rw [r193 .rdi (by decide), r191 .rdi (by decide), r188 .rdi (by decide), r184 .rdi (by decide), r181 .rdi (by decide), r178 .rdi (by decide), r174 .rdi (by decide), grdi]),
    (by rw [r193 .rcx (by decide), r191 .rcx (by decide), r188 .rcx (by decide), r184 .rcx (by decide), r181 .rcx (by decide), r178 .rcx (by decide), r174 .rcx (by decide), grcx]),
    (by rw [r193 .r9 (by decide), r191 .r9 (by decide), r188 .r9 (by decide), r184 .r9 (by decide), r181 .r9 (by decide), r178 .r9 (by decide), r174 .r9 (by decide), gr9]),
    (by rw [r193 .r10 (by decide), r191 .r10 (by decide), r188 .r10 (by decide), r184 .r10 (by decide), r181 .r10 (by decide), r178 .r10 (by decide), r174 .r10 (by decide), gr10]),
    (by rw [r193 .rax (by decide), r191 .rax (by decide), x188]),
    x193,
    (by rw [r193 .rdx (by decide), x191])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
