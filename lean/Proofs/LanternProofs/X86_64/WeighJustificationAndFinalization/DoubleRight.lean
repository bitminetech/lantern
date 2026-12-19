import LanternProofs.JustificationSpans
import LanternProofs.X86_64.WeighJustificationAndFinalization.CpuLemmas

namespace Lantern.Proofs.X86_64.WeighJustificationAndFinalization

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.WeighJustificationAndFinalization
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def doublerightLog (e : Env) (_a : Args) : Log := [
    entry e 126 i126,
    entry e 129 i129,
    entry e 132 i132,
    entry e 135 i135]

def doublerightData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.currPtr) 8]


theorem runDoubleRight (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 126)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grdx : s.regs.get .rdx = addr (prevPick a))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (before a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if 2^64 ≤ (a.right.toNat+a.right.toNat) then 558 else 141) ∧
      Segment e s t (doublerightLog e a) (doublerightData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)) ∧
      t.regs.get .rdx = addr (prevPick a) ∧
      t.regs.get .rcx = addr (a.right.toNat) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (before a) ∧
      t.regs.get .r11 = addr (header a) ∧
      t.regs.get .rax = addr ((a.right.toNat+a.right.toNat)) := by
  let s126 := s
  have h126 : Ready e a s126 126 := h
  have b126 : s126.mem.read = s.mem.read := rfl
  generalize st126 : step i126 s126 = s129
  obtain ⟨pc126,l126,df126,m126,d126,r126⟩ := exec126 h126.live st126.symm
  have loc126 : s126.regs.get .rcx = addr (a.currPtr) := by rw [grcx]
  erw [loc126] at d126
  have p126 := single ha h126 i126 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st126.symm
    (xs:=[rd (a.currPtr) 8]) (by simp [accessOf,dataAccesses,operandAccess,i126,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc126)
  have h129 : Ready e a s129 129 := h126.move pc126 l126 df126 m126 .rcx (by simp [sysvCalleeSaved])
    r126 (by rw [r126 _ (by decide)];exact h126.slot)
  have x126 : s129.regs.get .rcx = addr (a.right.toNat) := by exact d126.trans (readWord (s:=s126) (currSpan he).fit (show u64At s126.mem.read (a.currPtr) = a.right.toNat from by rw [b126,orig];exact he.right))
  have b129 : s129.mem.read = s.mem.read := by rw [m126]
  generalize st129 : step i129 s129 = s132
  obtain ⟨pc129,l129,df129,m129,d129,r129⟩ := exec129 h129.live st129.symm
  have p129 := single ha h129 i129 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st129.symm (xs:=[]) rfl
  have h132 : Ready e a s132 132 := h129.move pc129 l129 df129 m129 .rax (by simp [sysvCalleeSaved])
    r129 (by rw [r129 _ (by decide)];exact h129.slot)
  have x129 : s132.regs.get .rax = addr (a.right.toNat) := by rw [d129,x126]
  have b132 : s132.mem.read = s.mem.read := by rw [m129];exact b129
  generalize st132 : step i132 s132 = s135
  obtain ⟨pc132,l132,df132,m132,cf132,d132,r132⟩ := exec132 h132.live st132.symm
  have p132 := single ha h132 i132 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st132.symm (xs:=[]) rfl
  have h135 : Ready e a s135 135 := h132.move pc132 l132 df132 m132 .rax (by simp [sysvCalleeSaved])
    r132 (by rw [r132 _ (by decide)];exact h132.slot)
  have x132 : s135.regs.get .rax = addr ((a.right.toNat+a.right.toNat)) := by rw [d132,x129,r129 .rcx (by decide),x126];exact plusAddr (a.right.toNat) (a.right.toNat) ((a.right.toNat+a.right.toNat)) (by rfl)
  have b135 : s135.mem.read = s.mem.read := by rw [m132];exact b132
  obtain ⟨s141,h141,p135,m135,r135⟩ := branch135 ha h135 (2^64 ≤ (a.right.toNat+a.right.toNat)) (by
      simp only [Cc.eval,cf132,decide_eq_true_eq];erw [x129,r129 .rcx (by decide),x126,addrVal a.right.toNat_lt])
  have b141 : s141.mem.read = s.mem.read := by rw [m135];exact b135
  exact ⟨_,
    h141,
    (((p126.join p129).join p132).join p135),
    b141,
    (by rw [r135, r132 .rdi (by decide), r129 .rdi (by decide), r126 .rdi (by decide), grdi]),
    (by rw [r135, r132 .rsi (by decide), r129 .rsi (by decide), r126 .rsi (by decide), grsi]),
    (by rw [r135, r132 .rdx (by decide), r129 .rdx (by decide), r126 .rdx (by decide), grdx]),
    (by rw [r135, r132 .rcx (by decide), r129 .rcx (by decide), x126]),
    (by rw [r135, r132 .r8 (by decide), r129 .r8 (by decide), r126 .r8 (by decide), gr8]),
    (by rw [r135, r132 .r9 (by decide), r129 .r9 (by decide), r126 .r9 (by decide), gr9]),
    (by rw [r135, r132 .r10 (by decide), r129 .r10 (by decide), r126 .r10 (by decide), gr10]),
    (by rw [r135, r132 .r11 (by decide), r129 .r11 (by decide), r126 .r11 (by decide), gr11]),
    (by rw [r135, x132])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
