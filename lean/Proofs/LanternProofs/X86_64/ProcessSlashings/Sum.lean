import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.X86_64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.X86_64.ProcessSlashings

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessSlashings
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def sumLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 74 i74,
    entry e 78 i78,
    entry e 81 i81]

def sumData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (record a idx+80) 8]


theorem runSum (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (hi : idx < a.validators)
    (small : acc < 2^64)
    (h : Ready e a s 74)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (grdx : s.regs.get .rdx = addr (current a))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if 2^64 ≤ acc+(a.effective idx).toNat then 432 else 87) ∧
      Segment e s t (sumLog e a idx) (sumData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .rdx = addr (current a) ∧
      t.regs.get .r11 = addr (acc+(a.effective idx).toNat) := by
  let s74 := s
  have h74 : Ready e a s74 74 := h
  have b74 : s74.mem.read = s.mem.read := rfl
  generalize st74 : step i74 s74 = s78
  obtain ⟨pc74,l74,df74,m74,d74,r74⟩ := exec74 h74.live st74.symm
  have loc74 : s74.regs.get .rsi + 80 = addr (record a idx+80) := by rw [grsi];apply plusAddr (y:=80);omega
  erw [loc74] at d74
  have p74 := single ha h74 i74 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st74.symm
    (xs:=[rd (record a idx+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i74,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc74)
  have h78 : Ready e a s78 78 := h74.move pc74 l74 df74 m74 .rax (by simp [sysvCalleeSaved])
    r74 (by rw [r74 _ (by decide)];exact h74.slot)
  have x74 : s78.regs.get .rax = addr ((a.effective idx).toNat) := by exact d74.trans (readWord (s:=s74) (itemSpan he hi (off:=80) (by decide) (by decide)).fit (show u64At s74.mem.read (record a idx+80) = (a.effective idx).toNat from by rw [b74,orig];exact effectiveRead he idx hi))
  have b78 : s78.mem.read = s.mem.read := by rw [m74]
  generalize st78 : step i78 s78 = s81
  obtain ⟨pc78,l78,df78,m78,cf78,d78,r78⟩ := exec78 h78.live st78.symm
  have p78 := single ha h78 i78 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st78.symm (xs:=[]) rfl
  have h81 : Ready e a s81 81 := h78.move pc78 l78 df78 m78 .r11 (by simp [sysvCalleeSaved])
    r78 (by rw [r78 _ (by decide)];exact h78.slot)
  have x78 : s81.regs.get .r11 = addr (acc+(a.effective idx).toNat) := by rw [d78,r74 .r11 (by decide),gr11,x74];exact plusAddr (acc) ((a.effective idx).toNat) (acc+(a.effective idx).toNat) (by omega)
  have b81 : s81.mem.read = s.mem.read := by rw [m78];exact b78
  obtain ⟨s87,h87,p81,m81,r81⟩ := branch81 ha h81 (2^64 ≤ acc+(a.effective idx).toNat) (by
      simp only [Cc.eval,cf78,decide_eq_true_eq];rw [r74 .r11 (by decide),gr11,x74,addrVal small,addrVal (a.effective idx).toNat_lt])
  have b87 : s87.mem.read = s.mem.read := by rw [m81];exact b81
  exact ⟨_,
    h87,
    ((p74.join p78).join p81),
    b87,
    (by rw [r81, r78 .rdi (by decide), r74 .rdi (by decide), grdi]),
    (by rw [r81, r78 .rcx (by decide), r74 .rcx (by decide), grcx]),
    (by rw [r81, r78 .r8 (by decide), r74 .r8 (by decide), gr8]),
    (by rw [r81, r78 .rsi (by decide), r74 .rsi (by decide), grsi]),
    (by rw [r81, r78 .rdx (by decide), r74 .rdx (by decide), grdx]),
    (by rw [r81, x78])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
