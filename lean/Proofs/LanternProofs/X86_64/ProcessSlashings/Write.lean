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
def writeLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 403 i403,
    entry e 406 i406]

def writeData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    wr (cell a idx) 8]


theorem runWrite (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.validators)
    (h : Ready e a s 403)
    (grcx : s.regs.get .rcx = addr (a.out))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (due a))
    (gr9 : s.regs.get .r9 = addr (cell a idx))
    (gr10 : s.regs.get .r10 = addr (rate a))
    (gr11 : s.regs.get .r11 = addr (divisor a))
    (grdx : s.regs.get .rdx = addr (bal xs idx))
    (grax : s.regs.get .rax = addr (min (bal xs idx) (penalty a idx))) :
    ∃ t, Ready e a t 409 ∧
      Segment e s t (writeLog e a idx) (writeData e a idx) ∧
      Wrote s.mem.read t.mem.read (cell a idx) 8 (bal xs idx - penalty a idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rdi = addr (due a) ∧
      t.regs.get .r9 = addr (cell a idx) ∧
      t.regs.get .r10 = addr (rate a) ∧
      t.regs.get .r11 = addr (divisor a) := by
  let s403 := s
  have h403 : Ready e a s403 403 := h
  have b403 : s403.mem.read = s.mem.read := rfl
  generalize st403 : step i403 s403 = s406
  obtain ⟨pc403,l403,df403,m403,d403,r403⟩ := exec403 h403.live st403.symm
  have p403 := single ha h403 i403 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st403.symm (xs:=[]) rfl
  have h406 : Ready e a s406 406 := h403.move pc403 l403 df403 m403 .rdx (by simp [sysvCalleeSaved])
    r403 (by rw [r403 _ (by decide)];exact h403.slot)
  have x403 : s406.regs.get .rdx = addr (bal xs idx - penalty a idx) := by rw [d403,grdx,grax,debitDiff]
  have b406 : s406.mem.read = s.mem.read := by rw [m403]
  generalize st406 : step i406 s406 = s409
  obtain ⟨pc406,l406,df406,m406,r406⟩ := exec406 h406.live st406.symm
  have loc406 : s406.regs.get .r9 = addr (cell a idx) := by rw [r403 .r9 (by decide),gr9]
  erw [loc406] at m406
  have p406 := single ha h406 i406 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st406.symm
    (xs:=[wr (cell a idx) 8]) (by simp [accessOf,dataAccesses,operandAccess,i406,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc406)
  obtain ⟨fr406,data406,same406⟩ := publish (t:=s409) h406.frame (cellSpan he hi).fit
    (cellSpan he hi).wr (n:=bal xs idx - penalty a idx) (by have := balLt xs idx;omega) (by rw [m406,x403])
  have wr406 : Wrote s406.mem.read s409.mem.read (cell a idx) 8 (bal xs idx - penalty a idx) := ⟨data406.2,same406⟩
  have h409 : Ready e a s409 409 := h406.store pc406 l406 df406 r406 fr406 rfl
  rw [b406] at wr406
  have b409 := wr406
  exact ⟨_,
    h409,
    (p403.join p406),
    b409,
    (by rw [r406, r403 .rcx (by decide), grcx]),
    (by rw [r406, r403 .rsi (by decide), grsi]),
    (by rw [r406, r403 .r8 (by decide), gr8]),
    (by rw [r406, r403 .rdi (by decide), grdi]),
    (by rw [r406, r403 .r9 (by decide), gr9]),
    (by rw [r406, r403 .r10 (by decide), gr10]),
    (by rw [r406, r403 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
