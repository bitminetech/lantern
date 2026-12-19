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
def balanceLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 392 i392,
    entry e 395 i395,
    entry e 398 i398]

def balanceData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (cell a idx) 8]


theorem runBalance (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (cell a idx) = bal xs idx)
    (hi : idx < a.validators)
    (good : valid a idx)
    (h : Ready e a s 392)
    (grcx : s.regs.get .rcx = addr (a.out))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (due a))
    (gr9 : s.regs.get .r9 = addr (cell a idx))
    (gr10 : s.regs.get .r10 = addr (rate a))
    (gr11 : s.regs.get .r11 = addr (divisor a))
    (grax : s.regs.get .rax = addr (penalty a idx)) :
    ∃ t, Ready e a t (if penalty a idx ≤ bal xs idx then 403 else 400) ∧
      Segment e s t (balanceLog e a idx) (balanceData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rdi = addr (due a) ∧
      t.regs.get .r9 = addr (cell a idx) ∧
      t.regs.get .r10 = addr (rate a) ∧
      t.regs.get .r11 = addr (divisor a) ∧
      t.regs.get .rax = addr (penalty a idx) ∧
      t.regs.get .rdx = addr (bal xs idx) := by
  let s392 := s
  have h392 : Ready e a s392 392 := h
  have b392 : s392.mem.read = s.mem.read := rfl
  generalize st392 : step i392 s392 = s395
  obtain ⟨pc392,l392,df392,m392,d392,r392⟩ := exec392 h392.live st392.symm
  have loc392 : s392.regs.get .r9 = addr (cell a idx) := by rw [gr9]
  erw [loc392] at d392
  have p392 := single ha h392 i392 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st392.symm
    (xs:=[rd (cell a idx) 8]) (by simp [accessOf,dataAccesses,operandAccess,i392,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc392)
  have h395 : Ready e a s395 395 := h392.move pc392 l392 df392 m392 .rdx (by simp [sysvCalleeSaved])
    r392 (by rw [r392 _ (by decide)];exact h392.slot)
  have x392 : s395.regs.get .rdx = addr (bal xs idx) := by exact d392.trans (readWord (s:=s392) (cellSpan he hi).fit (show u64At s392.mem.read (cell a idx) = bal xs idx from by rw [b392];exact load))
  have b395 : s395.mem.read = s.mem.read := by rw [m392]
  generalize st395 : step i395 s395 = s398
  obtain ⟨pc395,l395,df395,m395,cf395,zf395,r395⟩ := exec395 h395.live st395.symm
  have p395 := single ha h395 i395 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st395.symm (xs:=[]) rfl
  have h398 : Ready e a s398 398 := h395.store pc395 l395 df395 r395 (by unfold Frame;rw [m395];exact h395.frame) rfl
  have b398 : s398.mem.read = s.mem.read := by rw [m395];exact b395
  obtain ⟨s400,h400,p398,m398,r398⟩ := branch398 ha h398 (penalty a idx ≤ bal xs idx) (by
      simp [Cc.eval,cf395];rw [x392,r392 .rax (by decide),grax,addrVal (balLt xs idx),addrVal good.2])
  have b400 : s400.mem.read = s.mem.read := by rw [m398];exact b398
  exact ⟨_,
    h400,
    ((p392.join p395).join p398),
    b400,
    (by rw [r398, r395, r392 .rcx (by decide), grcx]),
    (by rw [r398, r395, r392 .rsi (by decide), grsi]),
    (by rw [r398, r395, r392 .r8 (by decide), gr8]),
    (by rw [r398, r395, r392 .rdi (by decide), grdi]),
    (by rw [r398, r395, r392 .r9 (by decide), gr9]),
    (by rw [r398, r395, r392 .r10 (by decide), gr10]),
    (by rw [r398, r395, r392 .r11 (by decide), gr11]),
    (by rw [r398, r395, r392 .rax (by decide), grax]),
    (by rw [r398, r395, x392])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
