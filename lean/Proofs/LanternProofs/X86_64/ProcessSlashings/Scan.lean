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
def scanLog (e : Env) (_a : Args) : Log := [
    entry e 306 i306,
    entry e 309 i309]

def scanData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runScan (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 306)
    (grcx : s.regs.get .rcx = addr (a.out))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (due a))
    (gr9 : s.regs.get .r9 = addr (cell a idx))
    (gr10 : s.regs.get .r10 = addr (rate a))
    (gr11 : s.regs.get .r11 = addr (divisor a)) :
    ∃ t, Ready e a t (if a.validators - idx = 0 then 426 else 311) ∧
      Segment e s t (scanLog e a) (scanData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rdi = addr (due a) ∧
      t.regs.get .r9 = addr (cell a idx) ∧
      t.regs.get .r10 = addr (rate a) ∧
      t.regs.get .r11 = addr (divisor a) := by
  let s306 := s
  have h306 : Ready e a s306 306 := h
  have b306 : s306.mem.read = s.mem.read := rfl
  generalize st306 : step i306 s306 = s309
  obtain ⟨pc306,l306,df306,m306,zf306,r306⟩ := exec306 h306.live st306.symm
  have p306 := single ha h306 i306 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st306.symm (xs:=[]) rfl
  have h309 : Ready e a s309 309 := h306.store pc306 l306 df306 r306 (by unfold Frame;rw [m306];exact h306.frame) rfl
  have b309 : s309.mem.read = s.mem.read := by rw [m306]
  obtain ⟨s311,h311,p309,m309,r309⟩ := branch309 ha h309 (a.validators - idx = 0) (by
      simp only [Cc.eval,zf306];rw [gr8];rw [beq_iff_eq];exact addrZero (leftLt he idx))
  have b311 : s311.mem.read = s.mem.read := by rw [m309];exact b309
  exact ⟨_,
    h311,
    (p306.join p309),
    b311,
    (by rw [r309, r306, grcx]),
    (by rw [r309, r306, grsi]),
    (by rw [r309, r306, gr8]),
    (by rw [r309, r306, grdi]),
    (by rw [r309, r306, gr9]),
    (by rw [r309, r306, gr10]),
    (by rw [r309, r306, gr11])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
