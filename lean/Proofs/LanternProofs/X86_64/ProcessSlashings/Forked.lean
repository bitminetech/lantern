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
def forkedLog (e : Env) (_a : Args) : Log := [
    entry e 371 i371,
    entry e 374 i374]

def forkedData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runForked (ha : admitted e m a) (_he : Entry m a)
    (ok : safe a)
    (h : Ready e a s 371)
    (grcx : s.regs.get .rcx = addr (a.out))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (due a))
    (gr9 : s.regs.get .r9 = addr (cell a idx))
    (gr10 : s.regs.get .r10 = addr (rate a))
    (gr11 : s.regs.get .r11 = addr (divisor a))
    (grax : s.regs.get .rax = addr (product a idx))
    (grdx : s.regs.get .rdx = addr (product a idx / 2^64)) :
    ∃ t, Ready e a t (if modern a.fork = true then 392 else 376) ∧
      Segment e s t (forkedLog e a) (forkedData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rdi = addr (due a) ∧
      t.regs.get .r9 = addr (cell a idx) ∧
      t.regs.get .r10 = addr (rate a) ∧
      t.regs.get .r11 = addr (divisor a) ∧
      t.regs.get .rax = addr (product a idx) ∧
      t.regs.get .rdx = addr (product a idx / 2^64) := by
  let s371 := s
  have h371 : Ready e a s371 371 := h
  have b371 : s371.mem.read = s.mem.read := rfl
  generalize st371 : step i371 s371 = s374
  obtain ⟨pc371,l371,df371,m371,zf371,r371⟩ := exec371 h371.live st371.symm
  have p371 := single ha h371 i371 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st371.symm (xs:=[]) rfl
  have h374 : Ready e a s374 374 := h371.store pc371 l371 df371 r371 (by unfold Frame;rw [m371];exact h371.frame) rfl
  have b374 : s374.mem.read = s.mem.read := by rw [m371]
  obtain ⟨s376,h376,p374,m374,r374⟩ := branch374 ha h374 (modern a.fork = true) (by
      simp only [Cc.eval,zf371];rw [gr11];rw [beq_iff_eq];exact divisorZero a ok)
  have b376 : s376.mem.read = s.mem.read := by rw [m374];exact b374
  exact ⟨_,
    h376,
    (p371.join p374),
    b376,
    (by rw [r374, r371, grcx]),
    (by rw [r374, r371, grsi]),
    (by rw [r374, r371, gr8]),
    (by rw [r374, r371, grdi]),
    (by rw [r374, r371, gr9]),
    (by rw [r374, r371, gr10]),
    (by rw [r374, r371, gr11]),
    (by rw [r374, r371, grax]),
    (by rw [r374, r371, grdx])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
