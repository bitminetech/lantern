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
def forkLog (e : Env) (a : Args) : Log := [
    entry e 219 i219,
    entry e 222 (i222 a.mode),
    entry e 227 i227,
    entry e 230 i230]

def forkData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runFork (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 219)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (stake a))
    (grax : s.regs.get .rax = addr (adjusted a)) :
    ∃ t, Ready e a t (if modern a.fork = false then 263 else 232) ∧
      Segment e s t (forkLog e a) (forkData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (stake a) ∧
      t.regs.get .r10 = addr (adjusted a) := by
  let s219 := s
  have h219 : Ready e a s219 219 := h
  have b219 : s219.mem.read = s.mem.read := rfl
  generalize st219 : step i219 s219 = s222
  obtain ⟨pc219,l219,df219,m219,d219,r219⟩ := exec219 h219.live st219.symm
  have p219 := single ha h219 i219 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st219.symm (xs:=[]) rfl
  have h222 : Ready e a s222 222 := h219.move pc219 l219 df219 m219 .r10 (by simp [sysvCalleeSaved])
    r219 (by rw [r219 _ (by decide)];exact h219.slot)
  have x219 : s222.regs.get .r10 = addr (adjusted a) := by rw [d219,grax]
  have b222 : s222.mem.read = s.mem.read := by rw [m219]
  generalize st222 : step (i222 a.mode) s222 = s227
  obtain ⟨pc222,l222,df222,m222,d222,r222⟩ := exec222 a.mode h222.live st222.symm
  have p222 := single ha h222 (i222 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st222.symm (xs:=[]) rfl
  have h227 : Ready e a s227 227 := h222.move pc222 l222 df222 m222 .rdx (by simp [sysvCalleeSaved])
    r222 (by rw [r222 _ (by decide)];exact h222.slot)
  have x222 : s227.regs.get .rdx = addr (forkBit a) := by rw [d222];unfold forkBit;unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  have b227 : s227.mem.read = s.mem.read := by rw [m222];exact b222
  generalize st227 : step i227 s227 = s230
  obtain ⟨pc227,l227,df227,m227,zf227,r227⟩ := exec227 h227.live st227.symm
  have p227 := single ha h227 i227 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st227.symm (xs:=[]) rfl
  have h230 : Ready e a s230 230 := h227.store pc227 l227 df227 r227 (by unfold Frame;rw [m227];exact h227.frame) rfl
  have b230 : s230.mem.read = s.mem.read := by rw [m227];exact b227
  obtain ⟨s232,h232,p230,m230,r230⟩ := branch230 ha h230 (modern a.fork = false) (by
      simp only [Cc.eval,zf227];rw [x222];rw [beq_iff_eq];exact forkZero a)
  have b232 : s232.mem.read = s.mem.read := by rw [m230];exact b230
  exact ⟨_,
    h232,
    (((p219.join p222).join p227).join p230),
    b232,
    (by rw [r230, r227, r222 .rdi (by decide), r219 .rdi (by decide), grdi]),
    (by rw [r230, r227, r222 .rcx (by decide), r219 .rcx (by decide), grcx]),
    (by rw [r230, r227, r222 .r11 (by decide), r219 .r11 (by decide), gr11]),
    (by rw [r230, r227, r222 .r10 (by decide), x219])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
