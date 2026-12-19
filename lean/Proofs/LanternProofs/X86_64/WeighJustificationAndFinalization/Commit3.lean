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

def commit3Log (e : Env) (_a : Args) : Log := [
    entry e 387 i387,
    entry e 391 i391]

def commit3Data (_e : Env) (a : Args) : List DataAccess := [
    rd (cell a (finalIndex a+3)) 8,
    wr (cell a 14) 8]


theorem runCommit3 (ha : admitted e m a) (he : Entry m a)
    (ok : source a ≠ 0)
    (load : u64At s.mem.read (cell a (finalIndex a+3)) = (a.words (finalIndex a+3)).toNat)
    (h : Ready e a s 387)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (source a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 395 ∧
      Segment e s t (commit3Log e a) (commit3Data e a) ∧
      Wrote s.mem.read t.mem.read (cell a 14) 8 ((a.words (finalIndex a+3)).toNat) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (source a) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s387 := s
  have h387 : Ready e a s387 387 := h
  have b387 : s387.mem.read = s.mem.read := rfl
  generalize st387 : step i387 s387 = s391
  obtain ⟨pc387,l387,df387,m387,d387,r387⟩ := exec387 h387.live st387.symm
  have loc387 : s387.regs.get .rsi + 24 = addr (cell a (finalIndex a+3)) := by rw [grsi];rw [srcEq ok];apply plusAddr (y:=24);unfold cell;omega
  erw [loc387] at d387
  have p387 := single ha h387 i387 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st387.symm
    (xs:=[rd (cell a (finalIndex a+3)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i387,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc387)
  have h391 : Ready e a s391 391 := h387.move pc387 l387 df387 m387 .rax (by simp [sysvCalleeSaved])
    r387 (by rw [r387 _ (by decide)];exact h387.slot)
  have x387 : s391.regs.get .rax = addr ((a.words (finalIndex a+3)).toNat) := by exact d387.trans (readWord (s:=s387) (cellSpan he (finalIndex a+3) (by have := srcOK ok;omega)).fit (show u64At s387.mem.read (cell a (finalIndex a+3)) = (a.words (finalIndex a+3)).toNat from by rw [b387];exact load))
  have b391 : s391.mem.read = s.mem.read := by rw [m387]
  generalize st391 : step i391 s391 = s395
  obtain ⟨pc391,l391,df391,m391,r391⟩ := exec391 h391.live st391.symm
  have loc391 : s391.regs.get .r11 + 112 = addr (cell a 14) := by rw [r387 .r11 (by decide),gr11];apply plusAddr (y:=112);unfold cell;omega
  erw [loc391] at m391
  have p391 := single ha h391 i391 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st391.symm
    (xs:=[wr (cell a 14) 8]) (by simp [accessOf,dataAccesses,operandAccess,i391,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc391)
  obtain ⟨fr391,data391,same391⟩ := publish (t:=s395) h391.frame (cellSpan he 14 (by decide)).fit
    (cellSpan he 14 (by decide)).wr (n:=(a.words (finalIndex a+3)).toNat) (a.words (finalIndex a+3)).toNat_lt (by rw [m391,x387])
  have wr391 : Wrote s391.mem.read s395.mem.read (cell a 14) 8 ((a.words (finalIndex a+3)).toNat) := ⟨data391.2,same391⟩
  have h395 : Ready e a s395 395 := h391.store pc391 l391 df391 r391 fr391 rfl
  rw [b391] at wr391
  have b395 := wr391
  exact ⟨_,
    h395,
    (p387.join p391),
    b395,
    (by rw [r391, r387 .rdi (by decide), grdi]),
    (by rw [r391, r387 .rsi (by decide), grsi]),
    (by rw [r391, r387 .rdx (by decide), grdx]),
    (by rw [r391, r387 .r8 (by decide), gr8]),
    (by rw [r391, r387 .r10 (by decide), gr10]),
    (by rw [r391, r387 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
