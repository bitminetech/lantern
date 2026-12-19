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

def commit2Log (e : Env) (_a : Args) : Log := [
    entry e 379 i379,
    entry e 383 i383]

def commit2Data (_e : Env) (a : Args) : List DataAccess := [
    rd (cell a (finalIndex a+2)) 8,
    wr (cell a 13) 8]


theorem runCommit2 (ha : admitted e m a) (he : Entry m a)
    (ok : source a ≠ 0)
    (load : u64At s.mem.read (cell a (finalIndex a+2)) = (a.words (finalIndex a+2)).toNat)
    (h : Ready e a s 379)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (source a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 387 ∧
      Segment e s t (commit2Log e a) (commit2Data e a) ∧
      Wrote s.mem.read t.mem.read (cell a 13) 8 ((a.words (finalIndex a+2)).toNat) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (source a) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s379 := s
  have h379 : Ready e a s379 379 := h
  have b379 : s379.mem.read = s.mem.read := rfl
  generalize st379 : step i379 s379 = s383
  obtain ⟨pc379,l379,df379,m379,d379,r379⟩ := exec379 h379.live st379.symm
  have loc379 : s379.regs.get .rsi + 16 = addr (cell a (finalIndex a+2)) := by rw [grsi];rw [srcEq ok];apply plusAddr (y:=16);unfold cell;omega
  erw [loc379] at d379
  have p379 := single ha h379 i379 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st379.symm
    (xs:=[rd (cell a (finalIndex a+2)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i379,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc379)
  have h383 : Ready e a s383 383 := h379.move pc379 l379 df379 m379 .rax (by simp [sysvCalleeSaved])
    r379 (by rw [r379 _ (by decide)];exact h379.slot)
  have x379 : s383.regs.get .rax = addr ((a.words (finalIndex a+2)).toNat) := by exact d379.trans (readWord (s:=s379) (cellSpan he (finalIndex a+2) (by have := srcOK ok;omega)).fit (show u64At s379.mem.read (cell a (finalIndex a+2)) = (a.words (finalIndex a+2)).toNat from by rw [b379];exact load))
  have b383 : s383.mem.read = s.mem.read := by rw [m379]
  generalize st383 : step i383 s383 = s387
  obtain ⟨pc383,l383,df383,m383,r383⟩ := exec383 h383.live st383.symm
  have loc383 : s383.regs.get .r11 + 104 = addr (cell a 13) := by rw [r379 .r11 (by decide),gr11];apply plusAddr (y:=104);unfold cell;omega
  erw [loc383] at m383
  have p383 := single ha h383 i383 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st383.symm
    (xs:=[wr (cell a 13) 8]) (by simp [accessOf,dataAccesses,operandAccess,i383,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc383)
  obtain ⟨fr383,data383,same383⟩ := publish (t:=s387) h383.frame (cellSpan he 13 (by decide)).fit
    (cellSpan he 13 (by decide)).wr (n:=(a.words (finalIndex a+2)).toNat) (a.words (finalIndex a+2)).toNat_lt (by rw [m383,x379])
  have wr383 : Wrote s383.mem.read s387.mem.read (cell a 13) 8 ((a.words (finalIndex a+2)).toNat) := ⟨data383.2,same383⟩
  have h387 : Ready e a s387 387 := h383.store pc383 l383 df383 r383 fr383 rfl
  rw [b383] at wr383
  have b387 := wr383
  exact ⟨_,
    h387,
    (p379.join p383),
    b387,
    (by rw [r383, r379 .rdi (by decide), grdi]),
    (by rw [r383, r379 .rsi (by decide), grsi]),
    (by rw [r383, r379 .rdx (by decide), grdx]),
    (by rw [r383, r379 .r8 (by decide), gr8]),
    (by rw [r383, r379 .r10 (by decide), gr10]),
    (by rw [r383, r379 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
