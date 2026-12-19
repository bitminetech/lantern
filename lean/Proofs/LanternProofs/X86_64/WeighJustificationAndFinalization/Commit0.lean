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

def commit0Log (e : Env) (_a : Args) : Log := [
    entry e 364 i364,
    entry e 367 i367]

def commit0Data (_e : Env) (a : Args) : List DataAccess := [
    rd (cell a (finalIndex a+0)) 8,
    wr (cell a 11) 8]


theorem runCommit0 (ha : admitted e m a) (he : Entry m a)
    (ok : source a ≠ 0)
    (load : u64At s.mem.read (cell a (finalIndex a+0)) = (a.words (finalIndex a+0)).toNat)
    (h : Ready e a s 364)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (source a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 371 ∧
      Segment e s t (commit0Log e a) (commit0Data e a) ∧
      Wrote s.mem.read t.mem.read (cell a 11) 8 ((a.words (finalIndex a+0)).toNat) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (source a) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s364 := s
  have h364 : Ready e a s364 364 := h
  have b364 : s364.mem.read = s.mem.read := rfl
  generalize st364 : step i364 s364 = s367
  obtain ⟨pc364,l364,df364,m364,d364,r364⟩ := exec364 h364.live st364.symm
  have loc364 : s364.regs.get .rsi = addr (cell a (finalIndex a+0)) := by rw [grsi];rw [srcEq ok];rfl
  erw [loc364] at d364
  have p364 := single ha h364 i364 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st364.symm
    (xs:=[rd (cell a (finalIndex a+0)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i364,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc364)
  have h367 : Ready e a s367 367 := h364.move pc364 l364 df364 m364 .rax (by simp [sysvCalleeSaved])
    r364 (by rw [r364 _ (by decide)];exact h364.slot)
  have x364 : s367.regs.get .rax = addr ((a.words (finalIndex a+0)).toNat) := by exact d364.trans (readWord (s:=s364) (cellSpan he (finalIndex a+0) (by have := srcOK ok;omega)).fit (show u64At s364.mem.read (cell a (finalIndex a+0)) = (a.words (finalIndex a+0)).toNat from by rw [b364];exact load))
  have b367 : s367.mem.read = s.mem.read := by rw [m364]
  generalize st367 : step i367 s367 = s371
  obtain ⟨pc367,l367,df367,m367,r367⟩ := exec367 h367.live st367.symm
  have loc367 : s367.regs.get .r11 + 88 = addr (cell a 11) := by rw [r364 .r11 (by decide),gr11];apply plusAddr (y:=88);unfold cell;omega
  erw [loc367] at m367
  have p367 := single ha h367 i367 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st367.symm
    (xs:=[wr (cell a 11) 8]) (by simp [accessOf,dataAccesses,operandAccess,i367,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc367)
  obtain ⟨fr367,data367,same367⟩ := publish (t:=s371) h367.frame (cellSpan he 11 (by decide)).fit
    (cellSpan he 11 (by decide)).wr (n:=(a.words (finalIndex a+0)).toNat) (a.words (finalIndex a+0)).toNat_lt (by rw [m367,x364])
  have wr367 : Wrote s367.mem.read s371.mem.read (cell a 11) 8 ((a.words (finalIndex a+0)).toNat) := ⟨data367.2,same367⟩
  have h371 : Ready e a s371 371 := h367.store pc367 l367 df367 r367 fr367 rfl
  rw [b367] at wr367
  have b371 := wr367
  exact ⟨_,
    h371,
    (p364.join p367),
    b371,
    (by rw [r367, r364 .rdi (by decide), grdi]),
    (by rw [r367, r364 .rsi (by decide), grsi]),
    (by rw [r367, r364 .rdx (by decide), grdx]),
    (by rw [r367, r364 .r8 (by decide), gr8]),
    (by rw [r367, r364 .r10 (by decide), gr10]),
    (by rw [r367, r364 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
