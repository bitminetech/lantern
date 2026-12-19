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

def commit1Log (e : Env) (_a : Args) : Log := [
    entry e 371 i371,
    entry e 375 i375]

def commit1Data (_e : Env) (a : Args) : List DataAccess := [
    rd (cell a (finalIndex a+1)) 8,
    wr (cell a 12) 8]


theorem runCommit1 (ha : admitted e m a) (he : Entry m a)
    (ok : source a ≠ 0)
    (load : u64At s.mem.read (cell a (finalIndex a+1)) = (a.words (finalIndex a+1)).toNat)
    (h : Ready e a s 371)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (source a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 379 ∧
      Segment e s t (commit1Log e a) (commit1Data e a) ∧
      Wrote s.mem.read t.mem.read (cell a 12) 8 ((a.words (finalIndex a+1)).toNat) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (source a) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s371 := s
  have h371 : Ready e a s371 371 := h
  have b371 : s371.mem.read = s.mem.read := rfl
  generalize st371 : step i371 s371 = s375
  obtain ⟨pc371,l371,df371,m371,d371,r371⟩ := exec371 h371.live st371.symm
  have loc371 : s371.regs.get .rsi + 8 = addr (cell a (finalIndex a+1)) := by rw [grsi];rw [srcEq ok];apply plusAddr (y:=8);unfold cell;omega
  erw [loc371] at d371
  have p371 := single ha h371 i371 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st371.symm
    (xs:=[rd (cell a (finalIndex a+1)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i371,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc371)
  have h375 : Ready e a s375 375 := h371.move pc371 l371 df371 m371 .rax (by simp [sysvCalleeSaved])
    r371 (by rw [r371 _ (by decide)];exact h371.slot)
  have x371 : s375.regs.get .rax = addr ((a.words (finalIndex a+1)).toNat) := by exact d371.trans (readWord (s:=s371) (cellSpan he (finalIndex a+1) (by have := srcOK ok;omega)).fit (show u64At s371.mem.read (cell a (finalIndex a+1)) = (a.words (finalIndex a+1)).toNat from by rw [b371];exact load))
  have b375 : s375.mem.read = s.mem.read := by rw [m371]
  generalize st375 : step i375 s375 = s379
  obtain ⟨pc375,l375,df375,m375,r375⟩ := exec375 h375.live st375.symm
  have loc375 : s375.regs.get .r11 + 96 = addr (cell a 12) := by rw [r371 .r11 (by decide),gr11];apply plusAddr (y:=96);unfold cell;omega
  erw [loc375] at m375
  have p375 := single ha h375 i375 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st375.symm
    (xs:=[wr (cell a 12) 8]) (by simp [accessOf,dataAccesses,operandAccess,i375,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc375)
  obtain ⟨fr375,data375,same375⟩ := publish (t:=s379) h375.frame (cellSpan he 12 (by decide)).fit
    (cellSpan he 12 (by decide)).wr (n:=(a.words (finalIndex a+1)).toNat) (a.words (finalIndex a+1)).toNat_lt (by rw [m375,x371])
  have wr375 : Wrote s375.mem.read s379.mem.read (cell a 12) 8 ((a.words (finalIndex a+1)).toNat) := ⟨data375.2,same375⟩
  have h379 : Ready e a s379 379 := h375.store pc375 l375 df375 r375 fr375 rfl
  rw [b375] at wr375
  have b379 := wr375
  exact ⟨_,
    h379,
    (p371.join p375),
    b379,
    (by rw [r375, r371 .rdi (by decide), grdi]),
    (by rw [r375, r371 .rsi (by decide), grsi]),
    (by rw [r375, r371 .rdx (by decide), grdx]),
    (by rw [r375, r371 .r8 (by decide), gr8]),
    (by rw [r375, r371 .r10 (by decide), gr10]),
    (by rw [r375, r371 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
