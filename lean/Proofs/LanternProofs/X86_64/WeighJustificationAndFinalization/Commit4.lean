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

def commit4Log (e : Env) (_a : Args) : Log := [
    entry e 395 i395,
    entry e 399 i399]

def commit4Data (_e : Env) (a : Args) : List DataAccess := [
    rd (cell a (finalIndex a+4)) 8,
    wr (cell a 15) 8]


theorem runCommit4 (ha : admitted e m a) (he : Entry m a)
    (ok : source a ≠ 0)
    (load : u64At s.mem.read (cell a (finalIndex a+4)) = (a.words (finalIndex a+4)).toNat)
    (h : Ready e a s 395)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (source a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 403 ∧
      Segment e s t (commit4Log e a) (commit4Data e a) ∧
      Wrote s.mem.read t.mem.read (cell a 15) 8 ((a.words (finalIndex a+4)).toNat) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (source a) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (bits a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s395 := s
  have h395 : Ready e a s395 395 := h
  have b395 : s395.mem.read = s.mem.read := rfl
  generalize st395 : step i395 s395 = s399
  obtain ⟨pc395,l395,df395,m395,d395,r395⟩ := exec395 h395.live st395.symm
  have loc395 : s395.regs.get .rsi + 32 = addr (cell a (finalIndex a+4)) := by rw [grsi];rw [srcEq ok];apply plusAddr (y:=32);unfold cell;omega
  erw [loc395] at d395
  have p395 := single ha h395 i395 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st395.symm
    (xs:=[rd (cell a (finalIndex a+4)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i395,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc395)
  have h399 : Ready e a s399 399 := h395.move pc395 l395 df395 m395 .rax (by simp [sysvCalleeSaved])
    r395 (by rw [r395 _ (by decide)];exact h395.slot)
  have x395 : s399.regs.get .rax = addr ((a.words (finalIndex a+4)).toNat) := by exact d395.trans (readWord (s:=s395) (cellSpan he (finalIndex a+4) (by have := srcOK ok;omega)).fit (show u64At s395.mem.read (cell a (finalIndex a+4)) = (a.words (finalIndex a+4)).toNat from by rw [b395];exact load))
  have b399 : s399.mem.read = s.mem.read := by rw [m395]
  generalize st399 : step i399 s399 = s403
  obtain ⟨pc399,l399,df399,m399,r399⟩ := exec399 h399.live st399.symm
  have loc399 : s399.regs.get .r11 + 120 = addr (cell a 15) := by rw [r395 .r11 (by decide),gr11];apply plusAddr (y:=120);unfold cell;omega
  erw [loc399] at m399
  have p399 := single ha h399 i399 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st399.symm
    (xs:=[wr (cell a 15) 8]) (by simp [accessOf,dataAccesses,operandAccess,i399,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc399)
  obtain ⟨fr399,data399,same399⟩ := publish (t:=s403) h399.frame (cellSpan he 15 (by decide)).fit
    (cellSpan he 15 (by decide)).wr (n:=(a.words (finalIndex a+4)).toNat) (a.words (finalIndex a+4)).toNat_lt (by rw [m399,x395])
  have wr399 : Wrote s399.mem.read s403.mem.read (cell a 15) 8 ((a.words (finalIndex a+4)).toNat) := ⟨data399.2,same399⟩
  have h403 : Ready e a s403 403 := h399.store pc399 l399 df399 r399 fr399 rfl
  rw [b399] at wr399
  have b403 := wr399
  exact ⟨_,
    h403,
    (p395.join p399),
    b403,
    (by rw [r399, r395 .rdi (by decide), grdi]),
    (by rw [r399, r395 .rsi (by decide), grsi]),
    (by rw [r399, r395 .rdx (by decide), grdx]),
    (by rw [r399, r395 .r8 (by decide), gr8]),
    (by rw [r399, r395 .r10 (by decide), gr10]),
    (by rw [r399, r395 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
