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

def move3Log (e : Env) (_a : Args) : Log := [
    entry e 430 i430,
    entry e 434 i434]

def move3Data (_e : Env) (a : Args) : List DataAccess := [
    rd (cell a 9) 8,
    wr (cell a 4) 8]


theorem runMove3 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (cell a 9) = (a.words 9).toNat)
    (h : Ready e a s 430)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 438 ∧
      Segment e s t (move3Log e a) (move3Data e a) ∧
      Wrote s.mem.read t.mem.read (cell a 4) 8 ((a.words 9).toNat) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r11 = addr (header a) := by
  let s430 := s
  have h430 : Ready e a s430 430 := h
  have b430 : s430.mem.read = s.mem.read := rfl
  generalize st430 : step i430 s430 = s434
  obtain ⟨pc430,l430,df430,m430,d430,r430⟩ := exec430 h430.live st430.symm
  have loc430 : s430.regs.get .r11 + 72 = addr (cell a 9) := by rw [gr11];apply plusAddr (y:=72);unfold cell;omega
  erw [loc430] at d430
  have p430 := single ha h430 i430 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st430.symm
    (xs:=[rd (cell a 9) 8]) (by simp [accessOf,dataAccesses,operandAccess,i430,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc430)
  have h434 : Ready e a s434 434 := h430.move pc430 l430 df430 m430 .rax (by simp [sysvCalleeSaved])
    r430 (by rw [r430 _ (by decide)];exact h430.slot)
  have x430 : s434.regs.get .rax = addr ((a.words 9).toNat) := by exact d430.trans (readWord (s:=s430) (cellSpan he 9 (by decide)).fit (show u64At s430.mem.read (cell a 9) = (a.words 9).toNat from by rw [b430];exact load))
  have b434 : s434.mem.read = s.mem.read := by rw [m430]
  generalize st434 : step i434 s434 = s438
  obtain ⟨pc434,l434,df434,m434,r434⟩ := exec434 h434.live st434.symm
  have loc434 : s434.regs.get .r11 + 32 = addr (cell a 4) := by rw [r430 .r11 (by decide),gr11];apply plusAddr (y:=32);unfold cell;omega
  erw [loc434] at m434
  have p434 := single ha h434 i434 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st434.symm
    (xs:=[wr (cell a 4) 8]) (by simp [accessOf,dataAccesses,operandAccess,i434,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc434)
  obtain ⟨fr434,data434,same434⟩ := publish (t:=s438) h434.frame (cellSpan he 4 (by decide)).fit
    (cellSpan he 4 (by decide)).wr (n:=(a.words 9).toNat) (a.words 9).toNat_lt (by rw [m434,x430])
  have wr434 : Wrote s434.mem.read s438.mem.read (cell a 4) 8 ((a.words 9).toNat) := ⟨data434.2,same434⟩
  have h438 : Ready e a s438 438 := h434.store pc434 l434 df434 r434 fr434 rfl
  rw [b434] at wr434
  have b438 := wr434
  exact ⟨_,
    h438,
    (p430.join p434),
    b438,
    (by rw [r434, r430 .rdi (by decide), grdi]),
    (by rw [r434, r430 .rdx (by decide), grdx]),
    (by rw [r434, r430 .r8 (by decide), gr8]),
    (by rw [r434, r430 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
