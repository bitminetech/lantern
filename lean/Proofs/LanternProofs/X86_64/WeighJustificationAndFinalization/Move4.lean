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

def move4Log (e : Env) (_a : Args) : Log := [
    entry e 438 i438,
    entry e 442 i442]

def move4Data (_e : Env) (a : Args) : List DataAccess := [
    rd (cell a 10) 8,
    wr (cell a 5) 8]


theorem runMove4 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (cell a 10) = (a.words 10).toNat)
    (h : Ready e a s 438)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 446 ∧
      Segment e s t (move4Log e a) (move4Data e a) ∧
      Wrote s.mem.read t.mem.read (cell a 5) 8 ((a.words 10).toNat) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r11 = addr (header a) := by
  let s438 := s
  have h438 : Ready e a s438 438 := h
  have b438 : s438.mem.read = s.mem.read := rfl
  generalize st438 : step i438 s438 = s442
  obtain ⟨pc438,l438,df438,m438,d438,r438⟩ := exec438 h438.live st438.symm
  have loc438 : s438.regs.get .r11 + 80 = addr (cell a 10) := by rw [gr11];apply plusAddr (y:=80);unfold cell;omega
  erw [loc438] at d438
  have p438 := single ha h438 i438 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st438.symm
    (xs:=[rd (cell a 10) 8]) (by simp [accessOf,dataAccesses,operandAccess,i438,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc438)
  have h442 : Ready e a s442 442 := h438.move pc438 l438 df438 m438 .rax (by simp [sysvCalleeSaved])
    r438 (by rw [r438 _ (by decide)];exact h438.slot)
  have x438 : s442.regs.get .rax = addr ((a.words 10).toNat) := by exact d438.trans (readWord (s:=s438) (cellSpan he 10 (by decide)).fit (show u64At s438.mem.read (cell a 10) = (a.words 10).toNat from by rw [b438];exact load))
  have b442 : s442.mem.read = s.mem.read := by rw [m438]
  generalize st442 : step i442 s442 = s446
  obtain ⟨pc442,l442,df442,m442,r442⟩ := exec442 h442.live st442.symm
  have loc442 : s442.regs.get .r11 + 40 = addr (cell a 5) := by rw [r438 .r11 (by decide),gr11];apply plusAddr (y:=40);unfold cell;omega
  erw [loc442] at m442
  have p442 := single ha h442 i442 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st442.symm
    (xs:=[wr (cell a 5) 8]) (by simp [accessOf,dataAccesses,operandAccess,i442,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc442)
  obtain ⟨fr442,data442,same442⟩ := publish (t:=s446) h442.frame (cellSpan he 5 (by decide)).fit
    (cellSpan he 5 (by decide)).wr (n:=(a.words 10).toNat) (a.words 10).toNat_lt (by rw [m442,x438])
  have wr442 : Wrote s442.mem.read s446.mem.read (cell a 5) 8 ((a.words 10).toNat) := ⟨data442.2,same442⟩
  have h446 : Ready e a s446 446 := h442.store pc442 l442 df442 r442 fr442 rfl
  rw [b442] at wr442
  have b446 := wr442
  exact ⟨_,
    h446,
    (p438.join p442),
    b446,
    (by rw [r442, r438 .rdi (by decide), grdi]),
    (by rw [r442, r438 .rdx (by decide), grdx]),
    (by rw [r442, r438 .r8 (by decide), gr8]),
    (by rw [r442, r438 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
