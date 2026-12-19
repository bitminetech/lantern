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

def move1Log (e : Env) (_a : Args) : Log := [
    entry e 414 i414,
    entry e 418 i418]

def move1Data (_e : Env) (a : Args) : List DataAccess := [
    rd (cell a 7) 8,
    wr (cell a 2) 8]


theorem runMove1 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (cell a 7) = (a.words 7).toNat)
    (h : Ready e a s 414)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 422 ∧
      Segment e s t (move1Log e a) (move1Data e a) ∧
      Wrote s.mem.read t.mem.read (cell a 2) 8 ((a.words 7).toNat) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r11 = addr (header a) := by
  let s414 := s
  have h414 : Ready e a s414 414 := h
  have b414 : s414.mem.read = s.mem.read := rfl
  generalize st414 : step i414 s414 = s418
  obtain ⟨pc414,l414,df414,m414,d414,r414⟩ := exec414 h414.live st414.symm
  have loc414 : s414.regs.get .r11 + 56 = addr (cell a 7) := by rw [gr11];apply plusAddr (y:=56);unfold cell;omega
  erw [loc414] at d414
  have p414 := single ha h414 i414 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st414.symm
    (xs:=[rd (cell a 7) 8]) (by simp [accessOf,dataAccesses,operandAccess,i414,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc414)
  have h418 : Ready e a s418 418 := h414.move pc414 l414 df414 m414 .rax (by simp [sysvCalleeSaved])
    r414 (by rw [r414 _ (by decide)];exact h414.slot)
  have x414 : s418.regs.get .rax = addr ((a.words 7).toNat) := by exact d414.trans (readWord (s:=s414) (cellSpan he 7 (by decide)).fit (show u64At s414.mem.read (cell a 7) = (a.words 7).toNat from by rw [b414];exact load))
  have b418 : s418.mem.read = s.mem.read := by rw [m414]
  generalize st418 : step i418 s418 = s422
  obtain ⟨pc418,l418,df418,m418,r418⟩ := exec418 h418.live st418.symm
  have loc418 : s418.regs.get .r11 + 16 = addr (cell a 2) := by rw [r414 .r11 (by decide),gr11];apply plusAddr (y:=16);unfold cell;omega
  erw [loc418] at m418
  have p418 := single ha h418 i418 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st418.symm
    (xs:=[wr (cell a 2) 8]) (by simp [accessOf,dataAccesses,operandAccess,i418,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc418)
  obtain ⟨fr418,data418,same418⟩ := publish (t:=s422) h418.frame (cellSpan he 2 (by decide)).fit
    (cellSpan he 2 (by decide)).wr (n:=(a.words 7).toNat) (a.words 7).toNat_lt (by rw [m418,x414])
  have wr418 : Wrote s418.mem.read s422.mem.read (cell a 2) 8 ((a.words 7).toNat) := ⟨data418.2,same418⟩
  have h422 : Ready e a s422 422 := h418.store pc418 l418 df418 r418 fr418 rfl
  rw [b418] at wr418
  have b422 := wr418
  exact ⟨_,
    h422,
    (p414.join p418),
    b422,
    (by rw [r418, r414 .rdi (by decide), grdi]),
    (by rw [r418, r414 .rdx (by decide), grdx]),
    (by rw [r418, r414 .r8 (by decide), gr8]),
    (by rw [r418, r414 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
