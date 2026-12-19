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

def move2Log (e : Env) (_a : Args) : Log := [
    entry e 422 i422,
    entry e 426 i426]

def move2Data (_e : Env) (a : Args) : List DataAccess := [
    rd (cell a 8) 8,
    wr (cell a 3) 8]


theorem runMove2 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (cell a 8) = (a.words 8).toNat)
    (h : Ready e a s 422)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 430 ∧
      Segment e s t (move2Log e a) (move2Data e a) ∧
      Wrote s.mem.read t.mem.read (cell a 3) 8 ((a.words 8).toNat) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r11 = addr (header a) := by
  let s422 := s
  have h422 : Ready e a s422 422 := h
  have b422 : s422.mem.read = s.mem.read := rfl
  generalize st422 : step i422 s422 = s426
  obtain ⟨pc422,l422,df422,m422,d422,r422⟩ := exec422 h422.live st422.symm
  have loc422 : s422.regs.get .r11 + 64 = addr (cell a 8) := by rw [gr11];apply plusAddr (y:=64);unfold cell;omega
  erw [loc422] at d422
  have p422 := single ha h422 i422 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st422.symm
    (xs:=[rd (cell a 8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i422,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc422)
  have h426 : Ready e a s426 426 := h422.move pc422 l422 df422 m422 .rax (by simp [sysvCalleeSaved])
    r422 (by rw [r422 _ (by decide)];exact h422.slot)
  have x422 : s426.regs.get .rax = addr ((a.words 8).toNat) := by exact d422.trans (readWord (s:=s422) (cellSpan he 8 (by decide)).fit (show u64At s422.mem.read (cell a 8) = (a.words 8).toNat from by rw [b422];exact load))
  have b426 : s426.mem.read = s.mem.read := by rw [m422]
  generalize st426 : step i426 s426 = s430
  obtain ⟨pc426,l426,df426,m426,r426⟩ := exec426 h426.live st426.symm
  have loc426 : s426.regs.get .r11 + 24 = addr (cell a 3) := by rw [r422 .r11 (by decide),gr11];apply plusAddr (y:=24);unfold cell;omega
  erw [loc426] at m426
  have p426 := single ha h426 i426 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st426.symm
    (xs:=[wr (cell a 3) 8]) (by simp [accessOf,dataAccesses,operandAccess,i426,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc426)
  obtain ⟨fr426,data426,same426⟩ := publish (t:=s430) h426.frame (cellSpan he 3 (by decide)).fit
    (cellSpan he 3 (by decide)).wr (n:=(a.words 8).toNat) (a.words 8).toNat_lt (by rw [m426,x422])
  have wr426 : Wrote s426.mem.read s430.mem.read (cell a 3) 8 ((a.words 8).toNat) := ⟨data426.2,same426⟩
  have h430 : Ready e a s430 430 := h426.store pc426 l426 df426 r426 fr426 rfl
  rw [b426] at wr426
  have b430 := wr426
  exact ⟨_,
    h430,
    (p422.join p426),
    b430,
    (by rw [r426, r422 .rdi (by decide), grdi]),
    (by rw [r426, r422 .rdx (by decide), grdx]),
    (by rw [r426, r422 .r8 (by decide), gr8]),
    (by rw [r426, r422 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
