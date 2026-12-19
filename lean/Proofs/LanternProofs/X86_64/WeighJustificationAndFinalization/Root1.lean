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

def root1Log (e : Env) (_a : Args) : Log := [
    entry e 489 i489,
    entry e 496 i496]

def root1Data (_e : Env) (a : Args) : List DataAccess := [
    rd (table a (rowIndex a) 1) 8,
    wr (cell a 8) 8]


theorem runRoot1 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (table a (rowIndex a) 1) = (a.roots (rowIndex a) 1).toNat)
    (h : Ready e a s 489)
    (grdx : s.regs.get .rdx = addr (rowBase a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 500 ∧
      Segment e s t (root1Log e a) (root1Data e a) ∧
      Wrote s.mem.read t.mem.read (cell a 8) 8 ((a.roots (rowIndex a) 1).toNat) ∧
      t.regs.get .rdx = addr (rowBase a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r11 = addr (header a) := by
  let s489 := s
  have h489 : Ready e a s489 489 := h
  have b489 : s489.mem.read = s.mem.read := rfl
  generalize st489 : step i489 s489 = s496
  obtain ⟨pc489,l489,df489,m489,d489,r489⟩ := exec489 h489.live st489.symm
  have loc489 : s489.regs.get .rdx + 192 = addr (table a (rowIndex a) 1) := by rw [grdx];apply plusAddr (y:=192);unfold rowBase table;omega
  erw [loc489] at d489
  have p489 := single ha h489 i489 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st489.symm
    (xs:=[rd (table a (rowIndex a) 1) 8]) (by simp [accessOf,dataAccesses,operandAccess,i489,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc489)
  have h496 : Ready e a s496 496 := h489.move pc489 l489 df489 m489 .rax (by simp [sysvCalleeSaved])
    r489 (by rw [r489 _ (by decide)];exact h489.slot)
  have x489 : s496.regs.get .rax = addr ((a.roots (rowIndex a) 1).toNat) := by exact d489.trans (readWord (s:=s489) (tableSpan he (rowIndex a) 1 (indexLt a) (by decide)).fit (show u64At s489.mem.read (table a (rowIndex a) 1) = (a.roots (rowIndex a) 1).toNat from by rw [b489];exact load))
  have b496 : s496.mem.read = s.mem.read := by rw [m489]
  generalize st496 : step i496 s496 = s500
  obtain ⟨pc496,l496,df496,m496,r496⟩ := exec496 h496.live st496.symm
  have loc496 : s496.regs.get .r11 + 64 = addr (cell a 8) := by rw [r489 .r11 (by decide),gr11];apply plusAddr (y:=64);unfold cell;omega
  erw [loc496] at m496
  have p496 := single ha h496 i496 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st496.symm
    (xs:=[wr (cell a 8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i496,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc496)
  obtain ⟨fr496,data496,same496⟩ := publish (t:=s500) h496.frame (cellSpan he 8 (by decide)).fit
    (cellSpan he 8 (by decide)).wr (n:=(a.roots (rowIndex a) 1).toNat) (a.roots (rowIndex a) 1).toNat_lt (by rw [m496,x489])
  have wr496 : Wrote s496.mem.read s500.mem.read (cell a 8) 8 ((a.roots (rowIndex a) 1).toNat) := ⟨data496.2,same496⟩
  have h500 : Ready e a s500 500 := h496.store pc496 l496 df496 r496 fr496 rfl
  rw [b496] at wr496
  have b500 := wr496
  exact ⟨_,
    h500,
    (p489.join p496),
    b500,
    (by rw [r496, r489 .rdx (by decide), grdx]),
    (by rw [r496, r489 .r8 (by decide), gr8]),
    (by rw [r496, r489 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
