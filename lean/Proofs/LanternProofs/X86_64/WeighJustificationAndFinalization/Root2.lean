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

def root2Log (e : Env) (_a : Args) : Log := [
    entry e 500 i500,
    entry e 507 i507]

def root2Data (_e : Env) (a : Args) : List DataAccess := [
    rd (table a (rowIndex a) 2) 8,
    wr (cell a 9) 8]


theorem runRoot2 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (table a (rowIndex a) 2) = (a.roots (rowIndex a) 2).toNat)
    (h : Ready e a s 500)
    (grdx : s.regs.get .rdx = addr (rowBase a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 511 ∧
      Segment e s t (root2Log e a) (root2Data e a) ∧
      Wrote s.mem.read t.mem.read (cell a 9) 8 ((a.roots (rowIndex a) 2).toNat) ∧
      t.regs.get .rdx = addr (rowBase a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r11 = addr (header a) := by
  let s500 := s
  have h500 : Ready e a s500 500 := h
  have b500 : s500.mem.read = s.mem.read := rfl
  generalize st500 : step i500 s500 = s507
  obtain ⟨pc500,l500,df500,m500,d500,r500⟩ := exec500 h500.live st500.symm
  have loc500 : s500.regs.get .rdx + 200 = addr (table a (rowIndex a) 2) := by rw [grdx];apply plusAddr (y:=200);unfold rowBase table;omega
  erw [loc500] at d500
  have p500 := single ha h500 i500 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st500.symm
    (xs:=[rd (table a (rowIndex a) 2) 8]) (by simp [accessOf,dataAccesses,operandAccess,i500,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc500)
  have h507 : Ready e a s507 507 := h500.move pc500 l500 df500 m500 .rax (by simp [sysvCalleeSaved])
    r500 (by rw [r500 _ (by decide)];exact h500.slot)
  have x500 : s507.regs.get .rax = addr ((a.roots (rowIndex a) 2).toNat) := by exact d500.trans (readWord (s:=s500) (tableSpan he (rowIndex a) 2 (indexLt a) (by decide)).fit (show u64At s500.mem.read (table a (rowIndex a) 2) = (a.roots (rowIndex a) 2).toNat from by rw [b500];exact load))
  have b507 : s507.mem.read = s.mem.read := by rw [m500]
  generalize st507 : step i507 s507 = s511
  obtain ⟨pc507,l507,df507,m507,r507⟩ := exec507 h507.live st507.symm
  have loc507 : s507.regs.get .r11 + 72 = addr (cell a 9) := by rw [r500 .r11 (by decide),gr11];apply plusAddr (y:=72);unfold cell;omega
  erw [loc507] at m507
  have p507 := single ha h507 i507 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st507.symm
    (xs:=[wr (cell a 9) 8]) (by simp [accessOf,dataAccesses,operandAccess,i507,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc507)
  obtain ⟨fr507,data507,same507⟩ := publish (t:=s511) h507.frame (cellSpan he 9 (by decide)).fit
    (cellSpan he 9 (by decide)).wr (n:=(a.roots (rowIndex a) 2).toNat) (a.roots (rowIndex a) 2).toNat_lt (by rw [m507,x500])
  have wr507 : Wrote s507.mem.read s511.mem.read (cell a 9) 8 ((a.roots (rowIndex a) 2).toNat) := ⟨data507.2,same507⟩
  have h511 : Ready e a s511 511 := h507.store pc507 l507 df507 r507 fr507 rfl
  rw [b507] at wr507
  have b511 := wr507
  exact ⟨_,
    h511,
    (p500.join p507),
    b511,
    (by rw [r507, r500 .rdx (by decide), grdx]),
    (by rw [r507, r500 .r8 (by decide), gr8]),
    (by rw [r507, r500 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
