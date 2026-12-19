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

def root3Log (e : Env) (_a : Args) : Log := [
    entry e 511 i511,
    entry e 518 i518]

def root3Data (_e : Env) (a : Args) : List DataAccess := [
    rd (table a (rowIndex a) 3) 8,
    wr (cell a 10) 8]


theorem runRoot3 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (table a (rowIndex a) 3) = (a.roots (rowIndex a) 3).toNat)
    (h : Ready e a s 511)
    (grdx : s.regs.get .rdx = addr (rowBase a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 522 ∧
      Segment e s t (root3Log e a) (root3Data e a) ∧
      Wrote s.mem.read t.mem.read (cell a 10) 8 ((a.roots (rowIndex a) 3).toNat) ∧
      t.regs.get .rdx = addr (rowBase a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r11 = addr (header a) := by
  let s511 := s
  have h511 : Ready e a s511 511 := h
  have b511 : s511.mem.read = s.mem.read := rfl
  generalize st511 : step i511 s511 = s518
  obtain ⟨pc511,l511,df511,m511,d511,r511⟩ := exec511 h511.live st511.symm
  have loc511 : s511.regs.get .rdx + 208 = addr (table a (rowIndex a) 3) := by rw [grdx];apply plusAddr (y:=208);unfold rowBase table;omega
  erw [loc511] at d511
  have p511 := single ha h511 i511 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st511.symm
    (xs:=[rd (table a (rowIndex a) 3) 8]) (by simp [accessOf,dataAccesses,operandAccess,i511,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc511)
  have h518 : Ready e a s518 518 := h511.move pc511 l511 df511 m511 .rax (by simp [sysvCalleeSaved])
    r511 (by rw [r511 _ (by decide)];exact h511.slot)
  have x511 : s518.regs.get .rax = addr ((a.roots (rowIndex a) 3).toNat) := by exact d511.trans (readWord (s:=s511) (tableSpan he (rowIndex a) 3 (indexLt a) (by decide)).fit (show u64At s511.mem.read (table a (rowIndex a) 3) = (a.roots (rowIndex a) 3).toNat from by rw [b511];exact load))
  have b518 : s518.mem.read = s.mem.read := by rw [m511]
  generalize st518 : step i518 s518 = s522
  obtain ⟨pc518,l518,df518,m518,r518⟩ := exec518 h518.live st518.symm
  have loc518 : s518.regs.get .r11 + 80 = addr (cell a 10) := by rw [r511 .r11 (by decide),gr11];apply plusAddr (y:=80);unfold cell;omega
  erw [loc518] at m518
  have p518 := single ha h518 i518 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st518.symm
    (xs:=[wr (cell a 10) 8]) (by simp [accessOf,dataAccesses,operandAccess,i518,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc518)
  obtain ⟨fr518,data518,same518⟩ := publish (t:=s522) h518.frame (cellSpan he 10 (by decide)).fit
    (cellSpan he 10 (by decide)).wr (n:=(a.roots (rowIndex a) 3).toNat) (a.roots (rowIndex a) 3).toNat_lt (by rw [m518,x511])
  have wr518 : Wrote s518.mem.read s522.mem.read (cell a 10) 8 ((a.roots (rowIndex a) 3).toNat) := ⟨data518.2,same518⟩
  have h522 : Ready e a s522 522 := h518.store pc518 l518 df518 r518 fr518 rfl
  rw [b518] at wr518
  have b522 := wr518
  exact ⟨_,
    h522,
    (p511.join p518),
    b522,
    (by rw [r518, r511 .rdx (by decide), grdx]),
    (by rw [r518, r511 .r8 (by decide), gr8]),
    (by rw [r518, r511 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
