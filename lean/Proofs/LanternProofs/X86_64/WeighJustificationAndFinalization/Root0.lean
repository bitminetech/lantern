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

def root0Log (e : Env) (_a : Args) : Log := [
    entry e 478 i478,
    entry e 485 i485]

def root0Data (_e : Env) (a : Args) : List DataAccess := [
    rd (table a (rowIndex a) 0) 8,
    wr (cell a 7) 8]


theorem runRoot0 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (table a (rowIndex a) 0) = (a.roots (rowIndex a) 0).toNat)
    (h : Ready e a s 478)
    (grdx : s.regs.get .rdx = addr (rowBase a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 489 ∧
      Segment e s t (root0Log e a) (root0Data e a) ∧
      Wrote s.mem.read t.mem.read (cell a 7) 8 ((a.roots (rowIndex a) 0).toNat) ∧
      t.regs.get .rdx = addr (rowBase a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r11 = addr (header a) := by
  let s478 := s
  have h478 : Ready e a s478 478 := h
  have b478 : s478.mem.read = s.mem.read := rfl
  generalize st478 : step i478 s478 = s485
  obtain ⟨pc478,l478,df478,m478,d478,r478⟩ := exec478 h478.live st478.symm
  have loc478 : s478.regs.get .rdx + 184 = addr (table a (rowIndex a) 0) := by rw [grdx];apply plusAddr (y:=184);unfold rowBase table;omega
  erw [loc478] at d478
  have p478 := single ha h478 i478 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st478.symm
    (xs:=[rd (table a (rowIndex a) 0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i478,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc478)
  have h485 : Ready e a s485 485 := h478.move pc478 l478 df478 m478 .rax (by simp [sysvCalleeSaved])
    r478 (by rw [r478 _ (by decide)];exact h478.slot)
  have x478 : s485.regs.get .rax = addr ((a.roots (rowIndex a) 0).toNat) := by exact d478.trans (readWord (s:=s478) (tableSpan he (rowIndex a) 0 (indexLt a) (by decide)).fit (show u64At s478.mem.read (table a (rowIndex a) 0) = (a.roots (rowIndex a) 0).toNat from by rw [b478];exact load))
  have b485 : s485.mem.read = s.mem.read := by rw [m478]
  generalize st485 : step i485 s485 = s489
  obtain ⟨pc485,l485,df485,m485,r485⟩ := exec485 h485.live st485.symm
  have loc485 : s485.regs.get .r11 + 56 = addr (cell a 7) := by rw [r478 .r11 (by decide),gr11];apply plusAddr (y:=56);unfold cell;omega
  erw [loc485] at m485
  have p485 := single ha h485 i485 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st485.symm
    (xs:=[wr (cell a 7) 8]) (by simp [accessOf,dataAccesses,operandAccess,i485,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc485)
  obtain ⟨fr485,data485,same485⟩ := publish (t:=s489) h485.frame (cellSpan he 7 (by decide)).fit
    (cellSpan he 7 (by decide)).wr (n:=(a.roots (rowIndex a) 0).toNat) (a.roots (rowIndex a) 0).toNat_lt (by rw [m485,x478])
  have wr485 : Wrote s485.mem.read s489.mem.read (cell a 7) 8 ((a.roots (rowIndex a) 0).toNat) := ⟨data485.2,same485⟩
  have h489 : Ready e a s489 489 := h485.store pc485 l485 df485 r485 fr485 rfl
  rw [b485] at wr485
  have b489 := wr485
  exact ⟨_,
    h489,
    (p478.join p485),
    b489,
    (by rw [r485, r478 .rdx (by decide), grdx]),
    (by rw [r485, r478 .r8 (by decide), gr8]),
    (by rw [r485, r478 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
