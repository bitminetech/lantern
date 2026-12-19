import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.X86_64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.X86_64.ProcessSlashings

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessSlashings
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def invalidLog (e : Env) (_a : Args) : Log := [
    entry e 432 i432,
    entry e 437 i437,
    entry e 440 i440]

def invalidData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out) 8]


theorem runInvalid (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 432)
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t 442 ∧
      Segment e s t (invalidLog e a) (invalidData e a) ∧
      Wrote s.mem.read t.mem.read (a.out) 8 (4) ∧
      t.regs.get .rax = addr (0) := by
  let s432 := s
  have h432 : Ready e a s432 432 := h
  have b432 : s432.mem.read = s.mem.read := rfl
  generalize st432 : step i432 s432 = s437
  obtain ⟨pc432,l432,df432,m432,d432,r432⟩ := exec432 h432.live st432.symm
  have p432 := single ha h432 i432 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st432.symm (xs:=[]) rfl
  have h437 : Ready e a s437 437 := h432.move pc432 l432 df432 m432 .rax (by simp [sysvCalleeSaved])
    r432 (by rw [r432 _ (by decide)];exact h432.slot)
  have x432 : s437.regs.get .rax = addr (4) := by exact d432
  have b437 : s437.mem.read = s.mem.read := by rw [m432]
  generalize st437 : step i437 s437 = s440
  obtain ⟨pc437,l437,df437,m437,r437⟩ := exec437 h437.live st437.symm
  have loc437 : s437.regs.get .rcx = addr (a.out) := by rw [r432 .rcx (by decide),grcx]
  erw [loc437] at m437
  have p437 := single ha h437 i437 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st437.symm
    (xs:=[wr (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i437,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc437)
  obtain ⟨fr437,data437,same437⟩ := publish (t:=s440) h437.frame (outSpan he).fit
    (outSpan he).wr (n:=4) (by decide) (by rw [m437,x432])
  have wr437 : Wrote s437.mem.read s440.mem.read (a.out) 8 (4) := ⟨data437.2,same437⟩
  have h440 : Ready e a s440 440 := h437.store pc437 l437 df437 r437 fr437 rfl
  rw [b437] at wr437
  have b440 := wr437
  generalize st440 : step i440 s440 = s442
  obtain ⟨pc440,l440,df440,m440,d440,r440⟩ := exec440 h440.live st440.symm
  have p440 := single ha h440 i440 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st440.symm (xs:=[]) rfl
  have h442 : Ready e a s442 442 := h440.move pc440 l440 df440 m440 .rax (by simp [sysvCalleeSaved])
    r440 (by rw [r440 _ (by decide)];exact h440.slot)
  have x440 : s442.regs.get .rax = addr (0) := by exact d440
  have b442 : Wrote s.mem.read s442.mem.read (a.out) 8 (4) := by rw [m440];exact b440
  exact ⟨_,
    h442,
    ((p432.join p437).join p440),
    b442,
    x440⟩

end Lantern.Proofs.X86_64.ProcessSlashings
