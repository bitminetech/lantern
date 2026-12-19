import LanternProofs.StoreResizeArithmetic
import LanternProofs.X86_64.StoreCopy.CpuLemmas

namespace Lantern.Proofs.X86_64.StoreCopy

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.StoreCopy
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def fixfirstLog (e : Env) (_a : Args) : Log := [
    entry e 117 i117,
    entry e 122 i122]

def fixfirstData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out+264) 8]


theorem runFixFirst (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (h : Ready e a s 117)
    (gr9 : s.regs.get .r9 = addr (a.store))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (a.validators))
    (gr11 : s.regs.get .r11 = addr (offsetOf a))
    (grdi : s.regs.get .rdi = addr (a.out+2224)) :
    ∃ t, Ready e a t 129 ∧
      Segment e s t (fixfirstLog e a) (fixfirstData e a) ∧
      Wrote s.mem.read t.mem.read (a.out+264) 8 (2224) ∧
      t.regs.get .r9 = addr (a.store) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (a.validators) ∧
      t.regs.get .r11 = addr (offsetOf a) ∧
      t.regs.get .rdi = addr (a.out+2224) := by
  let s117 := s
  have h117 : Ready e a s117 117 := h
  have b117 : s117.mem.read = s.mem.read := rfl
  generalize st117 : step i117 s117 = s122
  obtain ⟨pc117,l117,df117,m117,d117,r117⟩ := exec117 h117.live st117.symm
  have p117 := single ha h117 i117 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st117.symm (xs:=[]) rfl
  have h122 : Ready e a s122 122 := h117.move pc117 l117 df117 m117 .rax (by simp [sysvCalleeSaved])
    r117 (by rw [r117 _ (by decide)];exact h117.slot)
  have x117 : s122.regs.get .rax = addr (2224) := by exact d117
  have b122 : s122.mem.read = s.mem.read := by rw [m117]
  generalize st122 : step i122 s122 = s129
  obtain ⟨pc122,l122,df122,m122,r122⟩ := exec122 h122.live st122.symm
  have loc122 : s122.regs.get .r8 + 264 = addr (a.out+264) := by rw [r117 .r8 (by decide),gr8];apply plusAddr (y:=264);omega
  erw [loc122] at m122
  have p122 := single ha h122 i122 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st122.symm
    (xs:=[wr (a.out+264) 8]) (by simp [accessOf,dataAccesses,operandAccess,i122,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc122)
  obtain ⟨fr122,data122,same122⟩ := publish (t:=s129) h122.frame (outSpan he en (off:=264) (by decide) (by decide) (by decide)).fit
    (outSpan he en (off:=264) (by decide) (by decide) (by decide)).wr (n:=2224) (by decide) (by rw [m122,x117])
  have wr122 : Wrote s122.mem.read s129.mem.read (a.out+264) 8 (2224) := ⟨data122.2,same122⟩
  have h129 : Ready e a s129 129 := h122.store pc122 l122 df122 r122 fr122 rfl
  rw [b122] at wr122
  have b129 := wr122
  exact ⟨_,
    h129,
    (p117.join p122),
    b129,
    (by rw [r122, r117 .r9 (by decide), gr9]),
    (by rw [r122, r117 .r8 (by decide), gr8]),
    (by rw [r122, r117 .r10 (by decide), gr10]),
    (by rw [r122, r117 .r11 (by decide), gr11]),
    (by rw [r122, r117 .rdi (by decide), grdi])⟩

end Lantern.Proofs.X86_64.StoreCopy
