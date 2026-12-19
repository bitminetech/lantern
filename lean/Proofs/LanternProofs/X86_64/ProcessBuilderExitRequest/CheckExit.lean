import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.X86_64.ProcessBuilderExitRequest.Extra

namespace Lantern.Proofs.X86_64.ProcessBuilderExitRequest

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderExitRequest
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def checkexitLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 86 i86,
    entry e 91 i91]

def checkexitData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (record a idx+88) 8]


theorem runCheckExit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.checkExit idx))
    (orig : s.mem.read = m)
    (h : Ready e a s 86)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.request))
    (grdx : s.regs.get .rdx = addr (a.config))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx)) :
    ∃ t, Ready e a t (if ¬far a idx then 229 else 97) ∧
      Segment e s t (checkexitLog e a idx) (checkexitData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.request) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) := by
  let s86 := s
  have h86 : Ready e a s86 86 := h
  have b86 : s86.mem.read = s.mem.read := rfl
  have hi : idx < a.size := hp
  generalize st86 : step i86 s86 = s91
  obtain ⟨pc86,l86,df86,m86,zf86,r86⟩ := exec86 h86.live st86.symm
  have loc86 : s86.regs.get .r9 + 88 = addr (record a idx+88) := by rw [gr9];exact plusAddr _ 88 _ rfl

  have p86 := single ha h86 i86 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st86.symm
    (xs:=[rd (record a idx+88) 8]) (by simp [accessOf,dataAccesses,operandAccess,i86,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes];exact loc86)
  have load86 := readWord (s:=s86) (withdrawSpan he hi).fit (show readLE s86.mem.read (record a idx+88) 8 = (a.builder idx).withdrawableEpoch.toNat from by rw [b86,orig];exact he.exits idx hi)
  have h91 : Ready e a s91 91 := h86.store pc86 l86 df86 r86 (by unfold Frame;rw [m86];exact h86.frame) rfl
  have b91 : s91.mem.read = s.mem.read := by rw [m86]
  obtain ⟨s97,h97,p91,m91,r91⟩ := branch91 ha h91 (¬far a idx) (by
      simp only [Cc.eval,zf86];erw [loc86,load86];rw [Bool.not_eq_true',beq_eq_false_iff_ne];rw [farEq];exact subNe (UInt64.toNat_lt _) (by decide))
  have b97 : s97.mem.read = s.mem.read := by rw [m91];exact b91
  exact ⟨_,
    h97,
    (p86.join p91),
    b97,
    (by rw [r91, r86, grdi]),
    (by rw [r91, r86, grsi]),
    (by rw [r91, r86, grdx]),
    (by rw [r91, r86, gr8]),
    (by rw [r91, r86, gr9]),
    (by rw [r91, r86, gr10])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
