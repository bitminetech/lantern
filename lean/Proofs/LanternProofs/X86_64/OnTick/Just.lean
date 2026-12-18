import LanternProofs.OnTickCalc
import LanternProofs.X86_64.OnTick.Basic

namespace Lantern.Proofs.X86_64.OnTick

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.OnTick
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.OnTick
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}



open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
def justLog (e : Env) (_a : Args) := [entry e 135 i135, entry e 139 i139, entry e 143 i143, entry e 146 i146]
def justData (_e : Env) (a : Args) : List DataAccess := [rd (loc a 3) 8, rd (loc a 13) 8]

theorem runJust (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e a s 135) (bank : Bank m a s.mem.read (w))
    (grdi : s.regs.get .rdi = addr a.store) :
    ∃ t, Ready e a t (if w 13 ≤ w 3 then 190 else 148) ∧
      Segment e s t (justLog e a) (justData e a) ∧
      Bank m a t.mem.read (w) ∧
      t.regs.get .rdi = addr a.store ∧
      t.regs.get .rax = addr (w 13) := by
  let s135 := s
  have h135 : Ready e a s135 135 := h
  have b135 : Bank m a s135.mem.read (w) := bank
  generalize st135 : step i135 s135 = s139
  obtain ⟨pc135,l135,df135,m135,d135,r135⟩ := exec135 h135.live st135.symm
  have loc135 : s135.regs.get .rdi + 24 = addr (loc a 3) := by rw [grdi];exact (BitVec.ofNat_add _ 24).symm
  rw [loc135] at d135
  have p135 := single ha h135 i135 rfl (by decide) (by decide) st135.symm
    (xs:=[rd (loc a 3) 8]) (by simp [accessOf,dataAccesses,operandAccess,i135,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc135)
  have h139 : Ready e a s139 139 := h135.move pc135 l135 df135 m135 .rcx (by simp [sysvCalleeSaved])
    r135 (by rw [r135 _ (by decide)];exact h135.slot)
  have x135 : s139.regs.get .rcx = addr (w 3) := by exact d135.trans (readWord (s:=s135) (fit he (i:=3) (by decide)) (show u64At s135.mem.read (loc a 3) = w 3 from b135.value _ (by decide)))
  have b139 : Bank m a s139.mem.read (w) := by rw [m135]; exact b135
  generalize st139 : step i139 s139 = s143
  obtain ⟨pc139,l139,df139,m139,d139,r139⟩ := exec139 h139.live st139.symm
  have loc139 : s139.regs.get .rdi + 104 = addr (loc a 13) := by rw [r135 .rdi (by decide),grdi];exact (BitVec.ofNat_add _ 104).symm
  rw [loc139] at d139
  have p139 := single ha h139 i139 rfl (by decide) (by decide) st139.symm
    (xs:=[rd (loc a 13) 8]) (by simp [accessOf,dataAccesses,operandAccess,i139,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc139)
  have h143 : Ready e a s143 143 := h139.move pc139 l139 df139 m139 .rax (by simp [sysvCalleeSaved])
    r139 (by rw [r139 _ (by decide)];exact h139.slot)
  have x139 : s143.regs.get .rax = addr (w 13) := by exact d139.trans (readWord (s:=s139) (fit he (i:=13) (by decide)) (show u64At s139.mem.read (loc a 13) = w 13 from b139.value _ (by decide)))
  have b143 : Bank m a s143.mem.read (w) := by rw [m139]; exact b139
  generalize st143 : step i143 s143 = s146
  obtain ⟨pc143,l143,df143,m143,cf143,r143⟩ := exec143 h143.live st143.symm
  have p143 := single ha h143 i143 rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st143.symm (xs:=[]) rfl
  have h146 : Ready e a s146 146 := h143.store pc143 l143 df143 r143 (by unfold Frame;rw [m143];exact h143.frame) rfl
  have b146 : Bank m a s146.mem.read (w) := by rw [m143]; exact b143
  obtain ⟨s148,h148,p146,m146,r146⟩ := branch146 ha h146 (w 13 ≤ w 3)
    (by simp only [Cc.eval,cf143,r139 .rcx (by decide),x135,x139,s135,val (bound (i:=3) bank (by decide)),val (bound (i:=13) bank (by decide)),Bool.not_eq_true',
      decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_lt])
  have b148 : Bank m a s148.mem.read (w) := by rw [m146]; exact b146
  exact ⟨_,
    h148,
    (((p135.join p139).join p143).join p146),
    b148,
    (by rw [r146, r143, r139 .rdi (by decide), r135 .rdi (by decide), grdi]),
    (by rw [r146, r143, x139])⟩

end Lantern.Proofs.X86_64.OnTick
