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
def finalLog (e : Env) (_a : Args) := [entry e 190 i190, entry e 194 i194, entry e 201 i201, entry e 204 i204]
def finalData (_e : Env) (a : Args) : List DataAccess := [rd (loc a 8) 8, rd (loc a 18) 8]

theorem runFinal (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e a s 190) (bank : Bank m a s.mem.read (w))
    (grdi : s.regs.get .rdi = addr a.store) :
    ∃ t, Ready e a t (if w 18 ≤ w 8 then 254 else 206) ∧
      Segment e s t (finalLog e a) (finalData e a) ∧
      Bank m a t.mem.read (w) ∧
      t.regs.get .rdi = addr a.store ∧
      t.regs.get .rax = addr (w 18) := by
  let s190 := s
  have h190 : Ready e a s190 190 := h
  have b190 : Bank m a s190.mem.read (w) := bank
  generalize st190 : step i190 s190 = s194
  obtain ⟨pc190,l190,df190,m190,d190,r190⟩ := exec190 h190.live st190.symm
  have loc190 : s190.regs.get .rdi + 64 = addr (loc a 8) := by rw [grdi];exact (BitVec.ofNat_add _ 64).symm
  rw [loc190] at d190
  have p190 := single ha h190 i190 rfl (by decide) (by decide) st190.symm
    (xs:=[rd (loc a 8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i190,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc190)
  have h194 : Ready e a s194 194 := h190.move pc190 l190 df190 m190 .rcx (by simp [sysvCalleeSaved])
    r190 (by rw [r190 _ (by decide)];exact h190.slot)
  have x190 : s194.regs.get .rcx = addr (w 8) := by exact d190.trans (readWord (s:=s190) (fit he (i:=8) (by decide)) (show u64At s190.mem.read (loc a 8) = w 8 from b190.value _ (by decide)))
  have b194 : Bank m a s194.mem.read (w) := by rw [m190]; exact b190
  generalize st194 : step i194 s194 = s201
  obtain ⟨pc194,l194,df194,m194,d194,r194⟩ := exec194 h194.live st194.symm
  have loc194 : s194.regs.get .rdi + 144 = addr (loc a 18) := by rw [r190 .rdi (by decide),grdi];exact (BitVec.ofNat_add _ 144).symm
  rw [loc194] at d194
  have p194 := single ha h194 i194 rfl (by decide) (by decide) st194.symm
    (xs:=[rd (loc a 18) 8]) (by simp [accessOf,dataAccesses,operandAccess,i194,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc194)
  have h201 : Ready e a s201 201 := h194.move pc194 l194 df194 m194 .rax (by simp [sysvCalleeSaved])
    r194 (by rw [r194 _ (by decide)];exact h194.slot)
  have x194 : s201.regs.get .rax = addr (w 18) := by exact d194.trans (readWord (s:=s194) (fit he (i:=18) (by decide)) (show u64At s194.mem.read (loc a 18) = w 18 from b194.value _ (by decide)))
  have b201 : Bank m a s201.mem.read (w) := by rw [m194]; exact b194
  generalize st201 : step i201 s201 = s204
  obtain ⟨pc201,l201,df201,m201,cf201,r201⟩ := exec201 h201.live st201.symm
  have p201 := single ha h201 i201 rfl (by first | decide | exact of_decide_eq_true rfl) (by first | decide | exact of_decide_eq_true rfl) st201.symm (xs:=[]) rfl
  have h204 : Ready e a s204 204 := h201.store pc201 l201 df201 r201 (by unfold Frame;rw [m201];exact h201.frame) rfl
  have b204 : Bank m a s204.mem.read (w) := by rw [m201]; exact b201
  obtain ⟨s206,h206,p204,m204,r204⟩ := branch204 ha h204 (w 18 ≤ w 8)
    (by simp only [Cc.eval,cf201,r194 .rcx (by decide),x190,x194,s190,val (bound (i:=8) bank (by decide)),val (bound (i:=18) bank (by decide)),Bool.not_eq_true',
      decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_lt])
  have b206 : Bank m a s206.mem.read (w) := by rw [m204]; exact b204
  exact ⟨_,
    h206,
    (((p190.join p194).join p201).join p204),
    b206,
    (by rw [r204, r201, r194 .rdi (by decide), r190 .rdi (by decide), grdi]),
    (by rw [r204, r201, x194])⟩

end Lantern.Proofs.X86_64.OnTick
