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
def headerLog (e : Env) (_a : Args) : Log := [
    entry e 65 i65,
    entry e 68 i68,
    entry e 71 i71,
    entry e 74 i74]

def headerData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out) 8]


theorem runHeader (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (small : offsetOf a < 2^64)
    (h : Ready e a s 65)
    (gr9 : s.regs.get .r9 = addr (a.store))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (a.validators))
    (grax : s.regs.get .rax = addr (offsetOf a)) :
    ∃ t, Ready e a t (if a.capacity < offsetOf a then 250 else 80) ∧
      Segment e s t (headerLog e a) (headerData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .r9 = addr (a.store) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (a.validators) ∧
      t.regs.get .r11 = addr (offsetOf a) ∧
      t.regs.get .rax = addr (offsetOf a) ∧
      t.regs.get .rcx = addr (a.capacity) := by
  let s65 := s
  have h65 : Ready e a s65 65 := h
  have b65 : s65.mem.read = s.mem.read := rfl
  generalize st65 : step i65 s65 = s68
  obtain ⟨pc65,l65,df65,m65,d65,r65⟩ := exec65 h65.live st65.symm
  have p65 := single ha h65 i65 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st65.symm (xs:=[]) rfl
  have h68 : Ready e a s68 68 := h65.move pc65 l65 df65 m65 .r11 (by simp [sysvCalleeSaved])
    r65 (by rw [r65 _ (by decide)];exact h65.slot)
  have x65 : s68.regs.get .r11 = addr (offsetOf a) := by rw [d65,grax]
  have b68 : s68.mem.read = s.mem.read := by rw [m65]
  generalize st68 : step i68 s68 = s71
  obtain ⟨pc68,l68,df68,m68,d68,r68⟩ := exec68 h68.live st68.symm
  have loc68 : s68.regs.get .r8 = addr (a.out) := by rw [r65 .r8 (by decide),gr8]
  erw [loc68] at d68
  have p68 := single ha h68 i68 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st68.symm
    (xs:=[rd (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i68,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc68)
  have h71 : Ready e a s71 71 := h68.move pc68 l68 df68 m68 .rcx (by simp [sysvCalleeSaved])
    r68 (by rw [r68 _ (by decide)];exact h68.slot)
  have x68 : s71.regs.get .rcx = addr (a.capacity) := by exact d68.trans (readWord (s:=s68) (headerSpan he).fit (show u64At s68.mem.read (a.out) = a.capacity from by rw [b68,orig];exact he.capacity))
  have b71 : s71.mem.read = s.mem.read := by rw [m68];exact b68
  generalize st71 : step i71 s71 = s74
  obtain ⟨pc71,l71,df71,m71,cf71,zf71,r71⟩ := exec71 h71.live st71.symm
  have p71 := single ha h71 i71 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st71.symm (xs:=[]) rfl
  have h74 : Ready e a s74 74 := h71.store pc71 l71 df71 r71 (by unfold Frame;rw [m71];exact h71.frame) rfl
  have b74 : s74.mem.read = s.mem.read := by rw [m71];exact b71
  obtain ⟨s80,h80,p74,m74,r74⟩ := branch74 ha h74 (a.capacity < offsetOf a) (by
      simp only [Cc.eval,cf71,decide_eq_true_eq];erw [x68,r68 .rax (by decide),r65 .rax (by decide),grax,addrVal (by have := bounds he;omega : a.capacity < 2^64),addrVal small])
  have b80 : s80.mem.read = s.mem.read := by rw [m74];exact b74
  exact ⟨_,
    h80,
    (((p65.join p68).join p71).join p74),
    b80,
    (by rw [r74, r71, r68 .r9 (by decide), r65 .r9 (by decide), gr9]),
    (by rw [r74, r71, r68 .r8 (by decide), r65 .r8 (by decide), gr8]),
    (by rw [r74, r71, r68 .r10 (by decide), r65 .r10 (by decide), gr10]),
    (by rw [r74, r71, r68 .r11 (by decide), x65]),
    (by rw [r74, r71, r68 .rax (by decide), r65 .rax (by decide), grax]),
    (by rw [r74, r71, x68])⟩

end Lantern.Proofs.X86_64.StoreCopy
