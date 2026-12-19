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
def capacityLog (e : Env) (_a : Args) : Log := [
    entry e 80 i80,
    entry e 83 i83,
    entry e 87 i87,
    entry e 90 i90]

def capacityData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runCapacity (ha : admitted e m a) (he : Entry m a)
    (fits : offsetOf a ≤ a.capacity)
    (h : Ready e a s 80)
    (gr9 : s.regs.get .r9 = addr (a.store))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (a.validators))
    (gr11 : s.regs.get .r11 = addr (offsetOf a))
    (grax : s.regs.get .rax = addr (offsetOf a))
    (grcx : s.regs.get .rcx = addr (a.capacity)) :
    ∃ t, Ready e a t (if slots a < a.validators then 250 else 96) ∧
      Segment e s t (capacityLog e a) (capacityData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .r9 = addr (a.store) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (a.validators) ∧
      t.regs.get .r11 = addr (offsetOf a) := by
  let s80 := s
  have h80 : Ready e a s80 80 := h
  have b80 : s80.mem.read = s.mem.read := rfl
  generalize st80 : step i80 s80 = s83
  obtain ⟨pc80,l80,df80,m80,zf80,d80,r80⟩ := exec80 h80.live st80.symm
  have p80 := single ha h80 i80 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st80.symm (xs:=[]) rfl
  have h83 : Ready e a s83 83 := h80.move pc80 l80 df80 m80 .rcx (by simp [sysvCalleeSaved])
    r80 (by rw [r80 _ (by decide)];exact h80.slot)
  have x80 : s83.regs.get .rcx = addr (a.capacity-offsetOf a) := by rw [d80,grcx,grax,addrDiff fits]
  have b83 : s83.mem.read = s.mem.read := by rw [m80]
  generalize st83 : step i83 s83 = s87
  obtain ⟨pc83,l83,df83,m83,d83,r83⟩ := exec83 h83.live st83.symm
  have p83 := single ha h83 i83 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st83.symm (xs:=[]) rfl
  have h87 : Ready e a s87 87 := h83.move pc83 l83 df83 m83 .rcx (by simp [sysvCalleeSaved])
    r83 (by rw [r83 _ (by decide)];exact h83.slot)
  have x83 : s87.regs.get .rcx = addr (slots a) := by rw [d83,x80];exact slotShift he
  have b87 : s87.mem.read = s.mem.read := by rw [m83];exact b83
  generalize st87 : step i87 s87 = s90
  obtain ⟨pc87,l87,df87,m87,cf87,zf87,r87⟩ := exec87 h87.live st87.symm
  have p87 := single ha h87 i87 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st87.symm (xs:=[]) rfl
  have h90 : Ready e a s90 90 := h87.store pc87 l87 df87 r87 (by unfold Frame;rw [m87];exact h87.frame) rfl
  have b90 : s90.mem.read = s.mem.read := by rw [m87];exact b87
  obtain ⟨s96,h96,p90,m90,r90⟩ := branch90 ha h90 (slots a < a.validators) (by
      simp only [Cc.eval,cf87,decide_eq_true_eq];erw [x83,r83 .r10 (by decide),r80 .r10 (by decide),gr10,addrVal (by have := bounds he;unfold slots;omega : slots a < 2^64),addrVal (by have := bounds he;omega : a.validators < 2^64)])
  have b96 : s96.mem.read = s.mem.read := by rw [m90];exact b90
  exact ⟨_,
    h96,
    (((p80.join p83).join p87).join p90),
    b96,
    (by rw [r90, r87, r83 .r9 (by decide), r80 .r9 (by decide), gr9]),
    (by rw [r90, r87, r83 .r8 (by decide), r80 .r8 (by decide), gr8]),
    (by rw [r90, r87, r83 .r10 (by decide), r80 .r10 (by decide), gr10]),
    (by rw [r90, r87, r83 .r11 (by decide), r80 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.StoreCopy
