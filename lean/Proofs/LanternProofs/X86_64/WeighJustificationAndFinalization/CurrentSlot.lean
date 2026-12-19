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

def currentslotLog (e : Env) (a : Args) : Log := [
    entry e 155 i155,
    entry e 158 i158,
    entry e 161 (i161 a.preset),
    entry e 165 i165,
    entry e 169 i169]

def currentslotData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.state+48) 8]


theorem runCurrentSlot (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 155)
    (grdi : s.regs.get .rdi = addr (a.state))
    (_grdx : s.regs.get .rdx = addr (prevPick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (before a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if a.slot.toNat ≤ firstSlot a (current a) then 540 else 175) ∧
      Segment e s t (currentslotLog e a) (currentslotData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (current a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (before a) ∧
      t.regs.get .r11 = addr (header a) ∧
      t.regs.get .rax = addr (firstSlot a (current a)) := by
  let s155 := s
  have h155 : Ready e a s155 155 := h
  have b155 : s155.mem.read = s.mem.read := rfl
  generalize st155 : step i155 s155 = s158
  obtain ⟨pc155,l155,df155,m155,d155,r155⟩ := exec155 h155.live st155.symm
  have p155 := single ha h155 i155 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st155.symm (xs:=[]) rfl
  have h158 : Ready e a s158 158 := h155.move pc155 l155 df155 m155 .rdx (by simp [sysvCalleeSaved])
    r155 (by rw [r155 _ (by decide)];exact h155.slot)
  have x155 : s158.regs.get .rdx = addr (current a) := by rw [d155,gr9]
  have b158 : s158.mem.read = s.mem.read := by rw [m155]
  generalize st158 : step i158 s158 = s161
  obtain ⟨pc158,l158,df158,m158,d158,r158⟩ := exec158 h158.live st158.symm
  have p158 := single ha h158 i158 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st158.symm (xs:=[]) rfl
  have h161 : Ready e a s161 161 := h158.move pc158 l158 df158 m158 .rax (by simp [sysvCalleeSaved])
    r158 (by rw [r158 _ (by decide)];exact h158.slot)
  have x158 : s161.regs.get .rax = addr (current a) := by rw [d158,x155]
  have b161 : s161.mem.read = s.mem.read := by rw [m158];exact b158
  generalize st161 : step (i161 a.preset) s161 = s165
  obtain ⟨pc161,l161,df161,m161,d161,r161⟩ := exec161 a.preset h161.live st161.symm
  have p161 := single ha h161 (i161 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st161.symm (xs:=[]) rfl
  have h165 : Ready e a s165 165 := h161.move pc161 l161 df161 m161 .rax (by simp [sysvCalleeSaved])
    r161 (by rw [r161 _ (by decide)];exact h161.slot)
  have x161 : s165.regs.get .rax = addr (firstSlot a (current a)) := by rw [d161,x158,shiftStart]
  have b165 : s165.mem.read = s.mem.read := by rw [m161];exact b161
  generalize st165 : step i165 s165 = s169
  obtain ⟨pc165,l165,df165,m165,cf165,zf165,r165⟩ := exec165 h165.live st165.symm
  have loc165 : s165.regs.get .rdi + 48 = addr (a.state+48) := by rw [r161 .rdi (by decide),r158 .rdi (by decide),r155 .rdi (by decide),grdi];apply plusAddr (y:=48);omega

  have p165 := single ha h165 i165 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st165.symm
    (xs:=[rd (a.state+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i165,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc165)
  have load165 := readWord (s:=s165) (slotSpan he).fit (show u64At s165.mem.read (a.state+48) = a.slot.toNat from by rw [b165,orig];exact he.slot)
  have h169 : Ready e a s169 169 := h165.store pc165 l165 df165 r165 (by unfold Frame;rw [m165];exact h165.frame) rfl
  have b169 : s169.mem.read = s.mem.read := by rw [m165];exact b165
  obtain ⟨s175,h175,p169,m169,r169⟩ := branch169 ha h169 (a.slot.toNat ≤ firstSlot a (current a)) (by
      simp [Cc.eval,cf165];erw [loc165,load165,x161,addrVal a.slot.toNat_lt,addrVal (firstLt (a:=a) (Nat.sub_le _ 1) (Nat.le_refl _))])
  have b175 : s175.mem.read = s.mem.read := by rw [m169];exact b169
  exact ⟨_,
    h175,
    ((((p155.join p158).join p161).join p165).join p169),
    b175,
    (by rw [r169, r165, r161 .rdi (by decide), r158 .rdi (by decide), r155 .rdi (by decide), grdi]),
    (by rw [r169, r165, r161 .rdx (by decide), r158 .rdx (by decide), x155]),
    (by rw [r169, r165, r161 .r8 (by decide), r158 .r8 (by decide), r155 .r8 (by decide), gr8]),
    (by rw [r169, r165, r161 .r9 (by decide), r158 .r9 (by decide), r155 .r9 (by decide), gr9]),
    (by rw [r169, r165, r161 .r10 (by decide), r158 .r10 (by decide), r155 .r10 (by decide), gr10]),
    (by rw [r169, r165, r161 .r11 (by decide), r158 .r11 (by decide), r155 .r11 (by decide), gr11]),
    (by rw [r169, r165, x161])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
