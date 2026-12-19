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

def previousslotLog (e : Env) (a : Args) : Log := [
    entry e 89 i89,
    entry e 92 (i92 a.preset),
    entry e 96 i96,
    entry e 100 i100]

def previousslotData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.state+48) 8]


theorem runPreviousSlot (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 89)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grdx : s.regs.get .rdx = addr (previous a))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (shifted a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if a.slot.toNat ≤ firstSlot a (previous a) then 540 else 106) ∧
      Segment e s t (previousslotLog e a) (previousslotData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)) ∧
      t.regs.get .rdx = addr (previous a) ∧
      t.regs.get .rcx = addr (a.currPtr) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (shifted a) ∧
      t.regs.get .r11 = addr (header a) ∧
      t.regs.get .rax = addr (firstSlot a (previous a)) := by
  let s89 := s
  have h89 : Ready e a s89 89 := h
  have b89 : s89.mem.read = s.mem.read := rfl
  generalize st89 : step i89 s89 = s92
  obtain ⟨pc89,l89,df89,m89,d89,r89⟩ := exec89 h89.live st89.symm
  have p89 := single ha h89 i89 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st89.symm (xs:=[]) rfl
  have h92 : Ready e a s92 92 := h89.move pc89 l89 df89 m89 .rax (by simp [sysvCalleeSaved])
    r89 (by rw [r89 _ (by decide)];exact h89.slot)
  have x89 : s92.regs.get .rax = addr (previous a) := by rw [d89,grdx]
  have b92 : s92.mem.read = s.mem.read := by rw [m89]
  generalize st92 : step (i92 a.preset) s92 = s96
  obtain ⟨pc92,l92,df92,m92,d92,r92⟩ := exec92 a.preset h92.live st92.symm
  have p92 := single ha h92 (i92 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st92.symm (xs:=[]) rfl
  have h96 : Ready e a s96 96 := h92.move pc92 l92 df92 m92 .rax (by simp [sysvCalleeSaved])
    r92 (by rw [r92 _ (by decide)];exact h92.slot)
  have x92 : s96.regs.get .rax = addr (firstSlot a (previous a)) := by rw [d92,x89,shiftStart]
  have b96 : s96.mem.read = s.mem.read := by rw [m92];exact b92
  generalize st96 : step i96 s96 = s100
  obtain ⟨pc96,l96,df96,m96,cf96,zf96,r96⟩ := exec96 h96.live st96.symm
  have loc96 : s96.regs.get .rdi + 48 = addr (a.state+48) := by rw [r92 .rdi (by decide),r89 .rdi (by decide),grdi];apply plusAddr (y:=48);omega

  have p96 := single ha h96 i96 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st96.symm
    (xs:=[rd (a.state+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i96,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc96)
  have load96 := readWord (s:=s96) (slotSpan he).fit (show u64At s96.mem.read (a.state+48) = a.slot.toNat from by rw [b96,orig];exact he.slot)
  have h100 : Ready e a s100 100 := h96.store pc96 l96 df96 r96 (by unfold Frame;rw [m96];exact h96.frame) rfl
  have b100 : s100.mem.read = s.mem.read := by rw [m96];exact b96
  obtain ⟨s106,h106,p100,m100,r100⟩ := branch100 ha h100 (a.slot.toNat ≤ firstSlot a (previous a)) (by
      simp [Cc.eval,cf96];erw [loc96,load96,x92,addrVal a.slot.toNat_lt,addrVal (firstLt (a:=a) (Nat.le_refl _) (Nat.sub_le _ 1))])
  have b106 : s106.mem.read = s.mem.read := by rw [m100];exact b100
  exact ⟨_,
    h106,
    (((p89.join p92).join p96).join p100),
    b106,
    (by rw [r100, r96, r92 .rdi (by decide), r89 .rdi (by decide), grdi]),
    (by rw [r100, r96, r92 .rsi (by decide), r89 .rsi (by decide), grsi]),
    (by rw [r100, r96, r92 .rdx (by decide), r89 .rdx (by decide), grdx]),
    (by rw [r100, r96, r92 .rcx (by decide), r89 .rcx (by decide), grcx]),
    (by rw [r100, r96, r92 .r8 (by decide), r89 .r8 (by decide), gr8]),
    (by rw [r100, r96, r92 .r9 (by decide), r89 .r9 (by decide), gr9]),
    (by rw [r100, r96, r92 .r10 (by decide), r89 .r10 (by decide), gr10]),
    (by rw [r100, r96, r92 .r11 (by decide), r89 .r11 (by decide), gr11]),
    (by rw [r100, r96, x92])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
