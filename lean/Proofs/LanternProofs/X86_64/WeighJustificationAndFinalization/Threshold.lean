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

def thresholdLog (e : Env) (a : Args) : Log := [
    entry e 36 i36,
    entry e 40 (i40 a.preset),
    entry e 44 (i44 a.preset),
    entry e 51 i51,
    entry e 54 i54,
    entry e 57 i57,
    entry e 60 i60,
    entry e 64 i64,
    entry e 71 i71,
    entry e 74 i74]

def thresholdData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.state+48) 8,
    rd (cell a 0) 8]


theorem runThreshold (ha : admitted e m a) (he : Entry m a)
    (ok : (a.left.toNat+a.left.toNat)+a.left.toNat < 2^64 ∧ (a.total.toNat+a.total.toNat) < 2^64)
    (orig : s.mem.read = m)
    (h : Ready e a s 36)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (grax : s.regs.get .rax = addr ((a.left.toNat+a.left.toNat)+a.left.toNat)) :
    ∃ t, Ready e a t (if (a.left.toNat+a.left.toNat)+a.left.toNat < (a.total.toNat+a.total.toNat) then 126 else 76) ∧
      Segment e s t (thresholdLog e a) (thresholdData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)) ∧
      t.regs.get .rdx = addr (0) ∧
      t.regs.get .rcx = addr (a.currPtr) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (shifted a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s36 := s
  have h36 : Ready e a s36 36 := h
  have b36 : s36.mem.read = s.mem.read := rfl
  generalize st36 : step i36 s36 = s40
  obtain ⟨pc36,l36,df36,m36,d36,r36⟩ := exec36 h36.live st36.symm
  have loc36 : s36.regs.get .rdi + 48 = addr (a.state+48) := by rw [grdi];apply plusAddr (y:=48);omega
  erw [loc36] at d36
  have p36 := single ha h36 i36 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st36.symm
    (xs:=[rd (a.state+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i36,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc36)
  have h40 : Ready e a s40 40 := h36.move pc36 l36 df36 m36 .r9 (by simp [sysvCalleeSaved])
    r36 (by rw [r36 _ (by decide)];exact h36.slot)
  have x36 : s40.regs.get .r9 = addr (a.slot.toNat) := by exact d36.trans (readWord (s:=s36) (slotSpan he).fit (show u64At s36.mem.read (a.state+48) = a.slot.toNat from by rw [b36,orig];exact he.slot))
  have b40 : s40.mem.read = s.mem.read := by rw [m36]
  generalize st40 : step (i40 a.preset) s40 = s44
  obtain ⟨pc40,l40,df40,m40,d40,r40⟩ := exec40 a.preset h40.live st40.symm
  have p40 := single ha h40 (i40 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st40.symm (xs:=[]) rfl
  have h44 : Ready e a s44 44 := h40.move pc40 l40 df40 m40 .r9 (by simp [sysvCalleeSaved])
    r40 (by rw [r40 _ (by decide)];exact h40.slot)
  have x40 : s44.regs.get .r9 = addr (current a) := by rw [d40,x36,slotShift]
  have b44 : s44.mem.read = s.mem.read := by rw [m40];exact b40
  generalize st44 : step (i44 a.preset) s44 = s51
  obtain ⟨pc44,l44,df44,m44,d44,r44⟩ := exec44 a.preset h44.live st44.symm
  have p44 := single ha h44 (i44 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st44.symm (xs:=[]) rfl
  have h51 : Ready e a s51 51 := h44.move pc44 l44 df44 m44 .r11 (by simp [sysvCalleeSaved])
    r44 (by rw [r44 _ (by decide)];exact h44.slot)
  have x44 : s51.regs.get .r11 = addr (offset a.preset) := by rw [d44];generalize a.preset = pr;cases pr <;> rfl
  have b51 : s51.mem.read = s.mem.read := by rw [m44];exact b44
  generalize st51 : step i51 s51 = s54
  obtain ⟨pc51,l51,df51,m51,cf51,d51,r51⟩ := exec51 h51.live st51.symm
  have p51 := single ha h51 i51 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st51.symm (xs:=[]) rfl
  have h54 : Ready e a s54 54 := h51.move pc51 l51 df51 m51 .r11 (by simp [sysvCalleeSaved])
    r51 (by rw [r51 _ (by decide)];exact h51.slot)
  have x51 : s54.regs.get .r11 = addr (header a) := by rw [d51,x44,r44 .rdi (by decide),r40 .rdi (by decide),r36 .rdi (by decide),grdi];exact plusAddr (offset a.preset) (a.state) (header a) (by unfold header;omega)
  have b54 : s54.mem.read = s.mem.read := by rw [m51];exact b51
  generalize st54 : step i54 s54 = s57
  obtain ⟨pc54,l54,df54,m54,d54,r54⟩ := exec54 h54.live st54.symm
  have loc54 : s54.regs.get .r11 = addr (cell a 0) := by rw [x51];rfl
  erw [loc54] at d54
  have p54 := single ha h54 i54 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st54.symm
    (xs:=[rd (cell a 0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i54,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc54)
  have h57 : Ready e a s57 57 := h54.move pc54 l54 df54 m54 .r10 (by simp [sysvCalleeSaved])
    r54 (by rw [r54 _ (by decide)];exact h54.slot)
  have x54 : s57.regs.get .r10 = addr ((a.words 0).toNat) := by exact d54.trans (readWord (s:=s54) (cellSpan he 0 (by decide)).fit (show u64At s54.mem.read (cell a 0) = (a.words 0).toNat from by rw [b54,orig];exact he.words 0 (by decide)))
  have b57 : s57.mem.read = s.mem.read := by rw [m54];exact b54
  generalize st57 : step i57 s57 = s60
  obtain ⟨pc57,l57,df57,m57,d57,r57⟩ := exec57 h57.live st57.symm
  have p57 := single ha h57 i57 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st57.symm (xs:=[]) rfl
  have h60 : Ready e a s60 60 := h57.move pc57 l57 df57 m57 .r10 (by simp [sysvCalleeSaved])
    r57 (by rw [r57 _ (by decide)];exact h57.slot)
  have x57 : s60.regs.get .r10 = addr ((a.words 0).toNat*2) := by rw [d57,x54,leftShift]
  have b60 : s60.mem.read = s.mem.read := by rw [m57];exact b57
  generalize st60 : step i60 s60 = s64
  obtain ⟨pc60,l60,df60,m60,d60,r60⟩ := exec60 h60.live st60.symm
  have p60 := single ha h60 i60 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st60.symm (xs:=[]) rfl
  have h64 : Ready e a s64 64 := h60.move pc60 l60 df60 m60 .r10 (by simp [sysvCalleeSaved])
    r60 (by rw [r60 _ (by decide)];exact h60.slot)
  have x60 : s64.regs.get .r10 = addr (shifted a) := by rw [d60,x57];exact andAddr ((a.words 0).toNat*2) 14
  have b64 : s64.mem.read = s.mem.read := by rw [m60];exact b60
  generalize st64 : step i64 s64 = s71
  obtain ⟨pc64,l64,df64,m64,d64,r64⟩ := exec64 h64.live st64.symm
  have p64 := single ha h64 i64 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st64.symm (xs:=[]) rfl
  have h71 : Ready e a s71 71 := h64.move pc64 l64 df64 m64 .rdx (by simp [sysvCalleeSaved])
    r64 (by rw [r64 _ (by decide)];exact h64.slot)
  have x64 : s71.regs.get .rdx = addr (0) := by exact d64
  have b71 : s71.mem.read = s.mem.read := by rw [m64];exact b64
  generalize st71 : step i71 s71 = s74
  obtain ⟨pc71,l71,df71,m71,cf71,zf71,r71⟩ := exec71 h71.live st71.symm
  have p71 := single ha h71 i71 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st71.symm (xs:=[]) rfl
  have h74 : Ready e a s74 74 := h71.store pc71 l71 df71 r71 (by unfold Frame;rw [m71];exact h71.frame) rfl
  have b74 : s74.mem.read = s.mem.read := by rw [m71];exact b71
  obtain ⟨s76,h76,p74,m74,r74⟩ := branch74 ha h74 ((a.left.toNat+a.left.toNat)+a.left.toNat < (a.total.toNat+a.total.toNat)) (by
      simp only [Cc.eval,cf71,decide_eq_true_eq];erw [r64 .rax (by decide),r60 .rax (by decide),r57 .rax (by decide),r54 .rax (by decide),r51 .rax (by decide),r44 .rax (by decide),r40 .rax (by decide),r36 .rax (by decide),grax,r64 .rsi (by decide),r60 .rsi (by decide),r57 .rsi (by decide),r54 .rsi (by decide),r51 .rsi (by decide),r44 .rsi (by decide),r40 .rsi (by decide),r36 .rsi (by decide),grsi,addrVal ok.1,addrVal ok.2])
  have b76 : s76.mem.read = s.mem.read := by rw [m74];exact b74
  exact ⟨_,
    h76,
    (((((((((p36.join p40).join p44).join p51).join p54).join p57).join p60).join p64).join p71).join p74),
    b76,
    (by rw [r74, r71, r64 .rdi (by decide), r60 .rdi (by decide), r57 .rdi (by decide), r54 .rdi (by decide), r51 .rdi (by decide), r44 .rdi (by decide), r40 .rdi (by decide), r36 .rdi (by decide), grdi]),
    (by rw [r74, r71, r64 .rsi (by decide), r60 .rsi (by decide), r57 .rsi (by decide), r54 .rsi (by decide), r51 .rsi (by decide), r44 .rsi (by decide), r40 .rsi (by decide), r36 .rsi (by decide), grsi]),
    (by rw [r74, r71, x64]),
    (by rw [r74, r71, r64 .rcx (by decide), r60 .rcx (by decide), r57 .rcx (by decide), r54 .rcx (by decide), r51 .rcx (by decide), r44 .rcx (by decide), r40 .rcx (by decide), r36 .rcx (by decide), grcx]),
    (by rw [r74, r71, r64 .r8 (by decide), r60 .r8 (by decide), r57 .r8 (by decide), r54 .r8 (by decide), r51 .r8 (by decide), r44 .r8 (by decide), r40 .r8 (by decide), r36 .r8 (by decide), gr8]),
    (by rw [r74, r71, r64 .r9 (by decide), r60 .r9 (by decide), r57 .r9 (by decide), r54 .r9 (by decide), r51 .r9 (by decide), r44 .r9 (by decide), x40]),
    (by rw [r74, r71, r64 .r10 (by decide), x60]),
    (by rw [r74, r71, r64 .r11 (by decide), r60 .r11 (by decide), r57 .r11 (by decide), r54 .r11 (by decide), x51])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
