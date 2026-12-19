import LanternProofs.PayloadIndexArithmetic
import LanternProofs.X86_64.GetIndexedPayloadAttestation.CpuLemmas

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetIndexedPayloadAttestation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def setupLog (e : Env) (a : Args) : Log := [
    entry e 65 (i65 a.preset),
    entry e 69 (i69 a.preset),
    entry e 73 i73,
    entry e 76 (i76 a.preset),
    entry e 80 i80,
    entry e 83 (i83 a.preset),
    entry e 89 i89,
    entry e 92 i92,
    entry e 95 i95,
    entry e 102 (i102 a.preset)]

def setupData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runSetup (ha : admitted e m a) (he : Entry m a)
    (hit : available a)
    (h : Ready e a s 65)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.vote))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (a.requested))
    (grax : s.regs.get .rax = addr (delta a)) :
    ∃ t, Ready e a t 108 ∧
      Segment e s t (setupLog e a) (setupData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (seat a (0)) ∧
      t.regs.get .rsi = addr (maskAddr a 0) ∧
      t.regs.get .rdx = addr (cell a (selected a (0)).length) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (groups a.preset-0) := by
  let s65 := s
  have h65 : Ready e a s65 65 := h
  have b65 : s65.mem.read = s.mem.read := rfl
  generalize st65 : step (i65 a.preset) s65 = s69
  obtain ⟨pc65,l65,df65,m65,d65,r65⟩ := exec65 a.preset h65.live st65.symm
  have p65 := single ha h65 (i65 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st65.symm (xs:=[]) rfl
  have h69 : Ready e a s69 69 := h65.move pc65 l65 df65 m65 .rax (by simp [sysvCalleeSaved])
    r65 (by rw [r65 _ (by decide)];exact h65.slot)
  have x65 : s69.regs.get .rax = addr (highPart a) := by rw [d65,grax];exact highEq a
  have b69 : s69.mem.read = s.mem.read := by rw [m65]
  generalize st69 : step (i69 a.preset) s69 = s73
  obtain ⟨pc69,l69,df69,m69,d69,r69⟩ := exec69 a.preset h69.live st69.symm
  have p69 := single ha h69 (i69 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st69.symm (xs:=[]) rfl
  have h73 : Ready e a s73 73 := h69.move pc69 l69 df69 m69 .r8 (by simp [sysvCalleeSaved])
    r69 (by rw [r69 _ (by decide)];exact h69.slot)
  have x69 : s73.regs.get .r8 = addr (lowPart a) := by rw [d69,r65 .r8 (by decide),gr8];exact Eq.trans (show _ = addr a.requested &&& addr (slotsPerEpoch a.preset-1) by generalize a.preset = pr;cases pr <;> rfl) (lowEq a)
  have b73 : s73.mem.read = s.mem.read := by rw [m69];exact b69
  generalize st73 : step i73 s73 = s76
  obtain ⟨pc73,l73,df73,m73,d73,r73⟩ := exec73 h73.live st73.symm
  have p73 := single ha h73 i73 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st73.symm (xs:=[]) rfl
  have h76 : Ready e a s76 76 := h73.move pc73 l73 df73 m73 .rax (by simp [sysvCalleeSaved])
    r73 (by rw [r73 _ (by decide)];exact h73.slot)
  have x73 : s76.regs.get .rax = addr (index a) := by rw [d73,r69 .rax (by decide),x65,x69];exact joinEq he hit
  have b76 : s76.mem.read = s.mem.read := by rw [m73];exact b73
  generalize st76 : step (i76 a.preset) s76 = s80
  obtain ⟨pc76,l76,df76,m76,d76,r76⟩ := exec76 a.preset h76.live st76.symm
  have p76 := single ha h76 (i76 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st76.symm (xs:=[]) rfl
  have h80 : Ready e a s80 80 := h76.move pc76 l76 df76 m76 .rax (by simp [sysvCalleeSaved])
    r76 (by rw [r76 _ (by decide)];exact h76.slot)
  have x76 : s80.regs.get .rax = addr (index a * width a.preset) := by rw [d76,x73];exact Lantern.Reference.GetPtc.scaleEq (query a) (index a)
  have b80 : s80.mem.read = s.mem.read := by rw [m76];exact b76
  generalize st80 : step i80 s80 = s83
  obtain ⟨pc80,l80,df80,m80,d80,r80⟩ := exec80 h80.live st80.symm
  have p80 := single ha h80 i80 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st80.symm (xs:=[]) rfl
  have h83 : Ready e a s83 83 := h80.move pc80 l80 df80 m80 .rax (by simp [sysvCalleeSaved])
    r80 (by rw [r80 _ (by decide)];exact h80.slot)
  have x80 : s83.regs.get .rax = addr (index a * width a.preset+a.state) := by rw [d80,x76,r76 .rdi (by decide),r73 .rdi (by decide),r69 .rdi (by decide),r65 .rdi (by decide),grdi];exact plusAddr _ _ _ rfl
  have b83 : s83.mem.read = s.mem.read := by rw [m80];exact b80
  generalize st83 : step (i83 a.preset) s83 = s89
  obtain ⟨pc83,l83,df83,m83,d83,r83⟩ := exec83 a.preset h83.live st83.symm
  have p83 := single ha h83 (i83 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st83.symm (xs:=[]) rfl
  have h89 : Ready e a s89 89 := h83.move pc83 l83 df83 m83 .rax (by simp [sysvCalleeSaved])
    r83 (by rw [r83 _ (by decide)];exact h83.slot)
  have x83 : s89.regs.get .rax = addr (seat a 0) := by rw [d83,x80];exact seatAddr a
  have b89 : s89.mem.read = s.mem.read := by rw [m83];exact b83
  generalize st89 : step i89 s89 = s92
  obtain ⟨pc89,l89,df89,m89,d89,r89⟩ := exec89 h89.live st89.symm
  have p89 := single ha h89 i89 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st89.symm (xs:=[]) rfl
  have h92 : Ready e a s92 92 := h89.move pc89 l89 df89 m89 .rdi (by simp [sysvCalleeSaved])
    r89 (by rw [r89 _ (by decide)];exact h89.slot)
  have x89 : s92.regs.get .rdi = addr (seat a 0) := by rw [d89,x83]
  have b92 : s92.mem.read = s.mem.read := by rw [m89];exact b89
  generalize st92 : step i92 s92 = s95
  obtain ⟨pc92,l92,df92,m92,d92,r92⟩ := exec92 h92.live st92.symm
  have p92 := single ha h92 i92 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st92.symm (xs:=[]) rfl
  have h95 : Ready e a s95 95 := h92.move pc92 l92 df92 m92 .rdx (by simp [sysvCalleeSaved])
    r92 (by rw [r92 _ (by decide)];exact h92.slot)
  have x92 : s95.regs.get .rdx = addr (a.out) := by rw [d92,r89 .rcx (by decide),r83 .rcx (by decide),r80 .rcx (by decide),r76 .rcx (by decide),r73 .rcx (by decide),r69 .rcx (by decide),r65 .rcx (by decide),grcx]
  have b95 : s95.mem.read = s.mem.read := by rw [m92];exact b92
  generalize st95 : step i95 s95 = s102
  obtain ⟨pc95,l95,df95,m95,d95,r95⟩ := exec95 h95.live st95.symm
  have p95 := single ha h95 i95 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st95.symm (xs:=[]) rfl
  have h102 : Ready e a s102 102 := h95.move pc95 l95 df95 m95 .rdx (by simp [sysvCalleeSaved])
    r95 (by rw [r95 _ (by decide)];exact h95.slot)
  have x95 : s102.regs.get .rdx = addr (a.out+168) := by rw [d95,x92];exact plusAddr _ 168 _ rfl
  have b102 : s102.mem.read = s.mem.read := by rw [m95];exact b95
  generalize st102 : step (i102 a.preset) s102 = s108
  obtain ⟨pc102,l102,df102,m102,d102,r102⟩ := exec102 a.preset h102.live st102.symm
  have p102 := single ha h102 (i102 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st102.symm (xs:=[]) rfl
  have h108 : Ready e a s108 108 := h102.move pc102 l102 df102 m102 .r10 (by simp [sysvCalleeSaved])
    r102 (by rw [r102 _ (by decide)];exact h102.slot)
  have x102 : s108.regs.get .r10 = addr (groups a.preset) := by rw [d102];generalize a.preset = pr;cases pr <;> rfl
  have b108 : s108.mem.read = s.mem.read := by rw [m102];exact b102
  exact ⟨_,
    h108,
    (((((((((p65.join p69).join p73).join p76).join p80).join p83).join p89).join p92).join p95).join p102),
    b108,
    (by rw [r102 .rdi (by decide),r95 .rdi (by decide),r92 .rdi (by decide),x89]),
    (by rw [r102 .rsi (by decide),r95 .rsi (by decide),r92 .rsi (by decide),r89 .rsi (by decide),r83 .rsi (by decide),r80 .rsi (by decide),r76 .rsi (by decide),r73 .rsi (by decide),r69 .rsi (by decide),r65 .rsi (by decide),grsi];rfl),
    (by rw [r102 .rdx (by decide),x95];rfl),
    (by rw [r102 .rcx (by decide), r95 .rcx (by decide), r92 .rcx (by decide), r89 .rcx (by decide), r83 .rcx (by decide), r80 .rcx (by decide), r76 .rcx (by decide), r73 .rcx (by decide), r69 .rcx (by decide), r65 .rcx (by decide), grcx]),
    (by rw [x102];rfl)⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
