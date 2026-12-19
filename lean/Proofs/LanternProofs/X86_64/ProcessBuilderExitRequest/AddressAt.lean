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

def addressatLog (e : Env) (_a : Args) (_idx : Nat) (_k : Nat) : Log := [
    entry e 100 i100,
    entry e 106 i106,
    entry e 110 i110]

def addressatData (_e : Env) (a : Args) (idx : Nat) (k : Nat) : List DataAccess := [
    rd (record a idx+49+k) 1,
    rd (a.request+k) 1]


theorem runAddressAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.addressAt idx k))
    (orig : s.mem.read = m)
    (h : Ready e a s 100)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.request))
    (grdx : s.regs.get .rdx = addr (a.config))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (k)) :
    ∃ t, Ready e a t (if byte a idx k ≠ source a k then 229 else 112) ∧
      Segment e s t (addressatLog e a idx k) (addressatData e a idx k) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.request) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (k) := by
  let s100 := s
  have h100 : Ready e a s100 100 := h
  have b100 : s100.mem.read = s.mem.read := rfl
  obtain ⟨hi,hk⟩ := hp
  generalize st100 : step i100 s100 = s106
  obtain ⟨pc100,l100,df100,m100,d100,r100⟩ := exec100 h100.live st100.symm
  have loc100 : s100.regs.get .r9 + s100.regs.get .r11 + 49 = addr (record a idx+49+k) := by rw [gr9,gr11];rw [plusAddr _ _ _ rfl];exact plusAddr _ 49 _ (by omega)
  erw [loc100] at d100
  have p100 := single ha h100 i100 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st100.symm
    (xs:=[rd (record a idx+49+k) 1]) (by simp [accessOf,dataAccesses,operandAccess,i100,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes];exact loc100)
  have h106 : Ready e a s106 106 := h100.move pc100 l100 df100 m100 .rax (by simp [sysvCalleeSaved])
    r100 (by rw [r100 _ (by decide)];exact h100.slot)
  have x100 : s106.regs.get .rax = addr (byte a idx k) := by exact d100.trans (readFlag (s:=s100) (addressSpan he hi hk).fit (show readLE s100.mem.read (record a idx+49+k) 1 = byte a idx k from by rw [b100,orig];exact readByte (he.addresses idx hi) hk))
  have b106 : s106.mem.read = s.mem.read := by rw [m100]
  generalize st106 : step i106 s106 = s110
  obtain ⟨pc106,l106,df106,m106,zf106,r106⟩ := exec106 h106.live st106.symm
  have loc106 : s106.regs.get .rsi + s106.regs.get .r11 = addr (a.request+k) := by rw [r100 .rsi (by decide),grsi,r100 .r11 (by decide),gr11];rw [plusAddr _ _ _ rfl]

  have p106 := single ha h106 i106 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st106.symm
    (xs:=[rd (a.request+k) 1]) (by simp [accessOf,dataAccesses,operandAccess,i106,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes];exact loc106)
  have load106 := load8 (s:=s106) (sourceSpan he hk).fit (show readLE s106.mem.read (a.request+k) 1 = source a k from by rw [b106,orig];exact readByte he.source hk)
  have h110 : Ready e a s110 110 := h106.store pc106 l106 df106 r106 (by unfold Frame;rw [m106];exact h106.frame) rfl
  have b110 : s110.mem.read = s.mem.read := by rw [m106];exact b106
  obtain ⟨s112,h112,p110,m110,r110⟩ := branch110 ha h110 (byte a idx k ≠ source a k) (by
      simp only [Cc.eval,zf106];erw [loc106,load106,x100];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact narrow8 (UInt8.toNat_lt _) (UInt8.toNat_lt _))
  have b112 : s112.mem.read = s.mem.read := by rw [m110];exact b110
  exact ⟨_,
    h112,
    ((p100.join p106).join p110),
    b112,
    (by rw [r110, r106, r100 .rdi (by decide), grdi]),
    (by rw [r110, r106, r100 .rsi (by decide), grsi]),
    (by rw [r110, r106, r100 .rdx (by decide), grdx]),
    (by rw [r110, r106, r100 .r8 (by decide), gr8]),
    (by rw [r110, r106, r100 .r9 (by decide), gr9]),
    (by rw [r110, r106, r100 .r10 (by decide), gr10]),
    (by rw [r110, r106, r100 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
