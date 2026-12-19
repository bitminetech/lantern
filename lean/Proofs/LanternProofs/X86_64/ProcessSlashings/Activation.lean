import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.X86_64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.X86_64.ProcessSlashings

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessSlashings
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def activationLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 56 i56,
    entry e 60 i60,
    entry e 63 i63]

def activationData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (record a idx+104) 8]


theorem runActivation (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (hi : idx < a.validators)
    (h : Ready e a s 56)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (grdx : s.regs.get .rdx = addr (current a))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if current a < (a.activation idx).toNat then 87 else 65) ∧
      Segment e s t (activationLog e a idx) (activationData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .rdx = addr (current a) ∧
      t.regs.get .r11 = addr (acc) := by
  let s56 := s
  have h56 : Ready e a s56 56 := h
  have b56 : s56.mem.read = s.mem.read := rfl
  generalize st56 : step i56 s56 = s60
  obtain ⟨pc56,l56,df56,m56,d56,r56⟩ := exec56 h56.live st56.symm
  have loc56 : s56.regs.get .rsi + 104 = addr (record a idx+104) := by rw [grsi];apply plusAddr (y:=104);omega
  erw [loc56] at d56
  have p56 := single ha h56 i56 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st56.symm
    (xs:=[rd (record a idx+104) 8]) (by simp [accessOf,dataAccesses,operandAccess,i56,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc56)
  have h60 : Ready e a s60 60 := h56.move pc56 l56 df56 m56 .rax (by simp [sysvCalleeSaved])
    r56 (by rw [r56 _ (by decide)];exact h56.slot)
  have x56 : s60.regs.get .rax = addr ((a.activation idx).toNat) := by exact d56.trans (readWord (s:=s56) (itemSpan he hi (off:=104) (by decide) (by decide)).fit (show u64At s56.mem.read (record a idx+104) = (a.activation idx).toNat from by rw [b56,orig];exact activationRead he idx hi))
  have b60 : s60.mem.read = s.mem.read := by rw [m56]
  generalize st60 : step i60 s60 = s63
  obtain ⟨pc60,l60,df60,m60,cf60,zf60,r60⟩ := exec60 h60.live st60.symm
  have p60 := single ha h60 i60 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st60.symm (xs:=[]) rfl
  have h63 : Ready e a s63 63 := h60.store pc60 l60 df60 r60 (by unfold Frame;rw [m60];exact h60.frame) rfl
  have b63 : s63.mem.read = s.mem.read := by rw [m60];exact b60
  obtain ⟨s65,h65,p63,m63,r63⟩ := branch63 ha h63 (current a < (a.activation idx).toNat) (by
      simp only [Cc.eval,cf60,decide_eq_true_eq];erw [r56 .rdx (by decide),grdx,x56,addrVal (epochLt a),addrVal (a.activation idx).toNat_lt])
  have b65 : s65.mem.read = s.mem.read := by rw [m63];exact b63
  exact ⟨_,
    h65,
    ((p56.join p60).join p63),
    b65,
    (by rw [r63, r60, r56 .rdi (by decide), grdi]),
    (by rw [r63, r60, r56 .rcx (by decide), grcx]),
    (by rw [r63, r60, r56 .r8 (by decide), gr8]),
    (by rw [r63, r60, r56 .rsi (by decide), grsi]),
    (by rw [r63, r60, r56 .rdx (by decide), grdx]),
    (by rw [r63, r60, r56 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
