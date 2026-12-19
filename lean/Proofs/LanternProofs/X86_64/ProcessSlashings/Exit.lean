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
def exitLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 65 i65,
    entry e 69 i69,
    entry e 72 i72]

def exitData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (record a idx+112) 8]


theorem runExit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (hi : idx < a.validators)
    (h : Ready e a s 65)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (grdx : s.regs.get .rdx = addr (current a))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t (if (a.exitEpoch idx).toNat ≤ current a then 87 else 74) ∧
      Segment e s t (exitLog e a idx) (exitData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .rdx = addr (current a) ∧
      t.regs.get .r11 = addr (acc) := by
  let s65 := s
  have h65 : Ready e a s65 65 := h
  have b65 : s65.mem.read = s.mem.read := rfl
  generalize st65 : step i65 s65 = s69
  obtain ⟨pc65,l65,df65,m65,d65,r65⟩ := exec65 h65.live st65.symm
  have loc65 : s65.regs.get .rsi + 112 = addr (record a idx+112) := by rw [grsi];apply plusAddr (y:=112);omega
  erw [loc65] at d65
  have p65 := single ha h65 i65 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st65.symm
    (xs:=[rd (record a idx+112) 8]) (by simp [accessOf,dataAccesses,operandAccess,i65,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc65)
  have h69 : Ready e a s69 69 := h65.move pc65 l65 df65 m65 .rax (by simp [sysvCalleeSaved])
    r65 (by rw [r65 _ (by decide)];exact h65.slot)
  have x65 : s69.regs.get .rax = addr ((a.exitEpoch idx).toNat) := by exact d65.trans (readWord (s:=s65) (itemSpan he hi (off:=112) (by decide) (by decide)).fit (show u64At s65.mem.read (record a idx+112) = (a.exitEpoch idx).toNat from by rw [b65,orig];exact exitEpochRead he idx hi))
  have b69 : s69.mem.read = s.mem.read := by rw [m65]
  generalize st69 : step i69 s69 = s72
  obtain ⟨pc69,l69,df69,m69,cf69,zf69,r69⟩ := exec69 h69.live st69.symm
  have p69 := single ha h69 i69 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st69.symm (xs:=[]) rfl
  have h72 : Ready e a s72 72 := h69.store pc69 l69 df69 r69 (by unfold Frame;rw [m69];exact h69.frame) rfl
  have b72 : s72.mem.read = s.mem.read := by rw [m69];exact b69
  obtain ⟨s74,h74,p72,m72,r72⟩ := branch72 ha h72 ((a.exitEpoch idx).toNat ≤ current a) (by
      simp [Cc.eval,cf69];rw [r65 .rdx (by decide),grdx,x65,addrVal (epochLt a),addrVal (a.exitEpoch idx).toNat_lt])
  have b74 : s74.mem.read = s.mem.read := by rw [m72];exact b72
  exact ⟨_,
    h74,
    ((p65.join p69).join p72),
    b74,
    (by rw [r72, r69, r65 .rdi (by decide), grdi]),
    (by rw [r72, r69, r65 .rcx (by decide), grcx]),
    (by rw [r72, r69, r65 .r8 (by decide), gr8]),
    (by rw [r72, r69, r65 .rsi (by decide), grsi]),
    (by rw [r72, r69, r65 .rdx (by decide), grdx]),
    (by rw [r72, r69, r65 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
