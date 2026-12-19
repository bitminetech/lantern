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

def checkdepositLog (e : Env) (a : Args) (_idx : Nat) : Log := [
    entry e 69 i69,
    entry e 73 (i73 a.preset),
    entry e 80 i80]

def checkdepositData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (record a idx+80) 8,
    rd (finalizedAt a) 8]


theorem runCheckDeposit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.checkDeposit idx))
    (orig : s.mem.read = m)
    (h : Ready e a s 69)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.request))
    (grdx : s.regs.get .rdx = addr (a.config))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx)) :
    ∃ t, Ready e a t (if ¬active a idx then 229 else 86) ∧
      Segment e s t (checkdepositLog e a idx) (checkdepositData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.request) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) := by
  let s69 := s
  have h69 : Ready e a s69 69 := h
  have b69 : s69.mem.read = s.mem.read := rfl
  have hi : idx < a.size := hp
  generalize st69 : step i69 s69 = s73
  obtain ⟨pc69,l69,df69,m69,d69,r69⟩ := exec69 h69.live st69.symm
  have loc69 : s69.regs.get .r9 + 80 = addr (record a idx+80) := by rw [gr9];exact plusAddr _ 80 _ rfl
  erw [loc69] at d69
  have p69 := single ha h69 i69 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st69.symm
    (xs:=[rd (record a idx+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i69,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes];exact loc69)
  have h73 : Ready e a s73 73 := h69.move pc69 l69 df69 m69 .rax (by simp [sysvCalleeSaved])
    r69 (by rw [r69 _ (by decide)];exact h69.slot)
  have x69 : s73.regs.get .rax = addr ((a.builder idx).depositEpoch.toNat) := by exact d69.trans (readWord (s:=s69) (depositSpan he hi).fit (show u64At s69.mem.read (record a idx+80) = (a.builder idx).depositEpoch.toNat from by rw [b69,orig];exact he.deposits idx hi))
  have b73 : s73.mem.read = s.mem.read := by rw [m69]
  generalize st73 : step (i73 a.preset) s73 = s80
  obtain ⟨pc73,l73,df73,m73,cf73,r73⟩ := exec73 a.preset h73.live st73.symm
  have loc73 : s73.regs.get .rdi + addr (IsActiveBuilder.finalizedCheckpointEpochOffset a.preset) = addr (finalizedAt a) := by rw [r69 .rdi (by decide),grdi];exact plusAddr _ _ _ rfl

  have p73 := single ha h73 (i73 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st73.symm
    (xs:=[rd (finalizedAt a) 8]) (by generalize a.preset = pr at loc73 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i73,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes,IsActiveBuilder.buildersOffset,IsActiveBuilder.finalizedCheckpointEpochOffset,GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset,GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset] at loc73 ⊢ <;> exact loc73)
  have load73 := readWord (s:=s73) (finalSpan he).fit (show readLE s73.mem.read (finalizedAt a) 8 = a.finalized.toNat from by rw [b73,orig];exact he.finalized)
  have h80 : Ready e a s80 80 := h73.store pc73 l73 df73 r73 (by unfold Frame;rw [m73];exact h73.frame) rfl
  have b80 : s80.mem.read = s.mem.read := by rw [m73];exact b73
  obtain ⟨s86,h86,p80,m80,r80⟩ := branch80 ha h80 (¬active a idx) (by
      simp only [Cc.eval,cf73,Bool.not_eq_true,decide_eq_false_iff_not];erw [loc73,load73,x69,addrVal (UInt64.toNat_lt _),addrVal (UInt64.toNat_lt _)];simp [active])
  have b86 : s86.mem.read = s.mem.read := by rw [m80];exact b80
  exact ⟨_,
    h86,
    ((p69.join p73).join p80),
    b86,
    (by rw [r80, r73, r69 .rdi (by decide), grdi]),
    (by rw [r80, r73, r69 .rsi (by decide), grsi]),
    (by rw [r80, r73, r69 .rdx (by decide), grdx]),
    (by rw [r80, r73, r69 .r8 (by decide), gr8]),
    (by rw [r80, r73, r69 .r9 (by decide), gr9]),
    (by rw [r80, r73, r69 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
