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

def beginqueueLog (e : Env) (a : Args) (_idx : Nat) : Log := [
    entry e 122 i122,
    entry e 125 (i125 a.preset),
    entry e 132 i132,
    entry e 135 (i135 a.preset)]

def beginqueueData (_e : Env) (a : Args) (_idx : Nat) : List DataAccess := [
    rd (header a) 8,
    rd (header a+8) 8]


theorem runBeginQueue (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.beginQueue idx))
    (orig : s.mem.read = m)
    (h : Ready e a s 122)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.config))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (record a idx))
    (gr10 : s.regs.get .r10 = addr (idx)) :
    ∃ t, Ready e a t 142 ∧
      Segment e s t (beginqueueLog e a idx) (beginqueueData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.state+a.start+40*0) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .rcx = addr (a.count-0) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (record a idx) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (0) := by
  let s122 := s
  have h122 : Ready e a s122 122 := h
  have b122 : s122.mem.read = s.mem.read := rfl
  have hi : idx < a.size := hp
  generalize st122 : step i122 s122 = s125
  obtain ⟨pc122,l122,df122,m122,d122,r122⟩ := exec122 h122.live st122.symm
  have p122 := single ha h122 i122 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st122.symm (xs:=[]) rfl
  have h125 : Ready e a s125 125 := h122.move pc122 l122 df122 m122 .r11 (by simp [sysvCalleeSaved])
    r122 (by rw [r122 _ (by decide)];exact h122.slot)
  have x122 : s125.regs.get .r11 = addr (0) := by exact d122
  have b125 : s125.mem.read = s.mem.read := by rw [m122]
  generalize st125 : step (i125 a.preset) s125 = s132
  obtain ⟨pc125,l125,df125,m125,d125,r125⟩ := exec125 a.preset h125.live st125.symm
  have loc125 : s125.regs.get .rdi + addr (GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset a.preset) = addr (header a) := by rw [r122 .rdi (by decide),grdi];exact plusAddr _ _ _ rfl
  erw [loc125] at d125
  have p125 := single ha h125 (i125 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st125.symm
    (xs:=[rd (header a) 8]) (by generalize a.preset = pr at loc125 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i125,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes,IsActiveBuilder.buildersOffset,IsActiveBuilder.finalizedCheckpointEpochOffset,GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset,GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset] at loc125 ⊢ <;> exact loc125)
  have h132 : Ready e a s132 132 := h125.move pc125 l125 df125 m125 .rsi (by simp [sysvCalleeSaved])
    r125 (by rw [r125 _ (by decide)];exact h125.slot)
  have x125 : s132.regs.get .rsi = addr (a.start) := by exact d125.trans (readWord (s:=s125) (headerSpan he).fit (show u64At s125.mem.read (header a) = a.start from by rw [b125,orig];exact he.start))
  have b132 : s132.mem.read = s.mem.read := by rw [m125];exact b125
  generalize st132 : step i132 s132 = s135
  obtain ⟨pc132,l132,df132,m132,d132,r132⟩ := exec132 h132.live st132.symm
  have p132 := single ha h132 i132 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st132.symm (xs:=[]) rfl
  have h135 : Ready e a s135 135 := h132.move pc132 l132 df132 m132 .rsi (by simp [sysvCalleeSaved])
    r132 (by rw [r132 _ (by decide)];exact h132.slot)
  have x132 : s135.regs.get .rsi = addr (a.start+a.state) := by rw [d132,x125,r125 .rdi (by decide),r122 .rdi (by decide),grdi];exact (plusAddr _ _ _ rfl)
  have b135 : s135.mem.read = s.mem.read := by rw [m132];exact b132
  generalize st135 : step (i135 a.preset) s135 = s142
  obtain ⟨pc135,l135,df135,m135,d135,r135⟩ := exec135 a.preset h135.live st135.symm
  have loc135 : s135.regs.get .rdi + addr (GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset a.preset + 8) = addr (header a+8) := by rw [r132 .rdi (by decide),r125 .rdi (by decide),r122 .rdi (by decide),grdi];exact plusAddr _ _ _ (Nat.add_assoc _ _ _).symm
  erw [loc135] at d135
  have p135 := single ha h135 (i135 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st135.symm
    (xs:=[rd (header a+8) 8]) (by generalize a.preset = pr at loc135 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i135,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes,IsActiveBuilder.buildersOffset,IsActiveBuilder.finalizedCheckpointEpochOffset,GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset,GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset] at loc135 ⊢ <;> exact loc135)
  have h142 : Ready e a s142 142 := h135.move pc135 l135 df135 m135 .rcx (by simp [sysvCalleeSaved])
    r135 (by rw [r135 _ (by decide)];exact h135.slot)
  have x135 : s142.regs.get .rcx = addr (a.count) := by exact d135.trans (readWord (s:=s135) (countSpan he).fit (show u64At s135.mem.read (header a+8) = a.count from by rw [b135,orig];exact he.count))
  have b142 : s142.mem.read = s.mem.read := by rw [m135];exact b135
  exact ⟨_,
    h142,
    (((p122.join p125).join p132).join p135),
    b142,
    (by rw [r135 .rdi (by decide), r132 .rdi (by decide), r125 .rdi (by decide), r122 .rdi (by decide), grdi]),
    (by rw [r135 .rsi (by decide),x132];apply congrArg addr;omega),
    (by rw [r135 .rdx (by decide), r132 .rdx (by decide), r125 .rdx (by decide), r122 .rdx (by decide), grdx]),
    x135,
    (by rw [r135 .r8 (by decide), r132 .r8 (by decide), r125 .r8 (by decide), r122 .r8 (by decide), gr8]),
    (by rw [r135 .r9 (by decide), r132 .r9 (by decide), r125 .r9 (by decide), r122 .r9 (by decide), gr9]),
    (by rw [r135 .r10 (by decide), r132 .r10 (by decide), r125 .r10 (by decide), r122 .r10 (by decide), gr10]),
    (by rw [r135 .r11 (by decide), r132 .r11 (by decide), r125 .r11 (by decide), x122])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
