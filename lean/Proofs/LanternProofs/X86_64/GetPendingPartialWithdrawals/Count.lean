import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetPendingPartialWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def countLog (e : Env) (a : Args) : Log := [
    entry e 94 i94,
    entry e 98 (i98 a.mode),
    entry e 102 i102]

def countData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out+32) 8]


theorem runCount (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 94)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k)) :
    ∃ t, Ready e a t (if portion a ≤ ws.size then 456 else 108) ∧
      Segment e s t (countLog e a) (countData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .rax = addr (ws.size) := by
  let s94 := s
  have h94 : Ready e a s94 94 := h
  have b94 : s94.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st94 : step i94 s94 = s98
  obtain ⟨pc94,l94,df94,m94,d94,r94⟩ := exec94 h94.live st94.symm
  have loc94 : s94.regs.get .r8 + 32 = addr (a.out+32) := by rw [gr8];exact (BitVec.ofNat_add (a.out) 32).symm
  erw [loc94] at d94
  have p94 := single ha h94 i94 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st94.symm
    (xs:=[rd (a.out+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i94,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc94)
  have h98 : Ready e a s98 98 := h94.move pc94 l94 df94 m94 .rax (by simp [sysvCalleeSaved])
    r94 (by rw [r94 _ (by decide)];exact h94.slot)
  have x94 : s98.regs.get .rax = addr (ws.size) := by exact d94.trans (readWord (s:=s94) (outSpan he (off:=32) (by decide) (by decide)).fit (show u64At s94.mem.read (a.out+32) = ws.size from by rw [b94];exact pub.count.2))
  have b98 : s98.mem.read = s.mem.read := by rw [m94]
  generalize st98 : step (i98 a.mode) s98 = s102
  obtain ⟨pc98,l98,df98,m98,cf98,zf98,r98⟩ := exec98 a.mode h98.live st98.symm
  have p98 := single ha h98 (i98 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st98.symm (xs:=[]) rfl
  have h102 : Ready e a s102 102 := h98.store pc98 l98 df98 r98 (by unfold Frame;rw [m98];exact h98.frame) rfl
  have b102 : s102.mem.read = s.mem.read := by rw [m98];exact b98
  obtain ⟨s108,h108,p102,m102,r102⟩ := branch102 ha h102 (portion a ≤ ws.size) (by
      simp [Cc.eval,cf98];rw [x94,addrVal (Nat.lt_of_le_of_lt small (limitLt a))];rw [modePreset];unfold portion;cases a.preset <;> rfl)
  have b108 : s108.mem.read = s.mem.read := by rw [m102];exact b102
  exact ⟨_,
    h108,
    ((p94.join p98).join p102),
    b108,
    (by rw [r102, r98, r94 .rdi (by decide), grdi]),
    (by rw [r102, r98, r94 .rdx (by decide), grdx]),
    (by rw [r102, r98, r94 .r8 (by decide), gr8]),
    (by rw [r102, r98, r94 .r9 (by decide), gr9]),
    (by rw [r102, r98, x94])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
