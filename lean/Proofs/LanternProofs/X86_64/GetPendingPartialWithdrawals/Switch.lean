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

def switchLog (e : Env) (_a : Args) : Log := [
    entry e 201 i201,
    entry e 205 i205]

def switchData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out+32) 8]


theorem runSwitch (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 201)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (sum.toNat)) :
    ∃ t, Ready e a t 208 ∧
      Segment e s t (switchLog e a) (switchData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (ws.size) := by
  let s201 := s
  have h201 : Ready e a s201 201 := h
  have b201 : s201.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st201 : step i201 s201 = s205
  obtain ⟨pc201,l201,df201,m201,d201,r201⟩ := exec201 h201.live st201.symm
  have loc201 : s201.regs.get .r8 + 32 = addr (a.out+32) := by rw [gr8];exact (BitVec.ofNat_add (a.out) 32).symm
  erw [loc201] at d201
  have p201 := single ha h201 i201 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st201.symm
    (xs:=[rd (a.out+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i201,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc201)
  have h205 : Ready e a s205 205 := h201.move pc201 l201 df201 m201 .r10 (by simp [sysvCalleeSaved])
    r201 (by rw [r201 _ (by decide)];exact h201.slot)
  have x201 : s205.regs.get .r10 = addr (ws.size) := by exact d201.trans (readWord (s:=s201) (outSpan he (off:=32) (by decide) (by decide)).fit (show u64At s201.mem.read (a.out+32) = ws.size from by rw [b201];exact pub.count.2))
  have b205 : s205.mem.read = s.mem.read := by rw [m201]
  generalize st205 : step i205 s205 = s208
  obtain ⟨pc205,l205,df205,m205,d205,r205⟩ := exec205 h205.live st205.symm
  have p205 := single ha h205 i205 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st205.symm (xs:=[]) rfl
  have h208 : Ready e a s208 208 := h205.move pc205 l205 df205 m205 .rcx (by simp [sysvCalleeSaved])
    r205 (by rw [r205 _ (by decide)];exact h205.slot)
  have x205 : s208.regs.get .rcx = addr (a.out) := by rw [d205,r201 .r8 (by decide),gr8]
  have b208 : s208.mem.read = s.mem.read := by rw [m205];exact b205
  exact ⟨_,
    h208,
    (p201.join p205),
    b208,
    (by rw [r205 .rdi (by decide), r201 .rdi (by decide), grdi]),
    (by rw [r205 .rdx (by decide), r201 .rdx (by decide), grdx]),
    (by rw [r205 .r8 (by decide), r201 .r8 (by decide), gr8]),
    (by rw [r205 .r9 (by decide), r201 .r9 (by decide), gr9]),
    (by rw [r205 .r11 (by decide), r201 .r11 (by decide), gr11]),
    (by rw [r205 .rsi (by decide), r201 .rsi (by decide), grsi]),
    x205,
    (by rw [r205 .r10 (by decide), x201])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
