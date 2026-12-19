import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.ReadFlag
import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetValidatorsSweepWithdrawals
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

def otherLog (e : Env) (a : Args) : Log := [
    entry e 297 (i297 a.mode),
    entry e 301 i301]

def otherData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runOther (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e a s 297)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (grax : s.regs.get .rax = addr (prefixByte m a idx)) :
    ∃ t, Ready e a t (if prefixByte m a idx ≠ lastPrefix a.era then 449 else 307) ∧
      Segment e s t (otherLog e a) (otherData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (amount.toNat) ∧
      t.regs.get .rcx = addr (source a idx) := by
  let s297 := s
  have h297 : Ready e a s297 297 := h
  have b297 : s297.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st297 : step (i297 a.mode) s297 = s301
  obtain ⟨pc297,l297,df297,m297,cf297,zf297,r297⟩ := exec297 a.mode h297.live st297.symm
  have p297 := single ha h297 (i297 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st297.symm (xs:=[]) rfl
  have h301 : Ready e a s301 301 := h297.store pc297 l297 df297 r297 (by unfold Frame;rw [m297];exact h297.frame) rfl
  have b301 : s301.mem.read = s.mem.read := by rw [m297]
  obtain ⟨s307,h307,p301,m301,r301⟩ := branch301 ha h301 (prefixByte m a idx ≠ lastPrefix a.era) (by
      simp only [Cc.eval,zf297];rw [grax];have h := notEq (prefixLt m a idx) (lastLt a);unfold Args.mode;generalize a.era = k at *;cases a.preset <;> cases k <;> exact h)
  have b307 : s307.mem.read = s.mem.read := by rw [m301];exact b301
  exact ⟨_,
    h307,
    (p297.join p301),
    b307,
    (by rw [r301, r297, grdi]),
    (by rw [r301, r297, grdx]),
    (by rw [r301, r297, gr8]),
    (by rw [r301, r297, gr9]),
    (by rw [r301, r297, gr11]),
    (by rw [r301, r297, grsi]),
    (by rw [r301, r297, grcx])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
