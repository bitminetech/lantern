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

def ptLog (e : Env) (_a : Args) : Log := [
    entry e 164 i164,
    entry e 167 i167]

def ptData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runPT (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hn : n < 2^64)
    (h : Ready e a s 164)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (cursor a j))
    (gr10 : s.regs.get .r10 = addr (n)) :
    ∃ t, Ready e a t (if n = 0 then 201 else 169) ∧
      Segment e s t (ptLog e a) (ptData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (cursor a j) ∧
      t.regs.get .r10 = addr (n) := by
  let s164 := s
  have h164 : Ready e a s164 164 := h
  have b164 : s164.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st164 : step i164 s164 = s167
  obtain ⟨pc164,l164,df164,m164,zf164,r164⟩ := exec164 h164.live st164.symm
  have p164 := single ha h164 i164 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st164.symm (xs:=[]) rfl
  have h167 : Ready e a s167 167 := h164.store pc164 l164 df164 r164 (by unfold Frame;rw [m164];exact h164.frame) rfl
  have b167 : s167.mem.read = s.mem.read := by rw [m164]
  obtain ⟨s169,h169,p167,m167,r167⟩ := branch167 ha h167 (n = 0) (by
      simp only [Cc.eval,zf164,beq_iff_eq];rw [gr10];exact addrZero hn)
  have b169 : s169.mem.read = s.mem.read := by rw [m167];exact b167
  exact ⟨_,
    h169,
    (p164.join p167),
    b169,
    (by rw [r167, r164, grdi]),
    (by rw [r167, r164, grdx]),
    (by rw [r167, r164, gr8]),
    (by rw [r167, r164, gr9]),
    (by rw [r167, r164, gr11]),
    (by rw [r167, r164, grsi]),
    (by rw [r167, r164, grcx]),
    (by rw [r167, r164, gr10])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
