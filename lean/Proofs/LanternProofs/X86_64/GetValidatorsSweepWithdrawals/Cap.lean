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

def capLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 328 i328,
    entry e 338 i338,
    entry e 342 i342,
    entry e 346 i346]

def capData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (source a idx+48) 1]


theorem runCap (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (hi : idx < a.validators)
    (h : Ready e a s 328)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx)) :
    ∃ t, Ready e a t (if prefixByte m a idx = 1 then 352 else 348) ∧
      Segment e s t (capLog e a idx) (capData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (amount.toNat) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (32000000000) := by
  let s328 := s
  have h328 : Ready e a s328 328 := h
  have b328 : s328.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st328 : step i328 s328 = s338
  obtain ⟨pc328,l328,df328,m328,d328,r328⟩ := exec328 h328.live st328.symm
  have p328 := single ha h328 i328 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st328.symm (xs:=[]) rfl
  have h338 : Ready e a s338 338 := h328.move pc328 l328 df328 m328 .r10 (by simp [sysvCalleeSaved])
    r328 (by rw [r328 _ (by decide)];exact h328.slot)
  have x328 : s338.regs.get .r10 = addr (32000000000) := by exact d328
  have b338 : s338.mem.read = s.mem.read := by rw [m328]
  generalize st338 : step i338 s338 = s342
  obtain ⟨pc338,l338,df338,m338,d338,r338⟩ := exec338 h338.live st338.symm
  have loc338 : s338.regs.get .rcx + 48 = addr (source a idx+48) := by rw [r328 .rcx (by decide),grcx];exact (BitVec.ofNat_add (source a idx) 48).symm
  erw [loc338] at d338
  have p338 := single ha h338 i338 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st338.symm
    (xs:=[rd (source a idx+48) 1]) (by simp [accessOf,dataAccesses,operandAccess,i338,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc338)
  have h342 : Ready e a s342 342 := h338.move pc338 l338 df338 m338 .rax (by simp [sysvCalleeSaved])
    r338 (by rw [r338 _ (by decide)];exact h338.slot)
  have x338 : s342.regs.get .rax = addr (prefixByte m a idx) := by exact d338.trans (readFlag (s:=s338) (itemSpan he hi (off:=48) (n:=1) (by decide)).fit (show readLE s338.mem.read (source a idx+48) 1 = prefixByte m a idx from by rw [b338];exact (read.read he (itemSpan he hi (off:=48) (n:=1) (by decide))).trans (prefixRead _ _ _)))
  have b342 : s342.mem.read = s.mem.read := by rw [m338];exact b338
  generalize st342 : step i342 s342 = s346
  obtain ⟨pc342,l342,df342,m342,cf342,zf342,r342⟩ := exec342 h342.live st342.symm
  have p342 := single ha h342 i342 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st342.symm (xs:=[]) rfl
  have h346 : Ready e a s346 346 := h342.store pc342 l342 df342 r342 (by unfold Frame;rw [m342];exact h342.frame) rfl
  have b346 : s346.mem.read = s.mem.read := by rw [m342];exact b342
  obtain ⟨s348,h348,p346,m346,r346⟩ := branch346 ha h346 (prefixByte m a idx = 1) (by
      simp only [Cc.eval,zf342];rw [x338];exact wordEq (prefixLt _ _ _) (by decide : 1 < 2^64))
  have b348 : s348.mem.read = s.mem.read := by rw [m346];exact b346
  exact ⟨_,
    h348,
    (((p328.join p338).join p342).join p346),
    b348,
    (by rw [r346, r342, r338 .rdi (by decide), r328 .rdi (by decide), grdi]),
    (by rw [r346, r342, r338 .rdx (by decide), r328 .rdx (by decide), grdx]),
    (by rw [r346, r342, r338 .r8 (by decide), r328 .r8 (by decide), gr8]),
    (by rw [r346, r342, r338 .r9 (by decide), r328 .r9 (by decide), gr9]),
    (by rw [r346, r342, r338 .r11 (by decide), r328 .r11 (by decide), gr11]),
    (by rw [r346, r342, r338 .rsi (by decide), r328 .rsi (by decide), grsi]),
    (by rw [r346, r342, r338 .rcx (by decide), r328 .rcx (by decide), grcx]),
    (by rw [r346, r342, r338 .r10 (by decide), x328])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
