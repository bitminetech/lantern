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

def fullLog (e : Env) (a : Args) : Log := [
    entry e 108 i108,
    entry e 112 i112,
    entry e 115 (i115 a.mode),
    entry e 119 i119]

def fullData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.prior+16) 8]


theorem runFull (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (valid : a.used ≤ limit a)
    (h : Ready e a s 108)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (grax : s.regs.get .rax = addr (ws.size)) :
    ∃ t, Ready e a t (if limit a ≤ ws.size+a.used then 456 else 125) ∧
      Segment e s t (fullLog e a) (fullData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r10 = addr (a.used) := by
  let s108 := s
  have h108 : Ready e a s108 108 := h
  have b108 : s108.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st108 : step i108 s108 = s112
  obtain ⟨pc108,l108,df108,m108,d108,r108⟩ := exec108 h108.live st108.symm
  have loc108 : s108.regs.get .rdx + 16 = addr (a.prior+16) := by rw [grdx];exact (BitVec.ofNat_add (a.prior) 16).symm
  erw [loc108] at d108
  have p108 := single ha h108 i108 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st108.symm
    (xs:=[rd (a.prior+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i108,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc108)
  have h112 : Ready e a s112 112 := h108.move pc108 l108 df108 m108 .r10 (by simp [sysvCalleeSaved])
    r108 (by rw [r108 _ (by decide)];exact h108.slot)
  have x108 : s112.regs.get .r10 = addr (a.used) := by exact d108.trans (readWord (s:=s108) (priorSpan he (off:=16) (by decide) (by omega)).fit (show u64At s108.mem.read (a.prior+16) = a.used from by rw [b108];exact (read.read he (priorSpan he (off:=16) (by decide) (by omega)).toInput).trans he.priorSize))
  have b112 : s112.mem.read = s.mem.read := by rw [m108]
  generalize st112 : step i112 s112 = s115
  obtain ⟨pc112,l112,df112,m112,d112,r112⟩ := exec112 h112.live st112.symm
  have p112 := single ha h112 i112 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st112.symm (xs:=[]) rfl
  have h115 : Ready e a s115 115 := h112.move pc112 l112 df112 m112 .rax (by simp [sysvCalleeSaved])
    r112 (by rw [r112 _ (by decide)];exact h112.slot)
  have x112 : s115.regs.get .rax = addr (ws.size+a.used) := by rw [d112,r108 .rax (by decide),grax,x108];exact (BitVec.ofNat_add ws.size a.used).symm
  have b115 : s115.mem.read = s.mem.read := by rw [m112];exact b112
  generalize st115 : step (i115 a.mode) s115 = s119
  obtain ⟨pc115,l115,df115,m115,cf115,zf115,r115⟩ := exec115 a.mode h115.live st115.symm
  have p115 := single ha h115 (i115 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st115.symm (xs:=[]) rfl
  have h119 : Ready e a s119 119 := h115.store pc115 l115 df115 r115 (by unfold Frame;rw [m115];exact h115.frame) rfl
  have b119 : s119.mem.read = s.mem.read := by rw [m115];exact b115
  obtain ⟨s125,h125,p119,m119,r119⟩ := branch119 ha h119 (limit a ≤ ws.size+a.used) (by
      simp [Cc.eval,cf115];rw [x112,addrVal (bothLt small valid)];rw [modePreset];unfold limit maxCount;cases a.preset <;> rfl)
  have b125 : s125.mem.read = s.mem.read := by rw [m119];exact b119
  exact ⟨_,
    h125,
    (((p108.join p112).join p115).join p119),
    b125,
    (by rw [r119, r115, r112 .rdi (by decide), r108 .rdi (by decide), grdi]),
    (by rw [r119, r115, r112 .rdx (by decide), r108 .rdx (by decide), grdx]),
    (by rw [r119, r115, r112 .r8 (by decide), r108 .r8 (by decide), gr8]),
    (by rw [r119, r115, r112 .r9 (by decide), r108 .r9 (by decide), gr9]),
    (by rw [r119, r115, r112 .r10 (by decide), x108])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
