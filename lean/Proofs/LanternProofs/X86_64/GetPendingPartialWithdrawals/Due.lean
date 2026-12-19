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

def dueLog (e : Env) (a : Args) (_k : Nat) : Log := [
    entry e 125 i125,
    entry e 129 (i129 a.mode),
    entry e 133 i133,
    entry e 137 i137]

def dueData (_e : Env) (a : Args) (k : Nat) : List DataAccess := [
    rd (a.state+48) 8,
    rd (pending a k+16) 8]


theorem runDue (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hq : k < a.queued)
    (h : Ready e a s 125)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr10 : s.regs.get .r10 = addr (a.used)) :
    ∃ t, Ready e a t (if epoch a < readyAt m a k then 456 else 143) ∧
      Segment e s t (dueLog e a k) (dueData e a k) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r10 = addr (a.used) := by
  let s125 := s
  have h125 : Ready e a s125 125 := h
  have b125 : s125.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st125 : step i125 s125 = s129
  obtain ⟨pc125,l125,df125,m125,d125,r125⟩ := exec125 h125.live st125.symm
  have loc125 : s125.regs.get .rdi + 48 = addr (a.state+48) := by rw [grdi];exact (BitVec.ofNat_add (a.state) 48).symm
  erw [loc125] at d125
  have p125 := single ha h125 i125 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st125.symm
    (xs:=[rd (a.state+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i125,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc125)
  have h129 : Ready e a s129 129 := h125.move pc125 l125 df125 m125 .rax (by simp [sysvCalleeSaved])
    r125 (by rw [r125 _ (by decide)];exact h125.slot)
  have x125 : s129.regs.get .rax = addr (a.slot) := by exact d125.trans (readWord (s:=s125) (slotSpan he).fit (show u64At s125.mem.read (a.state+48) = a.slot from by rw [b125];exact (read.read he (slotSpan he).toInput).trans he.clock))
  have b129 : s129.mem.read = s.mem.read := by rw [m125]
  generalize st129 : step (i129 a.mode) s129 = s133
  obtain ⟨pc129,l129,df129,m129,d129,r129⟩ := exec129 a.mode h129.live st129.symm
  have p129 := single ha h129 (i129 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st129.symm (xs:=[]) rfl
  have h133 : Ready e a s133 133 := h129.move pc129 l129 df129 m129 .rax (by simp [sysvCalleeSaved])
    r129 (by rw [r129 _ (by decide)];exact h129.slot)
  have x129 : s133.regs.get .rax = addr (epoch a) := by rw [d129,x125,modePreset,clockShift he]
  have b133 : s133.mem.read = s.mem.read := by rw [m129];exact b129
  generalize st133 : step i133 s133 = s137
  obtain ⟨pc133,l133,df133,m133,cf133,zf133,r133⟩ := exec133 h133.live st133.symm
  have loc133 : s133.regs.get .r9 + 16 = addr (pending a k+16) := by rw [r129 .r9 (by decide),r125 .r9 (by decide),gr9];exact (BitVec.ofNat_add (pending a k) 16).symm

  have p133 := single ha h133 i133 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st133.symm
    (xs:=[rd (pending a k+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i133,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc133)
  have load133 := readWord (s:=s133) (pendingSpan he hq (off:=16) (by decide) (by decide)).fit (show u64At s133.mem.read (pending a k+16) = readyAt m a k from by rw [b133];exact (read.read he (pendingSpan he hq (off:=16) (by decide) (by decide)).toInput).trans rfl)
  have h137 : Ready e a s137 137 := h133.store pc133 l133 df133 r133 (by unfold Frame;rw [m133];exact h133.frame) rfl
  have b137 : s137.mem.read = s.mem.read := by rw [m133];exact b133
  obtain ⟨s143,h143,p137,m137,r137⟩ := branch137 ha h137 (epoch a < readyAt m a k) (by
      simp only [Cc.eval,cf133,Bool.not_eq_true,decide_eq_false_iff_not,decide_eq_true_eq,Nat.not_lt];erw [x129,addrVal (clockLt he),loc133,load133,addrVal (show readyAt m a k < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have b143 : s143.mem.read = s.mem.read := by rw [m137];exact b137
  exact ⟨_,
    h143,
    (((p125.join p129).join p133).join p137),
    b143,
    (by rw [r137, r133, r129 .rdi (by decide), r125 .rdi (by decide), grdi]),
    (by rw [r137, r133, r129 .rdx (by decide), r125 .rdx (by decide), grdx]),
    (by rw [r137, r133, r129 .r8 (by decide), r125 .r8 (by decide), gr8]),
    (by rw [r137, r133, r129 .r9 (by decide), r125 .r9 (by decide), gr9]),
    (by rw [r137, r133, r129 .r10 (by decide), r125 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
