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

def incrementLog (e : Env) (_a : Args) : Log := [
    entry e 439 i439,
    entry e 443 i443,
    entry e 447 i447,
    entry e 451 i451]

def incrementData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out+8) 8,
    wr (a.out+8) 8]


theorem runIncrement (ha : admitted e m a) (he : Entry m a)
    (inc : k+1 < 2^64) (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 439)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a (k+1))) :
    ∃ t, Ready e a t 77 ∧
      Segment e s t (incrementLog e a) (incrementData e a) ∧
      Published m a t.mem.read ws next (k+1) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a (k+1)) := by
  let s439 := s
  have h439 : Ready e a s439 439 := h
  have b439 : s439.mem.read = s.mem.read := rfl
  generalize st439 : step i439 s439 = s443
  obtain ⟨pc439,l439,df439,m439,d439,r439⟩ := exec439 h439.live st439.symm
  have loc439 : s439.regs.get .r8 + 8 = addr (a.out+8) := by rw [gr8];exact (BitVec.ofNat_add (a.out) 8).symm
  rw [loc439] at d439
  have p439 := single ha h439 i439 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st439.symm
    (xs:=[rd (a.out+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i439,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc439)
  have h443 : Ready e a s443 443 := h439.move pc439 l439 df439 m439 .rax (by simp [sysvCalleeSaved])
    r439 (by rw [r439 _ (by decide)];exact h439.slot)
  have x439 : s443.regs.get .rax = addr (k) := by exact d439.trans (readWord (s:=s439) (outSpan he (off:=8) (by decide) (by decide)).fit (show u64At s439.mem.read (a.out+8) = k from by rw [b439];exact pub.done.2))
  have b443 : s443.mem.read = s.mem.read := by rw [m439]
  generalize st443 : step i443 s443 = s447
  obtain ⟨pc443,l443,df443,m443,d443,r443⟩ := exec443 h443.live st443.symm
  have p443 := single ha h443 i443 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st443.symm (xs:=[]) rfl
  have h447 : Ready e a s447 447 := h443.move pc443 l443 df443 m443 .rax (by simp [sysvCalleeSaved])
    r443 (by rw [r443 _ (by decide)];exact h443.slot)
  have x443 : s447.regs.get .rax = addr (k+1) := by rw [d443,x439];exact (BitVec.ofNat_add k 1).symm
  have b447 : s447.mem.read = s.mem.read := by rw [m443];exact b443
  generalize st447 : step i447 s447 = s451
  obtain ⟨pc447,l447,df447,m447,r447⟩ := exec447 h447.live st447.symm
  have loc447 : s447.regs.get .r8 + 8 = addr (a.out+8) := by rw [r443 .r8 (by decide),r439 .r8 (by decide),gr8];exact (BitVec.ofNat_add (a.out) 8).symm
  rw [loc447] at m447
  have p447 := single ha h447 i447 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st447.symm
    (xs:=[wr (a.out+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i447,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc447)
  obtain ⟨fr447,data447,same447⟩ := publish (t:=s451) h447.frame (outSpan he (off:=8) (by decide) (by decide)).fit
    (outSpan he (off:=8) (by decide) (by decide)).wr (n:=k+1) inc (by rw [m447,x443])
  have wr447 : Wrote s447.mem.read s451.mem.read (a.out+8) 8 (k+1) := ⟨data447.2,same447⟩
  have h451 : Ready e a s451 451 := h447.store pc447 l447 df447 r447 fr447 rfl
  rw [b447] at wr447
  have b451 := wr447
  obtain ⟨s456,h456,p451,m451,r451⟩ := back451 ha h451
  have b456 := b451
  rw [← show s456.mem.read = s451.mem.read by rw [m451]] at b456
  exact ⟨_,
    h456,
    (((p439.join p443).join p447).join p451),
    processed he pub small b456,
    (by rw [r451, r447, r443 .rdi (by decide), r439 .rdi (by decide), grdi]),
    (by rw [r451, r447, r443 .rdx (by decide), r439 .rdx (by decide), grdx]),
    (by rw [r451, r447, r443 .r8 (by decide), r439 .r8 (by decide), gr8]),
    (by rw [r451, r447, r443 .r9 (by decide), r439 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
