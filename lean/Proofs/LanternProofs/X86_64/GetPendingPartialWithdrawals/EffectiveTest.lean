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

def effectivetestLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 313 i313,
    entry e 323 i323,
    entry e 327 i327,
    entry e 330 i330]

def effectivetestData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (source a idx+80) 8]


theorem runEffectiveTest (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (hi : idx < a.validators)
    (h : Ready e a s 313)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx)) :
    ∃ t, Ready e a t (if effective m a idx < 32000000000 then 435 else 332) ∧
      Segment e s t (effectivetestLog e a idx) (effectivetestData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr (amount.toNat) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (32000000000) := by
  let s313 := s
  have h313 : Ready e a s313 313 := h
  have b313 : s313.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st313 : step i313 s313 = s323
  obtain ⟨pc313,l313,df313,m313,d313,r313⟩ := exec313 h313.live st313.symm
  have p313 := single ha h313 i313 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st313.symm (xs:=[]) rfl
  have h323 : Ready e a s323 323 := h313.move pc313 l313 df313 m313 .r10 (by simp [sysvCalleeSaved])
    r313 (by rw [r313 _ (by decide)];exact h313.slot)
  have x313 : s323.regs.get .r10 = addr (32000000000) := by exact d313
  have b323 : s323.mem.read = s.mem.read := by rw [m313]
  generalize st323 : step i323 s323 = s327
  obtain ⟨pc323,l323,df323,m323,d323,r323⟩ := exec323 h323.live st323.symm
  have loc323 : s323.regs.get .rcx + 80 = addr (source a idx+80) := by rw [r313 .rcx (by decide),grcx];exact (BitVec.ofNat_add (source a idx) 80).symm
  erw [loc323] at d323
  have p323 := single ha h323 i323 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st323.symm
    (xs:=[rd (source a idx+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i323,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc323)
  have h327 : Ready e a s327 327 := h323.move pc323 l323 df323 m323 .rax (by simp [sysvCalleeSaved])
    r323 (by rw [r323 _ (by decide)];exact h323.slot)
  have x323 : s327.regs.get .rax = addr (effective m a idx) := by exact d323.trans (readWord (s:=s323) (itemAligned he hi (off:=80) (by decide) (by decide)).fit (show u64At s323.mem.read (source a idx+80) = effective m a idx from by rw [b323];exact (read.read he (itemAligned he hi (off:=80) (by decide) (by decide)).toInput).trans rfl))
  have b327 : s327.mem.read = s.mem.read := by rw [m323];exact b323
  generalize st327 : step i327 s327 = s330
  obtain ⟨pc327,l327,df327,m327,cf327,zf327,r327⟩ := exec327 h327.live st327.symm
  have p327 := single ha h327 i327 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st327.symm (xs:=[]) rfl
  have h330 : Ready e a s330 330 := h327.store pc327 l327 df327 r327 (by unfold Frame;rw [m327];exact h327.frame) rfl
  have b330 : s330.mem.read = s.mem.read := by rw [m327];exact b327
  obtain ⟨s332,h332,p330,m330,r330⟩ := branch330 ha h330 (effective m a idx < 32000000000) (by
      simp [Cc.eval,cf327];rw [x323,addrVal (show effective m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _),r323 .r10 (by decide),x313,addrVal (by decide : 32000000000 < 2^64)])
  have b332 : s332.mem.read = s.mem.read := by rw [m330];exact b330
  exact ⟨_,
    h332,
    (((p313.join p323).join p327).join p330),
    b332,
    (by rw [r330, r327, r323 .rdi (by decide), r313 .rdi (by decide), grdi]),
    (by rw [r330, r327, r323 .rdx (by decide), r313 .rdx (by decide), grdx]),
    (by rw [r330, r327, r323 .r8 (by decide), r313 .r8 (by decide), gr8]),
    (by rw [r330, r327, r323 .r9 (by decide), r313 .r9 (by decide), gr9]),
    (by rw [r330, r327, r323 .r11 (by decide), r313 .r11 (by decide), gr11]),
    (by rw [r330, r327, r323 .rsi (by decide), r313 .rsi (by decide), grsi]),
    (by rw [r330, r327, r323 .rcx (by decide), r313 .rcx (by decide), grcx]),
    (by rw [r330, r327, r323 .r10 (by decide), x313])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
