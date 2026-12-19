import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuildersSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def incrementLog (e : Env) (_a : Args) : Log := [
    entry e 393 i393,
    entry e 397 i397,
    entry e 401 i401,
    entry e 405 i405]

def incrementData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out+8) 8,
    wr (a.out+8) 8]


theorem runIncrement (ha : admitted e m a) (he : Entry m a)
    (inc : k+1 < 2^64) (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 393)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx)) :
    ∃ t, Ready e a t 74 ∧
      Segment e s t (incrementLog e a) (incrementData e a) ∧
      Published m a t.mem.read ws next (k+1) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) := by
  let s393 := s
  have h393 : Ready e a s393 393 := h
  have b393 : s393.mem.read = s.mem.read := rfl
  generalize st393 : step i393 s393 = s397
  obtain ⟨pc393,l393,df393,m393,d393,r393⟩ := exec393 h393.live st393.symm
  have loc393 : s393.regs.get .r8 + 8 = addr (a.out+8) := by rw [gr8];exact (BitVec.ofNat_add (a.out) 8).symm
  rw [loc393] at d393
  have p393 := single ha h393 i393 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st393.symm
    (xs:=[rd (a.out+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i393,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc393)
  have h397 : Ready e a s397 397 := h393.move pc393 l393 df393 m393 .rax (by simp [sysvCalleeSaved])
    r393 (by rw [r393 _ (by decide)];exact h393.slot)
  have x393 : s397.regs.get .rax = addr (k) := by exact d393.trans (readWord (s:=s393) (outSpan he (off:=8) (by decide) (by decide)).fit (show u64At s393.mem.read (a.out+8) = k from by rw [b393];exact pub.done.2))
  have b397 : s397.mem.read = s.mem.read := by rw [m393]
  generalize st397 : step i397 s397 = s401
  obtain ⟨pc397,l397,df397,m397,d397,r397⟩ := exec397 h397.live st397.symm
  have p397 := single ha h397 i397 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st397.symm (xs:=[]) rfl
  have h401 : Ready e a s401 401 := h397.move pc397 l397 df397 m397 .rax (by simp [sysvCalleeSaved])
    r397 (by rw [r397 _ (by decide)];exact h397.slot)
  have x397 : s401.regs.get .rax = addr (k+1) := by rw [d397,x393];exact (BitVec.ofNat_add k 1).symm
  have b401 : s401.mem.read = s.mem.read := by rw [m397];exact b397
  generalize st401 : step i401 s401 = s405
  obtain ⟨pc401,l401,df401,m401,r401⟩ := exec401 h401.live st401.symm
  have loc401 : s401.regs.get .r8 + 8 = addr (a.out+8) := by rw [r397 .r8 (by decide),r393 .r8 (by decide),gr8];exact (BitVec.ofNat_add (a.out) 8).symm
  rw [loc401] at m401
  have p401 := single ha h401 i401 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st401.symm
    (xs:=[wr (a.out+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i401,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc401)
  obtain ⟨fr401,data401,same401⟩ := publish (t:=s405) h401.frame (outSpan he (off:=8) (by decide) (by decide)).fit
    (outSpan he (off:=8) (by decide) (by decide)).wr (n:=k+1) inc (by rw [m401,x397])
  have wr401 : Wrote s401.mem.read s405.mem.read (a.out+8) 8 (k+1) := ⟨data401.2,same401⟩
  have h405 : Ready e a s405 405 := h401.store pc401 l401 df401 r401 fr401 rfl
  rw [b401] at wr401
  have b405 := wr401
  obtain ⟨s410,h410,p405,m405,r405⟩ := back405 ha h405
  have b410 := b405
  rw [← show s410.mem.read = s405.mem.read by rw [m405]] at b410
  exact ⟨_,
    h410,
    (((p393.join p397).join p401).join p405),
    processed he pub small b410,
    (by rw [r405, r401, r397 .rdi (by decide), r393 .rdi (by decide), grdi]),
    (by rw [r405, r401, r397 .rdx (by decide), r393 .rdx (by decide), grdx]),
    (by rw [r405, r401, r397 .r8 (by decide), r393 .r8 (by decide), gr8]),
    (by rw [r405, r401, r397 .r9 (by decide), r393 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals
