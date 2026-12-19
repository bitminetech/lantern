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

def paLog (e : Env) (_a : Args) (_j : Nat) : Log := [
    entry e 178 i178,
    entry e 182 i182,
    entry e 185 i185]

def paData (_e : Env) (a : Args) (j : Nat) : List DataAccess := [
    rd (cursor a j+64) 8]


theorem runPA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : (prior m a)[j]? = some w)
    (h : Ready e a s 178)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (cursor a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t (if 2^64 ≤ sum.toNat+w.amount.toNat then 477 else 191) ∧
      Segment e s t (paLog e a j) (paData e a j) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr (sum.toNat+w.amount.toNat) ∧
      t.regs.get .rcx = addr (cursor a j) ∧
      t.regs.get .r10 = addr (n+1) := by
  let s178 := s
  have h178 : Ready e a s178 178 := h
  have b178 : s178.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := priorRow row
  generalize st178 : step i178 s178 = s182
  obtain ⟨pc178,l178,df178,m178,d178,r178⟩ := exec178 h178.live st178.symm
  have loc178 : s178.regs.get .rcx + 64 = addr (cursor a j+64) := by rw [grcx];exact (BitVec.ofNat_add (cursor a j) 64).symm
  erw [loc178] at d178
  have p178 := single ha h178 i178 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st178.symm
    (xs:=[rd (cursor a j+64) 8]) (by simp [accessOf,dataAccesses,operandAccess,i178,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc178)
  have h182 : Ready e a s182 182 := h178.move pc178 l178 df178 m178 .rax (by simp [sysvCalleeSaved])
    r178 (by rw [r178 _ (by decide)];exact h178.slot)
  have x178 : s182.regs.get .rax = addr (w.amount.toNat) := by exact d178.trans (readWord (s:=s178) (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).fit (show u64At s178.mem.read (cursor a j+64) = w.amount.toNat from by rw [b178];exact (read.read he (priorAligned he ahead.1 (off:=64) (by decide) (by decide)).toInput).trans ahead.2.2))
  have b182 : s182.mem.read = s.mem.read := by rw [m178]
  generalize st182 : step i182 s182 = s185
  obtain ⟨pc182,l182,df182,m182,cf182,d182,r182⟩ := exec182 h182.live st182.symm
  have p182 := single ha h182 i182 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st182.symm (xs:=[]) rfl
  have h185 : Ready e a s185 185 := h182.move pc182 l182 df182 m182 .rsi (by simp [sysvCalleeSaved])
    r182 (by rw [r182 _ (by decide)];exact h182.slot)
  have x182 : s185.regs.get .rsi = addr (sum.toNat+w.amount.toNat) := by rw [d182,r178 .rsi (by decide),grsi,x178];exact (BitVec.ofNat_add sum.toNat w.amount.toNat).symm
  have b185 : s185.mem.read = s.mem.read := by rw [m182];exact b182
  obtain ⟨s191,h191,p185,m185,r185⟩ := branch185 ha h185 (2^64 ≤ sum.toNat+w.amount.toNat) (by
      simp only [Cc.eval,cf182,decide_eq_true_eq];rw [r178 .rsi (by decide),grsi,x178,addrVal (UInt64.toNat_lt _),addrVal (UInt64.toNat_lt _)])
  have b191 : s191.mem.read = s.mem.read := by rw [m185];exact b185
  exact ⟨_,
    h191,
    ((p178.join p182).join p185),
    b191,
    (by rw [r185, r182 .rdi (by decide), r178 .rdi (by decide), grdi]),
    (by rw [r185, r182 .rdx (by decide), r178 .rdx (by decide), grdx]),
    (by rw [r185, r182 .r8 (by decide), r178 .r8 (by decide), gr8]),
    (by rw [r185, r182 .r9 (by decide), r178 .r9 (by decide), gr9]),
    (by rw [r185, r182 .r11 (by decide), r178 .r11 (by decide), gr11]),
    (by rw [r185, x182]),
    (by rw [r185, r182 .rcx (by decide), r178 .rcx (by decide), grcx]),
    (by rw [r185, r182 .r10 (by decide), r178 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
