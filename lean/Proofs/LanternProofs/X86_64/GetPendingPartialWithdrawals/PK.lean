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

def pkLog (e : Env) (_a : Args) (_j : Nat) : Log := [
    entry e 169 i169,
    entry e 173 i173,
    entry e 176 i176]

def pkData (_e : Env) (a : Args) (j : Nat) : List DataAccess := [
    rd (cursor a j+32) 8]


theorem runPK (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : (prior m a)[j]? = some w)
    (h : Ready e a s 169)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (cursor a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t (if w.validatorIndex ≠ named idx then 191 else 178) ∧
      Segment e s t (pkLog e a j) (pkData e a j) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (cursor a j) ∧
      t.regs.get .r10 = addr (n+1) := by
  let s169 := s
  have h169 : Ready e a s169 169 := h
  have b169 : s169.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := priorRow row
  generalize st169 : step i169 s169 = s173
  obtain ⟨pc169,l169,df169,m169,d169,r169⟩ := exec169 h169.live st169.symm
  have loc169 : s169.regs.get .rcx + 32 = addr (cursor a j+32) := by rw [grcx];exact (BitVec.ofNat_add (cursor a j) 32).symm
  erw [loc169] at d169
  have p169 := single ha h169 i169 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st169.symm
    (xs:=[rd (cursor a j+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i169,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc169)
  have h173 : Ready e a s173 173 := h169.move pc169 l169 df169 m169 .rax (by simp [sysvCalleeSaved])
    r169 (by rw [r169 _ (by decide)];exact h169.slot)
  have x169 : s173.regs.get .rax = addr (w.validatorIndex.toNat) := by exact d169.trans (readWord (s:=s169) (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).fit (show u64At s169.mem.read (cursor a j+32) = w.validatorIndex.toNat from by rw [b169];exact (read.read he (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).toInput).trans ahead.2.1))
  have b173 : s173.mem.read = s.mem.read := by rw [m169]
  generalize st173 : step i173 s173 = s176
  obtain ⟨pc173,l173,df173,m173,cf173,zf173,r173⟩ := exec173 h173.live st173.symm
  have p173 := single ha h173 i173 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st173.symm (xs:=[]) rfl
  have h176 : Ready e a s176 176 := h173.store pc173 l173 df173 r173 (by unfold Frame;rw [m173];exact h173.frame) rfl
  have b176 : s176.mem.read = s.mem.read := by rw [m173];exact b173
  obtain ⟨s178,h178,p176,m176,r176⟩ := branch176 ha h176 (w.validatorIndex ≠ named idx) (by
      rw [show Cc.eval .ne s176.flags = !s176.flags.zf from rfl,zf173,x169,r169 .r11 (by decide),gr11];rw [different];exact tagIndex _ _)
  have b178 : s178.mem.read = s.mem.read := by rw [m176];exact b176
  exact ⟨_,
    h178,
    ((p169.join p173).join p176),
    b178,
    (by rw [r176, r173, r169 .rdi (by decide), grdi]),
    (by rw [r176, r173, r169 .rdx (by decide), grdx]),
    (by rw [r176, r173, r169 .r8 (by decide), gr8]),
    (by rw [r176, r173, r169 .r9 (by decide), gr9]),
    (by rw [r176, r173, r169 .r11 (by decide), gr11]),
    (by rw [r176, r173, r169 .rsi (by decide), grsi]),
    (by rw [r176, r173, r169 .rcx (by decide), grcx]),
    (by rw [r176, r173, r169 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
