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

def pkLog (e : Env) (_a : Args) (_j : Nat) : Log := [
    entry e 163 i163,
    entry e 167 i167,
    entry e 170 i170]

def pkData (_e : Env) (a : Args) (j : Nat) : List DataAccess := [
    rd (cursor a j+32) 8]


theorem runPK (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : (prior m a)[j]? = some w)
    (h : Ready e a s 163)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (cursor a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t (if w.validatorIndex ≠ named idx then 185 else 172) ∧
      Segment e s t (pkLog e a j) (pkData e a j) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (cursor a j) ∧
      t.regs.get .r10 = addr (n+1) := by
  let s163 := s
  have h163 : Ready e a s163 163 := h
  have b163 : s163.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := priorRow row
  generalize st163 : step i163 s163 = s167
  obtain ⟨pc163,l163,df163,m163,d163,r163⟩ := exec163 h163.live st163.symm
  have loc163 : s163.regs.get .rcx + 32 = addr (cursor a j+32) := by rw [grcx];exact (BitVec.ofNat_add (cursor a j) 32).symm
  rw [loc163] at d163
  have p163 := single ha h163 i163 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st163.symm
    (xs:=[rd (cursor a j+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i163,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc163)
  have h167 : Ready e a s167 167 := h163.move pc163 l163 df163 m163 .rax (by simp [sysvCalleeSaved])
    r163 (by rw [r163 _ (by decide)];exact h163.slot)
  have x163 : s167.regs.get .rax = addr (w.validatorIndex.toNat) := by exact d163.trans (readWord (s:=s163) (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).fit (show u64At s163.mem.read (cursor a j+32) = w.validatorIndex.toNat from by rw [b163];exact (read.read he (priorAligned he ahead.1 (off:=32) (by decide) (by decide)).toInput).trans ahead.2.1))
  have b167 : s167.mem.read = s.mem.read := by rw [m163]
  generalize st167 : step i167 s167 = s170
  obtain ⟨pc167,l167,df167,m167,cf167,zf167,r167⟩ := exec167 h167.live st167.symm
  have p167 := single ha h167 i167 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st167.symm (xs:=[]) rfl
  have h170 : Ready e a s170 170 := h167.store pc167 l167 df167 r167 (by unfold Frame;rw [m167];exact h167.frame) rfl
  have b170 : s170.mem.read = s.mem.read := by rw [m167];exact b167
  obtain ⟨s172,h172,p170,m170,r170⟩ := branch170 ha h170 (w.validatorIndex ≠ named idx) (by
      rw [show Cc.eval .ne s170.flags = !s170.flags.zf from rfl,zf167,x163,r163 .r11 (by decide),gr11];rw [different];exact tags _ _)
  have b172 : s172.mem.read = s.mem.read := by rw [m170];exact b170
  exact ⟨_,
    h172,
    ((p163.join p167).join p170),
    b172,
    (by rw [r170, r167, r163 .rdi (by decide), grdi]),
    (by rw [r170, r167, r163 .rdx (by decide), grdx]),
    (by rw [r170, r167, r163 .r8 (by decide), gr8]),
    (by rw [r170, r167, r163 .r9 (by decide), gr9]),
    (by rw [r170, r167, r163 .r11 (by decide), gr11]),
    (by rw [r170, r167, r163 .rsi (by decide), grsi]),
    (by rw [r170, r167, r163 .rcx (by decide), grcx]),
    (by rw [r170, r167, r163 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals
