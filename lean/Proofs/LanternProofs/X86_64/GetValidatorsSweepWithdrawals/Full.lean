import LanternProofs.ValidatorSweepMatching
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

def fullLog (e : Env) (a : Args) : Log := [
    entry e 106 i106,
    entry e 110 i110,
    entry e 114 i114,
    entry e 117 (i117 a.mode),
    entry e 121 i121]

def fullData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.prior+16) 8,
    rd (a.out+32) 8]


theorem runFull (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (valid : a.used ≤ limit a)
    (h : Ready e a s 106)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx)) :
    ∃ t, Ready e a t (if limit a ≤ ws.size+a.used then 482 else 127) ∧
      Segment e s t (fullLog e a) (fullData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r10 = addr (a.used) := by
  let s106 := s
  have h106 : Ready e a s106 106 := h
  have b106 : s106.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st106 : step i106 s106 = s110
  obtain ⟨pc106,l106,df106,m106,d106,r106⟩ := exec106 h106.live st106.symm
  have loc106 : s106.regs.get .rdx + 16 = addr (a.prior+16) := by rw [grdx];exact (BitVec.ofNat_add (a.prior) 16).symm
  erw [loc106] at d106
  have p106 := single ha h106 i106 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st106.symm
    (xs:=[rd (a.prior+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i106,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc106)
  have h110 : Ready e a s110 110 := h106.move pc106 l106 df106 m106 .r10 (by simp [sysvCalleeSaved])
    r106 (by rw [r106 _ (by decide)];exact h106.slot)
  have x106 : s110.regs.get .r10 = addr (a.used) := by exact d106.trans (readWord (s:=s106) (priorSpan he (off:=16) (by decide) (by omega)).fit (show u64At s106.mem.read (a.prior+16) = a.used from by rw [b106];exact (read.read he (priorSpan he (off:=16) (by decide) (by omega)).toInput).trans he.priorSize))
  have b110 : s110.mem.read = s.mem.read := by rw [m106]
  generalize st110 : step i110 s110 = s114
  obtain ⟨pc110,l110,df110,m110,d110,r110⟩ := exec110 h110.live st110.symm
  have loc110 : s110.regs.get .r8 + 32 = addr (a.out+32) := by rw [r106 .r8 (by decide),gr8];exact (BitVec.ofNat_add (a.out) 32).symm
  erw [loc110] at d110
  have p110 := single ha h110 i110 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st110.symm
    (xs:=[rd (a.out+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i110,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc110)
  have h114 : Ready e a s114 114 := h110.move pc110 l110 df110 m110 .rax (by simp [sysvCalleeSaved])
    r110 (by rw [r110 _ (by decide)];exact h110.slot)
  have x110 : s114.regs.get .rax = addr (ws.size) := by exact d110.trans (readWord (s:=s110) (outSpan he (off:=32) (by decide) (by decide)).fit (show u64At s110.mem.read (a.out+32) = ws.size from by rw [b110];exact pub.count.2))
  have b114 : s114.mem.read = s.mem.read := by rw [m110];exact b110
  generalize st114 : step i114 s114 = s117
  obtain ⟨pc114,l114,df114,m114,d114,r114⟩ := exec114 h114.live st114.symm
  have p114 := single ha h114 i114 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st114.symm (xs:=[]) rfl
  have h117 : Ready e a s117 117 := h114.move pc114 l114 df114 m114 .rax (by simp [sysvCalleeSaved])
    r114 (by rw [r114 _ (by decide)];exact h114.slot)
  have x114 : s117.regs.get .rax = addr (ws.size+a.used) := by rw [d114,x110,r110 .r10 (by decide),x106];exact (BitVec.ofNat_add ws.size a.used).symm
  have b117 : s117.mem.read = s.mem.read := by rw [m114];exact b114
  generalize st117 : step (i117 a.mode) s117 = s121
  obtain ⟨pc117,l117,df117,m117,cf117,zf117,r117⟩ := exec117 a.mode h117.live st117.symm
  have p117 := single ha h117 (i117 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st117.symm (xs:=[]) rfl
  have h121 : Ready e a s121 121 := h117.store pc117 l117 df117 r117 (by unfold Frame;rw [m117];exact h117.frame) rfl
  have b121 : s121.mem.read = s.mem.read := by rw [m117];exact b117
  obtain ⟨s127,h127,p121,m121,r121⟩ := branch121 ha h121 (limit a ≤ ws.size+a.used) (by
      simp [Cc.eval,cf117];rw [x114,addrVal (bothLt small valid)];rw [modePreset];unfold limit maxCount;cases a.preset <;> rfl)
  have b127 : s127.mem.read = s.mem.read := by rw [m121];exact b121
  exact ⟨_,
    h127,
    ((((p106.join p110).join p114).join p117).join p121),
    b127,
    (by rw [r121, r117, r114 .rdi (by decide), r110 .rdi (by decide), r106 .rdi (by decide), grdi]),
    (by rw [r121, r117, r114 .rdx (by decide), r110 .rdx (by decide), r106 .rdx (by decide), grdx]),
    (by rw [r121, r117, r114 .r8 (by decide), r110 .r8 (by decide), r106 .r8 (by decide), gr8]),
    (by rw [r121, r117, r114 .r9 (by decide), r110 .r9 (by decide), r106 .r9 (by decide), gr9]),
    (by rw [r121, r117, r114 .r10 (by decide), r110 .r10 (by decide), x106])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
