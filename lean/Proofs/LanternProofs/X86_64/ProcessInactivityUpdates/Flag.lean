import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.X86_64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.X86_64.ProcessInactivityUpdates

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessInactivityUpdates
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
private theorem lowBits {x : Nat} (hx : x < 256) :
    Value.trunc .d (addr x) = addr x := by
  apply BitVec.eq_of_toNat_eq
  change (addr x &&& 4294967295#64).toNat = _
  rw [BitVec.toNat_and,show (4294967295#64).toNat = 2^32-1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod,addrVal (by omega),Nat.mod_eq_of_lt (by omega)]


private theorem maskBits {x : Nat} (hx : x < 256) :
    Value.trunc .d (Value.trunc .d (addr x) &&& 2) = addr (x &&& 2) := by
  rw [lowBits hx,maskEq,lowBits (by have : x &&& 2 ≤ 2 := Nat.and_le_right;omega)]

def flagLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 156 i156,
    entry e 160 i160,
    entry e 163 i163,
    entry e 166 i166]

def flagData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (atFlag a idx) 1]


theorem runFlag (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read idx)
    (hi : idx < a.validators)
    (h : Ready e a s 156)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx)) :
    ∃ t, Ready e a t (if hasFlag (a.flags idx) 1 = false then 200 else 168) ∧
      Segment e s t (flagLog e a idx) (flagData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) := by
  let s156 := s
  have h156 : Ready e a s156 156 := h
  have b156 : s156.mem.read = s.mem.read := rfl
  generalize st156 : step i156 s156 = s160
  obtain ⟨pc156,l156,df156,m156,d156,r156⟩ := exec156 h156.live st156.symm
  have loc156 : s156.regs.get .r9 = addr (atFlag a idx) := by rw [gr9]
  erw [loc156] at d156
  have p156 := single ha h156 i156 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st156.symm
    (xs:=[rd (atFlag a idx) 1]) (by simp [accessOf,dataAccesses,operandAccess,i156,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc156)
  have h160 : Ready e a s160 160 := h156.move pc156 l156 df156 m156 .rax (by simp [sysvCalleeSaved])
    r156 (by rw [r156 _ (by decide)];exact h156.slot)
  have x156 : s160.regs.get .rax = addr ((a.flags idx).toNat) := by exact d156.trans (readFlag (s:=s156) (flagSpan he hi).fit (show readLE s156.mem.read (atFlag a idx) 1 = (a.flags idx).toNat from by rw [b156];exact (read.read (Nat.le_of_lt hi) (flagSpan he hi)).trans (flagEq he hi)))
  have b160 : s160.mem.read = s.mem.read := by rw [m156]
  have step160 := exec160 s160 h160.live
  dsimp only at step160
  generalize st160 : step i160 s160 = s163 at step160
  obtain ⟨l160,m160,pc160,df160,d160,r160⟩ := step160
  have p160 := single ha h160 i160 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st160.symm (xs:=[]) rfl
  have h163 : Ready e a s163 163 := h160.move pc160 l160 df160 m160 .rax (by simp [sysvCalleeSaved])
    r160 (by rw [r160 _ (by decide)];exact h160.slot)
  have x160 : s163.regs.get .rax = addr ((a.flags idx).toNat &&& 2) := by rw [d160,x156];exact maskBits (a.flags idx).toBitVec.isLt
  have b163 : s163.mem.read = s.mem.read := by rw [m160];exact b160
  generalize st163 : step i163 s163 = s166
  obtain ⟨pc163,l163,df163,m163,zf163,r163⟩ := exec163 h163.live st163.symm
  have p163 := single ha h163 i163 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st163.symm (xs:=[]) rfl
  have h166 : Ready e a s166 166 := h163.store pc163 l163 df163 r163 (by unfold Frame;rw [m163];exact h163.frame) rfl
  have b166 : s166.mem.read = s.mem.read := by rw [m163];exact b163
  obtain ⟨s168,h168,p166,m166,r166⟩ := branch166 ha h166 (hasFlag (a.flags idx) 1 = false) (by
      simp only [Cc.eval,zf163];rw [x160];rw [beq_iff_eq];exact maskZero _)
  have b168 : s168.mem.read = s.mem.read := by rw [m166];exact b166
  exact ⟨_,
    h168,
    (((p156.join p160).join p163).join p166),
    b168,
    (by rw [r166, r163, r160 .rdi (by decide), r156 .rdi (by decide), grdi]),
    (by rw [r166, r163, r160 .rsi (by decide), r156 .rsi (by decide), grsi]),
    (by rw [r166, r163, r160 .rdx (by decide), r156 .rdx (by decide), grdx]),
    (by rw [r166, r163, r160 .rcx (by decide), r156 .rcx (by decide), grcx]),
    (by rw [r166, r163, r160 .r8 (by decide), r156 .r8 (by decide), gr8]),
    (by rw [r166, r163, r160 .r9 (by decide), r156 .r9 (by decide), gr9]),
    (by rw [r166, r163, r160 .r10 (by decide), r156 .r10 (by decide), gr10]),
    (by rw [r166, r163, r160 .r11 (by decide), r156 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates
