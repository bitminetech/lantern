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
def addLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 205 i205,
    entry e 208 i208,
    entry e 211 i211]

def addData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (dest a idx) 8,
    rd (a.config+192) 8]


theorem runAdd (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read idx)
    (hi : idx < a.validators)
    (ok : biasPtr a ≠ 0)
    (h : Ready e a s 205)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx)) :
    ∃ t, Ready e a t (if 2^64 ≤ (a.scores idx).toNat+a.bias.toNat then 275 else 213) ∧
      Segment e s t (addLog e a idx) (addData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) ∧
      t.regs.get .rax = addr ((a.scores idx).toNat+a.bias.toNat) := by
  let s205 := s
  have h205 : Ready e a s205 205 := h
  have b205 : s205.mem.read = s.mem.read := rfl
  generalize st205 : step i205 s205 = s208
  obtain ⟨pc205,l205,df205,m205,d205,r205⟩ := exec205 h205.live st205.symm
  have loc205 : s205.regs.get .r10 = addr (dest a idx) := by rw [gr10]
  erw [loc205] at d205
  have p205 := single ha h205 i205 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st205.symm
    (xs:=[rd (dest a idx) 8]) (by simp [accessOf,dataAccesses,operandAccess,i205,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc205)
  have h208 : Ready e a s208 208 := h205.move pc205 l205 df205 m205 .rax (by simp [sysvCalleeSaved])
    r205 (by rw [r205 _ (by decide)];exact h205.slot)
  have x205 : s208.regs.get .rax = addr ((a.scores idx).toNat) := by exact d205.trans (readWord (s:=s205) (destSpan he hi).fit (show u64At s205.mem.read (dest a idx) = (a.scores idx).toNat from by rw [b205];exact read.score hi))
  have b208 : s208.mem.read = s.mem.read := by rw [m205]
  generalize st208 : step i208 s208 = s211
  obtain ⟨pc208,l208,df208,m208,cf208,d208,r208⟩ := exec208 h208.live st208.symm
  have loc208 : s208.regs.get .rsi = addr (a.config+192) := by rw [r205 .rsi (by decide),grsi];rw [ptrOk ok]
  erw [loc208] at d208
  have p208 := single ha h208 i208 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st208.symm
    (xs:=[rd (a.config+192) 8]) (by simp [accessOf,dataAccesses,operandAccess,i208,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc208)
  have h211 : Ready e a s211 211 := h208.move pc208 l208 df208 m208 .rax (by simp [sysvCalleeSaved])
    r208 (by rw [r208 _ (by decide)];exact h208.slot)
  have load208 := readWord (s:=s208) (configSpan he (off:=192) (by decide)).fit (show u64At s208.mem.read (a.config+192) = a.bias.toNat from by rw [b208];exact (read.read (Nat.le_of_lt hi) (configSpan he (off:=192) (by decide)).toInput).trans he.bias)
  have x208 : s211.regs.get .rax = addr ((a.scores idx).toNat+a.bias.toNat) := by rw [d208,load208,x205];exact (BitVec.ofNat_add _ _).symm
  have b211 : s211.mem.read = s.mem.read := by rw [m208];exact b208
  obtain ⟨s213,h213,p211,m211,r211⟩ := branch211 ha h211 (2^64 ≤ (a.scores idx).toNat+a.bias.toNat) (by
      simp only [Cc.eval,cf208,decide_eq_true_eq];erw [loc208,load208,x205,addrVal (a.scores idx).toNat_lt,addrVal a.bias.toNat_lt])
  have b213 : s213.mem.read = s.mem.read := by rw [m211];exact b211
  exact ⟨_,
    h213,
    ((p205.join p208).join p211),
    b213,
    (by rw [r211, r208 .rdi (by decide), r205 .rdi (by decide), grdi]),
    (by rw [r211, r208 .rsi (by decide), r205 .rsi (by decide), grsi]),
    (by rw [r211, r208 .rdx (by decide), r205 .rdx (by decide), grdx]),
    (by rw [r211, r208 .rcx (by decide), r205 .rcx (by decide), grcx]),
    (by rw [r211, r208 .r8 (by decide), r205 .r8 (by decide), gr8]),
    (by rw [r211, r208 .r9 (by decide), r205 .r9 (by decide), gr9]),
    (by rw [r211, r208 .r10 (by decide), r205 .r10 (by decide), gr10]),
    (by rw [r211, r208 .r11 (by decide), r205 .r11 (by decide), gr11]),
    (by rw [r211, x208])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates
