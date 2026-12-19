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
def storeLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 232 i232]

def storeData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    wr (dest a idx) 8]


theorem runStore (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.validators)
    (small : updated a idx < 2^64)
    (h : Ready e a s 232)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx))
    (grax : s.regs.get .rax = addr (updated a idx)) :
    ∃ t, Ready e a t 235 ∧
      Segment e s t (storeLog e a idx) (storeData e a idx) ∧
      Wrote s.mem.read t.mem.read (dest a idx) 8 (updated a idx) ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) := by
  let s232 := s
  have h232 : Ready e a s232 232 := h
  have b232 : s232.mem.read = s.mem.read := rfl
  generalize st232 : step i232 s232 = s235
  obtain ⟨pc232,l232,df232,m232,r232⟩ := exec232 h232.live st232.symm
  have loc232 : s232.regs.get .r10 = addr (dest a idx) := by rw [gr10]
  erw [loc232] at m232
  have p232 := single ha h232 i232 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st232.symm
    (xs:=[wr (dest a idx) 8]) (by simp [accessOf,dataAccesses,operandAccess,i232,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc232)
  obtain ⟨fr232,data232,same232⟩ := publish (t:=s235) h232.frame (destSpan he hi).fit
    (destSpan he hi).wr (n:=updated a idx) small (by rw [m232,grax])
  have wr232 : Wrote s232.mem.read s235.mem.read (dest a idx) 8 (updated a idx) := ⟨data232.2,same232⟩
  have h235 : Ready e a s235 235 := h232.store pc232 l232 df232 r232 fr232 rfl
  rw [b232] at wr232
  have b235 := wr232
  exact ⟨_,
    h235,
    p232,
    b235,
    (by rw [r232, grdi]),
    (by rw [r232, grsi]),
    (by rw [r232, grdx]),
    (by rw [r232, grcx]),
    (by rw [r232, gr8]),
    (by rw [r232, gr9]),
    (by rw [r232, gr10]),
    (by rw [r232, gr11])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates
