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
def inactiveLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 182 i182,
    entry e 186 i186,
    entry e 189 i189]

def inactiveData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (source a idx+88) 1]


theorem runInactive (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read idx)
    (hi : idx < a.validators)
    (h : Ready e a s 182)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (biasPtr a))
    (grdx : s.regs.get .rdx = addr (recovery a))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (current a))
    (gr9 : s.regs.get .r9 = addr (atFlag a idx))
    (gr10 : s.regs.get .r10 = addr (dest a idx))
    (gr11 : s.regs.get .r11 = addr (a.validators - idx)) :
    ∃ t, Ready e a t (if slashed a idx = false then 235 else 191) ∧
      Segment e s t (inactiveLog e a idx) (inactiveData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (biasPtr a) ∧
      t.regs.get .rdx = addr (recovery a) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (current a) ∧
      t.regs.get .r9 = addr (atFlag a idx) ∧
      t.regs.get .r10 = addr (dest a idx) ∧
      t.regs.get .r11 = addr (a.validators - idx) := by
  let s182 := s
  have h182 : Ready e a s182 182 := h
  have b182 : s182.mem.read = s.mem.read := rfl
  generalize st182 : step i182 s182 = s186
  obtain ⟨pc182,l182,df182,m182,d182,r182⟩ := exec182 h182.live st182.symm
  have loc182 : s182.regs.get .rdi + 88 = addr (source a idx+88) := by rw [grdi];exact (BitVec.ofNat_add (source a idx) 88).symm
  erw [loc182] at d182
  have p182 := single ha h182 i182 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st182.symm
    (xs:=[rd (source a idx+88) 1]) (by simp [accessOf,dataAccesses,operandAccess,i182,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc182)
  have h186 : Ready e a s186 186 := h182.move pc182 l182 df182 m182 .rax (by simp [sysvCalleeSaved])
    r182 (by rw [r182 _ (by decide)];exact h182.slot)
  have x182 : s186.regs.get .rax = addr (u8At m (source a idx+88)) := by exact d182.trans (readFlag (s:=s182) (itemSpan he hi (off:=88) (n:=1) (by decide)).fit (show readLE s182.mem.read (source a idx+88) 1 = u8At m (source a idx+88) from by rw [b182];exact (read.read (Nat.le_of_lt hi) (itemSpan he hi (off:=88) (n:=1) (by decide))).trans (byteEq _ _)))
  have b186 : s186.mem.read = s.mem.read := by rw [m182]
  generalize st186 : step i186 s186 = s189
  obtain ⟨pc186,l186,df186,m186,zf186,r186⟩ := exec186 h186.live st186.symm
  have p186 := single ha h186 i186 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st186.symm (xs:=[]) rfl
  have h189 : Ready e a s189 189 := h186.store pc186 l186 df186 r186 (by unfold Frame;rw [m186];exact h186.frame) rfl
  have b189 : s189.mem.read = s.mem.read := by rw [m186];exact b186
  obtain ⟨s191,h191,p189,m189,r189⟩ := branch189 ha h189 (slashed a idx = false) (by
      simp only [Cc.eval,zf186];rw [x182];rw [beq_iff_eq];exact rowZero he hi)
  have b191 : s191.mem.read = s.mem.read := by rw [m189];exact b189
  exact ⟨_,
    h191,
    ((p182.join p186).join p189),
    b191,
    (by rw [r189, r186, r182 .rdi (by decide), grdi]),
    (by rw [r189, r186, r182 .rsi (by decide), grsi]),
    (by rw [r189, r186, r182 .rdx (by decide), grdx]),
    (by rw [r189, r186, r182 .rcx (by decide), grcx]),
    (by rw [r189, r186, r182 .r8 (by decide), gr8]),
    (by rw [r189, r186, r182 .r9 (by decide), gr9]),
    (by rw [r189, r186, r182 .r10 (by decide), gr10]),
    (by rw [r189, r186, r182 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates
