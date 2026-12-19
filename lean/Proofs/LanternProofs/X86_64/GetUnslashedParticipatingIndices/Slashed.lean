import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetUnslashedParticipatingIndices
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def slashedLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 149 i149,
    entry e 153 i153,
    entry e 156 i156]

def slashedData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (source a idx+88) 1]


theorem runSlashed (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read)
    (hi : idx < a.validators)
    (h : Ready e a s 149)
    (grdi : s.regs.get .rdi = addr (source a idx))
    (grsi : s.regs.get .rsi = addr (atFlag a idx))
    (grdx : s.regs.get .rdx = addr (a.epoch))
    (grcx : s.regs.get .rcx = addr (a.bit))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (a.validators))
    (gr10 : s.regs.get .r10 = addr (idx))
    (gr11 : s.regs.get .r11 = addr (j)) :
    ∃ t, Ready e a t (if slashed m a idx ≠ 0 then 189 else 158) ∧
      Segment e s t (slashedLog e a idx) (slashedData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (source a idx) ∧
      t.regs.get .rsi = addr (atFlag a idx) ∧
      t.regs.get .rdx = addr (a.epoch) ∧
      t.regs.get .rcx = addr (a.bit) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (a.validators) ∧
      t.regs.get .r10 = addr (idx) ∧
      t.regs.get .r11 = addr (j) := by
  let s149 := s
  have h149 : Ready e a s149 149 := h
  have b149 : s149.mem.read = s.mem.read := rfl
  generalize st149 : step i149 s149 = s153
  obtain ⟨pc149,l149,df149,m149,d149,r149⟩ := exec149 h149.live st149.symm
  have loc149 : s149.regs.get .rdi + 88 = addr (source a idx+88) := by rw [grdi];exact (BitVec.ofNat_add (source a idx) 88).symm
  erw [loc149] at d149
  have p149 := single ha h149 i149 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st149.symm
    (xs:=[rd (source a idx+88) 1]) (by simp [accessOf,dataAccesses,operandAccess,i149,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc149)
  have h153 : Ready e a s153 153 := h149.move pc149 l149 df149 m149 .rax (by simp [sysvCalleeSaved])
    r149 (by rw [r149 _ (by decide)];exact h149.slot)
  have x149 : s153.regs.get .rax = addr (slashed m a idx) := by exact d149.trans (readFlag (s:=s149) (itemSpan he hi (off:=88) (n:=1) (by decide)).fit (show readLE s149.mem.read (source a idx+88) 1 = slashed m a idx from by rw [b149];exact (read.read he (itemSpan he hi (off:=88) (n:=1) (by decide))).trans (byteEq _ _)))
  have b153 : s153.mem.read = s.mem.read := by rw [m149]
  generalize st153 : step i153 s153 = s156
  obtain ⟨pc153,l153,df153,m153,zf153,r153⟩ := exec153 h153.live st153.symm
  have p153 := single ha h153 i153 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st153.symm (xs:=[]) rfl
  have h156 : Ready e a s156 156 := h153.store pc153 l153 df153 r153 (by unfold Frame;rw [m153];exact h153.frame) rfl
  have b156 : s156.mem.read = s.mem.read := by rw [m153];exact b153
  obtain ⟨s158,h158,p156,m156,r156⟩ := branch156 ha h156 (slashed m a idx ≠ 0) (by
      simp only [Cc.eval,zf153];rw [x149];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact not_congr (addrZero (byteLt m (source a idx+88))))
  have b158 : s158.mem.read = s.mem.read := by rw [m156];exact b156
  exact ⟨_,
    h158,
    ((p149.join p153).join p156),
    b158,
    (by rw [r156, r153, r149 .rdi (by decide), grdi]),
    (by rw [r156, r153, r149 .rsi (by decide), grsi]),
    (by rw [r156, r153, r149 .rdx (by decide), grdx]),
    (by rw [r156, r153, r149 .rcx (by decide), grcx]),
    (by rw [r156, r153, r149 .r8 (by decide), gr8]),
    (by rw [r156, r153, r149 .r9 (by decide), gr9]),
    (by rw [r156, r153, r149 .r10 (by decide), gr10]),
    (by rw [r156, r153, r149 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices
