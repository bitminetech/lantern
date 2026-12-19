import LanternProofs.JustificationSpans
import LanternProofs.X86_64.WeighJustificationAndFinalization.CpuLemmas

namespace Lantern.Proofs.X86_64.WeighJustificationAndFinalization

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.WeighJustificationAndFinalization
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def genesisLog (e : Env) (_a : Args) : Log := [
    entry e 76 i76,
    entry e 79 i79,
    entry e 83 i83]

def genesisData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runGenesis (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 76)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (_grdx : s.regs.get .rdx = addr (0))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (shifted a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (if current a = 0 then 89 else 85) ∧
      Segment e s t (genesisLog e a) (genesisData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)) ∧
      t.regs.get .rdx = addr (current a) ∧
      t.regs.get .rcx = addr (a.currPtr) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (shifted a) ∧
      t.regs.get .r11 = addr (header a) := by
  let s76 := s
  have h76 : Ready e a s76 76 := h
  have b76 : s76.mem.read = s.mem.read := rfl
  generalize st76 : step i76 s76 = s79
  obtain ⟨pc76,l76,df76,m76,d76,r76⟩ := exec76 h76.live st76.symm
  have p76 := single ha h76 i76 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st76.symm (xs:=[]) rfl
  have h79 : Ready e a s79 79 := h76.move pc76 l76 df76 m76 .rdx (by simp [sysvCalleeSaved])
    r76 (by rw [r76 _ (by decide)];exact h76.slot)
  have x76 : s79.regs.get .rdx = addr (current a) := by rw [d76,gr9]
  have b79 : s79.mem.read = s.mem.read := by rw [m76]
  generalize st79 : step i79 s79 = s83
  obtain ⟨pc79,l79,df79,m79,cf79,zf79,r79⟩ := exec79 h79.live st79.symm
  have p79 := single ha h79 i79 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st79.symm (xs:=[]) rfl
  have h83 : Ready e a s83 83 := h79.store pc79 l79 df79 r79 (by unfold Frame;rw [m79];exact h79.frame) rfl
  have b83 : s83.mem.read = s.mem.read := by rw [m79];exact b79
  obtain ⟨s85,h85,p83,m83,r83⟩ := branch83 ha h83 (current a = 0) (by
      simp only [Cc.eval,zf79];rw [x76];exact wordEq (show current a < 2^64 by have := epochBound a;omega) (show 0 < 2^64 by decide))
  have b85 : s85.mem.read = s.mem.read := by rw [m83];exact b83
  exact ⟨_,
    h85,
    ((p76.join p79).join p83),
    b85,
    (by rw [r83, r79, r76 .rdi (by decide), grdi]),
    (by rw [r83, r79, r76 .rsi (by decide), grsi]),
    (by rw [r83, r79, x76]),
    (by rw [r83, r79, r76 .rcx (by decide), grcx]),
    (by rw [r83, r79, r76 .r8 (by decide), gr8]),
    (by rw [r83, r79, r76 .r9 (by decide), gr9]),
    (by rw [r83, r79, r76 .r10 (by decide), gr10]),
    (by rw [r83, r79, r76 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
