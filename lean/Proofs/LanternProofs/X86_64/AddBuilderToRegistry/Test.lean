import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Branches

namespace Lantern.Proofs.X86_64.AddBuilderToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.AddBuilderToRegistry
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

def testLog (e : Env) (_a : Args) : Log := [
    entry e 25 i25,
    entry e 28 i28]

def testData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runTest (ha : admitted e m a)
    (hn : n < 2^64)
    (h : Ready e a s 25) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.version))
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (pos a idx))
    (gr11 : s.regs.get .r11 = addr (now m a))
    (gr10 : s.regs.get .r10 = addr (n)) :
    ∃ t, Ready e a t (if n = 0 then 53 else 30) ∧
      Segment e s t (testLog e a) (testData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.key) ∧
      t.regs.get .rdx = addr (a.version) ∧
      t.regs.get .rcx = addr (a.recipient) ∧
      t.regs.get .r8 = addr (a.amount) ∧
      t.regs.get .r9 = addr (a.slot) ∧
      t.regs.get .rax = addr (pos a idx) ∧
      t.regs.get .r11 = addr (now m a) ∧
      t.regs.get .r10 = addr (n) := by
  let s25 := s
  have h25 : Ready e a s25 25 := h
  have b25 : s25.mem.read = m := orig
  generalize st25 : step i25 s25 = s28
  obtain ⟨pc25,l25,df25,m25,zf25,r25⟩ := exec25 h25.live st25.symm
  have p25 := single ha h25 i25 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st25.symm (xs:=[]) rfl
  have h28 : Ready e a s28 28 := h25.store pc25 l25 df25 r25 (by unfold Frame;rw [m25];exact h25.frame) rfl
  have b28 : s28.mem.read = m := by rw [m25];exact b25
  obtain ⟨s30,h30,p28,m28,r28⟩ := branch28 ha h28 (n = 0) (by
      simp only [Cc.eval,zf25,beq_iff_eq];rw [gr10];exact addrZero hn)
  have b30 : s30.mem.read = m := by rw [m28];exact b28
  exact ⟨_,
    h30,
    (p25.join p28),
    b30,
    (by rw [r28, r25, grdi]),
    (by rw [r28, r25, grsi]),
    (by rw [r28, r25, grdx]),
    (by rw [r28, r25, grcx]),
    (by rw [r28, r25, gr8]),
    (by rw [r28, r25, gr9]),
    (by rw [r28, r25, grax]),
    (by rw [r28, r25, gr11]),
    (by rw [r28, r25, gr10])⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
