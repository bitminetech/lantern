import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.X86_64.ProcessPendingConsolidations

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessPendingConsolidations
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
variable {j : Nat}
def testLog (e : Env) (_a : Args) : Log := [
    entry e 29 i29,
    entry e 32 i32]

def testData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runTest (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 29)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (following a)) :
    ∃ t, Ready e a t (if a.count - idx = 0 then 154 else 34) ∧
      Segment e s t (testLog e a) (testData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (following a) := by
  let s29 := s
  have h29 : Ready e a s29 29 := h
  have b29 : s29.mem.read = s.mem.read := rfl
  generalize st29 : step i29 s29 = s32
  obtain ⟨pc29,l29,df29,m29,zf29,r29⟩ := exec29 h29.live st29.symm
  have p29 := single ha h29 i29 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st29.symm (xs:=[]) rfl
  have h32 : Ready e a s32 32 := h29.store pc29 l29 df29 r29 (by unfold Frame;rw [m29];exact h29.frame) rfl
  have b32 : s32.mem.read = s.mem.read := by rw [m29]
  obtain ⟨s34,h34,p32,m32,r32⟩ := branch32 ha h32 (a.count - idx = 0) (by
      simp only [Cc.eval,zf29];rw [grdx];rw [beq_iff_eq];exact addrZero (remainingLt he idx))
  have b34 : s34.mem.read = s.mem.read := by rw [m32];exact b32
  exact ⟨_,
    h34,
    (p29.join p32),
    b34,
    (by rw [r32, r29, grdi]),
    (by rw [r32, r29, grsi]),
    (by rw [r32, r29, grdx]),
    (by rw [r32, r29, grcx]),
    (by rw [r32, r29, gr8])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
