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
def copytestLog (e : Env) (_a : Args) : Log := [
    entry e 183 i183,
    entry e 186 i186]

def copytestData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runCopyTest (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 183)
    (grdi : s.regs.get .rdi = addr (ticket a j))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t (if a.count - idx = 0 then 216 else 188) ∧
      Segment e s t (copytestLog e a) (copytestData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (ticket a j) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) := by
  let s183 := s
  have h183 : Ready e a s183 183 := h
  have b183 : s183.mem.read = s.mem.read := rfl
  generalize st183 : step i183 s183 = s186
  obtain ⟨pc183,l183,df183,m183,zf183,r183⟩ := exec183 h183.live st183.symm
  have p183 := single ha h183 i183 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st183.symm (xs:=[]) rfl
  have h186 : Ready e a s186 186 := h183.store pc183 l183 df183 r183 (by unfold Frame;rw [m183];exact h183.frame) rfl
  have b186 : s186.mem.read = s.mem.read := by rw [m183]
  obtain ⟨s188,h188,p186,m186,r186⟩ := branch186 ha h186 (a.count - idx = 0) (by
      simp only [Cc.eval,zf183];rw [grdx];rw [beq_iff_eq];exact addrZero (remainingLt he idx))
  have b188 : s188.mem.read = s.mem.read := by rw [m186];exact b186
  exact ⟨_,
    h188,
    (p183.join p186),
    b188,
    (by rw [r186, r183, grdi]),
    (by rw [r186, r183, grsi]),
    (by rw [r186, r183, grdx]),
    (by rw [r186, r183, grcx])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
