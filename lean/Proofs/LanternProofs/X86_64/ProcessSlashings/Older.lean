import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.X86_64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.X86_64.ProcessSlashings

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessSlashings
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def olderLog (e : Env) (_a : Args) : Log := [
    entry e 376 i376,
    entry e 379 i379,
    entry e 384 i384,
    entry e 387 i387,
    entry e 390 i390]

def olderData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runOlder (ha : admitted e m a) (_he : Entry m a)
    (ok : safe a)
    (fit : product a idx < 2^64) (legacy : modern a.fork ≠ true)
    (h : Ready e a s 376)
    (grcx : s.regs.get .rcx = addr (a.out))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (due a))
    (gr9 : s.regs.get .r9 = addr (cell a idx))
    (gr10 : s.regs.get .r10 = addr (rate a))
    (gr11 : s.regs.get .r11 = addr (divisor a))
    (grax : s.regs.get .rax = addr (product a idx))
    (grdx : s.regs.get .rdx = addr (product a idx / 2^64)) :
    ∃ t, Ready e a t (if 2^64 ≤ penalty a idx then 432 else 392) ∧
      Segment e s t (olderLog e a) (olderData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rdi = addr (due a) ∧
      t.regs.get .r9 = addr (cell a idx) ∧
      t.regs.get .r10 = addr (rate a) ∧
      t.regs.get .r11 = addr (divisor a) ∧
      t.regs.get .rax = addr (penalty a idx) := by
  let s376 := s
  have h376 : Ready e a s376 376 := h
  have b376 : s376.mem.read = s.mem.read := rfl

  have step376 := exec376 s376 h376.live (by rw [grdx,Nat.div_eq_of_lt fit]) (by rw [gr11,Ne,addrZero (divisorLt ok)];exact (divNZ legacy))
  dsimp only at step376
  generalize st376 : step i376 s376 = s379 at step376
  obtain ⟨l376,m376,pc376,df376,d376,r376⟩ := step376
  have p376 := single ha h376 i376 rfl (by decide) (by decide) st376.symm (xs:=[]) rfl
  have h379 : Ready e a s379 379 := by
    refine ⟨?_,l376,(r376 .rsp (by decide) (by decide)).trans h376.slot,?_,df376.trans h376.df,?_⟩
    · rw [pc376,h376.pc,BitVec.add_assoc];rfl
    · intro g hg
      exact (r376 g (by intro e;subst g;contradiction) (by intro e;subst g;contradiction)).trans (h376.kept _ hg)
    · unfold Frame;rw [m376];exact h376.frame
  have x376 : s379.regs.get .rax = addr (product a idx / stake a) := by
    rw [d376,grax,gr11,addrVal fit,addrVal (divisorLt ok),legacyD legacy]
  have b379 : s379.mem.read = s.mem.read := by rw [m376]
  generalize st379 : step i379 s379 = s384
  obtain ⟨pc379,l379,df379,m379,d379,r379⟩ := exec379 h379.live st379.symm
  have p379 := single ha h379 i379 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st379.symm (xs:=[]) rfl
  have h384 : Ready e a s384 384 := h379.move pc379 l379 df379 m379 .rdx (by simp [sysvCalleeSaved])
    r379 (by rw [r379 _ (by decide)];exact h379.slot)
  have x379 : s384.regs.get .rdx = addr (1000000000) := by exact d379
  have b384 : s384.mem.read = s.mem.read := by rw [m379];exact b379

  have step384 := step_mul_reg .rdx 3 s384 h384.live
  dsimp only at step384
  have shape384 : step (⟨.muldiv .mul .q (.reg .rdx),3⟩) s384 = step i384 s384 := rfl
  rw [shape384] at step384
  generalize st384 : step i384 s384 = s387 at step384
  obtain ⟨l384,m384,pc384,df384,d384,hi384,r384⟩ := step384
  have p384 := single ha h384 i384 rfl (by decide) (by decide) st384.symm (xs:=[]) rfl
  have h387 : Ready e a s387 387 := by
    refine ⟨?_,l384,(r384 .rsp (by decide) (by decide)).trans h384.slot,?_,df384.trans h384.df,?_⟩
    · rw [pc384,h384.pc,BitVec.add_assoc];rfl
    · intro g hg
      exact (r384 g (by intro e;subst g;contradiction) (by intro e;subst g;contradiction)).trans (h384.kept _ hg)
    · unfold Frame;rw [m384];exact h384.frame
  have x384 : s387.regs.get .rax = addr (penalty a idx) := by
    rw [d384,r379 .rax (by decide),x376,x379,Value.mulPair,uval_q,uval_q,addrVal (divBound fit),addrVal (show 1000000000 < 2^64 by decide),legacyP legacy]
    change BitVec.ofNat 64 ((penalty a idx) % 2^64) = _
    apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_ofNat,Nat.mod_mod,BitVec.toNat_ofNat]
  have high384 : s387.regs.get .rdx = addr ((penalty a idx) / 2^64) := by
    rw [hi384,r379 .rax (by decide),x376,x379,Value.mulPair,uval_q,uval_q,addrVal (divBound fit),addrVal (show 1000000000 < 2^64 by decide),legacyP legacy]
    rfl
  have b387 : s387.mem.read = s.mem.read := by rw [m384];exact b384
  generalize st387 : step i387 s387 = s390
  obtain ⟨pc387,l387,df387,m387,zf387,r387⟩ := exec387 h387.live st387.symm
  have p387 := single ha h387 i387 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st387.symm (xs:=[]) rfl
  have h390 : Ready e a s390 390 := h387.store pc387 l387 df387 r387 (by unfold Frame;rw [m387];exact h387.frame) rfl
  have b390 : s390.mem.read = s.mem.read := by rw [m387];exact b387
  obtain ⟨s392,h392,p390,m390,r390⟩ := branch390 ha h390 (2^64 ≤ penalty a idx) (by
      simp only [Cc.eval,zf387];rw [high384];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact penaltyHigh a legacy fit)
  have b392 : s392.mem.read = s.mem.read := by rw [m390];exact b390
  exact ⟨_,
    h392,
    ((((p376.join p379).join p384).join p387).join p390),
    b392,
    (by rw [r390, r387, r384 .rcx (by decide) (by decide), r379 .rcx (by decide), r376 .rcx (by decide) (by decide), grcx]),
    (by rw [r390, r387, r384 .rsi (by decide) (by decide), r379 .rsi (by decide), r376 .rsi (by decide) (by decide), grsi]),
    (by rw [r390, r387, r384 .r8 (by decide) (by decide), r379 .r8 (by decide), r376 .r8 (by decide) (by decide), gr8]),
    (by rw [r390, r387, r384 .rdi (by decide) (by decide), r379 .rdi (by decide), r376 .rdi (by decide) (by decide), grdi]),
    (by rw [r390, r387, r384 .r9 (by decide) (by decide), r379 .r9 (by decide), r376 .r9 (by decide) (by decide), gr9]),
    (by rw [r390, r387, r384 .r10 (by decide) (by decide), r379 .r10 (by decide), r376 .r10 (by decide) (by decide), gr10]),
    (by rw [r390, r387, r384 .r11 (by decide) (by decide), r379 .r11 (by decide), r376 .r11 (by decide) (by decide), gr11]),
    (by rw [r390, r387, x384])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
