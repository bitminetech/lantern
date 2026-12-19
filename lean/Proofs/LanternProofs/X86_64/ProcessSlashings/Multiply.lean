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
def multiplyLog (e : Env) (a : Args) : Log := [
    entry e 193 (i193 a.mode),
    entry e 199 i199,
    entry e 202 i202,
    entry e 205 i205]

def multiplyData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runMultiply (ha : admitted e m a) (_he : Entry m a)
    (small : raw a < 2^64)
    (h : Ready e a s 193)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (stake a))
    (grax : s.regs.get .rax = addr (raw a)) :
    ∃ t, Ready e a t (if 2^64 ≤ scaled a then 432 else 211) ∧
      Segment e s t (multiplyLog e a) (multiplyData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r11 = addr (stake a) ∧
      t.regs.get .rax = addr (scaled a) := by
  let s193 := s
  have h193 : Ready e a s193 193 := h
  have b193 : s193.mem.read = s.mem.read := rfl
  generalize st193 : step (i193 a.mode) s193 = s199
  obtain ⟨pc193,l193,df193,m193,d193,r193⟩ := exec193 a.mode h193.live st193.symm
  have p193 := single ha h193 (i193 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st193.symm (xs:=[]) rfl
  have h199 : Ready e a s199 199 := h193.move pc193 l193 df193 m193 .r10 (by simp [sysvCalleeSaved])
    r193 (by rw [r193 _ (by decide)];exact h193.slot)
  have x193 : s199.regs.get .r10 = addr (factor a.preset a.fork) := by rw [d193];unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  have b199 : s199.mem.read = s.mem.read := by rw [m193]

  have step199 := step_mul_reg .r10 3 s199 h199.live
  dsimp only at step199
  have shape199 : step (⟨.muldiv .mul .q (.reg .r10),3⟩) s199 = step i199 s199 := rfl
  rw [shape199] at step199
  generalize st199 : step i199 s199 = s202 at step199
  obtain ⟨l199,m199,pc199,df199,d199,hi199,r199⟩ := step199
  have p199 := single ha h199 i199 rfl (by decide) (by decide) st199.symm (xs:=[]) rfl
  have h202 : Ready e a s202 202 := by
    refine ⟨?_,l199,(r199 .rsp (by decide) (by decide)).trans h199.slot,?_,df199.trans h199.df,?_⟩
    · rw [pc199,h199.pc,BitVec.add_assoc];rfl
    · intro g hg
      exact (r199 g (by intro e;subst g;contradiction) (by intro e;subst g;contradiction)).trans (h199.kept _ hg)
    · unfold Frame;rw [m199];exact h199.frame
  have x199 : s202.regs.get .rax = addr (scaled a) := by
    rw [d199,r193 .rax (by decide),grax,x193,Value.mulPair,uval_q,uval_q,addrVal small,addrVal (asFactor a)]
    change BitVec.ofNat 64 ((scaled a) % 2^64) = _
    apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_ofNat,Nat.mod_mod,BitVec.toNat_ofNat]
  have high199 : s202.regs.get .rdx = addr ((scaled a) / 2^64) := by
    rw [hi199,r193 .rax (by decide),grax,x193,Value.mulPair,uval_q,uval_q,addrVal small,addrVal (asFactor a)]
    rfl
  have b202 : s202.mem.read = s.mem.read := by rw [m199];exact b199
  generalize st202 : step i202 s202 = s205
  obtain ⟨pc202,l202,df202,m202,zf202,r202⟩ := exec202 h202.live st202.symm
  have p202 := single ha h202 i202 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st202.symm (xs:=[]) rfl
  have h205 : Ready e a s205 205 := h202.store pc202 l202 df202 r202 (by unfold Frame;rw [m202];exact h202.frame) rfl
  have b205 : s205.mem.read = s.mem.read := by rw [m202];exact b202
  obtain ⟨s211,h211,p205,m205,r205⟩ := branch205 ha h205 (2^64 ≤ scaled a) (by
      simp only [Cc.eval,zf202];rw [high199];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact scaledHigh a small)
  have b211 : s211.mem.read = s.mem.read := by rw [m205];exact b205
  exact ⟨_,
    h211,
    (((p193.join p199).join p202).join p205),
    b211,
    (by rw [r205, r202, r199 .rdi (by decide) (by decide), r193 .rdi (by decide), grdi]),
    (by rw [r205, r202, r199 .rcx (by decide) (by decide), r193 .rcx (by decide), grcx]),
    (by rw [r205, r202, r199 .r11 (by decide) (by decide), r193 .r11 (by decide), gr11]),
    (by rw [r205, r202, x199])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
