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
def flagLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 311 i311,
    entry e 315 i315,
    entry e 321 i321,
    entry e 324 i324]

def flagData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (record a idx+88) 8]


theorem runFlag (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (record a idx+88) = flagWord m a idx)
    (hi : idx < a.validators)
    (h : Ready e a s 311)
    (grcx : s.regs.get .rcx = addr (a.out))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (due a))
    (gr9 : s.regs.get .r9 = addr (cell a idx))
    (gr10 : s.regs.get .r10 = addr (rate a))
    (gr11 : s.regs.get .r11 = addr (divisor a)) :
    ∃ t, Ready e a t (if slashed a idx = false then 409 else 326) ∧
      Segment e s t (flagLog e a idx) (flagData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rdi = addr (due a) ∧
      t.regs.get .r9 = addr (cell a idx) ∧
      t.regs.get .r10 = addr (rate a) ∧
      t.regs.get .r11 = addr (divisor a) := by
  let s311 := s
  have h311 : Ready e a s311 311 := h
  have b311 : s311.mem.read = s.mem.read := rfl
  generalize st311 : step i311 s311 = s315
  obtain ⟨pc311,l311,df311,m311,d311,r311⟩ := exec311 h311.live st311.symm
  have loc311 : s311.regs.get .rsi + 88 = addr (record a idx+88) := by rw [grsi];apply plusAddr (y:=88);omega
  erw [loc311] at d311
  have p311 := single ha h311 i311 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st311.symm
    (xs:=[rd (record a idx+88) 8]) (by simp [accessOf,dataAccesses,operandAccess,i311,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc311)
  have h315 : Ready e a s315 315 := h311.move pc311 l311 df311 m311 .rax (by simp [sysvCalleeSaved])
    r311 (by rw [r311 _ (by decide)];exact h311.slot)
  have x311 : s315.regs.get .rax = addr (flagWord m a idx) := by exact d311.trans (readWord (s:=s311) (itemSpan he hi (off:=88) (by decide) (by decide)).fit (show u64At s311.mem.read (record a idx+88) = flagWord m a idx from by rw [b311];exact load))
  have b315 : s315.mem.read = s.mem.read := by rw [m311]
  generalize st315 : step i315 s315 = s321
  obtain ⟨pc315,l315,df315,m315,d315,r315⟩ := exec315 h315.live st315.symm
  have p315 := single ha h315 i315 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st315.symm (xs:=[]) rfl
  have h321 : Ready e a s321 321 := h315.move pc315 l315 df315 m315 .rax (by simp [sysvCalleeSaved])
    r315 (by rw [r315 _ (by decide)];exact h315.slot)
  have x315 : s321.regs.get .rax = addr (flagWord m a idx % 256) := by rw [d315,x311];exact flagMask he hi
  have b321 : s321.mem.read = s.mem.read := by rw [m315];exact b315
  generalize st321 : step i321 s321 = s324
  obtain ⟨pc321,l321,df321,m321,zf321,r321⟩ := exec321 h321.live st321.symm
  have p321 := single ha h321 i321 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st321.symm (xs:=[]) rfl
  have h324 : Ready e a s324 324 := h321.store pc321 l321 df321 r321 (by unfold Frame;rw [m321];exact h321.frame) rfl
  have b324 : s324.mem.read = s.mem.read := by rw [m321];exact b321
  obtain ⟨s326,h326,p324,m324,r324⟩ := branch324 ha h324 (slashed a idx = false) (by
      simp only [Cc.eval,zf321];rw [x315];rw [beq_iff_eq];exact (addrZero (by omega : flagWord m a idx % 256 < 2^64)).trans (lowByte he hi))
  have b326 : s326.mem.read = s.mem.read := by rw [m324];exact b324
  exact ⟨_,
    h326,
    (((p311.join p315).join p321).join p324),
    b326,
    (by rw [r324, r321, r315 .rcx (by decide), r311 .rcx (by decide), grcx]),
    (by rw [r324, r321, r315 .rsi (by decide), r311 .rsi (by decide), grsi]),
    (by rw [r324, r321, r315 .r8 (by decide), r311 .r8 (by decide), gr8]),
    (by rw [r324, r321, r315 .rdi (by decide), r311 .rdi (by decide), grdi]),
    (by rw [r324, r321, r315 .r9 (by decide), r311 .r9 (by decide), gr9]),
    (by rw [r324, r321, r315 .r10 (by decide), r311 .r10 (by decide), gr10]),
    (by rw [r324, r321, r315 .r11 (by decide), r311 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
