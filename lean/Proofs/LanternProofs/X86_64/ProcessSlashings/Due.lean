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
def dueLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 326 i326,
    entry e 330 i330,
    entry e 333 i333]

def dueData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (record a idx+120) 8]


theorem runDue (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (record a idx+120) = withdraw a idx)
    (hi : idx < a.validators)
    (h : Ready e a s 326)
    (grcx : s.regs.get .rcx = addr (a.out))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (due a))
    (gr9 : s.regs.get .r9 = addr (cell a idx))
    (gr10 : s.regs.get .r10 = addr (rate a))
    (gr11 : s.regs.get .r11 = addr (divisor a)) :
    ∃ t, Ready e a t (if withdraw a idx ≠ due a then 409 else 335) ∧
      Segment e s t (dueLog e a idx) (dueData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rsi = addr (record a idx) ∧
      t.regs.get .r8 = addr (a.validators - idx) ∧
      t.regs.get .rdi = addr (due a) ∧
      t.regs.get .r9 = addr (cell a idx) ∧
      t.regs.get .r10 = addr (rate a) ∧
      t.regs.get .r11 = addr (divisor a) := by
  let s326 := s
  have h326 : Ready e a s326 326 := h
  have b326 : s326.mem.read = s.mem.read := rfl
  generalize st326 : step i326 s326 = s330
  obtain ⟨pc326,l326,df326,m326,d326,r326⟩ := exec326 h326.live st326.symm
  have loc326 : s326.regs.get .rsi + 120 = addr (record a idx+120) := by rw [grsi];apply plusAddr (y:=120);omega
  erw [loc326] at d326
  have p326 := single ha h326 i326 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st326.symm
    (xs:=[rd (record a idx+120) 8]) (by simp [accessOf,dataAccesses,operandAccess,i326,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc326)
  have h330 : Ready e a s330 330 := h326.move pc326 l326 df326 m326 .rax (by simp [sysvCalleeSaved])
    r326 (by rw [r326 _ (by decide)];exact h326.slot)
  have x326 : s330.regs.get .rax = addr (withdraw a idx) := by exact d326.trans (readWord (s:=s326) (itemSpan he hi (off:=120) (by decide) (by decide)).fit (show u64At s326.mem.read (record a idx+120) = withdraw a idx from by rw [b326];exact load))
  have b330 : s330.mem.read = s.mem.read := by rw [m326]
  generalize st330 : step i330 s330 = s333
  obtain ⟨pc330,l330,df330,m330,cf330,zf330,r330⟩ := exec330 h330.live st330.symm
  have p330 := single ha h330 i330 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st330.symm (xs:=[]) rfl
  have h333 : Ready e a s333 333 := h330.store pc330 l330 df330 r330 (by unfold Frame;rw [m330];exact h330.frame) rfl
  have b333 : s333.mem.read = s.mem.read := by rw [m330];exact b330
  obtain ⟨s335,h335,p333,m333,r333⟩ := branch333 ha h333 (withdraw a idx ≠ due a) (by
      simp only [Cc.eval,zf330];rw [x326,r326 .rdi (by decide),grdi];exact notEq (GetEligibleValidatorIndices.item (registry a) idx).withdrawableEpoch.toNat_lt (dueLt a))
  have b335 : s335.mem.read = s.mem.read := by rw [m333];exact b333
  exact ⟨_,
    h335,
    ((p326.join p330).join p333),
    b335,
    (by rw [r333, r330, r326 .rcx (by decide), grcx]),
    (by rw [r333, r330, r326 .rsi (by decide), grsi]),
    (by rw [r333, r330, r326 .r8 (by decide), gr8]),
    (by rw [r333, r330, r326 .rdi (by decide), grdi]),
    (by rw [r333, r330, r326 .r9 (by decide), gr9]),
    (by rw [r333, r330, r326 .r10 (by decide), gr10]),
    (by rw [r333, r330, r326 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
