import LanternProofs.PayloadIndexArithmetic
import LanternProofs.X86_64.GetIndexedPayloadAttestation.CpuLemmas

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetIndexedPayloadAttestation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def windowLog (e : Env) (_a : Args) : Log := [
    entry e 48 i48,
    entry e 52 i52,
    entry e 55 i55,
    entry e 59 i59]

def windowData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runWindow (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 48)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.vote))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (a.requested))
    (gr9 : s.regs.get .r9 = addr (nowEpoch a))
    (grax : s.regs.get .rax = addr (epoch a)) :
    ∃ t, Ready e a t (if ¬rangeOk a then 259 else 65) ∧
      Segment e s t (windowLog e a) (windowData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.vote) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (a.requested) ∧
      t.regs.get .rax = addr (delta a) := by
  let s48 := s
  have h48 : Ready e a s48 48 := h
  have b48 : s48.mem.read = s.mem.read := rfl
  generalize st48 : step i48 s48 = s52
  obtain ⟨pc48,l48,df48,m48,d48,r48⟩ := exec48 h48.live st48.symm
  have p48 := single ha h48 i48 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st48.symm (xs:=[]) rfl
  have h52 : Ready e a s52 52 := h48.move pc48 l48 df48 m48 .rax (by simp [sysvCalleeSaved])
    r48 (by rw [r48 _ (by decide)];exact h48.slot)
  have x48 : s52.regs.get .rax = addr (epoch a+1) := by rw [d48,grax];exact plusAddr _ 1 _ rfl
  have b52 : s52.mem.read = s.mem.read := by rw [m48]
  generalize st52 : step i52 s52 = s55
  obtain ⟨pc52,l52,df52,m52,zf52,d52,r52⟩ := exec52 h52.live st52.symm
  have p52 := single ha h52 i52 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st52.symm (xs:=[]) rfl
  have h55 : Ready e a s55 55 := h52.move pc52 l52 df52 m52 .rax (by simp [sysvCalleeSaved])
    r52 (by rw [r52 _ (by decide)];exact h52.slot)
  have x52 : s55.regs.get .rax = addr (delta a) := by rw [d52,x48,r48 .r9 (by decide),gr9,← show addr (epoch a) + 1 = addr (epoch a+1) from plusAddr _ 1 _ rfl,deltaAddr]
  have b55 : s55.mem.read = s.mem.read := by rw [m52];exact b52
  generalize st55 : step i55 s55 = s59
  obtain ⟨pc55,l55,df55,m55,cf55,zf55,r55⟩ := exec55 h55.live st55.symm
  have p55 := single ha h55 i55 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st55.symm (xs:=[]) rfl
  have h59 : Ready e a s59 59 := h55.store pc55 l55 df55 r55 (by unfold Frame;rw [m55];exact h55.frame) rfl
  have b59 : s59.mem.read = s.mem.read := by rw [m55];exact b55
  obtain ⟨s65,h65,p59,m59,r59⟩ := branch59 ha h59 (¬rangeOk a) (by
      simp [Cc.eval,cf55];rw [x52,addrVal (deltaLt a)];change 3 ≤ delta a ↔ _;rw [← Nat.not_lt,deltaOk he])
  have b65 : s65.mem.read = s.mem.read := by rw [m59];exact b59
  exact ⟨_,
    h65,
    (((p48.join p52).join p55).join p59),
    b65,
    (by rw [r59, r55, r52 .rdi (by decide), r48 .rdi (by decide), grdi]),
    (by rw [r59, r55, r52 .rsi (by decide), r48 .rsi (by decide), grsi]),
    (by rw [r59, r55, r52 .rcx (by decide), r48 .rcx (by decide), grcx]),
    (by rw [r59, r55, r52 .r8 (by decide), r48 .r8 (by decide), gr8]),
    (by rw [r59, r55, x52])⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
