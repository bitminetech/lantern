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
def headerLog (e : Env) (_a : Args) : Log := [
    entry e 162 i162,
    entry e 167 i167]

def headerData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out+8) 8]


theorem runHeader (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hit : available a)
    (h : Ready e a s 162)
    (grsi : s.regs.get .rsi = addr (body a))
    (grdx : s.regs.get .rdx = addr (cell a (signers a).length))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t 171 ∧
      Segment e s t (headerLog e a) (headerData e a) ∧
      Wrote s.mem.read t.mem.read (a.out+8) 8 (168) ∧
      t.regs.get .rsi = addr (body a) ∧
      t.regs.get .rdx = addr (cell a (signers a).length) ∧
      t.regs.get .rcx = addr (a.out) := by
  let s162 := s
  have h162 : Ready e a s162 162 := h
  have b162 : s162.mem.read = s.mem.read := rfl
  generalize st162 : step i162 s162 = s167
  obtain ⟨pc162,l162,df162,m162,d162,r162⟩ := exec162 h162.live st162.symm
  have p162 := single ha h162 i162 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st162.symm (xs:=[]) rfl
  have h167 : Ready e a s167 167 := h162.move pc162 l162 df162 m162 .rax (by simp [sysvCalleeSaved])
    r162 (by rw [r162 _ (by decide)];exact h162.slot)
  have x162 : s167.regs.get .rax = addr (168) := by exact d162
  have b167 : s167.mem.read = s.mem.read := by rw [m162]
  generalize st167 : step i167 s167 = s171
  obtain ⟨pc167,l167,df167,m167,r167⟩ := exec167 h167.live st167.symm
  have loc167 : s167.regs.get .rcx + 8 = addr (a.out+8) := by rw [r162 .rcx (by decide),grcx];apply plusAddr (y:=8);omega
  erw [loc167] at m167
  have p167 := single ha h167 i167 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st167.symm
    (xs:=[wr (a.out+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i167,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc167)
  obtain ⟨fr167,data167,same167⟩ := publish (t:=s171) h167.frame (fixedSpan he en hit (off:=8) (by decide)).fit
    (fixedSpan he en hit (off:=8) (by decide)).wr (n:=168) (by decide) (by rw [m167,x162])
  have wr167 : Wrote s167.mem.read s171.mem.read (a.out+8) 8 (168) := ⟨data167.2,same167⟩
  have h171 : Ready e a s171 171 := h167.store pc167 l167 df167 r167 fr167 rfl
  rw [b167] at wr167
  have b171 := wr167
  exact ⟨_,
    h171,
    (p162.join p167),
    b171,
    (by rw [r167, r162 .rsi (by decide), grsi]),
    (by rw [r167, r162 .rdx (by decide), grdx]),
    (by rw [r167, r162 .rcx (by decide), grcx])⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
