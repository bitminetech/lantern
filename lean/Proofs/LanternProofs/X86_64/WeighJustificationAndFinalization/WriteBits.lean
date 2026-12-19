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

def writebitsLog (e : Env) (_a : Args) : Log := [
    entry e 403 i403]

def writebitsData (_e : Env) (a : Args) : List DataAccess := [
    wr (cell a 0) 8]


theorem runWriteBits (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 403)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 406 ∧
      Segment e s t (writebitsLog e a) (writebitsData e a) ∧
      Wrote s.mem.read t.mem.read (cell a 0) 8 (bits a) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (pick a) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r11 = addr (header a) := by
  let s403 := s
  have h403 : Ready e a s403 403 := h
  have b403 : s403.mem.read = s.mem.read := rfl
  generalize st403 : step i403 s403 = s406
  obtain ⟨pc403,l403,df403,m403,r403⟩ := exec403 h403.live st403.symm
  have loc403 : s403.regs.get .r11 = addr (cell a 0) := by rw [gr11];rfl
  erw [loc403] at m403
  have p403 := single ha h403 i403 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st403.symm
    (xs:=[wr (cell a 0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i403,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc403)
  obtain ⟨fr403,data403,same403⟩ := publish (t:=s406) h403.frame (cellSpan he 0 (by decide)).fit
    (cellSpan he 0 (by decide)).wr (n:=bits a) (by have := bitsBound a;omega) (by rw [m403,gr10])
  have wr403 : Wrote s403.mem.read s406.mem.read (cell a 0) 8 (bits a) := ⟨data403.2,same403⟩
  have h406 : Ready e a s406 406 := h403.store pc403 l403 df403 r403 fr403 rfl
  rw [b403] at wr403
  have b406 := wr403
  exact ⟨_,
    h406,
    p403,
    b406,
    (by rw [r403, grdi]),
    (by rw [r403, grdx]),
    (by rw [r403, gr8]),
    (by rw [r403, gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
