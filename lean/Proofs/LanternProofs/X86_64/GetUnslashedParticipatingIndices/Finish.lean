import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetUnslashedParticipatingIndices
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def finishLog (e : Env) (_a : Args) : Log := [
    entry e 206 i206]

def finishData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out+16) 8]


theorem runFinish (ha : admitted e m a) (he : Entry m a)
    (room : extent a ≤ a.room)
    (hj : j < 2^64)
    (h : Ready e a s 206)
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (j)) :
    ∃ t, Ready e a t 210 ∧
      Segment e s t (finishLog e a) (finishData e a) ∧
      Wrote s.mem.read t.mem.read (a.out+16) 8 (j) := by
  let s206 := s
  have h206 : Ready e a s206 206 := h
  have b206 : s206.mem.read = s.mem.read := rfl
  generalize st206 : step i206 s206 = s210
  obtain ⟨pc206,l206,df206,m206,r206⟩ := exec206 h206.live st206.symm
  have loc206 : s206.regs.get .r8 + 16 = addr (a.out+16) := by rw [gr8];exact (BitVec.ofNat_add (a.out) 16).symm
  erw [loc206] at m206
  have p206 := single ha h206 i206 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st206.symm
    (xs:=[wr (a.out+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i206,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc206)
  obtain ⟨fr206,data206,same206⟩ := publish (t:=s210) h206.frame (outSpan he room (off:=16) (by decide)).fit
    (outSpan he room (off:=16) (by decide)).wr (n:=j) hj (by rw [m206,gr11])
  have wr206 : Wrote s206.mem.read s210.mem.read (a.out+16) 8 (j) := ⟨data206.2,same206⟩
  have h210 : Ready e a s210 210 := h206.store pc206 l206 df206 r206 fr206 rfl
  rw [b206] at wr206
  have b210 := wr206
  exact ⟨_,
    h210,
    p206,
    b210⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices
