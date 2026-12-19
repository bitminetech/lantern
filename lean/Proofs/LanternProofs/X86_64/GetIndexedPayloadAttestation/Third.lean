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
def thirdLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 223 i223]

def thirdData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    wr (dest a (3 * idx+2)) 8]


theorem runThird (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hit : available a)
    (_hi : idx < 6)
    (h : Ready e a s 223)
    (grdi : s.regs.get .rdi = addr (a.out+168))
    (grsi : s.regs.get .rsi = addr (payloadAddr a (3 * idx)))
    (grdx : s.regs.get .rdx = addr (dest a (3 * idx)))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (6 - idx))
    (gr11 : s.regs.get .r11 = addr (a.payload (3 * idx+2))) :
    ∃ t, Ready e a t 227 ∧
      Segment e s t (thirdLog e a idx) (thirdData e a idx) ∧
      Wrote s.mem.read t.mem.read (dest a (3 * idx+2)) 8 (a.payload (3 * idx+2)) ∧
      t.regs.get .rdi = addr (a.out+168) ∧
      t.regs.get .rsi = addr (payloadAddr a (3 * idx)) ∧
      t.regs.get .rdx = addr (dest a (3 * idx)) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (6 - idx) := by
  let s223 := s
  have h223 : Ready e a s223 223 := h
  have b223 : s223.mem.read = s.mem.read := rfl
  generalize st223 : step i223 s223 = s227
  obtain ⟨pc223,l223,df223,m223,r223⟩ := exec223 h223.live st223.symm
  have loc223 : s223.regs.get .rdx + 16 = addr (dest a (3 * idx+2)) := by rw [grdx];apply plusAddr (y:=16);unfold dest;omega
  erw [loc223] at m223
  have p223 := single ha h223 i223 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st223.symm
    (xs:=[wr (dest a (3 * idx+2)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i223,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc223)
  obtain ⟨fr223,data223,same223⟩ := publish (t:=s227) h223.frame (destSpan he en hit (i:=(3 * idx+2)) (by omega)).fit
    (destSpan he en hit (i:=(3 * idx+2)) (by omega)).wr (n:=a.payload (3 * idx+2)) (by rw [← he.payload (3 * idx+2) (by omega)];exact Lantern.Reference.GetPtc.u64At_lt ..) (by rw [m223,gr11])
  have wr223 : Wrote s223.mem.read s227.mem.read (dest a (3 * idx+2)) 8 (a.payload (3 * idx+2)) := ⟨data223.2,same223⟩
  have h227 : Ready e a s227 227 := h223.store pc223 l223 df223 r223 fr223 rfl
  rw [b223] at wr223
  have b227 := wr223
  exact ⟨_,
    h227,
    p223,
    b227,
    (by rw [r223, grdi]),
    (by rw [r223, grsi]),
    (by rw [r223, grdx]),
    (by rw [r223, grcx]),
    (by rw [r223, gr10])⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
