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
def secondLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 219 i219]

def secondData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    wr (dest a (3 * idx+1)) 8]


theorem runSecond (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hit : available a)
    (_hi : idx < 6)
    (h : Ready e a s 219)
    (grdi : s.regs.get .rdi = addr (a.out+168))
    (grsi : s.regs.get .rsi = addr (payloadAddr a (3 * idx)))
    (grdx : s.regs.get .rdx = addr (dest a (3 * idx)))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (6 - idx))
    (gr9 : s.regs.get .r9 = addr (a.payload (3 * idx+1)))
    (gr11 : s.regs.get .r11 = addr (a.payload (3 * idx+2))) :
    ∃ t, Ready e a t 223 ∧
      Segment e s t (secondLog e a idx) (secondData e a idx) ∧
      Wrote s.mem.read t.mem.read (dest a (3 * idx+1)) 8 (a.payload (3 * idx+1)) ∧
      t.regs.get .rdi = addr (a.out+168) ∧
      t.regs.get .rsi = addr (payloadAddr a (3 * idx)) ∧
      t.regs.get .rdx = addr (dest a (3 * idx)) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (6 - idx) ∧
      t.regs.get .r11 = addr (a.payload (3 * idx+2)) := by
  let s219 := s
  have h219 : Ready e a s219 219 := h
  have b219 : s219.mem.read = s.mem.read := rfl
  generalize st219 : step i219 s219 = s223
  obtain ⟨pc219,l219,df219,m219,r219⟩ := exec219 h219.live st219.symm
  have loc219 : s219.regs.get .rdx + 8 = addr (dest a (3 * idx+1)) := by rw [grdx];apply plusAddr (y:=8);unfold dest;omega
  erw [loc219] at m219
  have p219 := single ha h219 i219 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st219.symm
    (xs:=[wr (dest a (3 * idx+1)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i219,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc219)
  obtain ⟨fr219,data219,same219⟩ := publish (t:=s223) h219.frame (destSpan he en hit (i:=(3 * idx+1)) (by omega)).fit
    (destSpan he en hit (i:=(3 * idx+1)) (by omega)).wr (n:=a.payload (3 * idx+1)) (by rw [← he.payload (3 * idx+1) (by omega)];exact Lantern.Reference.GetPtc.u64At_lt ..) (by rw [m219,gr9])
  have wr219 : Wrote s219.mem.read s223.mem.read (dest a (3 * idx+1)) 8 (a.payload (3 * idx+1)) := ⟨data219.2,same219⟩
  have h223 : Ready e a s223 223 := h219.store pc219 l219 df219 r219 fr219 rfl
  rw [b219] at wr219
  have b223 := wr219
  exact ⟨_,
    h223,
    p219,
    b223,
    (by rw [r219, grdi]),
    (by rw [r219, grsi]),
    (by rw [r219, grdx]),
    (by rw [r219, grcx]),
    (by rw [r219, gr10]),
    (by rw [r219, gr11])⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
