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
def roomLog (e : Env) (a : Args) : Log := [
    entry e 0 i0,
    entry e 3 (i3 a.preset),
    entry e 10 i10]

def roomData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out) 8]


theorem runRoom (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 0)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.vote))
    (grdx : s.regs.get .rdx = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t (if a.capacity < need a then 253 else 16) ∧
      Segment e s t (roomLog e a) (roomData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.vote) ∧
      t.regs.get .rdx = addr (a.config) ∧
      t.regs.get .rcx = addr (a.out) := by
  let s0 := s
  have h0 : Ready e a s0 0 := h
  have b0 : s0.mem.read = s.mem.read := rfl
  generalize st0 : step i0 s0 = s3
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec0 h0.live st0.symm
  have loc0 : s0.regs.get .rcx = addr (a.out) := by rw [grcx]
  erw [loc0] at d0
  have p0 := single ha h0 i0 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[rd (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i0,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc0)
  have h3 : Ready e a s3 3 := h0.move pc0 l0 df0 m0 .r8 (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s3.regs.get .r8 = addr (a.capacity) := by exact d0.trans (readWord (s:=s0) (headerSpan he).fit (show u64At s0.mem.read (a.out) = a.capacity from by rw [b0,orig];exact he.size))
  have b3 : s3.mem.read = s.mem.read := by rw [m0]
  generalize st3 : step (i3 a.preset) s3 = s10
  obtain ⟨pc3,l3,df3,m3,cf3,zf3,r3⟩ := exec3 a.preset h3.live st3.symm
  have p3 := single ha h3 (i3 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st3.symm (xs:=[]) rfl
  have h10 : Ready e a s10 10 := h3.store pc3 l3 df3 r3 (by unfold Frame;rw [m3];exact h3.frame) rfl
  have b10 : s10.mem.read = s.mem.read := by rw [m3];exact b3
  obtain ⟨s16,h16,p10,m10,r10⟩ := branch10 ha h10 (a.capacity < need a) (by
      simp only [Cc.eval,cf3,decide_eq_true_eq];erw [x0,addrVal (capacityLt he),show ((if a.preset = .mainnet then 4264 else 296):Val) = addr (need a) by unfold need;generalize a.preset = pr;cases pr <;> rfl,addrVal (needLt a)])
  have b16 : s16.mem.read = s.mem.read := by rw [m10];exact b10
  exact ⟨_,
    h16,
    ((p0.join p3).join p10),
    b16,
    (by rw [r10, r3, r0 .rdi (by decide), grdi]),
    (by rw [r10, r3, r0 .rsi (by decide), grsi]),
    (by rw [r10, r3, r0 .rdx (by decide), grdx]),
    (by rw [r10, r3, r0 .rcx (by decide), grcx])⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
