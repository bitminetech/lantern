import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Transfer

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 6000000

variable {b₀ b₁ b₂ : Lantern.Reference.Memory} {k : Nat}

structure Filling (e : Setup) (m : Lantern.Reference.Memory) (a : Args)
    (b₀ b₁ : Lantern.Reference.Memory) (j : Nat) : Prop where
  before : Before (stack e.env) m b₁
  kept : SameBytes b₀ b₁ (frame e+280) 56
  draft : Draft m b₀ b₁ a (area e) j

theorem Filling.start (ha : Admitted e m a) (before : Before (stack e.env) m b₀) :
    Filling e m a b₀ b₀ 0 :=
  ⟨before,fun _ _ => rfl,Draft.start (space ha)⟩

theorem Filling.push (ha : Admitted e m a) (d : Filling e m a b₀ b₁ j)
    (w : Stored b₁ b₂ (area e+96+8*j) 8 (payload m b₀ a (area e) j)) (lt : j < 16) :
    Filling e m a b₀ b₂ (j+1) := by
  have sz := frameFit ha
  have same := w.kept (i := (frame e+280)) (j := 56) (by unfold Fits at *;omega)
    (by unfold Apart area;omega)
  exact ⟨w.before d.before (stacked ha (by unfold area;omega) (by unfold area;omega)),
    fun x hx => (same x hx).trans (d.kept x hx),d.draft.push w lt⟩

theorem Filling.seal (ha : Admitted e m a) (d : Filling e m a b₀ b₁ 16)
    (w : Stored b₁ b₂ (area e+232) 8 (a.cache+24)) (key : Key m b₀ a (area e)) :
    Before (stack e.env) m b₂ ∧ SameBytes b₀ b₂ (frame e+280) 56 ∧
    Query m b₂ a (area e+96) ∧ u64At b₂ (area e+232) = a.cache+24 := by
  have sz := frameFit ha
  have same := w.kept (i := (frame e+280)) (j := 56) (by unfold Fits at *;omega)
    (by unfold Apart area;omega)
  exact ⟨w.before d.before (stacked ha (by unfold area;omega) (by unfold area;omega)),
    fun x hx => (same x hx).trans (d.kept x hx),d.draft.seal w key⟩

abbrev srcAt (e : Setup) (j : Nat) := area e+8*j
abbrev dstAt (e : Setup) (j : Nat) := area e+96+8*j

theorem copyStep (ha : Admitted e m a) (hc : Cache m a) (h : Ready e i s)
    (d : Filling e m a b₀ s.mem.read (j+3)) (lt : j < 12)
    (src : s.regs.get .rdx = addr (area e)) (dst : s.regs.get .rcx = addr (area e+96))
    (n : Nat) (len : i < length e.pr ∧ i+n+4 ≤ length e.pr)
    (op1 : instrAt e.pr (deltas e.layout e.pr) i = some (getQ .rax .rdx (addr (8*j)) n))
    (op2 : instrAt e.pr (deltas e.layout e.pr) (i+n) = some (putQ .rcx (addr (8*(j+3))) (.reg .rax) 4)) :
    ∃ t, Ready e (i+n+4) t ∧
      Segment e s t [entry e i (getQ .rax .rdx (addr (8*j)) n),
        entry e (i+n) (putQ .rcx (addr (8*(j+3))) (.reg .rax) 4)]
        [rd (srcAt e j) 8,wr (dstAt e (j+3)) 8] ∧
      Filling e m a b₀ t.mem.read (j+4) ∧ ∀ k, k ≠ .rax → t.regs.get k = s.regs.get k := by
  obtain ⟨u,h₁,seg₁,mem,v,regs⟩ := readReg ha h ⟨len.1,by omega⟩ .rdx _ .rax (by decide) op1
    (by rw [src,← BitVec.ofNat_add]) (stackFit ha (by unfold area;omega) (by unfold area;omega))
    (d.draft.get j lt)
  have ptr : u.regs.get .rcx + addr (8*(j+3)) = addr (dstAt e (j+3)) := by
    rw [regs _ (by decide),dst,← BitVec.ofNat_add]
  obtain ⟨t,h₂,seg₂,w,r₂⟩ := storeReg ha h₁ ⟨by omega,len.2⟩ .rcx _ .rax op2 ptr
    (stackFit ha (by unfold dstAt area;omega) (by unfold dstAt area;omega))
    (frameSafe ha (by unfold dstAt area;omega) (by unfold dstAt area;omega)) (payloadLt hc) v
  rw [mem] at w
  exact ⟨t,h₂,seg₁.join seg₂,d.push ha w (by omega),fun k hk => by rw [r₂,regs _ hk]⟩


end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
