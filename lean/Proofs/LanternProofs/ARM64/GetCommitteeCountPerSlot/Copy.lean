import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Transfer

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 6000000

variable {b₀ b₁ b₂ : Lantern.Reference.Memory} {k : Nat}

structure Filling (e : Setup) (m : Lantern.Reference.Memory) (a : Args)
    (b₀ b₁ : Lantern.Reference.Memory) (j : Nat) : Prop where
  before : Before (stack e.env) m b₁
  kept : SameBytes b₀ b₁ (frame e+0) 96
  draft : Draft m b₀ b₁ a (area e) j

theorem Filling.start (ha : Admitted e m a) (before : Before (stack e.env) m b₀) :
    Filling e m a b₀ b₀ 0 :=
  ⟨before,fun _ _ => rfl,Draft.start (space ha)⟩

theorem Filling.push (ha : Admitted e m a) (d : Filling e m a b₀ b₁ j)
    (w : Stored b₁ b₂ (area e+96+8*j) 8 (payload m b₀ a (area e) j)) (lt : j < 16) :
    Filling e m a b₀ b₂ (j+1) := by
  have sz := frameFit ha
  have same := w.kept (i := (frame e+0)) (j := 96) (by unfold Fits at *;omega)
    (by unfold Apart area;omega)
  exact ⟨w.before d.before (stacked ha (by unfold area;omega) (by unfold area;omega)),
    fun x hx => (same x hx).trans (d.kept x hx),d.draft.push w lt⟩

theorem Filling.seal (ha : Admitted e m a) (d : Filling e m a b₀ b₁ 16)
    (w : Stored b₁ b₂ (area e+232) 8 (a.cache+24)) (key : Key m b₀ a (area e)) :
    Before (stack e.env) m b₂ ∧ SameBytes b₀ b₂ (frame e+0) 96 ∧
    Query m b₂ a (area e+96) ∧ u64At b₂ (area e+232) = a.cache+24 := by
  have sz := frameFit ha
  have same := w.kept (i := (frame e+0)) (j := 96) (by unfold Fits at *;omega)
    (by unfold Apart area;omega)
  exact ⟨w.before d.before (stacked ha (by unfold area;omega) (by unfold area;omega)),
    fun x hx => (same x hx).trans (d.kept x hx),d.draft.seal w key⟩

abbrev srcAt (e : Setup) (j : Nat) := area e+8*j
abbrev dstAt (e : Setup) (j : Nat) := area e+96+8*j

theorem copyStep (ha : Admitted e m a) (hc : Cache m a) (h : Ready e i s)
    (d : Filling e m a b₀ s.mem.read8 (j+3)) (lt : j+1 < 12)
    (sp : s.sp = addr (frame e)) (src : get s 2 = addr (area e)) (dst : get s 9 = addr (area e+96))
    (lim : i+1 < length e.pr / 4)
    (op1 : inst e i = pair 10 11 2 (addr (8*j)))
    (op2 : inst e (i+1) = storePair 10 11 (r 9) (addr (8*(j+3)))) :
    ∃ t, Ready e (i+2) t ∧
      Segment e s t [ev e i (rd (srcAt e j) 8 ++ rd (srcAt e j+8) 8),
        ev e (i+1) (wr (dstAt e (j+3)) 8 ++ wr (dstAt e (j+3)+8) 8)] ∧
      Filling e m a b₀ t.mem.read8 (j+5) ∧ t.sp = s.sp ∧
      ∀ k, k < 31 → k ≠ 10 → k ≠ 11 → get t k = get s k := by
  obtain ⟨u,h₁,seg₁,v₁,v₂,regs,mem,sp₁⟩ := readPair ha h (by omega) sp 10 11 2 _
    (by decide) (by decide) (by decide) op1 (p := srcAt e j)
    (by rw [src,← BitVec.ofNat_add]) (by unfold srcAt area;omega) (by unfold srcAt area;omega)
  have ptr : u.readReg64 (r 9) + addr (8*(j+3)) = addr (dstAt e (j+3)) := by
    change get u 9 + _ = _
    rw [regs _ (by decide) (by decide) (by decide),dst,← BitVec.ofNat_add]
  rw [show srcAt e j+8 = area e+8*(j+1) by unfold srcAt;omega,d.draft.get _ lt] at v₂
  have val := v₁.trans (congrArg addr (d.draft.get j (by omega)))
  obtain ⟨t,b,h₂,seg₂,w₁,w₂,r₂,sp₂⟩ := storeBoth ha h₁ lim (sp₁.trans sp) 10 11 _ _ op2 rfl ptr
    (by unfold dstAt area;omega) (by unfold dstAt area;omega) (payloadLt hc) (payloadLt hc) val v₂
  rw [mem] at w₁
  rw [show dstAt e (j+3)+8 = area e+96+8*(j+4) by unfold dstAt;omega] at w₂
  exact ⟨_,h₂,seg₁.join seg₂,(d.push ha w₁ (by omega)).push ha w₂ (by omega),sp₂.trans sp₁,
    fun k l n₁ n₂ => (r₂ k).trans (regs _ l n₁ n₂)⟩


end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
