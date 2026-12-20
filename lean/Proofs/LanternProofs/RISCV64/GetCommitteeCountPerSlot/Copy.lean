import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Transfer


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 6000000

variable {b₀ b₁ b₂ : Lantern.Reference.Memory} {k : Nat}

structure Filling (e : Setup) (m : Lantern.Reference.Memory) (a : Args)
    (b₀ b₁ : Lantern.Reference.Memory) (j : Nat) : Prop where
  before : Before (stack e.env) m b₁
  kept : SameBytes b₀ b₁ (frame e+240) 88
  draft : Draft m b₀ b₁ a (area e) j

theorem Filling.start (ha : Admitted e m a) (before : Before (stack e.env) m b₀) :
    Filling e m a b₀ b₀ 0 :=
  ⟨before,fun _ _ => rfl,Draft.start (space ha)⟩

theorem Filling.push (ha : Admitted e m a) (d : Filling e m a b₀ b₁ j)
    (w : Stored b₁ b₂ (area e+96+8*j) 8 (payload m b₀ a (area e) j)) (lt : j < 16) :
    Filling e m a b₀ b₂ (j+1) := by
  have sz := frameFit ha
  have same := w.kept (i := (frame e+240)) (j := 88) (by unfold Fits at *;omega)
    (by unfold Apart area;omega)
  exact ⟨w.before d.before (stacked ha (by unfold area;omega) (by unfold area;omega)),
    fun x hx => (same x hx).trans (d.kept x hx),d.draft.push w lt⟩

theorem Filling.seal (ha : Admitted e m a) (d : Filling e m a b₀ b₁ 16)
    (w : Stored b₁ b₂ (area e+232) 8 (a.cache+24)) (key : Key m b₀ a (area e)) :
    Before (stack e.env) m b₂ ∧ SameBytes b₀ b₂ (frame e+240) 88 ∧
    Query m b₂ a (area e+96) ∧ u64At b₂ (area e+232) = a.cache+24 := by
  have sz := frameFit ha
  have same := w.kept (i := (frame e+240)) (j := 88) (by unfold Fits at *;omega)
    (by unfold Apart area;omega)
  exact ⟨w.before d.before (stacked ha (by unfold area;omega) (by unfold area;omega)),
    fun x hx => (same x hx).trans (d.kept x hx),d.draft.seal w key⟩

abbrev srcAt (e : Setup) (j : Nat) := area e+8*j
abbrev dstAt (e : Setup) (j : Nat) := area e+96+8*j

theorem copyStep (ha : Admitted e m a) (hc : Cache m a) (h : Ready e i u s)
    (d : Filling e m a b₀ s.mem (j+3)) (lt : j < 12)
    (sp : s.reg 2 = addr (frame e)) (src : s.reg 12 = addr (area e)) (dst : s.reg 5 = addr (area e+96))
    (even : i % 2 = 0) (lim : i+8 ≤ length e.pr)
    (wide₁ : isRVC (half e.pr (deltas e.layout e.pr) i) = false)
    (wide₂ : isRVC (half e.pr (deltas e.layout e.pr) (i+4)) = false)
    (dec₁ : Dec32 e.pr (deltas e.layout e.pr) u i (readAt 6 12 (BitVec.ofNat 12 (8*j))))
    (dec₂ : ∀ w, ScalarBoard w → Dec32 e.pr (deltas e.layout e.pr) w (i+4)
      (sd 6 5 (BitVec.ofNat 12 (8*(j+3))))) :
    ∃ v t, Ready e (i+8) v t ∧ Segment e u s v t [rwEvent e i false (srcAt e j) 8,
        rwEvent e (i+4) true (dstAt e (j+3)) 8] ∧
      Filling e m a b₀ t.mem (j+4) ∧ ∀ k, k ≠ 6 → t.reg k = s.reg k := by
  have al := frameAligned ha
  have signOk : ∀ idx : Nat, idx < 16 → (BitVec.ofNat 12 (8 * idx)).signExtend 64 = addr (8 * idx) := by
    have all : ∀ idx : Fin 16, (BitVec.ofNat 12 (8 * idx.val)).signExtend 64 = addr (8 * idx.val) := by decide
    exact fun i hi => all ⟨i,hi⟩
  obtain ⟨u₁,s₁,h₁,seg₁,r₁⟩ := load8 ha h sp even (by omega) 6 (by decide) 12 _ wide₁ dec₁
    (srcAt e j) (stackFit ha (by unfold srcAt area;omega) (by unfold srcAt area;omega))
    (by unfold srcAt area;omega) (framePerm ha (by unfold srcAt area;omega) (by unfold srcAt area;omega))
    (by rw [src,signOk _ (by omega),← BitVec.ofNat_add])
  have val : s₁.reg 6 = addr (payload m b₀ a (area e) (j+3)) :=
    r₁.value.trans (congrArg addr (d.draft.get j lt))
  obtain ⟨v,t,h₂,seg₂,r₂,w⟩ := stackPut ha h₁ ((r₁.other _ (by decide)).trans sp)
    (by omega) lim 6 5 _ wide₂ (dec₂ _ h₁.board) (p := dstAt e (j+3))
    (by unfold dstAt area;omega) (by unfold dstAt area;omega) (by unfold dstAt area;omega)
    (by rw [r₁.other _ (by decide),dst,signOk _ (by omega),← BitVec.ofNat_add]) (payloadLt hc) val
  rw [r₁.mem] at w
  exact ⟨_,_,h₂,seg₁.join seg₂,d.push ha w (by omega),fun k hk => (r₂ k).trans (r₁.other _ hk)⟩


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
