import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Frame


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


open StateCopySize (putOther putSelf advanceAt)
open ForkDataRoot (Put)

theorem write32 (ha : Admitted e m a) (h : Ready e i u s) (even : i%2 = 0)
    (lim : i+4 ≤ length e.pr)
    (ins : instruction) (wide : isRVC (half e.pr (deltas e.layout e.pr) i) = false)
    (dec : Dec32 e.pr (deltas e.layout e.pr) u i ins)
    (rt : Retired u s 4 ins) (nr : isRetInst ins = false)
    (d : Reg) (ok : d ≠ 0) (x : Addr) (eq : cpuStep s ins = cpuPut (cpuAdvance s 4) d x)
    {y : Event} (obs : record s ins = y) :
    ∃ v t, Ready e (i+4) v t ∧ Segment e u s v t [y] ∧ Put s t d x := by
  obtain ⟨v,l,seg⟩ := execute32 ha h even lim ins wide dec rt nr eq (by rw [cpuPut_mem];exact h.code) _ obs
  exact ⟨_,_,⟨l,by rw [cpuPut_pc];exact advanceAt h.pc 4⟩,seg,
    putSelf _ _ _ _ ok,fun _ hn => putOther _ _ _ _ _ hn,cpuPut_mem ..⟩

theorem write16 (ha : Admitted e m a) (h : Ready e i u s) (even : i%2 = 0)
    (lim : i+2 ≤ length e.pr) (room : i + 4 ≤ fetchExtent e.pr ∨ i % 4 = 2)
    (ins : instruction) (wide : isRVC (half e.pr (deltas e.layout e.pr) i) = true)
    (dec : Dec16 e.pr (deltas e.layout e.pr) u i ins)
    (rt : Retired u s 2 ins) (nr : isRetInst ins = false)
    (d : Reg) (ok : d ≠ 0) (x : Addr) (eq : cpuStep s ins = cpuPut (cpuAdvance s 2) d x)
    {y : Event} (obs : record s ins = y) :
    ∃ v t, Ready e (i+2) v t ∧ Segment e u s v t [y] ∧ Put s t d x := by
  obtain ⟨v,l,seg⟩ := execute16 ha h even lim room ins wide dec rt nr eq (by rw [cpuPut_mem];exact h.code) _ obs
  exact ⟨_,_,⟨l,by rw [cpuPut_pc];exact advanceAt h.pc 2⟩,seg,
    putSelf _ _ _ _ ok,fun _ hn => putOther _ _ _ _ _ hn,cpuPut_mem ..⟩

theorem span (fit : Fits p n) (can : ∀ q, Within p n q → ramWindowPred q 1 = true) (hn : 0 < n)
    (al : p%n = 0) {x : Addr} (ptr : x = addr p) :
    RAMWindow x n ∧ x.toNat % n = 0 ∧ canReadSpan ramWindowPred x n = true := by
  subst x
  refine ⟨lantern_sha256_at.readWindow fit hn can,?_,?_⟩
  · unfold Fits at fit
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64),al]
  · apply bytePermissions
    intro j hj
    rw [← BitVec.ofNat_add]
    exact can _ (lantern_sha256_at.addrWithin _ _ _ fit hj)


theorem load8 (ha : Admitted e m a) (h : Ready e i u s) (sp : s.reg 2 = addr (frame e)) (even : i%2 = 0) (lim : i+4 ≤ length e.pr)
    (d : Reg) (hd : d ≠ 0 ∧ d ≠ 2) (rs : Reg) (imm : BitVec 12)
    (wide : isRVC (half e.pr (deltas e.layout e.pr) i) = false) (dec : Dec32 e.pr (deltas e.layout e.pr) u i (readAt d rs imm))
    (p : Nat) (fit : Fits p 8) (al : p%8 = 0) (can : ∀ q, Within p 8 q → ramWindowPred q 1 = true)
    (ptr : s.reg rs + imm.signExtend 64 = addr p) :
    ∃ v t, Ready e (i+4) v t ∧ Segment e u s v t [rwEvent e i false p 8] ∧
      Put s t d (addr (readLE s.mem p 8)) := by
  obtain ⟨win,aligned,perm⟩ := span fit can (by decide) al ptr
  have rt : Retired u s 4 (readAt d rs imm) :=
    lantern_node_aggregate.retire_load_8 u s h.agree h.board 4 rs d imm win aligned perm
  apply write32 ha h even lim _ wide dec rt rfl d hd.1 _ _
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,sp,congrArg (fun q => [DataAccess.mk false q 8]) ptr,rfl⟩

  · change cpuPut (cpuAdvance s 4) d (read64Mem s.mem (s.reg rs + imm.signExtend 64)) = _
    rw [ptr,read64Mem_eq_ofNat_u64At _ _ fit];rfl



end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
