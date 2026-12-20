import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Store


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


open StateCopySize (advanceAt)
open SeenIndex (retire_store_4 indexWrite)

abbrev pc84 (e : Setup) := if e.pr = .mainnet then 84 else 82
theorem domainWrite (ha : Admitted e m a) (h : Ready e (pc84 e) u s)
    (sp : s.reg 2 = addr (frame e)) (dst : s.reg 12 = addr (area e)) (val : s.reg 5 = addr 1) :
    ∃ v t, Ready e (pc84 e+4) v t ∧ Segment e u s v t [rwEvent e (pc84 e) true (area e+32) 4] ∧
      Stored s.mem t.mem (area e+32) 4 1 ∧ (∀ j, t.reg j = s.reg j) := by
  have fit : Fits (area e+32) 4 := stackFit ha (by unfold area;omega) (by unfold area;omega)
  have safe := frameSafe (p := area e+32) (n := 4) ha (by unfold area;omega) (by unfold area;omega)
  have ptr : s.reg 12 + (32#12).signExtend 64 = addr (area e+32) := by
    rw [dst];exact (BitVec.ofNat_add ..).symm
  obtain ⟨win,align,_⟩ := span fit
    (fun q hq => (ha.entry.stackPerm _ (stacked ha (by unfold area;omega) (by unfold area;omega) _ hq)).1)
    (by decide) (by have := frameAligned ha;unfold area;omega) ptr
  have rt : Retired u s 4 i84 := retire_store_4 _ _ h.agree h.board 4 5 12 32 win align
  let c := store32Mem s.mem (addr (area e+32)) ((addr 1).setWidth 32)
  have eq : cpuStep s i84 = {cpuAdvance s 4 with mem := c} := by
    change {cpuAdvance s 4 with mem := store32Mem s.mem (s.reg 12 + (32#12).signExtend 64) ((s.reg 5).setWidth 32)} = _
    rw [ptr,val]
  have written := indexWrite s.mem _ 1 fit (by decide)
  have wr : Stored s.mem c (area e+32) 4 1 := ⟨written.value,written.frame⟩
  obtain ⟨v,l,w⟩ := execute32 ha h (by unfold pc84;cases e.pr <;> decide) (by unfold pc84;cases e.pr <;> decide)
    i84 (by unfold pc84;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (decode84 _ _ _ h.board) rt rfl eq (storeCode ha h wr safe) _
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,congrArg (fun q => [DataAccess.mk true q 4]) ptr,rfl⟩)
  exact ⟨_,_,⟨l,advanceAt h.pc 4⟩,w,wr,fun _ => rfl⟩


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
