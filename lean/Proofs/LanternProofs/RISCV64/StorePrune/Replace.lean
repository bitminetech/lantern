import LanternProofs.RISCV64.StorePrune.Positions
import LanternProofs.StorePrune.Relocation

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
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
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Final} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem runReplace {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (hj : j < a.blocks) (live : keep m a f i) (start : Fixed e m a f i j s) :
    ∃ t c, (backend e m a).copying f (i+1) t ∧ Piece e a s t ([rwEvent e 308 true (row a j+80) 8, rwEvent e 312 true (row a j+264) 8, quiet e 316, quiet e 318]) 4 ∧
      Stored (bytes s) c (row a j+80) 8 (parentIndex m a f i) ∧
      Stored c (bytes t) (row a j+264) 8 (payloadIndex m a f i) := by
  obtain ⟨pl,yl⟩ := indexBound he hi live
  have rp : Write a (row a j+80) := nodeWrite he ok hj (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have ry : Write a (row a j+264) := nodeWrite he ok hj (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  obtain ⟨h,g9,g19,g18,g21,g31,g20,g22,g23,g7,g28,g12⟩ := start
  obtain ⟨s308,h308,l308,w308,wp⟩ := op308 ha h rp (by rw [g7];exact addAddr _ 80) pl g28
  obtain ⟨s312,h312,l312,w312,wy⟩ := op312 ha h308 ry (by rw [((w308 7).trans (g7))];exact addAddr _ 264) yl ((w308 12).trans (g12))
  obtain ⟨s316,h316,l316,w316⟩ := op316 ha h312
  have g316v : s316.cpu.reg 22 = addr (i+1) := by
    rw [w316.value,((w312 22).trans (((w308 22).trans (g22)))),incAddr]
  have b316 : s316.cpu.mem = s312.cpu.mem := w316.mem
  obtain ⟨s318,h318,l318,w318,m318⟩ := op318 ha h316
  have b318 : s318.cpu.mem = s312.cpu.mem := ((m318).trans (b316))
  have stored : Stored (bytes s308) (bytes s318) (row a j+264) 8 (payloadIndex m a f i) := by
    unfold bytes;rw [b318];exact wy
  refine ⟨s318,bytes s308,⟨h318,
    ((w318 9).trans (((w316.other 9 (by decide)).trans (((w312 9).trans (((w308 9).trans (g9)))))))),
    ((w318 19).trans (((w316.other 19 (by decide)).trans (((w312 19).trans (((w308 19).trans (g19)))))))),
    ((w318 18).trans (((w316.other 18 (by decide)).trans (((w312 18).trans (((w308 18).trans (g18)))))))),
    ((w318 21).trans (((w316.other 21 (by decide)).trans (((w312 21).trans (((w308 21).trans (g21)))))))),
    ((w318 31).trans (((w316.other 31 (by decide)).trans (((w312 31).trans (((w308 31).trans (g31)))))))),
    ((w318 20).trans (((w316.other 20 (by decide)).trans (((w312 20).trans (((w308 20).trans (g20)))))))),
    ((w318 22).trans (g316v)),
    ((w318 23).trans (((w316.other 23 (by decide)).trans (((w312 23).trans (((w308 23).trans (g23))))))))⟩,?_,wp,stored⟩
  constructor
  · exact (l308.join (l312.join (l316.join l318)))
  ·
    apply localSafe
    all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact writeAllowed rp
      | with_reducible exact writeAllowed ry
  · simp only [List.cons_append,List.nil_append,List.append_nil,List.length_cons,List.length_nil];decide
  · exact fun q hq => (keepBytes ry stored q hq).trans (keepBytes rp wp q hq)

end Lantern.Proofs.RISCV64.StorePrune
