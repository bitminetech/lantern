import LanternProofs.ARM64.StorePrune.Positions
import LanternProofs.StorePrune.Relocation

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : State} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem runReplace {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (hj : j < a.blocks) (live : keep m a f i) (start : Fixed e m a f i j s) :
    ∃ t c, (backend e m a).copying f (i+1) t ∧ Piece e a s t ([ev e 86 (wr (row a j+80) 8), ev e 87 (wr (row a j+264) 8), ev e 88, ev e 89]) 4 ∧
      Stored (bytes s) c (row a j+80) 8 (parentIndex m a f i) ∧
      Stored c (bytes t) (row a j+264) 8 (payloadIndex m a f i) := by
  obtain ⟨pl,yl⟩ := indexBound he hi live
  have rp : Write a (row a j+80) := nodeWrite he ok hj (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have ry : Write a (row a j+264) := nodeWrite he ok hj (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  obtain ⟨h,g19,g21,g20,g23,g26,g22,g24,g25,g11,g13,g12⟩ := start
  obtain ⟨s86,h86,l86,w86,wp⟩ := op86 ha h rp (by rw [g11];exact addAddr _ 80) pl g13
  obtain ⟨s87,h87,l87,w87,wy⟩ := op87 ha h86 ry (by rw [((w86 11).trans (g11))];exact addAddr _ 264) yl ((w86 12).trans (g12))
  obtain ⟨s88,h88,l88,v88,w88,m88⟩ := op88 ha h87
  have g88v : get s88 24 = addr (i+1) := by
    rw [v88,((w87 24).trans (((w86 24).trans (g24)))),incAddr]
  have b88 : s88.mem = s87.mem := m88
  obtain ⟨s89,h89,l89,w89,m89⟩ := op89 ha h88
  have b89 : s89.mem = s87.mem := ((m89).trans (b88))
  have stored : Stored (bytes s86) (bytes s89) (row a j+264) 8 (payloadIndex m a f i) := by
    unfold bytes;rw [b89];exact wy
  refine ⟨s89,bytes s86,⟨h89,
    ((w89 19).trans (((w88 19 (by decide) (by decide)).trans (((w87 19).trans (((w86 19).trans (g19)))))))),
    ((w89 21).trans (((w88 21 (by decide) (by decide)).trans (((w87 21).trans (((w86 21).trans (g21)))))))),
    ((w89 20).trans (((w88 20 (by decide) (by decide)).trans (((w87 20).trans (((w86 20).trans (g20)))))))),
    ((w89 23).trans (((w88 23 (by decide) (by decide)).trans (((w87 23).trans (((w86 23).trans (g23)))))))),
    ((w89 26).trans (((w88 26 (by decide) (by decide)).trans (((w87 26).trans (((w86 26).trans (g26)))))))),
    ((w89 22).trans (((w88 22 (by decide) (by decide)).trans (((w87 22).trans (((w86 22).trans (g22)))))))),
    ((w89 24).trans (g88v)),
    ((w89 25).trans (((w88 25 (by decide) (by decide)).trans (((w87 25).trans (((w86 25).trans (g25))))))))⟩,?_,wp,stored⟩
  constructor
  · exact (l86.join (l87.join (l88.join l89)))
  ·
    apply localSafe
    all_goals simp only [ev,rd,wr,calls,All,List.flatMap_cons,List.flatMap_nil,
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

end Lantern.Proofs.ARM64.StorePrune
