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


theorem runPayload {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (hj : j < a.blocks) (start : Linked e m a f i j s)
    (inv : Rows m (bytes s) a f i) :
    ∃ t, Paired e m a f i j t ∧ Piece e a s t ([rwEvent e 262 false (row a i+264) 8, quiet e 266, quiet e 268] ++ (if payloadParent m a i = missing then [] else [quiet e 272, quiet e 274, rwEvent e 276 false (cell a (payloadParent m a i)) 8]) ++ [quiet e 278]) 10 ∧ bytes t = bytes s := by
  have rp : Read a (row a i+264) := nodeRead he hi (Nat.le_trans (by decide) (stride_bounds _).1) (by decide)
  have payloadWord : u64At (bytes s) (row a i+264) = payloadParent m a i :=
    Rows.read he inv hi (by decide) (Nat.le_trans (by decide) (stride_bounds _).1)
  unfold bytes at payloadWord
  have fit : payloadParent m a i < 2^64 := GetCurrentStoreEpoch.u64At_lt _ _
  obtain ⟨h,g9,g19,g18,g21,g31,g20,g22,g23,g7,g28,g6⟩ := start
  obtain ⟨s262,h262,l262,w262⟩ := op262 ha h rp (by rw [g6];exact addAddr _ 264)
  have g262v : s262.cpu.reg 12 = addr (payloadParent m a i) := by
    rw [w262.value,payloadWord]
  have b262 : s262.cpu.mem = s.cpu.mem := w262.mem
  obtain ⟨s266,h266,l266,w266⟩ := op266 ha h262
  have b266 : s266.cpu.mem = s.cpu.mem := ((w266.mem).trans (b262))
  obtain ⟨s268,h268,l268,w268,m268⟩ := op268 ha h266 (payloadParent m a i = missing) (by
    rw [((w266.other 12 (by decide)).trans (g262v)),w266.value];exact addrEq fit (by decide))
  have b268 : s268.cpu.mem = s.cpu.mem := ((m268).trans (b266))
  by_cases miss : payloadParent m a i = missing
  · rw [ite_eq_left miss] at h268
    have fix : payloadIndex m a f i = payloadParent m a i := by
      rw [payloadIndex,miss,remap,ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt (counts he).1))]
    obtain ⟨s278,h278,l278,w278,m278⟩ := op278 ha h268 (i = j) (by
      rw [((w268 6).trans (((w266.other 6 (by decide)).trans (((w262.other 6 (by decide)).trans (g6)))))),((w268 7).trans (((w266.other 7 (by decide)).trans (((w262.other 7 (by decide)).trans (g7))))))];exact rowEq he hi hj)
    have b278 : s278.cpu.mem = s.cpu.mem := ((m278).trans (b268))
    refine ⟨s278,⟨h278,
      ((w278 9).trans (((w268 9).trans (((w266.other 9 (by decide)).trans (((w262.other 9 (by decide)).trans (g9)))))))),
      ((w278 19).trans (((w268 19).trans (((w266.other 19 (by decide)).trans (((w262.other 19 (by decide)).trans (g19)))))))),
      ((w278 18).trans (((w268 18).trans (((w266.other 18 (by decide)).trans (((w262.other 18 (by decide)).trans (g18)))))))),
      ((w278 21).trans (((w268 21).trans (((w266.other 21 (by decide)).trans (((w262.other 21 (by decide)).trans (g21)))))))),
      ((w278 31).trans (((w268 31).trans (((w266.other 31 (by decide)).trans (((w262.other 31 (by decide)).trans (g31)))))))),
      ((w278 20).trans (((w268 20).trans (((w266.other 20 (by decide)).trans (((w262.other 20 (by decide)).trans (g20)))))))),
      ((w278 22).trans (((w268 22).trans (((w266.other 22 (by decide)).trans (((w262.other 22 (by decide)).trans (g22)))))))),
      ((w278 23).trans (((w268 23).trans (((w266.other 23 (by decide)).trans (((w262.other 23 (by decide)).trans (g23)))))))),
      ((w278 7).trans (((w268 7).trans (((w266.other 7 (by decide)).trans (((w262.other 7 (by decide)).trans (g7)))))))),
      ((w278 28).trans (((w268 28).trans (((w266.other 28 (by decide)).trans (((w262.other 28 (by decide)).trans (g28)))))))),
      ((w278 12).trans (((((w268 12).trans (((w266.other 12 (by decide)).trans (g262v))))).trans (congrArg addr fix.symm)))),
      ((w278 6).trans (((w268 6).trans (((w266.other 6 (by decide)).trans (((w262.other 6 (by decide)).trans (g6))))))))⟩,?_,by unfold bytes;rw [b278]⟩
    constructor
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left miss];exact (l262.join (l266.join (l268.join l278)))
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left miss]
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed rp
    · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_left miss,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [b278]
  rw [ite_eq_right miss] at h268
  have pi := (he.links i hi).resolve_left miss
  have pr := (cellWrite he ok pi).toRead
  have mapped := inv.entries _ pi
  unfold bytes at mapped
  obtain ⟨s272,h272,l272,w272⟩ := op272 ha h268
  have g272v : s272.cpu.reg 12 = addr (8 * payloadParent m a i) := by
    rw [w272.value,((w268 12).trans (((w266.other 12 (by decide)).trans (g262v)))),prod8]
  have b272 : s272.cpu.mem = s.cpu.mem := ((w272.mem).trans (b268))
  obtain ⟨s274,h274,l274,w274⟩ := op274 ha h272
  have g274v : s274.cpu.reg 12 = addr (cell a (payloadParent m a i)) := by
    rw [w274.value,g272v,((w272.other 18 (by decide)).trans (((w268 18).trans (((w266.other 18 (by decide)).trans (((w262.other 18 (by decide)).trans (g18)))))))),cellAdd]
  have b274 : s274.cpu.mem = s.cpu.mem := ((w274.mem).trans (b272))
  obtain ⟨s276,h276,l276,w276⟩ := op276 ha h274 pr (by rw [g274v];exact addAddr _ 0)
  have g276v : s276.cpu.reg 12 = addr (remap m a f (payloadParent m a i)) := by
    rw [w276.value,b274,mapped]
  have b276 : s276.cpu.mem = s.cpu.mem := ((w276.mem).trans (b274))
  obtain ⟨s278,h278,l278,w278,m278⟩ := op278 ha h276 (i = j) (by
    rw [((w276.other 6 (by decide)).trans (((w274.other 6 (by decide)).trans (((w272.other 6 (by decide)).trans (((w268 6).trans (((w266.other 6 (by decide)).trans (((w262.other 6 (by decide)).trans (g6)))))))))))),((w276.other 7 (by decide)).trans (((w274.other 7 (by decide)).trans (((w272.other 7 (by decide)).trans (((w268 7).trans (((w266.other 7 (by decide)).trans (((w262.other 7 (by decide)).trans (g7))))))))))))];exact rowEq he hi hj)
  have b278 : s278.cpu.mem = s.cpu.mem := ((m278).trans (b276))
  refine ⟨s278,⟨h278,
    ((w278 9).trans (((w276.other 9 (by decide)).trans (((w274.other 9 (by decide)).trans (((w272.other 9 (by decide)).trans (((w268 9).trans (((w266.other 9 (by decide)).trans (((w262.other 9 (by decide)).trans (g9)))))))))))))),
    ((w278 19).trans (((w276.other 19 (by decide)).trans (((w274.other 19 (by decide)).trans (((w272.other 19 (by decide)).trans (((w268 19).trans (((w266.other 19 (by decide)).trans (((w262.other 19 (by decide)).trans (g19)))))))))))))),
    ((w278 18).trans (((w276.other 18 (by decide)).trans (((w274.other 18 (by decide)).trans (((w272.other 18 (by decide)).trans (((w268 18).trans (((w266.other 18 (by decide)).trans (((w262.other 18 (by decide)).trans (g18)))))))))))))),
    ((w278 21).trans (((w276.other 21 (by decide)).trans (((w274.other 21 (by decide)).trans (((w272.other 21 (by decide)).trans (((w268 21).trans (((w266.other 21 (by decide)).trans (((w262.other 21 (by decide)).trans (g21)))))))))))))),
    ((w278 31).trans (((w276.other 31 (by decide)).trans (((w274.other 31 (by decide)).trans (((w272.other 31 (by decide)).trans (((w268 31).trans (((w266.other 31 (by decide)).trans (((w262.other 31 (by decide)).trans (g31)))))))))))))),
    ((w278 20).trans (((w276.other 20 (by decide)).trans (((w274.other 20 (by decide)).trans (((w272.other 20 (by decide)).trans (((w268 20).trans (((w266.other 20 (by decide)).trans (((w262.other 20 (by decide)).trans (g20)))))))))))))),
    ((w278 22).trans (((w276.other 22 (by decide)).trans (((w274.other 22 (by decide)).trans (((w272.other 22 (by decide)).trans (((w268 22).trans (((w266.other 22 (by decide)).trans (((w262.other 22 (by decide)).trans (g22)))))))))))))),
    ((w278 23).trans (((w276.other 23 (by decide)).trans (((w274.other 23 (by decide)).trans (((w272.other 23 (by decide)).trans (((w268 23).trans (((w266.other 23 (by decide)).trans (((w262.other 23 (by decide)).trans (g23)))))))))))))),
    ((w278 7).trans (((w276.other 7 (by decide)).trans (((w274.other 7 (by decide)).trans (((w272.other 7 (by decide)).trans (((w268 7).trans (((w266.other 7 (by decide)).trans (((w262.other 7 (by decide)).trans (g7)))))))))))))),
    ((w278 28).trans (((w276.other 28 (by decide)).trans (((w274.other 28 (by decide)).trans (((w272.other 28 (by decide)).trans (((w268 28).trans (((w266.other 28 (by decide)).trans (((w262.other 28 (by decide)).trans (g28)))))))))))))),
    ((w278 12).trans (g276v)),
    ((w278 6).trans (((w276.other 6 (by decide)).trans (((w274.other 6 (by decide)).trans (((w272.other 6 (by decide)).trans (((w268 6).trans (((w266.other 6 (by decide)).trans (((w262.other 6 (by decide)).trans (g6))))))))))))))⟩,?_,by unfold bytes;rw [b278]⟩
  constructor
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right miss];exact (l262.join (l266.join (l268.join (l272.join (l274.join (l276.join l278))))))
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right miss]
    apply localSafe
    all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
      List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
      List.forall_mem_cons,List.forall_mem_nil,and_true]
    all_goals repeat' with_reducible apply And.intro
    all_goals first
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | (unfold depth;with_reducible exact depthFrame ha)
      | with_reducible exact readAllowed rp
      | with_reducible exact readAllowed pr
  · simp only [List.cons_append,List.nil_append,List.append_nil,ite_eq_right miss,List.length_cons,List.length_nil];decide
  · intro x _;unfold bytes;rw [b278]

end Lantern.Proofs.RISCV64.StorePrune
