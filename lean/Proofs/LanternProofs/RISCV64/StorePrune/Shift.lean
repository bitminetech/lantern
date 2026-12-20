import LanternProofs.RISCV64.StorePrune.CopyLoop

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


theorem runShift {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (le : j ≤ i) (start : Paired e m a f i j s) :
    ∃ t, Fixed e m a f i j t ∧ Piece e a s t (if i = j then [] else [quiet e 282, quiet e 286, quiet e 288] ++ copyLog e a i j (stride a.preset/8) 0) 439 ∧ Moved (bytes s) (bytes t) a i j := by
  obtain ⟨h,g9,g19,g18,g21,g31,g20,g22,g23,g7,g28,g12,g6⟩ := start
  by_cases same : i = j
  · rw [ite_eq_left same] at h
    simp only [ite_eq_left same]
    exact ⟨s,⟨h,
      g9,
      g19,
      g18,
      g21,
      g31,
      g20,
      g22,
      g23,
      g7,
      g28,
      g12⟩,(Piece.nil _ _ _).relax (by decide),by rw [same];exact Moved.same _ _ _⟩
  rw [ite_eq_right same] at h
  have size := wordsFit a
  have lt := Nat.lt_of_le_of_ne le (Ne.symm same)
  obtain ⟨s282,h282,l282,w282⟩ := op282 ha h
  have b282 : s282.cpu.mem = s.cpu.mem := w282.mem
  have count : s282.cpu.reg 29 = addr (stride a.preset/8) := by
    rw [w282.value,ha.preset];cases a.preset <;> rfl
  obtain ⟨s286,h286,l286,w286⟩ := op286 ha h282
  have g286v : s286.cpu.reg 30 = addr (row a i) := by
    rw [w286.value,((w282.other 6 (by decide)).trans (g6))]
  have b286 : s286.cpu.mem = s.cpu.mem := ((w286.mem).trans (b282))
  obtain ⟨s288,h288,l288,w288⟩ := op288 ha h286
  have g288v : s288.cpu.reg 16 = addr (row a j) := by
    rw [w288.value,((w286.other 7 (by decide)).trans (((w282.other 7 (by decide)).trans (g7))))]
  have b288 : s288.cpu.mem = s.cpu.mem := ((w288.mem).trans (b286))
  have first : Remaining e m a f i j 0 (stride a.preset/8) s288 := by
    unfold Remaining
    rw [ite_eq_right (Nat.ne_of_gt size.1)]
    exact ⟨h288,
      ((w288.other 9 (by decide)).trans (((w286.other 9 (by decide)).trans (((w282.other 9 (by decide)).trans (g9)))))),
      ((w288.other 19 (by decide)).trans (((w286.other 19 (by decide)).trans (((w282.other 19 (by decide)).trans (g19)))))),
      ((w288.other 18 (by decide)).trans (((w286.other 18 (by decide)).trans (((w282.other 18 (by decide)).trans (g18)))))),
      ((w288.other 21 (by decide)).trans (((w286.other 21 (by decide)).trans (((w282.other 21 (by decide)).trans (g21)))))),
      ((w288.other 31 (by decide)).trans (((w286.other 31 (by decide)).trans (((w282.other 31 (by decide)).trans (g31)))))),
      ((w288.other 20 (by decide)).trans (((w286.other 20 (by decide)).trans (((w282.other 20 (by decide)).trans (g20)))))),
      ((w288.other 22 (by decide)).trans (((w286.other 22 (by decide)).trans (((w282.other 22 (by decide)).trans (g22)))))),
      ((w288.other 23 (by decide)).trans (((w286.other 23 (by decide)).trans (((w282.other 23 (by decide)).trans (g23)))))),
      ((w288.other 7 (by decide)).trans (((w286.other 7 (by decide)).trans (((w282.other 7 (by decide)).trans (g7)))))),
      ((w288.other 28 (by decide)).trans (((w286.other 28 (by decide)).trans (((w282.other 28 (by decide)).trans (g28)))))),
      ((w288.other 12 (by decide)).trans (((w286.other 12 (by decide)).trans (((w282.other 12 (by decide)).trans (g12)))))),
      ((w288.other 30 (by decide)).trans (g286v)),
      g288v,
      ((w288.other 29 (by decide)).trans (((w286.other 29 (by decide)).trans (count))))⟩
  have init : Piece e a s s288 ([quiet e 282, quiet e 286, quiet e 288]) 3 := by
    constructor
    · exact (l282.join (l286.join l288))
    ·
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
    · simp only [List.cons_append,List.nil_append,List.append_nil,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [b288]
  have pref : Lantern.Reference.StorePrune.Prefix (bytes s) (bytes s288) a i j (8 * 0) := by
    unfold bytes;rw [b288];exact Lantern.Reference.StorePrune.Prefix.empty _ _ _ _
  obtain ⟨t,ht,l,done⟩ := runCopy ha he ok hi lt (Nat.zero_add _) first pref
  refine ⟨t,ht,?_,done⟩
  simp only [ite_eq_right same]
  exact (init.join l).relax (by omega)

end Lantern.Proofs.RISCV64.StorePrune
