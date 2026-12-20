import LanternProofs.X86_64.StorePrune.CopyLoop

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Cpu} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem runShift {f : Nat} (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (le : j ≤ i) (start : Paired e m a f i j s) :
    ∃ t, Fixed e m a f i j t ∧ Piece e a s t (if i = j then [] else [entry e 299 (i299 e.pr)] ++ copyLog e a i j (stride a.preset/8) 0) (if i = j then [] else [] ++ copyData a i j (stride a.preset/8) 0) 439 ∧ Moved (bytes s) (bytes t) a i j := by
  obtain ⟨h,grbx,gr12,grbp,gr14,gr13,gr15,gr8,gr9,grdx,gr10,grsi,grdi⟩ := start
  by_cases same : i = j
  · rw [ite_eq_left same] at h
    simp only [ite_eq_left same]
    exact ⟨s,⟨h,
      grbx,
      gr12,
      grbp,
      gr14,
      gr13,
      gr15,
      gr8,
      gr9,
      grdx,
      gr10⟩,(Piece.nil _ _ _).relax (by decide),by rw [same];exact Moved.same _ _ _⟩
  rw [ite_eq_right same] at h
  have size := wordsFit a
  have lt := Nat.lt_of_le_of_ne le (Ne.symm same)
  obtain ⟨s299,h299,l299,v299,w299,m299⟩ := op299 ha h
  have b299 : s299.mem = s.mem := m299
  have count : s299.regs.get .rcx = addr (stride a.preset/8) := by
    rw [v299,ha.preset];cases a.preset <;> rfl
  have first : Remaining e m a f i j 0 (stride a.preset/8) s299 := by
    unfold Remaining
    exact ⟨h299,
      ((w299 .rbx (by decide)).trans (grbx)),
      ((w299 .r12 (by decide)).trans (gr12)),
      ((w299 .rbp (by decide)).trans (grbp)),
      ((w299 .r14 (by decide)).trans (gr14)),
      ((w299 .r13 (by decide)).trans (gr13)),
      ((w299 .r15 (by decide)).trans (gr15)),
      ((w299 .r8 (by decide)).trans (gr8)),
      ((w299 .r9 (by decide)).trans (gr9)),
      ((w299 .rdx (by decide)).trans (grdx)),
      ((w299 .r10 (by decide)).trans (gr10)),
      ((w299 .rsi (by decide)).trans (grsi)),
      ((w299 .rdi (by decide)).trans (grdi)),
      count⟩
  have init : Piece e a s s299 ([entry e 299 (i299 e.pr)]) ([]) 3 := by
    constructor
    · exact l299
    ·
      exact fun _ h => False.elim (List.not_mem_nil h)
    · simp only [List.cons_append,List.nil_append,List.append_nil,List.length_cons,List.length_nil];decide
    · intro x _;unfold bytes;rw [b299]
  have pref : Lantern.Reference.StorePrune.Prefix (bytes s) (bytes s299) a i j (8 * 0) := by
    unfold bytes;rw [b299];exact Lantern.Reference.StorePrune.Prefix.empty _ _ _ _
  obtain ⟨t,ht,l,done⟩ := runCopy ha he ok hi lt (Nat.zero_add _) first pref
  refine ⟨t,ht,?_,done⟩
  simp only [ite_eq_right same]
  exact (init.join l).relax (by omega)

end Lantern.Proofs.X86_64.StorePrune
