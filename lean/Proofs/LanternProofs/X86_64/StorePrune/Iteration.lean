import LanternProofs.X86_64.StorePrune.WordOps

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


def Remaining (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (f i j k n : Nat) (s : Cpu) :=
  Cursor e m a f i j k n s

theorem runWord {f : Nat} {b : Lantern.Reference.Memory}
    (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (lt : j < i) (size : k+(n+1) = stride a.preset/8)
    (start : Cursor e m a f i j k (n+1) s) (inv : Lantern.Reference.StorePrune.Prefix b (bytes s) a i j (8 * k)) :
    ∃ t, Remaining e m a f i j (k+1) n t ∧ Piece e a s t ([entry e 304 i304]) ([rd (row a i+8 * k) 8, wr (row a j+8 * k) 8]) 6 ∧
      Lantern.Reference.StorePrune.Prefix b (bytes t) a i j (8 * (k+1)) := by
  have sz := wordsFit a
  have lim : 8 * k + 8 ≤ stride a.preset := by omega
  have al : 8 * k % 8 = 0 := by omega
  have rp := nodeRead he hi lim al
  have wp := nodeWrite he ok (Nat.lt_trans lt hi) lim al
  have pos : addr (n+1) ≠ 0 := by
    exact fun bad => Nat.succ_ne_zero n ((addrEq (x:=n+1) (p:=0) (by omega) (by decide)).mp bad)
  obtain ⟨h,grbx,gr12,grbp,gr14,gr13,gr15,gr8,gr9,grdx,gr10,grsi,grdi,grcx⟩ := start
  obtain ⟨u,hu,w,x,y,z,g,wrote⟩ := op304 ha h rp wp grsi grdi (by rw [grcx];exact pos)
  refine ⟨u,?_,?_,?_⟩
  · exact ⟨hu,
    ((g .rbx (by decide) (by decide) (by decide)).trans (grbx)),
    ((g .r12 (by decide) (by decide) (by decide)).trans (gr12)),
    ((g .rbp (by decide) (by decide) (by decide)).trans (grbp)),
    ((g .r14 (by decide) (by decide) (by decide)).trans (gr14)),
    ((g .r13 (by decide) (by decide) (by decide)).trans (gr13)),
    ((g .r15 (by decide) (by decide) (by decide)).trans (gr15)),
    ((g .r8 (by decide) (by decide) (by decide)).trans (gr8)),
    ((g .r9 (by decide) (by decide) (by decide)).trans (gr9)),
    ((g .rdx (by decide) (by decide) (by decide)).trans (grdx)),
    ((g .r10 (by decide) (by decide) (by decide)).trans (gr10)),
    by rw [x,grsi,wordNext],
    by rw [y,grdi,wordNext],
    by rw [z,grcx,prevIndex]⟩
  · constructor
    · exact w
    ·
      simp only [All,List.forall_mem_cons,List.forall_mem_nil,and_true]
      repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | with_reducible exact readAllowed rp
        | with_reducible exact writeAllowed wp
    · simp only [List.length_cons,List.length_nil];decide
    · exact keepBytes wp wrote
  · rw [show 8 * (k+1) = 8 * k + 8 by omega]
    exact Lantern.Reference.StorePrune.Prefix.append he hi lt al lim inv wrote

end Lantern.Proofs.X86_64.StorePrune
