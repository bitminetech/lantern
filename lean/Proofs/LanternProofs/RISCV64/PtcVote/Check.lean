import LanternProofs.RISCV64.PtcVote.FetchMember

noncomputable section
namespace Lantern.Proofs.RISCV64.PtcVote

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PtcVote
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}


open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open Lantern.Reference.ProduceCopyBits (octetIndex bitIndex)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args}

set_option maxHeartbeats 1200000

theorem compareVote
    (h : Row e m a i (count m a i) (off a.preset 30) u s)
    (val : s.reg 7 = addr (member m a i)) :
    ∃ v t, Row e m a i (count m a i) (if member m a i ≠ key m a then off a.preset 130 else off a.preset 34) v t ∧
      Fragment e u s v t (quiet e (off a.preset 30)) := by
  have H := h.atPC
  let dest := if member m a i ≠ key m a then off a.preset 130 else off a.preset 34
  have cpu : cpuStep s i30 = {s with pc := pcAt e dest} := by
    change (if decide (s.reg 7 ≠ s.reg 12) then {s with pc := s.pc + 100} else cpuAdvance s 4) = _
    have ne : s.reg 7 ≠ s.reg 12 ↔ member m a i ≠ key m a := by
      apply not_congr
      rw [val,h.validator,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show member m a i < 2^64 from GetBalanceAfterWithdrawals.u64At_lt _ _),
        Nat.mod_eq_of_lt (show key m a < 2^64 from GetBalanceAfterWithdrawals.u64At_lt _ _)]
    unfold dest
    simp only [decide_eq_true_eq,ne]
    split
    · rw [H.pc,pcAt,BitVec.add_assoc];cases a.preset <;> rfl
    · change {s with pc := (cpuAdvance s 4).pc} = _
      rw [advanceAt (s := s) H.pc];rfl
  obtain ⟨v,f30,rdy⟩ := branch H (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    i30 (by cases a.preset <;> decide) (decode30 _ _ H.board)
    (retire30 _ _ H.agree H.board (H.even (by cases a.preset <;> decide)
      (by cases a.preset <;> decide))) rfl dest cpu rfl
  have row := moved h.toValues rdy h.done rfl rfl
  exact ⟨_,_,row,f30⟩

theorem check (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    (h : Row e m a i (count m a i) (off a.preset 30) u s)
    (val : s.reg 7 = addr (member m a i)) :
    ∃ w t, Values m a i (count m a (i+1)) t ∧ Ready e a.preset (off a.preset 130) w t ∧
      Progress m a t.mem (i+1) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (quiet e (off a.preset 30) :: (matchLog e m a i ++ l)) := by
  obtain ⟨v,t,row,f30⟩ := compareVote h val
  by_cases same : member m a i = key m a
  · rw [ite_eq_right (show ¬member m a i ≠ key m a from fun ne => ne same)] at row
    obtain ⟨w,b,z,y,p,c⟩ := hit he ha hi row same
    exact ⟨w,b,z,y,p,fun _ tail => f30.pre (c _ tail)⟩
  · rw [ite_eq_left same] at row
    rw [matchLog,ite_eq_right same,countStep _ _ hi,ite_eq_right same,Nat.add_zero]
    exact ⟨_,_,row.toValues,row.atPC,row.done.skip (.inl same),fun _ tail => f30.pre tail⟩

end Lantern.Proofs.RISCV64.PtcVote
