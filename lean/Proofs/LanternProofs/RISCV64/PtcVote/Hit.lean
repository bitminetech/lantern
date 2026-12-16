import LanternProofs.RISCV64.PtcVote.Edits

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

set_option maxHeartbeats 850000

def matchLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :=
  if member m a i = key m a then
    quiet e (off a.preset 34) :: quiet e (off a.preset 36) ::
      (if record m a = 0 then [] else edits e a i)
  else []


theorem moved (hv : Values m a i n s) (H : Ready e a.preset j v t)
    (h : Progress m a s.mem i) (reg : t.reg = s.reg) (mem : t.mem = s.mem) :
    Row e m a i n j v t := by
  refine ⟨?_,H,by rw [mem];exact h⟩
  constructor <;> rw [reg]
  · exact hv.node
  · exact hv.ptc
  · exact hv.validator
  · exact hv.payload
  · exact hv.data
  · exact hv.yes
  · exact hv.ix
  · exact hv.total
  · exact hv.out

theorem condition (h : Ready e a.preset (off a.preset 36) u s)
    (yes : s.reg 15 = addr (record m a)) :
    cpuStep s i36 = {s with pc := pcAt e (if record m a = 0 then off a.preset 130 else off a.preset 38)} := by
    change (if decide (s.reg 15 = 0) then {s with pc := s.pc + 94} else cpuAdvance s 2) = _
    have ez : s.reg 15 = 0 ↔ record m a = 0 := by
      rw [yes,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
        (show record m a < 2^64 from GetBalanceAfterWithdrawals.u64At_lt _ _)]
      rfl

    simp only [decide_eq_true_eq,ez]
    split
    · rw [h.pc,pcAt,BitVec.add_assoc];cases a.preset <;> rfl
    · change {s with pc := (cpuAdvance s 2).pc} = _
      rw [advanceAt (s := s) h.pc];rfl

theorem plusOne (x : Nat) : addr x + 1 = addr (x+1) := (BitVec.ofNat_add ..).symm

theorem decideHit (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    (same : member m a i = key m a)
    (row : Row e m a i n (if record m a = 0 then off a.preset 130 else off a.preset 38) u s) :
    ∃ w t, Values m a i n t ∧ Ready e a.preset (off a.preset 130) w t ∧
      Progress m a t.mem (i+1) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s ((if record m a = 0 then [] else edits e a i) ++ l) := by
  by_cases no : record m a = 0
  · rw [ite_eq_left no] at row ⊢
    exact ⟨u,s,row.toValues,row.atPC,row.done.skip (.inr no),fun _ tail => tail⟩
  · rw [ite_eq_right no] at row ⊢
    exact updateFields he ha hi row same no

theorem toBranch {s36 : CPU} {u36 : SailMachine}
    (h : Row e m a i n (off a.preset 36) u36 s36) :
    ∃ v t, Row e m a i n (if record m a = 0 then off a.preset 130 else off a.preset 38) v t ∧
      ∀ l, Runs e m a v t l → Runs e m a u36 s36 (quiet e (off a.preset 36) :: l) := by
  have H36 := h.atPC
  let dest := if record m a = 0 then off a.preset 130 else off a.preset 38
  have yes : s36.reg 15 = addr (record m a) := by exact h.yes
  have cpu := condition H36 yes
  obtain ⟨v,f36,H⟩ := shortBranch H36 (by cases a.preset <;> decide) (by cases a.preset <;> decide)
    i36 (by cases a.preset <;> decide) (decode36 _ _ H36.board)
    (retire36 _ _ H36.agree H36.board (H36.even (by cases a.preset <;> decide)
      (by cases a.preset <;> decide))) rfl dest cpu rfl
  exact ⟨_,_,moved h.toValues H h.done rfl rfl,fun _ tail => f36.pre tail⟩

theorem hitCore (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    {s34 : CPU} {u34 : SailMachine} (h : Row e m a i n (off a.preset 34) u34 s34)
    (same : member m a i = key m a) :
    ∃ w t, Values m a i (n+1) t ∧ Ready e a.preset (off a.preset 130) w t ∧
      Progress m a t.mem (i+1) ∧
      ∀ l, Runs e m a w t l → Runs e m a u34 s34 (matchLog e m a i ++ l) := by
  have H34 := h.atPC
  obtain ⟨u36,f34,H36⟩ := setShort (s := s34) H34 (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) (i34) (by cases a.preset <;> decide) (decode34 _ _ H34.board)
    (retire34 _ _ H34.agree H34.board) rfl 6 (addr (n+1)) (by decide) (by
      change cpuPut (cpuAdvance s34 2) 6 (s34.reg 6 + 1) = _
      rw [h.total,plusOne])
    (ev := quiet e (off a.preset 34)) (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
  let s36 := cpuPut (cpuAdvance s34 2) 6 (addr (n+1))

  have hv : Values m a i (n+1) s36 := by
    constructor <;> simp (config := {decide := true}) only [s36,h.node,h.ptc,h.validator,h.payload,h.data,h.yes,h.ix,h.total,h.out,putOther,putSelf]
  have h36 : Row e m a i (n+1) (off a.preset 36) u36 s36 := ⟨hv,H36,h.done⟩
  obtain ⟨v,t,row,f36⟩ := toBranch h36
  obtain ⟨w,b,z,y,p,c⟩ := decideHit he ha hi same row
  rw [matchLog,ite_eq_left same]
  exact ⟨w,b,z,y,p,fun _ tail => f34.pre (f36 _ (c _ tail))⟩

theorem hit (he : Entry m a) (ha : admitted e m a) (hi : i < size a)
    (h : Row e m a i (count m a i) (off a.preset 34) u s)
    (same : member m a i = key m a) :
    ∃ w t, Values m a i (count m a (i+1)) t ∧ Ready e a.preset (off a.preset 130) w t ∧
      Progress m a t.mem (i+1) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (matchLog e m a i ++ l) := by
  rw [countStep _ _ hi,ite_eq_left same]
  exact hitCore he ha hi h same

end Lantern.Proofs.RISCV64.PtcVote
