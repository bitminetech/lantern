import LanternProofs.ARM64.lantern_node_size.Complete

namespace Lantern.Proofs.ARM64.lantern_node_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize Lantern.Proofs.NodeSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem chooseLength {condition : Prop} [Decidable condition]
    {yes no : List Nat} {next : RunPlan} {length : Nat}
    (failLen : no.length ≤ yes.length) (bound : next.path.length ≤ length) :
    (choose condition yes no next).path.length ≤ yes.length + length := by
  unfold choose
  split
  · change (yes ++ next.path).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add_left bound _
  · exact Nat.le_trans failLen (Nat.le_add_right _ _)

theorem guardLength {condition : Prop} [Decidable condition]
    {offsets : List Nat} {next : RunPlan} {length : Nat} (bound : next.path.length ≤ length) :
    (guard condition offsets next).path.length ≤ offsets.length + length :=
  chooseLength (Nat.le_refl _) bound

theorem planLength (room : Room) : (plan room).path.length ≤ 131 := by
  simp only [plan, widthPlan, variablePlan, sumPlan, countPlan, afterCounts, afterLists,
    productPlan, bytesPlan, rootsPlan, tailPlan]
  refine guardLength (length := 128) ?_
  refine chooseLength (length := 122) (by decide) ?_
  refine guardLength (length := 119) ?_
  refine chooseLength (length := 113) (by decide) ?_
  refine guardLength (length := 111) ?_
  refine guardLength (length := 107) ?_
  refine guardLength (length := 104) ?_
  refine guardLength (length := 100) ?_
  refine guardLength (length := 97) ?_
  refine guardLength (length := 93) ?_
  refine guardLength (length := 90) ?_
  refine guardLength (length := 86) ?_
  refine guardLength (length := 83) ?_
  refine guardLength (length := 79) ?_
  refine guardLength (length := 76) ?_
  refine guardLength (length := 72) ?_
  refine guardLength (length := 69) ?_
  refine guardLength (length := 65) ?_
  refine guardLength (length := 62) ?_
  refine guardLength (length := 58) ?_
  refine guardLength (length := 55) ?_
  refine guardLength (length := 51) ?_
  refine guardLength (length := 48) ?_
  refine guardLength (length := 44) ?_
  refine guardLength (length := 41) ?_
  refine guardLength (length := 37) ?_
  refine guardLength (length := 34) ?_
  refine guardLength (length := 31) ?_
  refine guardLength (length := 28) ?_
  refine guardLength (length := 25) ?_
  refine guardLength (length := 22) ?_
  refine guardLength (length := 20) ?_
  refine guardLength (length := 17) ?_
  refine chooseLength (length := 14) (by decide) ?_
  refine guardLength (length := 12) ?_
  refine guardLength (length := 8) ?_
  refine guardLength (length := 5) ?_
  refine guardLength (length := 3) ?_
  refine guardLength (length := 0) ?_
  exact Nat.le_refl 0

def fullPath (p : RunPlan) : List Nat := p.path ++ exitPath p.value

theorem fullLength (room : Room) : (fullPath (plan room)).length ≤ 136 := by
  have h := planLength room
  have exitSmall : (exitPath (plan room).value).length ≤ 3 := by
    cases (plan room).value
    · exact (by decide : 2 ≤ 3)
    · exact Nat.le_refl 3
  rw [fullPath, List.length_append]
  omega

private def relocated (a : Args) (d : DataAccess) : DataAccess :=
  ⟨d.write, (if d.write then addr a.size else addr a.room) + d.address, d.bytes⟩

private def atZero : Args := ⟨.minimal, 0, 0⟩

private theorem relocate (a : Args) (i : Instr) :
    accessesAt a i = (accessesAt atZero i).map (relocated a) := by
  unfold accessesAt
  split <;> simp [relocated, atZero]

private def validOffset (d : DataAccess) : Bool :=
  decide (d.bytes = 8 ∧ if d.write then d.address = 0 else d.address.toNat + 8 ≤ roomBytes)

private theorem allOffsets :
    ∀ i : Fin 136, ((accessesAt atZero instrs[i.val]!).all validOffset) = true := by decide

private theorem staticAddresses (e : Env) (a : Args) (off : Nat) (d : DataAccess)
    (h : d ∈ (atOffset e a off).accesses) :
    d = ⟨true, addr a.size, 8⟩ ∨ ∃ k, k + 8 ≤ roomBytes ∧ d = ⟨false, addr (a.room + k), 8⟩ := by
  change d ∈ accessesAt a instrs[off / 4]! at h
  have ha : instrs.size = 136 := by decide
  by_cases valid : off / 4 < instrs.size
  · rw [relocate] at h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    have hv := List.all_eq_true.mp (allOffsets ⟨off / 4, ha ▸ valid⟩) r hr
    unfold validOffset at hv
    obtain ⟨h8, haddr⟩ := of_decide_eq_true hv
    cases write : r.write
    · have hfit : r.address.toNat + 8 ≤ roomBytes := by simpa only [write, Bool.false_eq_true, ite_false] using haddr
      refine Or.inr ⟨r.address.toNat, hfit, ?_⟩
      have hword : addr r.address.toNat = r.address := by simp [addr]
      simp only [relocated, h8, write, Bool.false_eq_true, ite_false]
      rw [← addrAdd, hword]
    · have hz : r.address = 0 := by simpa only [write, ite_true] using haddr
      apply Or.inl
      have hz' : r.address = (0#64 : BitVec 64) := hz
      simp only [relocated, write, hz', h8, ite_true, BitVec.add_zero]
  · rw [getElem!_neg instrs (off / 4) valid] at h
    exact (List.not_mem_nil h).elim

theorem allowedAccess (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (write : Bool) (path : List Nat) (p : Lantern.Reference.Address)
    (h : p ∈ dataBytes e write (events e a path)) :
    if write then writable m a p else readable m a p := by
  obtain ⟨ac, has, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hev, hw⟩ := List.mem_filter.mp has
  obtain ⟨ev, hes, hac⟩ := List.mem_flatMap.mp hev
  obtain ⟨off, _, rfl⟩ := List.mem_map.mp hes
  rcases staticAddresses e a off ac hac with rfl | ⟨k, hk, rfl⟩
  · have w : write = true := by simpa using hw.symm
    subst write
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    change Within a.size 8 (addr a.size + BitVec.ofNat 64 j)
    simpa only [Nat.add_zero] using (addr_within_sub (off := 0) he.2.2.2.1
      (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj))
  · have w : write = false := by simpa using hw.symm
    subst write
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have h8 : j < 8 := List.mem_range.mp hj
    change readable m a (addr (a.room + k) + BitVec.ofNat 64 j)
    rw [← BitVec.ofNat_add, Nat.add_assoc]
    exact inRoom he.2.1 (by omega)

theorem callsNil (e : Env) (a : Args) (path : List Nat) : calls e (events e a path) = [] := by
  induction path with
  | nil => rfl
  | cons n path ih => exact ih

theorem stackZero (e : Env) (a : Args) (path : List Nat) : stackUse e (events e a path) = 0 := by
  apply stackUse_eq_zero_of_sp
  intro ev hm
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
  rfl

end Lantern.Proofs.ARM64.lantern_node_size
