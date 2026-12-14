import LanternProofs.RISCV64.lantern_node_size.Complete

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize Lantern.Proofs.NodeSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 24000
set_option maxHeartbeats 2100000
set_option linter.unusedSimpArgs false

theorem chooseLength {condition : Prop} [Decidable condition]
    {yes no : List Event} {next : RunPlan} {length : Nat}
    (failLen : no.length ≤ yes.length) (bound : next.path.length ≤ length) :
    (choose condition yes no next).path.length ≤ yes.length + length := by
  unfold choose
  split
  · change (yes ++ next.path).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add_left bound _
  · exact Nat.le_trans failLen (Nat.le_add_right _ _)

theorem guardLength {condition : Prop} [Decidable condition]
    {path : List Event} {next : RunPlan} {length : Nat} (bound : next.path.length ≤ length) :
    (guard condition path next).path.length ≤ path.length + length :=
  chooseLength (Nat.le_refl _) bound

theorem planLength (e : Env) (a : Args) (room : Room) : (plan e a room).path.length ≤ 149 := by
  simp only [plan, widthPlan, variablePlan, addPlan, countPlan, afterCounts, afterLists,
    productPlan, bytesPlan, rootsPlan, fixedPlan]
  refine guardLength (length := 146) ?_
  refine chooseLength (length := 140) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 137) ?_
  refine chooseLength (length := 131) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine chooseLength (length := 128) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 124) ?_
  refine chooseLength (length := 120) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 116) ?_
  refine chooseLength (length := 112) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 108) ?_
  refine chooseLength (length := 104) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 100) ?_
  refine chooseLength (length := 96) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 92) ?_
  refine chooseLength (length := 88) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 84) ?_
  refine chooseLength (length := 80) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 76) ?_
  refine chooseLength (length := 72) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 68) ?_
  refine chooseLength (length := 64) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 60) ?_
  refine chooseLength (length := 56) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 52) ?_
  refine chooseLength (length := 48) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 44) ?_
  refine chooseLength (length := 40) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 37) ?_
  refine chooseLength (length := 33) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 30) ?_
  refine chooseLength (length := 26) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 24) ?_
  refine guardLength (length := 21) ?_
  refine chooseLength (length := 18) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine chooseLength (length := 15) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 11) ?_
  refine chooseLength (length := 7) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine chooseLength (length := 4) (by simp [events, widthPath, variablePath, productSum, sumPath, bytesMiddle]) ?_
  refine guardLength (length := 0) ?_
  exact Nat.le_refl 0

def fullPath (e : Env) (a : Args) (p : RunPlan) : List Event := p.path ++ exitPath e a p.value

theorem fullLength (e : Env) (a : Args) (room : Room) : (fullPath e a (plan e a room)).length ≤ instructions.length := by
  have h := planLength e a room
  have exitSmall : (exitPath e a (plan e a room).value).length ≤ 3 := by
    cases (plan e a room).value
    · exact (by decide : 2 ≤ 3)
    · exact Nat.le_refl 3
  rw [fullPath, List.length_append, show instructions.length = 154 by decide]
  omega

def PathEvents (e : Env) (a : Args) (xs : List Event) : Prop :=
  ∀ ev ∈ xs, ∃ off : Nat, ev = atOffset e a off

private theorem pathNil (e : Env) (a : Args) : PathEvents e a [] := by simp [PathEvents]

private theorem pathSingleton (e : Env) (a : Args) (off : Nat) :
    PathEvents e a [atOffset e a off] := by
  intro ev h
  exact ⟨off, List.mem_singleton.mp h⟩

private theorem pathAppend {e : Env} {a : Args} {p q : List Event}
    (hp : PathEvents e a p) (hq : PathEvents e a q) : PathEvents e a (p ++ q) := by
  intro ev h
  rcases List.mem_append.mp h with left | right
  · exact hp ev left
  · exact hq ev right

private theorem pathCons {e : Env} {a : Args} {p : List Event} {off : Nat}
    (hp : PathEvents e a p) : PathEvents e a (atOffset e a off :: p) :=
  pathAppend (pathSingleton e a off) hp

private theorem pathMap (e : Env) (a : Args) (path : List Nat) : PathEvents e a (events e a path) := by
  intro ev hm
  obtain ⟨off, _, same⟩ := List.mem_map.mp hm
  exact ⟨off, same.symm⟩

private theorem pathChoose {e : Env} {a : Args} {p : Prop} [Decidable p]
    {yes no : List Event} {next : RunPlan} (hyes : PathEvents e a yes) (hno : PathEvents e a no)
    (hnext : PathEvents e a next.path) : PathEvents e a (choose p yes no next).path := by
  unfold choose
  split
  · exact pathAppend hyes hnext
  · exact hno

private theorem pathGuard {e : Env} {a : Args} {p : Prop} [Decidable p]
    {offsets : List Event} {next : RunPlan} (h : PathEvents e a offsets) (hnext : PathEvents e a next.path) :
    PathEvents e a (guard p offsets next).path :=
  pathChoose h h hnext

theorem planEvents (e : Env) (a : Args) (room : Room) : PathEvents e a (plan e a room).path := by
  simp only [plan, widthPlan, variablePlan, addPlan, countPlan, afterCounts, afterLists,
    productPlan, bytesPlan, rootsPlan, fixedPlan, productPath, productGuard, productSum, sumPath]
  repeat' first
    | apply pathGuard
    | apply pathChoose
    | apply pathMap
    | apply pathAppend
    | apply pathSingleton
    | apply pathCons
    | apply pathNil

theorem fullEvents (e : Env) (a : Args) (room : Room) : PathEvents e a (fullPath e a (plan e a room)) := by
  apply pathAppend (planEvents e a room)
  cases (plan e a room).value <;> apply pathMap

private theorem staticAddresses (e : Env) (a : Args) (off : Nat) (d : DataAccess)
    (h : d ∈ (atOffset e a off).accesses) :
    d = ⟨true, addr a.size, 8⟩ ∨ ∃ k, k + 8 ≤ roomBytes ∧ d = ⟨false, addr (a.room + k), 8⟩ := by
  unfold atOffset at h
  dsimp only at h
  split at h
  all_goals first
    | exact (List.not_mem_nil h).elim
    | exact Or.inl (List.mem_singleton.mp h)
    | exact Or.inr ⟨_, by decide, List.mem_singleton.mp h⟩

theorem allowedAccess (e : Env) (m : Memory) (a : Args)
    (he : entry m a) (write : Bool) (es : List Event) (hs : PathEvents e a es) (p : Lantern.Reference.Address)
    (h : p ∈ dataBytes e write es) :
    if write then writable m a p else readable m a p := by
  obtain ⟨ac, has, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hev, hw⟩ := List.mem_filter.mp has
  obtain ⟨ev, hes, hac⟩ := List.mem_flatMap.mp hev
  obtain ⟨off, rfl⟩ := hs ev hes
  rcases staticAddresses e a off ac hac with rfl | ⟨k, hk, rfl⟩
  · have w : write = true := by simpa using hw.symm
    subst write
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact wordIn he.2.2.2.1 (List.mem_range.mp hj)
  · have w : write = false := by simpa using hw.symm
    subst write
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have h8 : j < 8 := List.mem_range.mp hj
    change readable m a (addr (a.room + k) + BitVec.ofNat 64 j)
    rw [← BitVec.ofNat_add, Nat.add_assoc]
    exact inRoom he.2.1 (by omega)

theorem callsNil (e : Env) (a : Args) (es : List Event) (hs : PathEvents e a es) : calls e es = [] := by
  induction es with
  | nil => rfl
  | cons ev rest ih =>
    obtain ⟨off, rfl⟩ := hs ev (List.mem_cons_self ..)
    exact ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))

theorem stackZero (e : Env) (a : Args) (es : List Event) (hs : PathEvents e a es) : stackUse e es = 0 := by
  have allSp : ∀ ev ∈ es, ev.sp = e.cpu.reg 2 := by
    intro ev hm
    obtain ⟨off, rfl⟩ := hs ev hm
    rfl
  have fold (l : List Event) (h : ∀ ev ∈ l, ev.sp = e.cpu.reg 2) :
      (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
    induction l with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.map_cons, List.foldl_cons, h ev (List.mem_cons_self ..), BitVec.sub_self]
      change (rest.map _).foldl max 0 = _
      exact ih (fun ev hm => h ev (List.mem_cons_of_mem _ hm))
  exact fold _ allSp

end Lantern.Proofs.RISCV64.lantern_node_size
