import LanternReference.SaturatingSub
import LanternProofs.UpgradeSize.Access

namespace Lantern.Reference.UpgradeSize
open Lantern.Models Lantern.Contract
open StateCopySize (Row)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {z : Part} {rs : List Part} {ns : List Nat}

open SaturatingSub (u64At_lt)
abbrev cap := 2^64

theorem Part.Valid.countLt (v : z.Valid m a) : z.count < cap :=
  v.countEq ▸ u64At_lt m _
theorem Part.Valid.usedLt (v : z.Valid m a) (he : Entry m a) : z.used < cap := by
  have := v.covers
  have hh := u64At_lt m a.state
  rw [he.stateSize] at hh;unfold cap
  omega

def Part.allotted (p : Part) := max (p.used+p.request) p.row.minimum

theorem limitTest (v : z.Valid m a) :
    z.extra ≤ z.row.limit ↔ z.request < cap := by
  have h : z.extra < 2^64 := v.extraEq ▸ u64At_lt m _
  unfold Part.request StateCopySize.Row.limit
  rw [Nat.le_div_iff_mul_le (by omega)]
  by_cases hh : z.row.width = 0
  · simp [hh,cap];omega
  rw [show max 1 z.row.width = z.row.width by omega]
  unfold cap;omega

theorem sumOver (x y : Nat) (hx : x < cap) (hy : y < cap) :
    (addr x + addr y).toNat < y ↔ cap ≤ x+y := by
  rw [addrPlus,BitVec.toNat_ofNat]
  unfold cap at *
  by_cases h : x+y < 2^64
  · rw [Nat.mod_eq_of_lt h];omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega

theorem allottedLt (loaded : z.row.Loaded m h) (hs : z.used + z.request < cap) :
    z.allotted < cap := by
  have min : z.row.minimum < cap := loaded.minimum ▸ u64At_lt m _
  unfold Part.allotted;omega

theorem spaceEq (z : Part) : z.space = (z.allotted+7)/8*8 := rfl

theorem spaceAtLeast (z : Part) : z.allotted ≤ z.space := by rw [spaceEq];omega

theorem rounded (z : Part) (hl : z.allotted+7 < cap) :
    (addr (z.allotted+7) >>> 3) <<< 3 = addr z.space := by
  rw [rightShift _ _ hl,leftShift,spaceEq,Nat.mul_comm]

theorem lower (n : Nat) (rs : List Part) : n ≤ required n rs := by
  induction rs generalizing n with
  | nil => exact Nat.le_refl _
  | cons z rs ih =>
    rw [required]
    exact Nat.le_trans (Nat.le_add_right _ _) (ih _)

theorem failAt (z : Part) (pos : Nat) (rs : List Part)
    (bad : cap ≤ pos + z.space) : cap ≤ required pos (z::rs) :=
  Nat.le_trans bad (lower _ _)

theorem failProduct (bad : ¬z.extra ≤ z.row.limit) (v : z.Valid m a) :
    cap ≤ pos + z.space := by
  rw [limitTest v] at bad
  have := spaceAtLeast z
  unfold Part.allotted at this;omega

theorem failSum (bad : ¬z.used + z.request < cap) :
    cap ≤ pos + z.space := by
  have := spaceAtLeast z
  unfold Part.allotted at this;omega

theorem failRound (bad : ¬z.allotted+7 < cap) : cap ≤ pos + z.space := by
  rw [spaceEq];unfold cap at *;omega

theorem spaceLt (good : z.allotted+7 < cap) : z.space < cap := by rw [spaceEq];omega


theorem filterEq {g f : Nat → Bool} (xs : List Nat)
    (eq : ∀ i ∈ xs, f i = g i) : xs.filter f = xs.filter g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,List.filter_cons,eq x (by simp),ih (fun i hi => eq i (by simp [hi]))]

theorem ref_eq (he : Entry m a) : ref m a = a.need := by
  have v := he.source
  have val : validators a.preset ≠ 0 := by unfold validators;omega
  have lt (i : Nat) (h : i ∈ List.range' 0 a.count) : i < a.count := by
    have := List.mem_range'.mp h;omega
  unfold ref Args.need Args.rest
  split
  next elec =>
    have ne : a.other ≠ 0 := by simp [Args.other,elec]
    have w : a.stride = 128 := by simp [Args.stride,ne]
    have rate : a.threshold = 32000000000 := by
      simp only [Args.threshold,elec,↓reduceIte]
      cases a.preset <;> rfl
    rw [UpgradeDepositCount.ref_eq,show a.width = 192 by simp [Args.width,ne]]
    unfold UpgradeDepositCount.search
    refine congrArg (fun xs : List Nat => a.base + xs.length * 192) ?_
    apply filterEq
    intro i hi
    have h := lt i hi
    have ac := v.activation ne i h
    have cr := v.credential i h
    have ba := v.balance ne i h
    simp only [Args.item,w,Args.pay] at ac cr ba
    simp [UpgradeDepositCount.hit,UpgradeDepositCount.waiting,UpgradeDepositCount.activation,
      UpgradeDepositCount.atIndex,UpgradeDepositCount.compounding,UpgradeDepositCount.credential,
      UpgradeDepositCount.excess,UpgradeDepositCount.balance,UpgradeDepositCount.Args.stride,
      deposits,Args.queued,rate,ne,ac,cr,ba]
  next n =>
    have eq : a.other = 0 := by simp [Args.other,n]
    split
    next =>
      rw [UpgradeBuilderCount.ref_eq,show a.width = 96 by simp [Args.width,eq]]
      unfold UpgradeBuilderCount.search
      refine congrArg (fun xs : List Nat => a.base + xs.length * 96) ?_
      apply filterEq
      intro i hi
      have cr := v.credential i (lt i hi)
      simp only [Args.item,Args.stride,eq,↓reduceIte] at cr
      simp [UpgradeBuilderCount.hit,UpgradeBuilderCount.credential,UpgradeBuilderCount.atIndex,
        UpgradeBuilderCount.Args.stride,builders,Args.queued,eq,cr]
    next g =>
      rw [v.empty (by simp [Args.field,n,g])]
      simp

theorem restStep (a : Args) (i n pos : Nat) :
    pos + a.rest i (n+1) =
    (if a.queued i then pos+a.width else pos) + a.rest (i+1) n := by
  cases h : a.queued i <;> simp [Args.rest,List.range'_succ,h,Nat.add_mul,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end Lantern.Reference.UpgradeSize
