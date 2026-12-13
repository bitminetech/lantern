import LanternProofs.DbSize.Arithmetic
import LanternReference.NodeSize

/-! Ordered unsigned checks in the leaf, independently related to the portable
layout sum and to the pinned EthLib-backed reference. -/

namespace Lantern.Proofs.NodeSize

open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize

set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

/-- Each stage adds one extent. Assembly may visit them in a different order
from the stored layout because every extent is nonnegative. -/
inductive Stage where
  | variablePart (width count : Field) (header : Nat)
  | product (count : Field) (stride : Nat)
  | bytes (width : Field)
  | roots
  | fixed (width : Nat)
  deriving DecidableEq, Repr

def stages : List Stage :=
  [.variablePart .requestBytes .streams streamFixed,
   .variablePart .responseBytes .responses responseFixed,
   .product .blocks 248, .product .checkpoints 48, .product .powBlocks 96,
   .product .peers 240, .product .messages 96, .product .blobs 72,
   .product .apiStreams 720, .product .pool 96, .product .proposers 136,
   .product .eth1Blocks 88, .product .eth1Deposits (200 + 32 + 48),
   .bytes .p2pOut, .bytes .engineBytes, .roots, .product .dbSlots DbSize.slotStride,
   .fixed DbSize.fixedBytes, .fixed fixedBytes]

abbrev n (r : Room) (f : Field) : Nat := (r f).toNat

def Stage.exact (r : Room) : Stage → Nat
  | .variablePart width count header => n r count * roundUp8 (header + n r width)
  | .product count stride => n r count * stride
  | .bytes width => listBytes (n r width)
  | .roots => n r .dbRoots * DbSize.rootStride
  | .fixed width => width

def Stage.valid (r : Room) : Stage → Bool
  | .variablePart width _ _ => decide (n r width < rawBytesLimit)
  | .roots => decide (n r .dbRoots).isPowerOfTwo
  | _ => true

/-- Booleans consumed by the machine's direct branches, in program order.
`true` means the corresponding guard passes. -/
def Stage.checks (r : Room) (total : Nat) (add : Bool) (s : Stage) : List Bool :=
  let amount := s.exact r
  let sum := if add then [decide (total + amount < 2 ^ 64)] else []
  match s with
  | .variablePart _ _ _ => [s.valid r, decide (amount < 2 ^ 64)] ++ sum
  | .product _ _ => [decide (amount < 2 ^ 64)] ++ sum
  | .bytes width => [decide (n r width + listFixed + 7 < 2 ^ 64)] ++ sum
  | .roots => [decide (n r .dbRoots ≠ 0), s.valid r, decide (amount < 2 ^ 64)] ++ sum
  | .fixed _ => sum

theorem rounded_fits (n : Nat) : roundUp8 n < 2 ^ 64 ↔ n + 7 < 2 ^ 64 := by
  unfold roundUp8
  omega

theorem checks_pass (r : Room) (total : Nat) (s : Stage) :
    (s.checks r total true).all id = true ↔
      s.valid r = true ∧ total + s.exact r < 2 ^ 64 := by
  cases s with
  | variablePart width count header =>
    simp [Stage.checks]
    omega
  | product count stride =>
    simp [Stage.checks, Stage.valid]
    omega
  | bytes width =>
    simp [Stage.checks, Stage.exact, Stage.valid, decide_eq_true_eq]
    constructor
    · intro h
      exact of_decide_eq_true h.2
    · intro h
      refine ⟨?_, decide_eq_true h⟩
      have hl : listBytes (n r width) < 2 ^ 64 := by omega
      have := (rounded_fits (listFixed + n r width)).mp hl
      omega
  | roots =>
    simp [Stage.checks, Stage.valid]
    constructor
    · exact fun h => ⟨h.2.1, h.2.2.2⟩
    · intro h
      exact ⟨Nat.ne_of_gt (Nat.pos_of_isPowerOfTwo h.1), h.1, by omega, h.2⟩
  | fixed width =>
    simp [Stage.checks, Stage.valid]

theorem first_pass (r : Room) :
    ((Stage.variablePart .requestBytes .streams streamFixed).checks r 0 false).all id = true ↔
      n r .requestBytes < rawBytesLimit ∧ n r .streams * streamStride r < 2 ^ 64 := by
  change (decide (n r .requestBytes < rawBytesLimit) &&
    (decide (n r .streams * streamStride r < 2 ^ 64) && true) = true) ↔ _
  simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]

theorem ordered_valid (r : Room) :
    (stages.all (Stage.valid r) = true) ↔ validFields r := by
  simp only [stages, Stage.valid, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq, validFields]

theorem ordered_size (r : Room) :
    ((stages.map (Stage.exact r)).sum) = exactSize r := by
  simp only [stages, Stage.exact, n, exactSize, layout, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PartSize.exact, streamStride, responseStride, DbSize.exactSize,
    DbSize.slotStride, DbSize.rootStride, DbSize.fixedBytes]
  omega

theorem amount_bound {l : List Stage} {r : Room} {x : Stage}
    (hx : x ∈ l) : x.exact r ≤ (l.map (Stage.exact r)).sum := by
  induction l with
  | nil => contradiction
  | cons a rest ih =>
    simp only [List.mem_cons] at hx
    simp only [List.map_cons, List.sum_cons]
    rcases hx with rfl | hh
    · omega
    · have := ih hh
      omega

theorem widthCheck {value k : Nat} (h : value < 2 ^ 64) :
    addr value >>> k = 0#64 ↔ value < 2 ^ k := by
  rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, addr_exact h]
  change value / 2 ^ k = 0 ↔ value < 2 ^ k
  rw [Nat.div_eq_zero_iff]
  simp [Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2) (n := k))]

theorem multiplyFits {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    x * y < 2 ^ 128 := by
  have h := Nat.mul_lt_mul_of_lt_of_le hx (Nat.le_of_lt hy) (by decide : 0 < 2 ^ 64)
  exact h

theorem highProduct {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (((addr x).zeroExtend 128 * (addr y).zeroExtend 128) >>> 64).truncate 64 = 0#64 ↔
      x * y < 2 ^ 64 := by
  have hxy := multiplyFits hx hy
  simp only [BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128),
    addr_exact hx, addr_exact hy, Nat.mod_eq_of_lt hxy]
  change x * y / 2 ^ 64 % 2 ^ 64 = 0 ↔ x * y < 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega : x * y / 2 ^ 64 < 2 ^ 64)]
  omega

theorem alignMask (n : Nat) (hn : n + 7 < 2 ^ 64) :
    addr (n + 7) &&& -8#64 = addr (roundUp8 n) := by
  have hbits (x : BitVec 64) : x &&& (-8#64) = (x >>> 3) <<< 3 :=
    (BitVec.shiftLeft_ushiftRight (n := 3) (x := x)).symm
  rw [hbits, BitVec.toNat_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    addr_exact hn, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  rfl


/-- Simulate the forward guard sequence independently of the instruction set. -/
def runStages (r : Room) (total : Nat) : List Stage → Option Nat
  | [] => some total
  | stage :: rest =>
      if (stage.checks r total true).all id then runStages r (total + stage.exact r) rest
      else none

theorem runStages_eq (r : Room) (total : Nat) (ht : total < 2 ^ 64) (xs : List Stage) :
    runStages r total xs =
      if xs.all (Stage.valid r) = true ∧ total + (xs.map (Stage.exact r)).sum < 2 ^ 64
      then some (total + (xs.map (Stage.exact r)).sum) else none := by
  induction xs generalizing total with
  | nil => simp [runStages, ht]
  | cons x rest ih =>
    simp only [runStages, List.all_cons, Bool.and_eq_true, List.map_cons, List.sum_cons]
    by_cases hp : (x.checks r total true).all id = true
    · obtain ⟨hv, hb⟩ := (checks_pass r total x).1 hp
      rw [ite_eq_left hp, ih _ hb]
      simp [hv, Nat.add_assoc]
    · rw [ite_eq_right hp]
      have hbad : ¬((x.valid r = true ∧ rest.all (Stage.valid r) = true) ∧
          total + (x.exact r + (rest.map (Stage.exact r)).sum) < 2 ^ 64) := by
        rintro ⟨⟨hv, hr⟩, hb⟩
        exact hp ((checks_pass r total x).2 ⟨hv, by omega⟩)
      exact (ite_eq_right hbad).symm

/-- The first product initializes the accumulator. It needs no addition guard. -/
def machineSize (r : Room) : Option Nat :=
  let first := Stage.variablePart .requestBytes .streams streamFixed
  if (first.checks r 0 false).all id then runStages r (first.exact r) (stages.drop 1)
  else none

theorem machineSize_eq (r : Room) :
    machineSize r = if accepts r then some (exactSize r) else none := by
  let first := Stage.variablePart .requestBytes .streams streamFixed
  let rest := stages.drop 1
  have hrest : first :: rest = stages := rfl
  have hsum : first.exact r + (rest.map (Stage.exact r)).sum = exactSize r := by
    rw [← ordered_size]
    conv => rhs; rw [← hrest]
    rfl
  have hvalid : first.valid r = true ∧ rest.all (Stage.valid r) = true ↔ validFields r := by
    rw [← Bool.and_eq_true]
    change (first :: rest).all (Stage.valid r) = true ↔ _
    rw [hrest]
    exact ordered_valid r
  have hfirst : ((first.checks r 0 false).all id = true) ↔
      first.valid r = true ∧ first.exact r < 2^64 := by
    simpa [first, Stage.valid, Stage.exact, streamStride] using first_pass r
  have hk (h : first.valid r = true) :
      rest.all (Stage.valid r) = true ∧ exactSize r < 2 ^ 64 ↔ accepts r := by
    unfold accepts
    rw [← hvalid, h]
    simp
  unfold machineSize
  change (if (first.checks r 0 false).all id = true then runStages r (first.exact r) rest else none) = _
  by_cases hp : (first.checks r 0 false).all id = true
  · obtain ⟨hv,hb⟩ := hfirst.mp hp
    rw [ite_eq_left hp, runStages_eq r _ hb, hsum]
    by_cases hs : accepts r
    · rw [ite_eq_left hs, ite_eq_left ((hk hv).mpr hs)]
    · rw [ite_eq_right hs, ite_eq_right (fun k => hs ((hk hv).mp k))]
  · rw [ite_eq_right hp]
    have hreject : ¬accepts r := by
      rintro ⟨hv,hb⟩
      obtain ⟨hf,_⟩ := hvalid.mpr hv
      exact hp (hfirst.mpr ⟨hf, by omega⟩)
    exact (ite_eq_right hreject).symm

end Lantern.Proofs.NodeSize
