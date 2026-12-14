import LanternReference.NodeForkLimit

namespace Lantern.Reference.NodeForkLimit

def test : Kind → BitVec 64 → BitVec 64
  | .blocks, x => x
  | .blobs, x => x >>> 7

def times : Kind → BitVec 64 → BitVec 64
  | .blocks, x => x
  | .blobs, x => x <<< 7

theorem capped (k : Kind) (x y : BitVec 64) :
    (if y ≤ test k x then times k y else x).toNat = min x.toNat (scale k * y.toNat) := by
  cases k
  · simp only [test, times, scale, BitVec.le_def, Nat.one_mul]
    split <;> omega
  · simp only [test, times, scale, BitVec.le_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    split
    · rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
    · omega

theorem boundWord (k : Kind) (m : Memory) (a : Args) :
    (if addr (cutoff k) ≤ addr (u64At m (a.view + 8)) then addr (late k m a)
     else addr (early k m a)).toNat = selected k m a := by
  have word (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)
  have e : (addr (early k m a)).toNat = early k m a := by cases k; rfl; exact word _
  have l : (addr (late k m a)).toNat = late k m a := by cases k; rfl; exact word _
  have c : (addr (cutoff k)).toNat = cutoff k := by cases k <;> rfl
  simp only [selected, BitVec.le_def, c, word]
  split <;> split <;> first | assumption | omega

theorem room_bv (k : Kind) {m : Memory} {a : Args} (he : Entry k m a) :
    let x := (addr (u64At m a.view) - 88) >>> 3
    let y := if addr (cutoff k) ≤ addr (u64At m (a.view + 8)) then addr (late k m a)
      else addr (early k m a)
    (if y ≤ test k x then times k y else x).toNat = room k m a := by
  have hs : (addr (u64At m a.view)).toNat = u64At m a.view :=
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.view)
  dsimp only
  rw [capped, boundWord, NodeRequestLimit.capacity_bv _ (by rw [hs]; exact he.header), hs]
  rfl

end Lantern.Reference.NodeForkLimit
