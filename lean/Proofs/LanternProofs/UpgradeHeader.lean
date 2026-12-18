import LanternReference.UpgradeHeader

namespace Lantern.Reference.UpgradeHeader

open Lantern.Contract

set_option maxHeartbeats 1400000

abbrev cell (a : Args) (n : Nat) := a.header+n*8
abbrev Filled := Copied
abbrev value := field

variable {a : Args} {m m' : Memory} {n : Nat}

theorem cleanWord (w : Nat) :
    (addr w <<< (32 : Nat)) >>> (32 : Nat) = addr (clean w) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  unfold clean
  omega

theorem sizeWord (k : Stage) (n : Nat) (h : n ≤ 32) :
    ((addr n + addr (fixed k + 7)) &&& (-8#64)) = addr (fixed k + roundUp8 n) := by
  have eq : ∀ j : Fin 33, ((addr j.val + addr (fixed k + 7)) &&& (-8#64)) =
      addr (fixed k + roundUp8 j.val) := by cases k <;> decide +kernel
  exact eq ⟨n,by omega⟩

theorem bound (he : Entry m a) (i : Nat) : field m a i < 2^64 := by
  have h := he.bound
  have lim : fixed a.stage ≤ 608 := by cases a.stage <;> decide
  unfold field sourceWord clean roundUp8
  split
  · omega
  split
  · omega
  split
  · dsimp only
    split
    · omega
    exact GetMaxPayloadGasLimit.u64At_lt ..
  split
  · decide
  exact GetMaxPayloadGasLimit.u64At_lt ..

theorem Entry.wordFit (he : Entry m a) (hn : n < slots a.stage) : Fits (cell a n) 8 := by
  have := slotRoom a.stage
  exact he.wordFits (by omega)

theorem Entry.wordAligned (he : Entry m a) (i : Nat) : cell a i % 8 = 0 := by
  have := he.dstAligned; unfold cell;omega

theorem inOutput {q : Address} (hn : n < slots a.stage) (hq : Within (cell a n) 8 q) :
    Writable a q := by
  have := slotRoom a.stage
  exact offsetWrite (d := n*8) (by omega) hq

def origin (a : Args) (b : Nat) := if b = 0 then a.pre else a.extra
def extent (a : Args) (b : Nat) := if b = 0 then old a.stage else 32

theorem inputFit (he : Entry m a) (b d : Nat) (hd : d+8 ≤ extent a b) :
    Fits (origin a b+d) 8 := by
  have h1 := he.preFits
  have h2 := he.extraFits
  unfold Fits origin at *
  unfold extent at hd
  split <;> split at hd <;> omega

theorem inInput {q : Address} (b d : Nat) (hd : d+8 ≤ extent a b)
    (hq : Within (origin a b+d) 8 q) : Readable a q := by
  unfold Readable Within origin extent at *
  by_cases hb : b = 0 <;> simp only [hb,ite_true,ite_false] at * <;> omega

theorem readSame (he : Entry m a) (hc : Copied m a n m')
    (b d : Nat) (hd : d+8 ≤ extent a b) :
    u64At m' (origin a b+d) = u64At m (origin a b+d) := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro i hi
  apply hc.frame
  have hf := inputFit he b d hd
  have hr : Readable a (addr (origin a b+d+i)) := by
    apply inInput b d hd
    unfold Within Fits at *
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have h1 := he.apartPre
  have h2 := he.apartExtra
  unfold Readable Writable Within Apart at *
  omega

end Lantern.Reference.UpgradeHeader
