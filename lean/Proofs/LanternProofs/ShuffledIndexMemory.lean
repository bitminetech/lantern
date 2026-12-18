import LanternProofs.ShuffledIndex
import LanternProofs.MerkleBranchStage
import EthLib.Base.Proofs.U256

namespace Lantern.Reference.ShuffledIndex

open EthLib.Consensus.Shuffle
open EthLib.Base.ByteOrder (ofLE toLE)
open GetSeed (byteAt_eq_readLE_shift)
export MerkleBranch (inside rootExt readWordEq sameRoot)
variable {b f m : Memory} {d p j r i k n : Nat} {v : Seed}

def hashArgs (d : Nat) : Sha256Short.Args := ⟨d,d+72,d+40⟩

theorem hashEntry (fit : Fits d 80) (align : d%8 = 0) (len : u64At m (d+72) = n)
    (small : n ≤ 40) : Sha256Short.entry m (hashArgs d) := by
  simp only [Sha256Short.entry,Sha256Short.Args.byteCount,hashArgs,len,Fits,Apart]
  unfold Fits at fit
  omega

theorem hashRead {q : Address} (len : u64At m (d+72) = n) (small : n ≤ 40)
    (h : Sha256Short.spec.readable m (hashArgs d) q) : Within d 80 q := by
  change Sha256Short.readable m (hashArgs d) q at h
  simp only [Sha256Short.readable,Sha256Short.Args.byteCount,hashArgs,len,Within] at h
  unfold Within;omega

theorem hashWrite {q : Address} (h : Sha256Short.spec.writable m (hashArgs d) q) :
    Within (d+40) 32 q := h

theorem hashResult {message : ByteArray}
    (input : bytesAt m d (u64At m (d+72)) = message)
    (g : Sha256Short.result m (hashArgs d) i f) :
    seedAt f (d+40) = EthLib.Cryptography.Hash.Sha256.hash32 message := by
  rw [← input]
  exact MerkleBranch.heldRoot g.2

private theorem ofLE_ofFn_eq_readLE (m : Memory) :
    ∀ (n p : Nat),
      EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin n => byteAt m (p + i.val)) = readLE m p n
  | 0, p => by
    simp [EthLib.Base.ByteOrder.ofLE_eq_foldr, Vector.toList_ofFn, readLE]
  | n + 1, p => by
    rw [EthLib.Base.ByteOrder.ofLE_ofFn_succ]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, readLE]
    have hfun : (fun i : Fin n => byteAt m (p + (i.val + 1))) =
        (fun i : Fin n => byteAt m (p + 1 + i.val)) := by
      funext i; congr 1; omega
    rw [hfun, ofLE_ofFn_eq_readLE m n (p + 1)]


theorem firstWord (h : seedAt m p = v) :
    u64At m p = ofLE (v.take 8) := by
  rw [← h,u64At,← ofLE_ofFn_eq_readLE]
  apply congrArg ofLE
  apply Vector.ext
  intro j hj
  symm
  exact (Vector.getElem_take (xs := seedAt m p) (j := 8) (i := j) (by omega)).trans (by simp [seedAt])

theorem readByte (h : seedAt m p = v) (hj : j < 32) :
    byteAt m (p+j) = v[j] := by rw [← h];simp [seedAt]

def packed (r position : Nat) := r + 256*(position/256)

theorem packFits (hr : r < 256) (hi : i < 2^40) : packed r i < 2^64 := by
  unfold packed;omega

theorem roundByte (_hr : r < 256) (last : u64At m (d+32) = packed r i) :
    byteAt m (d+32) = UInt8.ofNat r := by
  have hb := byteAt_eq_readLE_shift m (d+32) 8 0 (by decide)
  rw [show readLE m (d+32) 8 = _ from last, Nat.mul_zero, Nat.shiftRight_zero,Nat.add_zero] at hb
  rw [← hb]
  apply UInt8.toNat_inj.mp
  change packed r i % 256 = r % 256
  unfold packed
  omega

theorem bucketByte (hr : r < 256) (last : u64At m (d+32) = packed r i) (hj : j < 4) :
    byteAt m (d+33+j) = (toLE 4 (i/256))[j] := by
  have hb := byteAt_eq_readLE_shift m (d+32) 8 (j+1) (by omega)
  rw [show readLE m (d+32) 8 = _ from last,show d+32+(j+1)=d+33+j by omega,
    show 8*(j+1)=8+8*j by omega,Nat.shiftRight_add,
    show packed r i >>> 8 = i/256 by rw [Nat.shiftRight_eq_div_pow,packed];omega] at hb
  simp only [← hb,toLE,Vector.getElem_ofFn]

end Lantern.Reference.ShuffledIndex
