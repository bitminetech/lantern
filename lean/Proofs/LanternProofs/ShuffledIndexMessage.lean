import LanternProofs.ShuffledIndexMemory

namespace Lantern.Reference.ShuffledIndex
open EthLib.Consensus.Shuffle
open EthLib.Base.ByteOrder (toLE)
variable {m f : Memory} {d i j r n : Nat} {v : Seed}

theorem seedByte (h : seedAt m d = v) (hi : i < 32) :
    byteAt m (d+i) = (roundInput v r).data[i]'(by simp [roundInput];omega) := by
  rw [readByte h hi]
  simp [roundInput,Array.getElem_push_lt (by simpa using hi : i < v.toArray.size)]

theorem keyBytes (h : seedAt m d = v) (hr : r < 256)
    (last : u64At m (d+32) = packed r i) :
    bytesAt m d 33 = roundInput v r := by
  apply congrArg ByteArray.mk
  apply Array.ext
  · simp
  · intro j hj _
    have lt : j < 33 := by simpa using hj
    simp only [List.getElem_toArray,List.getElem_map,List.getElem_range]
    by_cases hi : j < 32
    · exact seedByte h hi
    have : j = 32 := by omega
    subst j
    simp [roundByte hr last,Array.getElem_push]

theorem bucketBytes (h : seedAt m d = v) (hr : r < 256)
    (last : u64At m (d+32) = packed r i) :
    bytesAt m d 37 = bucketInput v r (i/256) := by
  apply congrArg ByteArray.mk
  apply Array.ext
  · simp [roundInput]
  · intro j hj _
    have lt : j < 37 := by simpa using hj
    simp only [List.getElem_toArray,List.getElem_map,List.getElem_range]
    have sz : (roundInput v r).data.size = 33 := by simp [roundInput]
    by_cases hi : j < 33
    · rw [Array.getElem_append_left (by omega : j < (roundInput v r).data.size)]
      by_cases front : j < 32
      · exact seedByte h front
      have : j = 32 := by omega
      subst j
      simp [roundByte hr last,roundInput,Array.getElem_push]
    rw [Array.getElem_append_right (by omega : (roundInput v r).data.size ≤ j)]
    have z := bucketByte hr last (by omega : j - (roundInput v r).data.size < 4)
    rw [show d+33+(j-(roundInput v r).data.size)=d+j by omega] at z
    exact z

theorem pivotValue (h : seedAt m d = v) (hr : r < 256)
    (last : u64At m (d+32) = r) (len : u64At m (d+72) = 33)
    (g : Sha256Short.result m (hashArgs d) j f) :
    u64At f (d+40) % n = pivot v r n := by
  have key := keyBytes (i := 0) h hr last
  rw [← len] at key
  exact congrArg (· % n) (firstWord (hashResult key g))

theorem bucketValue (h : seedAt m d = v) (hr : r < 256)
    (last : u64At m (d+32) = packed r i) (len : u64At m (d+72) = 37)
    (g : Sha256Short.result m (hashArgs d) j f) :
    seedAt f (d+40) = bucketBits v r (i/256) := by
  have key := bucketBytes h hr last
  rw [← len] at key
  exact hashResult key g

end Lantern.Reference.ShuffledIndex
