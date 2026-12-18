import LanternReference.MerkleBranch
import LanternProofs.ComputeDomain

namespace Lantern.Reference.MerkleBranch
open EthLib.Cryptography.Merkle
open EthLib.Serialization.Ssz (isValidMerkleBranch computeMerkleBranchRoot climbBranch climbBranchM toChunk)
open EthLib.Consensus.DepositMerkleTree (hashPair)

theorem inside {p n i : Nat} (fit : Fits p n) (hi : i < n) : Within p n (addr (p+i)) :=
  ComputeDomain.inside fit hi

variable {m b : Memory} {a : Args} {p n i : Nat}

def left (i : Nat) (v s : Root) := if i % 2 = 0 then v else s
def right (i : Nat) (v s : Root) := if i % 2 = 0 then s else v
def join (i : Nat) (v s : Root) := hashPair (left i v s) (right i v s)

def ascend (m : Memory) (p i : Nat) (v : Root) : Nat → Root
  | 0 => v
  | n+1 => ascend m (p+32) (i/2) (join i v (rootAt m p)) n

def bytes (v : Root) : ByteArray := ⟨v.toArray⟩

theorem siblings_length (m : Memory) (p n : Nat) : (siblings m p n).length = n := by
  induction n generalizing p <;> simp_all [siblings]

def climbBytes (level i : Nat) (v : Root) (ls : List Root) : ByteArray :=
  (climb (m := Id) (fun _ => EthLib.Serialization.Ssz.combineM EthLib.Cryptography.Hash.Sha256.hash)
    ⟨level, i⟩ (bytes v) (ls.map bytes)).run

theorem climb_cons (level i : Nat) (v s : Root) (ls : List Root) :
    climbBytes level i v (s :: ls) = climbBytes (level+1) (i/2) (join i v s) ls := by
  by_cases bit : i % 2 = 0 <;>
    simp only [climbBytes,List.map_cons,climb,ordered,Position.isLeft,decide_eq_true_eq,
      bit,ite_true,ite_false,Position.parent,join,left,right] <;> rfl

theorem ascend_eq (level n p i : Nat) (v : Root) :
    climbBytes level i v (siblings m p n) = bytes (ascend m p i v n) := by
  induction n generalizing level p i v with
  | zero => simp [ascend,siblings,climbBytes,climb]
  | succ n ih => rw [siblings,climb_cons,ascend,ih]

theorem toChunk_bytes (v : Root) : toChunk (bytes v) = .ok v := by
  cases v with
  | mk data h =>
    simp [toChunk,bytes,EthLib.Base.exactBytes,EthLib.Base.exactArray,EthLib.Base.exactArray?,
      EthLib.Serialization.Ssz.bytesPerChunk,h]

theorem branchRoot (m : Memory) (p i n : Nat) (v : Root) :
    computeMerkleBranchRoot v (siblings m p n) n i = .ok (ascend m p i v n) := by
  have len := siblings_length m p n
  have take := List.take_of_length_le (show (siblings m p n).length ≤ n from Nat.le_of_eq len)
  unfold computeMerkleBranchRoot
  simp only [len,Nat.lt_irrefl,↓reduceIte,take,climbBranch,climbBranchM,Nat.shiftRight_zero]
  change toChunk (climbBytes 0 i v (siblings m p n)) = _
  rw [ascend_eq,toChunk_bytes]

theorem valid_eq (m : Memory) (a : Args) :
    valid m a = (ascend m a.branch a.position (rootAt m a.leaf) a.count == rootAt m a.root) := by
  simp only [valid,isValidMerkleBranch,siblings_length,beq_self_eq_true,branchRoot,Bool.true_and]


open ForkDataRoot (Wrote)

variable {q k j u d : Nat} {c f : Memory} {v w : Root}

def pair (d : Nat) : SrHash.Args := ⟨d,d+24,64,d+96,d+88⟩

structure PairReady (b : Memory) (d : Nat) (v w : Root) : Prop where
  length : HoldsU64 b (d+88) 64
  first : rootAt b (d+24) = v
  second : rootAt b (d+56) = w

theorem pairEntry (fit : Fits d 128) (align : d % 8 = 0) (h : PairReady b d v w) :
    SrHash.entry b (pair d) := by
  have len := h.length
  unfold Fits at fit
  simp only [SrHash.entry,pair,Sha256At.entry,Sha256At.byteListSize,Fits,Apart]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,len,?_,?_,?_,fun _ => ⟨?_,?_⟩⟩,trivial,trivial,?_⟩ <;> omega

theorem pairRead {z : Address} (h : SrHash.spec.readable b (pair d) z) :
    Within d 96 z := by
  change Sha256At.readable b (pair d) z at h
  simp only [Sha256At.readable,Sha256At.byteListSize,pair,Within] at h
  unfold Within
  omega

theorem pairWrite {z : Address} (h : SrHash.spec.writable b (pair d) z) :
    Within d 128 z := by
  change Sha256At.writable b (pair d) z at h
  simp only [Sha256At.writable,pair,Within] at h
  unfold Within
  omega

theorem rootExt (h : ∀ j < 32, byteAt m (p+j) = byteAt b (q+j)) :
    rootAt m p = rootAt b q := by
  apply Vector.ext
  intro j hj
  simpa [rootAt,E1Hash2.rootAt] using h j hj

theorem heldRoot (h : HoldsBytes b p (bytes v)) : rootAt b p = v := by
  apply Vector.ext
  intro j hj
  have z := h ⟨j,by simpa [bytes, ByteArray.size] using hj⟩
  simp only [rootAt,E1Hash2.rootAt,Vector.getElem_ofFn]
  exact z

theorem pairResult (h : PairReady b d v w) (g : SrHash.result b (pair d) u f) :
    rootAt f (d+96) = hashPair v w := by
  have x := g.2.2.2.2
  change HoldsBytes f (d+96) (bytes (hashPair (rootAt b (d+24)) (rootAt b (d+56)))) at x
  rw [h.first,h.second] at x
  exact heldRoot x

theorem readWordEq {b c : Memory} (fit : Fits p 8)
    (same : ∀ z, Within p 8 z → b z = c z) : u64At b p = u64At c p :=
  GetMaxPayloadGasLimit.readLE_congr (fun _ hj => same _ (inside fit hj))

theorem compareWord (e : u64At m p = u64At b q) (hi : j < 8) :
    byteAt m (p+j) = byteAt b (q+j) := by
  rw [← GetSeed.byteAt_eq_readLE_shift _ _ 8 _ hi,
      ← GetSeed.byteAt_eq_readLE_shift b _ 8 _ hi]
  rw [show readLE m p 8 = readLE b q 8 from e]

theorem wordIff (hi : i+8 ≤ 32) (eq : rootAt m p = rootAt b q) :
    u64At m (p+i) = u64At b (q+i) := by
  have aux : ∀ j n, j+n ≤ 32 → readLE m (p+j) n = readLE b (q+j) n := by
    intro j n
    induction n generalizing j with
    | zero => intros; rfl
    | succ n ih =>
      intro le
      have val := congrArg (fun x : Root => x[j]'(by omega)) eq
      have hh : byteAt m (p+j) = byteAt b (q+j) := by
        simpa [rootAt,E1Hash2.rootAt] using val
      rw [readLE,readLE,hh,Nat.add_assoc,Nat.add_assoc q,ih (j+1) (by omega)]
  exact aux i 8 hi

def diff (acc x y : BitVec 64) := acc ||| (x ^^^ y)

def chunk (m : Memory) (p i : Nat) := addr (u64At m (p+i))

def fold (m : Memory) (p : Nat) (b : Memory) (q : Nat) : Nat → BitVec 64
  | 0 => 0
  | j+1 => diff (fold m p b q j) (chunk m p (8*j)) (chunk b q (8*j))

theorem diffZero (acc x y : BitVec 64) : diff acc x y = 0 ↔ acc = 0 ∧ x = y := by
  unfold diff
  rw [show (0 : BitVec 64) = 0#64 by rfl,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff]

theorem chunkEq : chunk m p i = chunk b q i ↔ u64At m (p+i) = u64At b (q+i) := by
  constructor
  · intro h
    have z := congrArg BitVec.toNat h
    simpa only [chunk,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (ComputeForkVersion.readLE_lt m (p+i) 8),Nat.mod_eq_of_lt
      (ComputeForkVersion.readLE_lt b (q+i) 8),u64At] using z
  · exact congrArg addr

theorem foldZero : fold m p b q 4 = 0 ↔ rootAt m p = rootAt b q := by
  simp only [fold,diffZero,chunkEq,true_and]
  constructor
  · rintro ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩
    apply rootExt
    intro j hj
    by_cases j0 : j < 8
    · exact compareWord h0 j0
    by_cases j1 : j < 16
    · simpa only [show p+8*1+(j-8) = p+j by omega,show q+8*1+(j-8) = q+j by omega] using
        compareWord h1 (j := j-8) (by omega)
    by_cases j2 : j < 24
    · simpa only [show p+8*2+(j-16) = p+j by omega,show q+8*2+(j-16) = q+j by omega] using
        compareWord h2 (j := j-16) (by omega)
    simpa only [show p+8*3+(j-24) = p+j by omega,show q+8*3+(j-24) = q+j by omega] using
      compareWord h3 (j := j-24) (by omega)
  · intro eq
    exact ⟨⟨⟨wordIff (by decide) eq,wordIff (by decide) eq⟩,wordIff (by decide) eq⟩,wordIff (by decide) eq⟩

end Lantern.Reference.MerkleBranch
