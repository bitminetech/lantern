import LanternReference.PayloadVote
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Proofs.PayloadVote

open Lantern.Reference Lantern.Reference.PayloadVote

variable {m m' m'' : Memory} {a : Args}

structure Store (before after : Memory) (p v : Nat) : Prop where
  value : HoldsU64 after p v
  outside : ∀ q, ¬Within p 8 q → after q = before q

theorem outFit (he : Entry m a) {d : Nat} (h : d+8 ≤ 8) : Fits (a.out+d) 8 := by
  have := he.outFits
  unfold Fits at *
  omega

theorem inOut {d : Nat} (h : d+8 ≤ 8) (q : Address) (hw : Within (a.out+d) 8 q) :
    writable m a q := by
  unfold writable Within at *
  omega

theorem inWord (he : Entry m a) {d j : Nat} (h : d+8 ≤ 8) (hj : j < 8) :
    writable m a (addr (a.out+d)+addr j) :=
  RlpHeader.inside he.outFits h hj

theorem out0 (he : Entry m a) : Fits a.out 8 := outFit he (d := 0) (by decide)

def Framed (m : Memory) (a : Args) (mem : Memory) :=
  ∀ q, ¬writable m a q → mem q = m q

theorem Store.frame {d v : Nat} (h : Store m' m'' (a.out+d) v) (le : d+8 ≤ 8)
    (fr : Framed m a m') : Framed m a m'' :=
  fun q hq => (h.outside q (fun w => hq (inOut le q w))).trans (fr q hq)


theorem publishAll {left mem : Memory} (_he : Entry m a)
    (fr : Framed m a left) (x : Store left mem a.out (ref m a)) :
    result m a 0 mem ∧ Framed m a mem :=
  ⟨⟨rfl,x.value⟩,x.frame (d := 0) (by decide) fr⟩


def lane (x : Address) (k w : Nat) := x.toNat / 2^k % 2^w

theorem lane_add (x y : Address) (k w : Nat) (limit : k+w ≤ 64)
    (below : x.toNat % 2^k + y.toNat % 2^k < 2^k) :
    lane (x+y) k w = (lane x k w + lane y k w) % 2^w := by
  unfold lane
  rw [BitVec.toNat_add, ← Nat.mod_mul_right_div_self, ← Nat.pow_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 limit), Nat.pow_add, Nat.mod_mul_right_div_self,
    Nat.add_div (by exact Nat.two_pow_pos _), ite_eq_right (Nat.not_le.mpr below),
    Nat.add_zero,Nat.mod_add_mod,Nat.add_mod_mod]

def merge (x mask : Address) (d : Nat) :=
  (x &&& mask) + ((x >>> d) &&& mask)

def GoodMask (mask : Address) (k d : Nat) :=
  k + 2*d ≤ 64 ∧ 2*(mask.toNat % 2^k) < 2^k ∧
  lane mask k (2*d) = 2^d-1

theorem masked (x mask : Address) (k d : Nat) (h : GoodMask mask k d) :
    lane (x &&& mask) k (2*d) = lane x k d := by
  unfold lane
  rw [BitVec.toNat_and, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.and_mod_two_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show mask.toNat / 2^k % 2^(2*d) = 2^d-1 from h.2.2,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

theorem merge_lane (x mask : Address) (k d : Nat) (h : GoodMask mask k d)
    (hd : 0 < d) : lane (merge x mask d) k (2*d) = lane x k d + lane x (k+d) d := by
  have small (v : Address) : (v &&& mask).toNat % 2^k ≤ mask.toNat % 2^k := by
    rw [BitVec.toNat_and,Nat.and_mod_two_pow]
    exact Nat.and_le_right
  have hh := h.2.1
  rw [merge,lane_add _ _ _ _ h.1 (by have := small x; have := small (x >>> d); omega),
    masked _ _ _ _ h,masked _ _ _ _ h]
  have sh : lane (x >>> d) k d = lane x (k+d) d := by
    unfold lane
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
      Nat.mul_comm,Nat.pow_add]
  rw [sh,Nat.mod_eq_of_lt]
  have lt (q : Nat) : lane x q d < 2^d := Nat.mod_lt _ (Nat.two_pow_pos _)
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show d+1 ≤ 2*d by omega)
  rw [Nat.pow_succ] at le
  have := lt k
  have := lt (k+d)
  omega

def mask1 : Address := 0x5555555555555555
def mask2 : Address := 0x3333333333333333
def mask4 : Address := 0x0f0f0f0f0f0f0f0f
def mask8 : Address := 0x00ff00ff00ff00ff
def pairs (x : Address) := merge x mask1 1
def nibbles (x : Address) := merge (pairs x) mask2 2
def octets (x : Address) := merge (nibbles x) mask4 4
def packed (x : Address) := merge (octets x) mask8 8

def bits (x : Address) (start n : Nat) :=
  (List.range' start n).countP x.getLsbD

theorem bits_add (x : Address) (i n k : Nat) :
    bits x i (n+k) = bits x i n + bits x (i+n) k := by
  unfold bits
  rw [← List.range'_append,List.countP_append,Nat.one_mul]

theorem bit_one (x : Address) (i : Nat) : lane x i 1 = bits x i 1 := by
  simp only [bits,List.range'_succ,List.range'_zero,List.countP_cons,List.countP_nil,
    lane,BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq]
  split <;> simp_all <;> omega

theorem pairs_eq (x : Address) (k : Nat) (h : k < 32) :
    lane (pairs x) (k*2) 2 = bits x (k*2) 2 := by
  have masks : ∀ i : Fin 32, GoodMask mask1 (i.val*2) 1 := by
    unfold GoodMask
    decide
  rw [pairs,merge_lane _ _ _ _ (masks ⟨k,h⟩) (by decide),
    bits_add x (k*2) 1 1]
  rw [bit_one,bit_one]

theorem nibbles_eq (x : Address) (k : Nat) (h : k < 16) :
    lane (nibbles x) (k*4) 4 = bits x (k*4) 4 := by
  have masks : ∀ i : Fin 16, GoodMask mask2 (i.val*4) 2 := by
    unfold GoodMask
    decide
  rw [nibbles,merge_lane _ _ _ _ (masks ⟨k,h⟩) (by decide),
    bits_add x (k*4) 2 2]
  have lhs := pairs_eq x (k*2) (by omega)
  have rhs := pairs_eq x (k*2+1) (by omega)
  rw [show k*2*2 = k*4 by omega] at lhs
  rw [show (k*2+1)*2 = k*4+2 by omega] at rhs
  rw [lhs,rhs]

theorem octets_eq (x : Address) (k : Nat) (h : k < 8) :
    lane (octets x) (k*8) 8 = bits x (k*8) 8 := by
  have masks : ∀ i : Fin 8, GoodMask mask4 (i.val*8) 4 := by
    unfold GoodMask
    decide
  rw [octets,merge_lane _ _ _ _ (masks ⟨k,h⟩) (by decide),
    bits_add x (k*8) 4 4]
  have lhs := nibbles_eq x (k*2) (by omega)
  have rhs := nibbles_eq x (k*2+1) (by omega)
  rw [show k*2*4 = k*8 by omega] at lhs
  rw [show (k*2+1)*4 = k*8+4 by omega] at rhs
  rw [lhs,rhs]

theorem packed_eq (x : Address) (k : Nat) (h : k < 4) :
    lane (packed x) (k*16) 16 = bits x (k*16) 16 := by
  have masks : ∀ i : Fin 4, GoodMask mask8 (i.val*16) 8 := by
    unfold GoodMask
    decide
  rw [packed,merge_lane _ _ _ _ (masks ⟨k,h⟩) (by decide),
    bits_add x (k*16) 8 8]
  have lhs := octets_eq x (k*2) (by omega)
  have rhs := octets_eq x (k*2+1) (by omega)
  rw [show k*2*8 = k*16 by omega] at lhs
  rw [show (k*2+1)*8 = k*16+8 by omega] at rhs
  rw [lhs,rhs]

/-- The total bounds every lane, including after the eighth addition. -/
def Encodes (x : Address) (n : Nat) :=
  ∃ a b c d : Nat, n = a+b+c+d ∧ x.toNat = a+65536*b+4294967296*c+281474976710656*d

theorem packed_count (x : Address) : Encodes (packed x) (bits x 0 64) := by
  refine ⟨lane (packed x) 0 16,lane (packed x) 16 16,lane (packed x) 32 16,
    lane (packed x) 48 16,?_,?_⟩
  · rw [packed_eq x 0 (by decide),packed_eq x 1 (by decide),packed_eq x 2 (by decide),
      packed_eq x 3 (by decide), bits_add x 0 48 16,bits_add x 0 32 16,bits_add x 0 16 16]
  · have := (packed x).isLt
    unfold lane
    omega

theorem Encodes.add {x y : Address} {n m : Nat} (hx : Encodes x n) (hy : Encodes y m)
    (h : n+m ≤ 512) : Encodes (x+y) (n+m) := by
  obtain ⟨a,b,c,d,hn,u⟩ := hx
  obtain ⟨e,f,g,i,hm,v⟩ := hy
  refine ⟨a+e,b+f,c+g,d+i,by omega,?_⟩
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt] <;> omega

def collapse (x : Address) : Address :=
  let y := x + (x >>> 32)
  let z := y + (y >>> 16)
  (z <<< 48) >>> 48

theorem Encodes.collapse {x : Address} {n : Nat} (h : Encodes x n) (hn : n ≤ 512) :
    (PayloadVote.collapse x).toNat = n := by
  obtain ⟨a,b,c,d,he,hx⟩ := h
  simp only [PayloadVote.collapse,BitVec.toNat_ushiftRight,BitVec.toNat_add,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  have h1 : x.toNat / 2^32 = c+65536*d := Nat.div_eq_of_lt_le (by omega) (by omega)
  have h2 : (x.toNat + (c+65536*d))%2^64 = x.toNat + (c+65536*d) :=
    Nat.mod_eq_of_lt (by omega)
  have h3 : (x.toNat + (c+65536*d)) / 2^16 = b+d+65536*c+4294967296*d :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [h1,h2,h3,show 2^64 = 2^16*2^48 by decide,Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (by decide), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right ..)]
  omega

def matching (m : Memory) (a : Args) (j : Nat) :=
  (values m a j ^^^ word m a 32) &&& present m a j

def accumulate (m : Memory) (a : Args) : Nat → Address
  | 0 => 0
  | j+1 => accumulate m a j + packed (matching m a j)

def wins (m : Memory) (a : Args) (i : Nat) := vote m a i == some (side m a)

def tally (m : Memory) (a : Args) (i n : Nat) := (List.range' i n).countP (wins m a)

theorem tally_bound (m : Memory) (a : Args) (i n : Nat) : tally m a i n ≤ n := by
  unfold tally
  exact Nat.le_trans (List.countP_le_length ..) (by simp)

theorem tally_add (m : Memory) (a : Args) (i n k : Nat) :
    tally m a i (n+k) = tally m a i n + tally m a (i+n) k := by
  unfold tally
  rw [← List.range'_append,List.countP_append,Nat.one_mul]

theorem matches_vote (he : Entry m a) (j i : Nat) (hi : i < 64) :
    (matching m a j).getLsbD i = wins m a (j*64+i) := by
  rw [matching,BitVec.getLsbD_and,BitVec.getLsbD_xor,wins,vote,
      show (j*64+i)/64 = j by omega,show (j*64+i)%64 = i by omega]
  have ones : (addr (2^64-1)).getLsbD i = true := by
    rw [show addr (2^64-1) = BitVec.allOnes 64 by decide,BitVec.getLsbD_allOnes]
    exact decide_eq_true hi
  rcases he.inversion with h|h <;> cases hp : (present m a j).getLsbD i <;>
    cases hv : (values m a j).getLsbD i <;>
    simp only [side,word,h,ones] <;> simp [hi]

theorem matches_word (he : Entry m a) (j : Nat) :
    bits (matching m a j) 0 64 = tally m a (j*64) 64 := by
  have aux (i n : Nat) (h : i+n ≤ 64) :
      bits (matching m a j) i n = tally m a (j*64+i) n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      simp only [bits,tally,List.range'_succ,List.countP_cons,Nat.add_assoc]
      rw [matches_vote he j i (by omega)]
      have ht := ih (i+1) (by omega)
      unfold bits tally at ht
      rw [ht]
  exact aux 0 64 (by decide)

theorem accumulated (he : Entry m a) (j : Nat) (hj : j ≤ 8) :
    Encodes (accumulate m a j) (tally m a 0 (j*64)) := by
  induction j with
  | zero => exact ⟨0,0,0,0,rfl,rfl⟩
  | succ j ih =>
    rw [Nat.succ_mul, tally_add, Nat.zero_add, ← matches_word he j,accumulate]
    apply Encodes.add (ih (by omega)) (packed_count _)
    rw [matches_word he j]
    have := tally_bound m a 0 (j*64)
    have := tally_bound m a (j*64) 64
    omega

theorem votes_count (he : Entry m a) :
    (votes m a).toList.countP (· == some (side m a)) = tally m a 0 512 := by
  have le : count a ≤ 512 := by unfold count; cases a.preset <;> decide
  have rest : tally m a (count a) (512-count a) = 0 := by
    apply List.countP_eq_zero.mpr
    intro i hi
    rw [List.mem_range'_1] at hi
    simp [wins,he.padding i hi.1 (by omega)]
  have eq := tally_add m a 0 (count a) (512-count a)
  rw [Nat.zero_add,rest,Nat.add_zero,Nat.add_sub_of_le le] at eq
  rw [eq]
  simp only [votes, Vector.toList_mk,List.countP_map]
  rfl

def outcome (m : Memory) (a : Args) : Address :=
  let total := collapse (accumulate m a 8)
  let result := (word m a 48 - total) >>> 63
  let negative := word m a 32 >>> 63
  ((result ^^^ negative) &&& word m a 40) ^^^ negative

theorem highBit (t n : Nat) (ht : t ≤ 256) (hn : n ≤ 512) :
    (addr t - addr n) >>> 63 = if t < n then 1#64 else 0#64 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  split <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem answer (he : Entry m a) : (outcome m a).toNat = ref m a := by
  have hn := tally_bound m a 0 512
  have ht : field m a 48 ≤ 256 := by
    rw [he.threshold]
    cases a.preset <;> decide
  have hx : collapse (accumulate m a 8) = addr (tally m a 0 512) := by
    rw [← BitVec.toNat_inj,Encodes.collapse (accumulated he 8 (by decide)) hn,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold outcome ref
  dsimp only
  rw [hx,word,highBit _ _ ht hn,EthLib.Consensus.ptcMajority,votes_count he,← he.threshold]
  rcases he.inversion with h|h <;> rcases he.verified with v|v <;>
    simp only [side,word,h,v] <;> split <;> rename_i e <;> simp only [e,decide_true,decide_false] <;> decide

theorem bounds (he : Entry m a) : ref m a < 2^64 := by
  rw [← answer he]
  exact (outcome m a).isLt

end Lantern.Proofs.PayloadVote
