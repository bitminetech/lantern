import LanternReference.CommitteeKey

namespace Lantern.Proofs.CommitteeKey

open Lantern.Models Lantern.Contract Lantern.Reference Lantern.Reference.CommitteeKey

structure Input (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p % 8 = 0
  allow : ∀ q, Within p 8 q → Readable a q

structure Output (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p % 8 = 0
  allow : ∀ q, Within p 8 q → Writable a q
  loc : a.out ≤ p ∧ p + 8 ≤ a.out + 96

variable {m : Memory} {a : Args} {i j : Nat}

theorem Input.permit {p : Nat} (c : Input a p) (j : Nat) (hj : j < 8) :
    Readable a (addr p + addr j) := by
  have hf := c.fit
  unfold Fits at hf
  apply c.allow
  unfold Within
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Output.permit {p : Nat} (c : Output a p) (j : Nat) (hj : j < 8) :
    Writable a (addr p + addr j) := by
  have hf := c.fit
  unfold Fits at hf
  apply c.allow
  unfold Within
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega



theorem epochCell (h : Entry m a) : Input a a.epoch :=
  ⟨h.epochFit,h.epochAligned,fun _ hq => .inr (.inl hq)⟩

theorem fieldCell (h : Entry m a) (d : Nat) (al : d%8 = 0) (hd : d+8 ≤ 184) :
    Input a (a.view+d) := by
  have := h.viewFit;have := h.viewAligned
  unfold Fits extent at *
  refine ⟨by unfold Fits;omega,by omega,?_⟩
  intro q hq;left;unfold Within extent at *;omega

theorem rootCell (h : Entry m a) (j : Nat) (hj : j < 4) : Input a (root a+j*8) := by
  have hw : 0 < window a.preset := by cases a.preset <;> decide
  have hm := Nat.mod_lt (target a) hw
  have := h.viewFit;have := h.viewAligned
  unfold Fits extent at *
  unfold root offset
  refine ⟨by unfold Fits;omega,by omega,?_⟩
  intro q hq;left;unfold Within extent at *;omega

theorem outputCell (h : Entry m a) (j : Nat) (hj : j < 8) : Output a (dest a j) := by
  have := h.outFits;have := h.outAligned
  unfold Fits at *
  unfold dest
  refine ⟨by unfold Fits;omega,by omega,?_,by omega⟩
  intro q hq;unfold Writable Within at *;omega

theorem valueBound (m : Memory) (a : Args) (j : Nat) : word m a j < 2^64 := by
  unfold word
  split
  · split
    · rw [SeenSize.ethRead_eq];exact SeenSize.u64At_lt ..
    · decide
  · rw [SeenSize.ethRead_eq];exact SeenSize.u64At_lt ..

theorem yesWord (m : Memory) (ok : Hit a) (j : Nat) (hj : j < 4) :
    u64At m (root a+j*8) = word m a j := by
  rw [word,ite_eq_left hj,ite_eq_left ok,SeenSize.ethRead_eq];rfl

theorem noWord (m : Memory) (bad : ¬Hit a) (j : Nat) (hj : j < 4) :
    word m a j = 0 := by rw [word,ite_eq_left hj,ite_eq_right bad]

theorem lastWord (m : Memory) (a : Args) (j : Nat) :
    u64At m (a.view+(16+j*8)) = word m a (4+j) := by
  rw [word,ite_eq_right (by omega),SeenSize.ethRead_eq,Nat.add_sub_cancel_left,Nat.add_assoc];rfl

def quarter (a : Args) := a.current / 2 ^ CommitteeKey.shift a.preset
def Future (a : Args) := quarter a < a.number-4
instance (a : Args) : Decidable (Future a) := by unfold Future;infer_instance

theorem subFour (h : Entry m a) (big : ¬a.number < 5) :
    addr a.number - 4#64 = addr (a.number - 4) := by
  have := epochBound h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  rw [BitVec.toNat_ofNat]
  omega

theorem divide (h : Entry m a) : addr a.current >>> CommitteeKey.shift a.preset = addr (quarter a) := by
  unfold quarter
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (currentBound h),
    Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (currentBound h))]

theorem quarterBound (h : Entry m a) : quarter a < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self ..) (currentBound h)

theorem noFuture (f : Future a) : ¬Hit a := by
  unfold Future quarter at f
  unfold Hit target
  cases hp : a.preset <;> simp only [hp,CommitteeKey.shift,Nat.reducePow] at * <;> omega

theorem small (lo : a.number < 5) : target a = 0 := by
  unfold target;rw [show a.number-4 = 0 by omega,Nat.zero_mul]

theorem before (near : ¬Future a) : target a ≤ a.current := by
  unfold Future quarter at near
  unfold target
  cases hp : a.preset <;> simp only [hp,CommitteeKey.shift,Nat.reducePow] at * <;> omega

theorem scaled (h : Entry m a) (big : ¬a.number < 5) :
    (addr (a.number-4) <<< CommitteeKey.shift a.preset) - 1#64 = addr (target a) := by
  have hc := currentBound h
  have hn := epochBound h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show a.number-4 < 2^64 by omega),BitVec.toNat_ofNat]
  unfold target
  cases hp : a.preset <;> simp only [hp,CommitteeKey.shift,Nat.reducePow] at * <;> omega

theorem age (h : Entry m a) (past : target a < a.current) :
    addr a.current - addr (target a) = addr (a.current-target a) := by
  have := currentBound h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem maskEq (p : Preset) : addr (window p) - 1#64 = addr (window p - 1) := by
  cases p <;> decide

theorem mask (h : Entry m a) (ok : Hit a) :
    addr (target a) &&& addr (window a.preset - 1) = addr (target a % window a.preset) := by
  have ht := Nat.lt_trans ok.1 (currentBound h)
  have hw : window a.preset - 1 < 2^64 := by cases a.preset <;> decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ht,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hw,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) ht)]
  cases a.preset
  · exact Nat.and_two_pow_sub_one_eq_mod _ 13
  · exact Nat.and_two_pow_sub_one_eq_mod _ 6

def stride (a : Args) := 32 * (target a % window a.preset)
theorem scale (a : Args) : addr (target a % window a.preset) <<< 5 = addr (stride a) := by
  apply BitVec.eq_of_toNat_eq
  have hw : window a.preset < 2^64 := by cases a.preset <;> decide
  have hn : 0 < window a.preset := by cases a.preset <;> decide
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hn) hw),BitVec.toNat_ofNat,Nat.mul_comm]
  rfl

theorem location (a : Args) (i : Nat) :
    addr (a.view+stride a) + addr (184+i*8) = addr (root a+i*8) := by
  rw [← BitVec.ofNat_add];congr 1;unfold root stride offset;omega

end Lantern.Proofs.CommitteeKey
