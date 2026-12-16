import LanternReference.AppLineU64

namespace Lantern.Reference.AppLineIp4

open Lantern.Models Lantern.Contract

set_option maxHeartbeats 900000
set_option maxRecDepth 6000

abbrev Byte := BitVec 8

/-- Only the low four address bytes, in memory order, are rendered. -/
structure Args where
  preset : Preset
  value : Nat
  line : Nat
  ip : List Byte
  used : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.value,a.line]

def digits (n : Nat) : List Byte :=
  (AppLineU64.decimal n).map fun c => BitVec.ofNat 8 c.toNat

def sep (i : Nat) : List Byte := if i+1 = 4 then [] else [46]

def part (octets : List Byte) (i : Nat) := digits octets[i]!.toNat ++ sep i

def render (octets : List Byte) : Nat → Nat → List Byte
  | _,0 => []
  | i,n+1 => part octets i ++ render octets (i+1) n

def text (a : Args) := render a.ip 0 4
def count (a : Args) := min (text a).length (512-a.used)
def total (a : Args) := a.used + count a
def dst (a : Args) := a.line+8+a.used

def octets (m : Memory) (value : Nat) :=
  (List.range 4).map fun i => m (addr (value+i))

structure Entry (m : Memory) (a : Args) : Prop where
  valueFit : Fits a.value 8
  valueAligned : a.value % 8 = 0
  lineFit : Fits a.line 520
  lineAligned : a.line % 8 = 0
  apart : Apart a.line 520 a.value 8
  ipEq : octets m a.value = a.ip
  usedEq : u64At m a.line = a.used
  room : a.used ≤ 512

def Readable (a : Args) (p : Address) := Within a.value 8 p ∨ Within a.line 520 p

def Writable (a : Args) (p : Address) :=
  Within a.line 8 p ∨ Within (dst a) (count a) p

def ref (m : Memory) (a : Args) (f : Memory) :=
  let used := SeenSize.ethRead m a.line 8
  let bytes := render (octets m a.value) 0 4
  let n := min bytes.length (512-used)
  HoldsU64 f a.line (used+n) ∧
  (∀ i < n, f (addr (a.line+8+used+i)) = bytes[i]!) ∧
  ∀ p, ¬(Within a.line 8 p ∨ Within (a.line+8+used) n p) → f p = m p

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ ref m a f

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "lantern_app_line_ip4"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.line 520
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  change result m a status m' at h
  rw [h.1]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂




variable {a : Args} {m f g : Memory}


variable {n i : Nat} {bs : List Byte}

theorem bounds (he : Entry m a) :
    a.line+520 ≤ 2^64 ∧ a.value+8 ≤ 2^64 ∧ a.used ≤ 512 ∧
    count a ≤ (text a).length ∧ total a ≤ 512 ∧ dst a+count a ≤ a.line+520 := by
  have := he.room
  have := he.lineFit
  have := he.valueFit
  unfold Fits at *
  unfold total dst count
  omega

theorem width (n : Nat) (h : n < 256) :
    0 < (digits n).length ∧ (digits n).length ≤ 3 := by
  rw [digits,List.length_map,AppLineU64.decimal_eq]
  exact ⟨Nat.length_toDigits_pos, (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr (by omega)⟩

def pack : List Byte → Nat
  | [] => 0
  | b::xs => b.toNat + pack xs * 256

theorem packBound (xs : List Byte) : pack xs < 256 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [List.length_cons,Nat.pow_succ,pack]
    have := b.isLt
    omega

theorem packSmall (h : bs.length ≤ 4) : pack bs < 2^64 :=
  Nat.lt_of_lt_of_le (packBound bs) (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 256) h) (by decide))

theorem packByte (x : Byte) (xs : List Byte) : (addr (pack (x::xs))).setWidth 8 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [pack,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2^8 ∣ 2^64)]
  have := x.isLt
  omega

theorem shiftPack (x : Byte) (h : (x::bs).length ≤ 4) :
    addr (pack (x::bs)) >>> 8 = addr (pack bs) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (packSmall h),
    Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (packSmall (by simp at h;omega)),pack]
  have := x.isLt
  omega

def Valid (xs : List Byte) := ∀ b ∈ xs, b ≠ 0

theorem packPositive (valid : Valid bs) (ne : bs ≠ []) : 0 < pack bs := by
  cases bs with
  | nil => contradiction
  | cons b xs =>
    rw [pack]
    exact Nat.add_pos_left (Nat.pos_of_ne_zero (fun hz =>
      valid b (List.mem_cons_self ..) (BitVec.eq_of_toNat_eq hz))) _

def ascii (v : Nat) : Byte := BitVec.ofNat 8 (v%10+48)

theorem digitsDiv (v : Nat) : digits v =
    (if v/10 = 0 then [] else digits (v/10)) ++ [ascii v] := by
  simp only [digits,AppLineU64.decimal_eq,ascii]
  by_cases h : v < 10
  · rw [Nat.toDigits_of_lt_base h,ite_eq_left (by omega),Nat.mod_eq_of_lt h]
    simp [Nat.toNat_digitChar_of_lt_ten h,Nat.add_comm]
  · rw [Nat.toDigits_of_base_le (by decide) (by omega),ite_eq_right (by omega)]
    simp [Nat.toNat_digitChar_of_lt_ten (by omega : v%10 < 10),Nat.add_comm]

theorem validDigits (v : Nat) : Valid (digits v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro b hb
    rw [digitsDiv,List.mem_append] at hb
    rcases hb with h|h
    · split at h
      · contradiction
      · exact ih (v/10) (by omega) b h
    · rw [List.mem_singleton.mp h]
      intro hz
      have hh := congrArg BitVec.toNat hz
      simp [ascii] at hh
      omega

theorem groupInfo (ip : List Byte) (j : Nat) :
    0 < (part ip j).length ∧ (part ip j).length ≤ 4 ∧ Valid (part ip j) := by
  have := width ip[j]!.toNat ip[j]!.isLt
  unfold part
  rw [List.length_append]
  have hs : (sep j).length ≤ 1 := by unfold sep; split <;> decide
  refine ⟨by omega,by omega,?_⟩
  intro b hb
  rcases List.mem_append.mp hb with h|h
  · exact validDigits _ b h
  · unfold sep at h
    split at h
    · contradiction
    · rw [List.mem_singleton.mp h];decide

theorem pushDigit (v : Nat) (xs : List Byte) :
    (addr (pack xs) <<< 8) + addr (v%10+48) = addr (pack (ascii v :: xs)) := by
  have b : (ascii v).toNat = v%10+48 := Nat.mod_eq_of_lt (by omega : v%10+48 < 2^8)
  rw [pack,b,BitVec.shiftLeft_eq_mul_twoPow,BitVec.add_comm]
  unfold addr
  rw [BitVec.ofNat_add _ (pack xs * 256),BitVec.ofNat_mul]
  rfl

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q


theorem inRange {i b n : Nat} (hf : b+n ≤ 2^64) (hi : i < n) :
    Within b n (addr (b+i)) := by
  unfold Within addr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

structure Progress (m : Memory) (a : Args) (f : Memory) (n : Nat) (bs : List Byte) : Prop where
  frame : ∀ p, ¬Writable a p → f p = m p
  le : n ≤ count a
  rest : (text a).drop n = bs
  bytes : ∀ i < n, f (addr (dst a+i)) = (text a)[i]!

theorem start (m : Memory) (a : Args) : Progress m a m 0 (text a) :=
  ⟨fun _ _ => rfl, Nat.zero_le _,rfl, fun _ h => False.elim (by omega)⟩

theorem Progress.readOctet (h : Progress m a f n bs) (he : Entry m a) (hi : i < 4) :
    f (addr (a.value+i)) = a.ip[i]! := by
  have hb := bounds he
  have hm := inRange (show a.value+8 ≤ 2^64 by omega) (by omega : i < 8)
  rw [h.frame _ (by
    have := he.apart
    unfold Writable Within Apart dst at *
    omega),← he.ipEq,octets,getElem!_pos _ _ (by simpa),List.getElem_map,List.getElem_range]

variable {x : Byte}

theorem Progress.more (h : Progress m a f n (x::bs)) (room : a.used+n < 512) : n < count a := by
  have hl := congrArg List.length h.rest
  rw [List.length_drop,List.length_cons] at hl
  unfold count
  omega

theorem Progress.advance (h : Progress m a f n (x::bs)) (he : Entry m a) (hi : n < count a)
    (byte : g (addr (dst a+n)) = x)
    (keep : ∀ p, p ≠ addr (dst a+n) → g p = f p) : Progress m a g (n+1) bs := by
  have hb := bounds he
  have hm := inRange (show dst a+count a ≤ 2^64 by omega) hi
  refine ⟨fun p hp => (keep p (fun eq => hp (.inr (eq.symm ▸ hm)))).trans (h.frame p hp),
    hi,?_,?_⟩
  · rw [← List.drop_drop,h.rest];rfl
  · intro j hj
    by_cases eq : j = n
    · subst j
      have hl : n < (text a).length := by omega
      have hd := h.rest
      rw [List.drop_eq_getElem_cons hl] at hd
      rw [getElem!_pos (text a) n hl,(List.cons.inj hd).1,byte]
    · rw [keep _ (by
        intro same
        have := congrArg BitVec.toNat same
        unfold addr at this
        rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at this
        omega)]
      exact h.bytes j (by omega)

theorem Progress.done (h : Progress m a f n bs) (stop : bs = [] ∨ 512 ≤ a.used+n) : n = count a := by
  have hl := congrArg List.length h.rest
  rw [List.length_drop] at hl
  have := h.le
  unfold count at *
  rcases stop with eq|hz
  · rw [eq,List.length_nil] at hl;omega
  · omega

theorem Progress.finish (h : Progress m a f n bs) (he : Entry m a) (eq : n = count a)
    (w : Write f a.line (a.used+n) g) : Post m a 0 g := by
  subst n
  have hb := bounds he
  have frame : ∀ p, ¬Writable a p → g p = m p := fun p hp =>
    (w.frame p (fun e => hp (.inl e))).trans (h.frame p hp)
  refine ⟨⟨rfl,?_⟩,frame⟩
  simp only [ref,SeenSize.ethRead_eq,← show ∀ p, u64At m p = readLE m p 8 from fun _ => rfl,
    he.ipEq,he.usedEq]
  refine ⟨w.holds,?_,frame⟩
  intro i hi
  change i < count a at hi
  have hm := inRange (show dst a+count a ≤ 2^64 by omega) hi
  change g (addr (dst a+i)) = (text a)[i]!
  rw [w.frame _ (by unfold Within dst at *;omega),h.bytes _ hi]

theorem cwWithin {base len off j : Nat} (hf : Fits base len) (le : off+8 ≤ len)
    (hj : j < 8) : Within base len (addr (base+off) + addr j) := by
  unfold Fits at hf
  unfold Within addr
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def Access (a : Args) (write : Bool) (p : Address) : Prop :=
  ∀ j : Nat, j < 8 → if write then Writable a (p + addr j) else Readable a (p + addr j)


end Lantern.Reference.AppLineIp4
