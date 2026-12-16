import LanternReference.ProduceCopyBits
import EthLib.Consensus.ForkChoice.Handlers

namespace Lantern.Reference.PtcVote

open Lantern.Models Lantern.Contract
open EthLib.Consensus (ptcPositions setPtcVotes PayloadTimelinessCommittee)
open ProduceAttBits (toEthLibPreset)
open ProduceCopyBits (inRange cwWithin)
set_option maxHeartbeats 900000

structure Args where
  preset : Preset
  node : Nat
  ptc : Nat
  vote : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.node,a.ptc,a.vote,a.out]

def size (a : Args) := (toEthLibPreset a.preset).PTC_SIZE.toNat
def span (a : Args) := size a / 8
def extent (a : Args) := 320 + 4 * span a
def base (a : Args) (k : Nat) := a.node + 288 + k * span a
def loc (a : Args) (k i : Nat) := base a k + i/8

def key (m : Memory) (a : Args) := u64At m a.vote
def present (m : Memory) (a : Args) := u64At m (a.vote+8)
def available (m : Memory) (a : Args) := u64At m (a.vote+16)
def record (m : Memory) (a : Args) := u64At m (a.vote+24)
def member (m : Memory) (a : Args) (i : Nat) := u64At m (a.ptc+i*8)
def bit (m : Memory) (a : Args) (k i : Nat) := (m (addr (loc a k i))).getLsbD (i%8)
def flag (m : Memory) (a : Args) (k : Nat) : Bool :=
  if k = 1 then decide (present m a ≠ 0)
  else if k = 3 then decide (available m a ≠ 0) else true

def Inputs (a : Args) (p : Address) := Within a.ptc (size a * 8) p ∨ Within a.vote 32 p
def StateBytes (a : Args) (p : Address) := Within a.node (extent a) p
def Fields (a : Args) (p : Address) := Within (a.node+288) (4 * span a) p
def Readable (a : Args) (p : Address) := Inputs a p ∨ StateBytes a p
def Writable (a : Args) (p : Address) := StateBytes a p ∨ Within a.out 8 p

structure Entry (m : Memory) (a : Args) : Prop where
  nodeFit : Fits a.node (extent a)
  ptcFit : Fits a.ptc (size a * 8)
  voteFit : Fits a.vote 32
  outFit : Fits a.out 8
  nodeAligned : a.node % 8 = 0
  ptcAligned : a.ptc % 8 = 0
  voteAligned : a.vote % 8 = 0
  outAligned : a.out % 8 = 0
  nodePtc : Apart a.node (extent a) a.ptc (size a * 8)
  nodeVote : Apart a.node (extent a) a.vote 32
  outPtc : Apart a.out 8 a.ptc (size a * 8)
  outVote : Apart a.out 8 a.vote 32
  outNode : Apart a.out 8 a.node (extent a)
  hasPayload : present m a ≤ 1
  hasBlobs : available m a ≤ 1
  enable : record m a ≤ 1

def committee (m : Memory) (a : Args) : PayloadTimelinessCommittee (toEthLibPreset a.preset) :=
  Vector.ofFn fun i => UInt64.ofNat (member m a i.val)

def positions (m : Memory) (a : Args) : List (Fin (size a)) :=
  ptcPositions (committee m a) (UInt64.ofNat (key m a))

def votes (m : Memory) (a : Args) (k : Nat) : Vector (Option Bool) (size a) :=
  Vector.ofFn fun i => if bit m a k i.val then some (bit m a (k+1) i.val) else none

def update (m : Memory) (a : Args) (k : Nat) :=
  if record m a = 0 then votes m a k
  else setPtcVotes (votes m a k) (positions m a) (flag m a (k+1))

def ref (m : Memory) (a : Args) (f : Memory) :=
  HoldsU64 f a.out (positions m a).length ∧
  votes f a 0 = update m a 0 ∧ votes f a 2 = update m a 2 ∧
  (∀ k < 4, ∀ i : Fin (size a), bit f a k i.val =
    if record m a ≠ 0 ∧ i ∈ positions m a then flag m a k else bit m a k i.val) ∧
  ∀ p, ¬Fields a p → ¬Within a.out 8 p → f p = m p

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ ref m a f

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "lantern_ptc_vote"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ => StateBytes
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

theorem sizes (a : Args) : size a = 8 * span a ∧ 2 ≤ span a ∧ span a ≤ 64 := by
  unfold span size
  cases a.preset <;> decide

theorem selected (m : Memory) (a : Args) (i : Fin (size a)) :
    i ∈ positions m a ↔ member m a i.val = key m a := by
  have lookup (n : Nat) (j : Fin n) (v : Fin n → UInt64) (q : UInt64) :
      j ∈ ((List.finRange n).filter (fun k => decide ((Vector.ofFn v)[k] = q))) ↔ v j = q := by
    simp [List.mem_finRange]
  refine (lookup (size a) i (fun j => UInt64.ofNat (member m a j.val)) (UInt64.ofNat (key m a))).trans ?_
  constructor
  · intro h
    have eq := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat_of_lt' (show member m a i.val < 2^64 from SeenSize.u64At_lt ..),
      UInt64.toNat_ofNat_of_lt' (show key m a < 2^64 from SeenSize.u64At_lt ..)] at eq
    exact eq
  · exact congrArg UInt64.ofNat

def count (m : Memory) (a : Args) (i : Nat) :=
  ((positions m a).filter (fun j => j.val < i)).length

theorem countStep (m : Memory) (a : Args) {i : Nat} (hi : i < size a) :
    count m a (i+1) = count m a i + (if member m a i = key m a then 1 else 0) := by
  have nd : (positions m a).Nodup := by
    unfold positions ptcPositions
    exact (List.filter_sublist).nodup (List.nodup_finRange _)
  have x := selected m a ⟨i,hi⟩
  have lemma (xs : List (Fin (size a))) (h : xs.Nodup) :
      (xs.filter (fun j => j.val < i+1)).length = (xs.filter (fun j => j.val < i)).length +
        (if (⟨i,hi⟩ : Fin (size a)) ∈ xs then 1 else 0) := by
    induction xs with
    | nil => simp
    | cons y ys ih =>
      obtain ⟨ne,nd'⟩ := List.nodup_cons.mp h
      have z := ih nd'
      simp only [List.filter_cons,List.mem_cons]
      by_cases same : y.val = i
      · have ye : (⟨i,hi⟩ : Fin (size a)) = y := by ext;exact same.symm
        rw [ye] at z ⊢
        simp [same,ne,z]
      · have neq : (⟨i,hi⟩ : Fin (size a)) ≠ y := fun h => same (congrArg Fin.val h.symm)
        simp only [neq,false_or]
        have he : decide (y.val < i+1) = decide (y.val < i) := by simp;omega
        rw [he]
        split <;> simp only [List.length_cons,z] <;> omega
  unfold count
  rw [lemma _ nd]
  simp only [x]

theorem countEnd (m : Memory) (a : Args) :
    count m a (size a) = (positions m a).length := by
  unfold count
  rw [List.filter_eq_self.mpr (by intro i _;exact decide_eq_true i.isLt)]

theorem voted {n : Nat} (xs : List (Fin n)) (v : Vector (Option Bool) n) (b : Bool) (j : Fin n) :
    (setPtcVotes v xs b)[j] = if j ∈ xs then some b else v[j] := by
  induction xs generalizing v with
  | nil => simp [setPtcVotes]
  | cons i xs ih =>
    change (setPtcVotes (v.set i.val (some b) _) xs b)[j] = _
    rw [ih]
    by_cases eq : i = j
    · subst i;simp
    · have ne : i.val ≠ j.val := fun h => eq (Fin.ext h)
      simp [Ne.symm eq,ne]


theorem countBound (m : Memory) (a : Args) (i : Nat) : count m a i ≤ size a := by
  have sub : (positions m a).length ≤ (List.finRange (size a)).length :=
    List.length_filter_le _ _
  exact Nat.le_trans (List.length_filter_le _ _) (by simpa using sub)

theorem countZero (m : Memory) (a : Args) : count m a 0 = 0 := by simp [count]

theorem nodeField {q : Address} (hp : Fields a q) : StateBytes a q := by
  unfold StateBytes Fields Within extent at *;omega

theorem field (he : Entry m a) {i k : Nat} (hi : i < size a) (hk : k < 4) :
    Fields a (addr (loc a k i)) ∧ (addr (loc a k i)).toNat = loc a k i := by
  have hs := sizes a
  have f := he.nodeFit
  have l : k * span a ≤ 3 * span a := Nat.mul_le_mul_right _ (by omega)
  unfold Fits extent at f
  unfold Fields Within addr loc base
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem memberAt (he : Entry m a) {i : Nat} (hi : i < size a)
    (eq : ∀ q, Inputs a q → f q = m q) : member f a i = member m a i := by
  exact GetMaxPayloadGasLimit.u64At_congr fun j hj =>
    eq _ (.inl (inRange he.ptcFit (by omega : i*8+j < size a*8) |>.elim
      (fun l u => by rw [Nat.add_assoc];exact ⟨l,u⟩)))

def mask (i : Nat) : BitVec 8 := (1 : BitVec 8) <<< (i%8)
def replace (b : Bool) (i : Nat) (x : BitVec 8) : BitVec 8 :=
  if b then x ||| mask i else x &&& ~~~(mask i)

theorem replaceBit (x : BitVec 8) (b : Bool) (i j : Nat) :
    (replace b i x).getLsbD (j%8) =
      if j%8 = i%8 then b else x.getLsbD (j%8) := by
  have u : (mask i).getLsbD (j%8) = decide (j%8 = i%8) := by
    rw [mask,BitVec.getLsbD_shiftLeft,show (1 : BitVec 8) = 1#8 from rfl,BitVec.getLsbD_one]
    by_cases eq : j%8 = i%8
    · simp [eq,Nat.mod_lt _ (by decide : 0 < 8)]
    by_cases lt : j%8 < i%8
    · simp [lt,eq]
    · simp [eq,show j%8-i%8 ≠ 0 by omega]
  cases b
  · rw [replace,ite_eq_right (by decide),BitVec.getLsbD_and,BitVec.getLsbD_not,u]
    by_cases e : j%8 = i%8 <;> simp [e,Nat.mod_lt _ (by decide : 0 < 8)]
  · rw [replace,ite_eq_left rfl,BitVec.getLsbD_or,u]
    by_cases e : j%8 = i%8 <;> simp [e]

structure Changed (a : Args) (k i : Nat) (b : Bool) (f g : Memory) : Prop where
  value : g (addr (loc a k i)) = replace b i (f (addr (loc a k i)))
  frame : ∀ x, x ≠ addr (loc a k i) → g x = f x

variable {i k : Nat} {b : Bool}

theorem Changed.frameFields (he : Entry m a) (hi : i < size a) (hk : k < 4)
    (h : Changed a k i b f g) (p) (hp : ¬Fields a p) : g p = f p :=
  h.frame p (by rintro rfl;exact hp (field he hi hk).1)

theorem Changed.again {t : Memory} (x : Changed a k i false f g) (y : Changed a k i true g t) :
    Changed a k i true f t := by
  refine ⟨?_,fun p hp => (y.frame p hp).trans (x.frame p hp)⟩
  rw [y.value,x.value]
  generalize f _ = z
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [replace,Bool.false_eq_true,↓reduceIte,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not]
  cases (mask i).getLsbD j <;> simp [hj]

theorem Changed.bitAt (he : Entry m a) (hi : i < size a) (hk : k < 4)
    (h : Changed a k i b f g) {l j : Nat} (hl : l < 4) (hj : j < size a) :
    bit g a l j = if l = k ∧ j = i then b else bit f a l j := by
  have hs := sizes a
  unfold bit
  by_cases same : addr (loc a l j) = addr (loc a k i)
  · have eq := congrArg BitVec.toNat same
    rw [(field he hj hl).2,(field he hi hk).2] at eq
    have keys : l = k ∧ j/8 = i/8 := by
      unfold loc base at eq
      have ll : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      have kk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases ll with rfl|rfl|rfl|rfl <;> rcases kk with rfl|rfl|rfl|rfl <;> omega
    rw [same,h.value,replaceBit]
    simp only [show (j%8 = i%8) = (l = k ∧ j = i) by apply propext;omega]
  · rw [h.frame _ same,ite_eq_right (by rintro ⟨rfl,rfl⟩;exact same rfl)]

structure Progress (m : Memory) (a : Args) (f : Memory) (n : Nat) : Prop where
  frame : ∀ q, ¬Fields a q → f q = m q
  values : ∀ k < 4, ∀ j < size a, bit f a k j =
    if j < n ∧ member m a j = key m a ∧ record m a ≠ 0 then flag m a k else bit m a k j

theorem start (m : Memory) (a : Args) : Progress m a m 0 :=
  ⟨fun _ _ => rfl,by simp⟩

theorem Progress.inputs (he : Entry m a) (h : Progress m a f i) (q) (hq : Inputs a q) : f q = m q := by
  apply h.frame
  intro inField
  have w := nodeField inField
  have hp := he.nodePtc
  have hv := he.nodeVote
  unfold Inputs StateBytes Within Apart at *
  omega

theorem Progress.skip (h : Progress m a f i) (miss : member m a i ≠ key m a ∨ record m a = 0) :
    Progress m a f (i+1) := by
  refine ⟨h.frame,?_⟩
  intro k hk j hj
  rw [h.values k hk j hj]
  by_cases eq : j = i
  · subst j;rcases miss with ne|no <;> simp_all
  · simp only [show (j < i + 1) = (j < i) by apply propext;omega]

theorem Progress.applyVote (he : Entry m a) (h : Progress m a f i) (hi : i < size a)
    (same : member m a i = key m a) (yes : record m a ≠ 0)
    {u v w : Memory}
    (t : Changed a 0 i true f u) (d : Changed a 2 i true u v)
    (p : Changed a 1 i (decide (present m a ≠ 0)) v w)
    (z : Changed a 3 i (decide (available m a ≠ 0)) w g) :
    Progress m a g (i+1) := by
  constructor
  · intro q hq
    rw [z.frameFields he hi (by decide) q hq,p.frameFields he hi (by decide) q hq,
      d.frameFields he hi (by decide) q hq,t.frameFields he hi (by decide) q hq,h.frame q hq]
  intro k hk j hj
  rw [z.bitAt he hi (by decide) hk hj,p.bitAt he hi (by decide) hk hj,
    d.bitAt he hi (by decide) hk hj,t.bitAt he hi (by decide) hk hj,h.values k hk j hj]
  by_cases eq : j = i
  · subst j
    have kk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases kk with rfl|rfl|rfl|rfl <;> simp [flag,same,yes]
  · simp [eq,show (j < i + 1) = (j < i) by apply propext;omega]


theorem getVote (m : Memory) (a : Args) (k : Nat) (z : Fin (size a)) :
    (votes m a k)[z] = if bit m a k z.val then some (bit m a (k+1) z.val) else none := by
  unfold votes; exact Vector.getElem_ofFn z.isLt

theorem after (he : Entry m a) (h : Progress m a f (size a))
    (w : ProduceCopyBits.Write f a.out (count m a (size a)) g) : Post m a 0 g := by
  have bits (k : Nat) (hk : k < 4) (i : Fin (size a)) :
      bit g a k i.val = if record m a ≠ 0 ∧ i ∈ positions m a then flag m a k else bit m a k i.val := by
    have ext := nodeField (field he i.isLt hk).1
    have no : ¬Within a.out 8 (addr (loc a k i.val)) := by
      have e := he.outNode
      unfold StateBytes Within Apart at *;omega
    unfold bit
    rw [w.frame _ no]
    change bit f a k i.val = _
    rw [h.values _ hk _ i.isLt]
    simp only [i.isLt,selected,true_and,and_comm,bit]
  have both (k : Nat) (sel : k = 0 ∨ k = 2) (hk : k+1 < 4) : votes g a k = update m a k := by
    apply Vector.ext
    intro j hj
    let z : Fin (size a) := ⟨j,hj⟩
    change (votes g a k)[z] = (update m a k)[z]
    have set : flag m a k = true := by
      rcases sel with rfl|rfl <;> rfl
    unfold update
    by_cases yes : record m a = 0
    · rw [ite_eq_left yes]
      rw [getVote,getVote]
      have b0 := bits k (by omega) z
      have b1 := bits (k+1) hk z
      simp [yes] at b0 b1
      rw [b0,b1]
    · rw [ite_eq_right yes,voted]
      rw [getVote,getVote]
      rw [bits k (by omega) z,bits (k+1) hk z]
      by_cases mem : z ∈ positions m a <;> simp [mem,yes,set]
  have frame (q) (d : ¬Fields a q) (o : ¬Within a.out 8 q) :=
    (w.frame q o).trans (h.frame q d)
  exact ⟨⟨rfl,by rw [← countEnd];exact w.holds,both 0 (by decide) (by decide),both 2 (by decide) (by decide),bits,frame⟩,
    fun q nq => frame q (fun e => nq (.inl (nodeField e))) (fun e => nq (.inr e))⟩


theorem slotVote (_he : Entry m a) {n : Nat} (hn : n+8 ≤ 32) {q}
    (h : Within (a.vote+n) 8 q) : Inputs a q := by
  right
  unfold Within at *
  omega

theorem voteFit (he : Entry m a) {n : Nat} (hn : n+8 ≤ 32) : Fits (a.vote+n) 8 := by
  have b := he.voteFit
  unfold Fits at *
  omega

theorem slotMember {q} (hi : i < size a) (h : Within (a.ptc+i*8) 8 q) : Inputs a q := by
  left
  unfold Within at *
  omega

theorem fitMember (he : Entry m a) (hi : i < size a) : Fits (a.ptc+i*8) 8 := by
  have b := he.ptcFit
  unfold Fits at *
  omega

theorem fitField (he : Entry m a) (hi : i < size a) (hk : k < 4) : Fits (loc a k i) 1 := by
  have t := (field he hi hk).2
  have b := BitVec.isLt (addr (loc a k i))
  unfold Fits
  omega

theorem slotField (he : Entry m a) (hi : i < size a) (hk : k < 4) {q}
    (h : Within (loc a k i) 1 q) : StateBytes a q := by
  have ⟨r,v⟩ := field he hi hk
  have t := nodeField r
  unfold StateBytes Within at *
  omega

theorem countFits (m : Memory) (a : Args) (i : Nat) : count m a i < 2^64 := by
  have := countBound m a i
  have := sizes a
  omega

structure Shared (m f : Memory) (a : Args) : Prop where
  members : ∀ i < size a, member m a i = member f a i
  keys : key m a = key f a
  payload : present m a = present f a
  data : available m a = available f a
  apply : record m a = record f a

theorem shared (he : Entry m a)
    (hm : ∀ q, spec.readable m a q → ¬spec.secret m a q → m q = f q) :
    Shared m f a := by
  have eq (q) (hq : Inputs a q) : m q = f q := hm q (.inl hq) (by exact id)
  have atOff (n : Nat) (hn : n+8 ≤ 32) : u64At m (a.vote+n) = u64At f (a.vote+n) :=
    GetMaxPayloadGasLimit.u64At_congr fun j hj =>
      eq _ (slotVote he hn (inRange (voteFit he hn) hj))
  exact ⟨fun j hj => (memberAt he hj (f := f) (fun q hq => (eq q hq).symm)).symm,
    atOff 0 (by decide),atOff 8 (by decide),atOff 16 (by decide),atOff 24 (by decide)⟩

theorem masked (x : BitVec 8) (i : Nat) (b : Bool) :
    (x &&& ~~~(mask i)) ||| (if b then mask i else 0) = replace b i x := by
  cases b <;> simp [replace]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases (mask i).getLsbD j <;> simp [hj]

end Lantern.Reference.PtcVote
