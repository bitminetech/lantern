import LanternReference.SeenProbe
import LanternReference.ProduceCopyBits

namespace Lantern.Reference.SeenSuperset

open Lantern.Models Lantern.Contract
open EthLib.Serialization.Ssz
open SeenKeyRoom (readWord readWord_nat)
open ProduceCopyBits (packed)

structure Args where
  preset : Preset
  seen : Nat
  extent : Nat
  selector : Nat
  root : Nat
  bits : Nat
  out : Nat
  size : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.seen,a.selector,a.root,a.bits,a.out]
def span (a : Args) := (a.size+7)/8
def count (m : Memory) (a : Args) := u64At m (a.seen+32)
def table (m : Memory) (a : Args) := a.seen + u64At m (a.seen+24)
def row (m : Memory) (a : Args) (i : Nat) := table m a + i*320
def prior (m : Memory) (a : Args) (i j : Nat) := m (addr (row m a i+64+j))
def query (m : Memory) (a : Args) (j : Nat) := m (addr (a.bits+j))
def same (m : Memory) (a : Args) (i : Nat) (j q : Nat) :=
  u64At m (row m a i+j) = u64At m q

def KeyMatch (m : Memory) (a : Args) (i : Nat) :=
  same m a i 0 a.selector ∧ same m a i 40 (a.selector+8) ∧
  same m a i 48 (a.selector+16) ∧ same m a i 8 a.root ∧
  same m a i 16 (a.root+8) ∧ same m a i 24 (a.root+16) ∧ same m a i 32 (a.root+24)

def Matches (m : Memory) (a : Args) (i : Nat) :=
  KeyMatch m a i ∧ same m a i 56 (a.selector+24)

def missing (m : Memory) (a : Args) (i j : Nat) := query m a j &&& ~~~prior m a i j
def Covers (m : Memory) (a : Args) (i : Nat) := ∀ j < span a, missing m a i j = 0

structure Entry (m : Memory) (a : Args) : Prop where
  geom : SeenKeyRoom.SeenGeometry m a.seen a.extent
  selAlign : a.selector % 8 = 0
  rootAlign : a.root % 8 = 0
  bitsAlign : a.bits % 8 = 0
  outAlign : a.out % 8 = 0
  selFit : Fits a.selector 32
  rootFit : Fits a.root 32
  bitsFit : Fits a.bits (span a)
  outFit : Fits a.out 8
  sepSeen : Apart a.seen a.extent a.out 8
  sepSel : Apart a.selector 32 a.out 8
  sepRoot : Apart a.root 32 a.out 8
  sepBits : Apart a.bits (span a) a.out 8
  sizeEq : u64At m (a.selector+24) = a.size
  stored : ∀ i < count m a, u64At m (row m a i+56) ≤ 2048
  padding : ∀ j < span a, ∀ k < 8, a.size ≤ j*8+k → (query m a j).getLsbD k = false

def Readable (a : Args) (p : Address) :=
  Within a.seen a.extent p ∨ Within a.selector 32 p ∨ Within a.root 32 p ∨ Within a.bits (span a) p
def Writable (a : Args) (p : Address) := Within a.out 8 p

def decode (b : Nat → BitVec 8) (n : Nat) := (unpackBits (packed b ((n+7)/8)) n).toList

/-- Keep the entire history for the chosen key, including prior lists
whose lengths differ. EthLib handles length comparisons and inclusion. -/
def history (m : Memory) (a : Args) : List (List Bool) := by
  letI : ∀ i, Decidable (KeyMatch m a i) := fun i => by unfold KeyMatch same; infer_instance
  exact ((List.range (count m a)).filter (fun i => decide (KeyMatch m a i))).map fun i =>
    decode (prior m a i) (readWord m (row m a i+56)).toNat

def ref (m : Memory) (a : Args) :=
  if EthLib.Consensus.isNonStrictSuperset (history m a)
      (decode (query m a) (readWord m (a.selector+24)).toNat) then 1 else 0

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ HoldsU64 f a.out (ref m a)

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "lantern_seen_superset"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ => Writable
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

variable {m f : Memory} {a : Args} {i j : Nat}

@[simp] theorem decode_length (b n) : (decode b n).length = n := by
  simp [decode,unpackBits]

theorem decode_bit (b n) (h : i < n) :
    (decode b n)[i]? = some ((b (i/8)).getLsbD (i%8)) := by
  simp [decode,unpackBits,h]
  have hb : i/8 < (packed b ((n+7)/8)).size := by simp [packed,ByteArray.size];omega
  rw [getElem?_pos (packed b ((n+7)/8)) (i/8) hb]
  simp [packed,ByteArray.getElem_eq_getElem_data]
  exact ProduceCopyBits.byte _ _ (by omega)

theorem inclusion (b c : Nat → BitVec 8) (n : Nat) :
    ((decode b n).zip (decode c n)).all (fun (x,y) => !y || x) = true ↔
    ∀ k < n, (c (k/8)).getLsbD (k%8) = true → (b (k/8)).getLsbD (k%8) = true := by
  have imp : ∀ x y : Bool, (!y || x) = true ↔ (y = true → x = true) := by decide
  rw [List.all_eq_true]
  constructor
  · intro h k hk
    have z := h ((b (k/8)).getLsbD (k%8), (c (k/8)).getLsbD (k%8))
      (List.mem_iff_getElem?.mpr ⟨k,List.getElem?_zip_eq_some.mpr
        ⟨decode_bit _ _ hk, decode_bit _ _ hk⟩⟩)
    exact (imp _ _).mp z
  · rintro h ⟨x,y⟩ hz
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hz
    have lt : k < n := by
      by_cases h' : n ≤ k
      case neg => omega
      rw [List.getElem?_eq_none (by simp [h'])] at hk
      contradiction
    obtain ⟨hx,hy⟩ := List.getElem?_zip_eq_some.mp hk
    rw [decode_bit _ _ lt] at hx hy
    change _ = some x at hx
    change _ = some y at hy
    rw [← Option.some.inj hx,← Option.some.inj hy]
    exact (imp _ _).mpr (h k lt)

theorem covers_iff (he : Entry m a) (i : Nat) :
    ((decode (prior m a i) a.size).zip (decode (query m a) a.size)).all
      (fun (x,y) => !y || x) = true ↔ Covers m a i := by
  rw [inclusion]
  constructor
  · intro h j hj
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    by_cases hq : (query m a j).getLsbD k = true
    · have hn : j*8+k < a.size := by
        by_cases hm : a.size ≤ j*8+k
        · rw [he.padding j hj k hk hm] at hq
          contradiction
        · omega
      have hb := h (j*8+k) hn
      rw [show (j*8+k)/8 = j by omega, show (j*8+k)%8 = k by omega] at hb
      simp [missing,hq,hb hq,hk]
    · simp [missing,hq]
  · intro h k hk hq
    have eq := congrArg (fun x : BitVec 8 => x.getLsbD (k%8)) (h (k/8) (by unfold span;omega))
    simpa [missing,hq,show k%8 < 8 by omega] using eq

def Hit (m : Memory) (a : Args) := ∃ i < count m a, Matches m a i ∧ Covers m a i

set_option maxHeartbeats 600000 in
theorem ref_eq (he : Entry m a) :
    ref m a = 1 ↔ Hit m a := by
  unfold ref
  have flag : ∀ b : Bool, (if b then 1 else 0 : Nat) = 1 ↔ b = true := by decide
  rw [flag]
  simp only [
    EthLib.Consensus.isNonStrictSuperset, history, List.any_eq_true, List.mem_map,
    List.mem_filter, List.mem_range, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
    decode_length, readWord_nat]
  constructor
  · rintro ⟨_,⟨i,⟨hi,hk⟩,rfl⟩,hl,h⟩
    rw [decode_length] at hl
    refine ⟨i,hi,⟨hk,hl⟩,(covers_iff he _).mp ?_⟩
    rwa [hl,he.sizeEq] at h
  · rintro ⟨i,hi,⟨hk,hl⟩,h⟩
    refine ⟨_,⟨i,⟨hi,hk⟩,rfl⟩,?_,?_⟩
    · rw [decode_length];exact hl
    unfold same at hl
    rw [hl,he.sizeEq]
    exact (covers_iff he _).mpr h
instance (m a i j q) : Decidable (same m a i j q) := by unfold same; infer_instance
instance (m a i) : Decidable (Matches m a i) := by unfold Matches KeyMatch; infer_instance

theorem match_iff : Matches m a i ↔
    same m a i 0 a.selector ∧ same m a i 40 (a.selector+8) ∧
    same m a i 48 (a.selector+16) ∧ same m a i 56 (a.selector+24) ∧
    same m a i 8 a.root ∧ same m a i 16 (a.root+8) ∧
    same m a i 24 (a.root+16) ∧ same m a i 32 (a.root+24) := by
  exact ⟨fun ⟨⟨u,v,w,r⟩,l⟩ => ⟨u,v,w,l,r⟩,fun ⟨u,v,w,l,r⟩ => ⟨⟨u,v,w,r⟩,l⟩⟩

theorem Entry.bounds (he : Entry m a) :
    a.seen + a.extent ≤ 2^64 ∧ 112 ≤ a.extent ∧
    table m a + count m a * 320 ≤ a.seen+a.extent ∧ count m a < 2^64 := by
  have g := he.geom
  refine ⟨g.extentFits,g.fixedFits,?_,SeenSize.u64At_lt ..⟩
  unfold table count
  have b := g.bitsFit
  have c := g.blocksFit
  have d := g.rootsFit
  have e := g.headersFit
  unfold SeenSize.bitsStride at b
  omega

theorem Entry.rowBounds (he : Entry m a) (hi : i < count m a) :
    a.seen ≤ row m a i ∧ row m a i+320 ≤ a.seen+a.extent ∧ row m a i+320 ≤ 2^64 := by
  have h := he.bounds
  unfold row table at *
  omega

theorem Entry.header (he : Entry m a) {j : Nat} (le : j+8 ≤ 112)
    {p : Address} (hw : Within (a.seen+j) 8 p) : Readable a p := by
  left
  have g : 112 ≤ a.extent := he.geom.fixedFits
  unfold Within at *
  omega

theorem Entry.rowByte (he : Entry m a) (hi : i < count m a) (le : j+8 ≤ 320)
    {p : Address} (hw : Within (row m a i+j) 8 p) : Readable a p := by
  left
  have := he.rowBounds hi
  unfold Within at *
  omega

theorem Entry.limit (he : Entry m a) (hi : i < count m a) (hm : Matches m a i) :
    a.size ≤ 2048 ∧ span a ≤ 256 := by
  have eq := hm.2
  unfold same at eq
  have := he.stored i hi
  have := he.sizeEq
  unfold span
  omega

theorem Entry.bitsByte (he : Entry m a) (hj : j < span a) :
    Readable a (addr (a.bits+j)) :=
  Or.inr (Or.inr (Or.inr (ProduceCopyBits.inRange he.bitsFit hj)))

theorem Entry.priorByte (he : Entry m a) (hi : i < count m a) (hm : Matches m a i)
    (hj : j < span a) : Readable a (addr (row m a i+64+j)) := by
  left
  have := he.rowBounds hi
  have := he.limit hi hm
  unfold Within addr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Entry.spanEq (he : Entry m a) (hi : i < count m a) (hm : Matches m a i) :
    (addr (u64At m (a.selector+24)) + 7) >>> (3 : Nat) = addr (span a) := by
  have := he.limit hi hm
  rw [he.sizeEq,show addr a.size + 7 = addr (a.size+7) by unfold addr;rw [BitVec.ofNat_add]; rfl]
  exact ProduceCopyBits.octetIndex (by omega)

inductive Check (m : Memory) (a : Args) (i : Nat) : Nat → Nat → Nat → Prop
  | done : Check m a i (span a) 0 1
  | fail {j : Nat} : j < span a → missing m a i j ≠ 0 → Check m a i j 0 0
  | more {j k v : Nat} : j < span a → missing m a i j = 0 →
      Check m a i (j+1) k v → Check m a i j (k+1) v

inductive Scan (m : Memory) (a : Args) : Nat → List Nat → Nat → Prop
  | done : Scan m a (count m a) [] 0
  | skip {i : Nat} {t v} : i < count m a → ¬Matches m a i → Scan m a (i+1) t v →
      Scan m a i (0::t) v
  | fail {i : Nat} {t v k} : i < count m a → Matches m a i → Check m a i 0 k 0 →
      Scan m a (i+1) t v → Scan m a i (k::t) v
  | hit {i : Nat} {k} : i < count m a → Matches m a i → Check m a i 0 k 1 →
      Scan m a i [k] 1

variable {k v : Nat} {t : List Nat}

theorem checkExists (m a i) {j : Nat} (hj : j ≤ span a) :
    ∃ k v, Check m a i j k v ∧ (v = 0 ∨ v = 1) := by
  by_cases h : j = span a
  · subst j; exact ⟨0,1,.done,.inr rfl⟩
  by_cases b : missing m a i j = 0
  · obtain ⟨k,v,g,hv⟩ := checkExists m a i (j := j+1) (by omega)
    exact ⟨k+1,v,.more (by omega) b g,hv⟩
  exact ⟨0,0,.fail (by omega) b,.inl rfl⟩
termination_by span a-j

theorem scan (m a) {i : Nat} (hi : i ≤ count m a) : ∃ t v, Scan m a i t v := by
  by_cases h : i = count m a
  · subst i; exact ⟨[],0,.done⟩
  obtain ⟨t,v,p⟩ := scan m a (i := i+1) (by omega)
  by_cases hm : Matches m a i
  · obtain ⟨k,b,g,hb⟩ := checkExists m a i (j := 0) (by omega)
    rcases hb with rfl|rfl
    · exact ⟨_,_,.fail (by omega) hm g p⟩
    exact ⟨_,_,.hit (by omega) hm g⟩
  exact ⟨_,_,.skip (by omega) hm p⟩
termination_by count m a-i

theorem Check.correct (p : Check m a i j k v) :
    j+k ≤ span a ∧ (v = 1 ↔ ∀ b, j ≤ b → b < span a → missing m a i b = 0) := by
  induction p with
  | done => exact ⟨by omega,fun _ _ _ _ => by omega,fun _ => rfl⟩
  | fail h hn => exact ⟨by omega,by simp,fun g => False.elim (hn (g _ (by omega) h))⟩
  | @more j k v h hz _ ih =>
    refine ⟨by omega,fun hv b hb bl => ?_,fun g => ih.2.mpr (fun b hb => g b (by omega))⟩
    by_cases e : b = j
    · rwa [e]
    exact ih.2.mp hv b (by omega) bl

theorem Scan.correct (p : Scan m a i t v) :
    (v = 0 ∨ v = 1) ∧ (v = 1 ↔ ∃ b, i ≤ b ∧ b < count m a ∧ Matches m a b ∧ Covers m a b) := by
  induction p with
  | done => exact ⟨.inl rfl,by simp,fun ⟨_,h,l,_⟩ => by omega⟩
  | @skip i t v hi hm _ ih =>
    refine ⟨ih.1,fun h => ?_,fun ⟨b,hb,bl,bm,bg⟩ => ih.2.mpr ⟨b,?_,bl,bm,bg⟩⟩
    · obtain ⟨b,hb,bs⟩ := ih.2.mp h
      exact ⟨b,by omega,bs⟩
    · by_cases e : b = i
      · exact False.elim (hm (e ▸ bm))
      omega
  | @fail i t v k hi hm chk _ ih =>
    refine ⟨ih.1,fun h => ?_,fun ⟨b,hb,bl,bm,bg⟩ => ih.2.mpr ⟨b,?_,bl,bm,bg⟩⟩
    · obtain ⟨b,hb,bs⟩ := ih.2.mp h
      exact ⟨b,by omega,bs⟩
    · by_cases e : b = i
      · subst b
        have := chk.correct.2.mpr (fun j _ => bg j)
        exact False.elim (Nat.zero_ne_one this)
      omega
  | hit hi hm chk =>
    exact ⟨.inr rfl,fun _ => ⟨_,Nat.le_refl _,hi,hm,fun j => chk.correct.2.mp rfl j (Nat.zero_le _)⟩,fun _ => rfl⟩

theorem Scan.result (he : Entry m a) (p : Scan m a 0 t v) : ref m a = v := by
  have eq : v = 1 ↔ Hit m a := by simpa [Hit] using p.correct.2
  rcases p.correct.1 with rfl|rfl
  · have h : ref m a ≠ 1 := fun e => Nat.zero_ne_one (eq.mpr ((ref_eq he).mp e))
    have flag : ∀ b : Bool, (if b then 1 else 0 : Nat) ≠ 1 → (if b then 1 else 0 : Nat) = 0 := by decide
    exact flag _ h
  exact (ref_eq he).mpr (eq.mp rfl)
structure Shared (m f : Memory) (a : Args) : Prop where
  count : SeenSuperset.count m a = SeenSuperset.count f a
  row : ∀ i, SeenSuperset.row m a i = SeenSuperset.row f a i
  same : ∀ i, i < SeenSuperset.count m a → ∀ j, j+8 ≤ 64 → ∀ q,
    (a.selector ≤ q ∧ q+8 ≤ a.selector+32 ∨ a.root ≤ q ∧ q+8 ≤ a.root+32) →
    (SeenSuperset.same m a i j q ↔ SeenSuperset.same f a i j q)
  missing : ∀ i, i < SeenSuperset.count m a → Matches m a i → ∀ j, j < span a →
    SeenSuperset.missing m a i j = SeenSuperset.missing f a i j

theorem shared (he : Entry m a)
    (hm : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = f p) :
    Shared m f a := by
  have read (p : Nat) (hf : Fits p 8) (hr : ∀ q, Within p 8 q → Readable a q) :
      u64At m p = u64At f p := by
    apply GetMaxPayloadGasLimit.readLE_congr
    intro i hi
    apply hm _ (hr _ ?_) (by exact id)
    exact ProduceCopyBits.inRange hf hi
  have hf := he.bounds
  have hj := he.selFit
  have hl := he.rootFit
  unfold Fits at hj hl
  have hd (j : Nat) (le : j+8 ≤ 112) : u64At m (a.seen+j) = u64At f (a.seen+j) :=
    read _ (by unfold Fits; omega) (fun _ => he.header le)
  have hr (i) : row m a i = row f a i := by simp only [row,table,hd 24 (by decide)]
  refine ⟨hd 32 (by decide),hr,?_,?_⟩
  · intro i hi j le q hq
    have := he.rowBounds hi
    have eq : u64At m (row m a i+j) = u64At f (row m a i+j) :=
      read _ (by unfold Fits;omega) (fun _ => he.rowByte hi (by omega))
    rw [same,same,← hr,eq,read q (by unfold Fits;omega) (by
      intro p hp
      right
      unfold Within at *
      omega)]
  · intro i hi hs j hj
    unfold missing prior query
    rw [← hr,hm _ (he.bitsByte hj) (by exact id),hm _ (he.priorByte hi hs hj) (by exact id)]

theorem Shared.matchEq (sh : Shared m f a) (hi : i < SeenSuperset.count m a) :
    Matches m a i ↔ Matches f a i := by
  rw [match_iff,match_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (?_)))))))
  all_goals apply sh.same _ hi <;> first | decide | omega

theorem Check.transfer (p : Check m a i j k v) (sh : Shared m f a)
    (hi : i < count m a) (hs : Matches m a i) : Check f a i j k v := by
  induction p with
  | done => exact .done
  | fail h hn => exact .fail h (by rw [← sh.missing _ hi hs _ h];exact hn)
  | more h hz _ ih => exact .more h (by rw [← sh.missing _ hi hs _ h];exact hz) ih

theorem Scan.transfer (p : Scan m a i t v) (sh : Shared m f a) : Scan f a i t v := by
  induction p with
  | done => rw [sh.count];exact .done
  | skip h hn _ ih => exact .skip (sh.count ▸ h) (fun g => hn ((sh.matchEq h).mpr g)) ih
  | fail h hs chk _ ih => exact .fail (sh.count ▸ h) ((sh.matchEq h).mp hs) (chk.transfer sh h hs) ih
  | hit h hs chk => exact .hit (sh.count ▸ h) ((sh.matchEq h).mp hs) (chk.transfer sh h hs)

end Lantern.Reference.SeenSuperset
