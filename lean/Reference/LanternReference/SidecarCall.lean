import LanternReference.VerifyDataColumnSidecar

namespace Lantern.Reference.VerifyDataColumnSidecar

open Lantern.Contract Lantern.Models
open GetBlobParameters (configAt configSize blobEntryEpoch blobEntryLimit blobScheduleCount blobScheduleMax)

variable {a : Args} {m n : Memory}

private theorem readLE_eq_of_within (m1 m2 : Lantern.Reference.Memory) (a k : Nat)
    (h : ∀ j < k, m1 (BitVec.ofNat 64 (a + j)) = m2 (BitVec.ofNat 64 (a + j))) :
    readLE m1 a k = readLE m2 a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    unfold readLE byteAt
    have h0 : m1 (BitVec.ofNat 64 a) = m2 (BitVec.ofNat 64 a) := by simpa using h 0 (by omega)
    rw [h0]; congr 1
    rw [ih (a + 1) (fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show a + 1 + j = a + (j + 1) from by omega])]


theorem u64_same {start bytes off : Nat}
    (fits : Fits start bytes) (h : ∀ p, Within start bytes p → m p = n p) (lt : off + 8 ≤ bytes) :
    u64At m (start+off) = u64At n (start+off) := by
  apply readLE_eq_of_within
  intro j hj
  apply h
  unfold Fits at fits
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

structure SameSchedule (m n : Memory) (b : Nat) : Prop where
  count : blobScheduleCount m b = blobScheduleCount n b
  first : ∀ i, i < blobScheduleCount m b → blobEntryEpoch m b i = blobEntryEpoch n b i
  config : configAt m b = configAt n b

theorem schedule (e : Entry m a) (hf : a.era = .fulu)
    (h : ∀ p, Within a.source configSize p → m p = n p) : SameSchedule m n a.source := by
  have fit : Fits a.source configSize := by simpa only [sourceBytes,hf,ite_true] using e.sourceFit
  have get := fun (off : Nat) (lt : off+8 ≤ configSize) => u64_same fit h lt
  have cnt : blobScheduleCount m a.source = blobScheduleCount n a.source := get 400 (by decide)
  have maxn : blobScheduleCount m a.source ≤ 32 := e.count hf
  have first : ∀ i, i < blobScheduleCount m a.source → blobEntryEpoch m a.source i = blobEntryEpoch n a.source i := by
    intro i hi
    unfold blobEntryEpoch
    rw [Nat.add_assoc]
    exact get _ (by unfold GetBlobParameters.blobScheduleOffset configSize; omega)
  have lm : ∀ i, i < blobScheduleCount m a.source → blobEntryLimit m a.source i = blobEntryLimit n a.source i := by
    intro i hi
    unfold blobEntryLimit
    simp only [Nat.add_assoc]
    exact get _ (by unfold GetBlobParameters.blobScheduleOffset configSize; omega)
  have list : GetBlobParameters.blobScheduleList m a.source = GetBlobParameters.blobScheduleList n a.source := by
    unfold GetBlobParameters.blobScheduleList
    rw [← cnt]
    apply List.map_congr_left
    intro i hi
    have lt := List.mem_range.mp hi
    rw [first i lt,lm i lt]
  refine ⟨cnt,first,?_⟩
  unfold configAt
  rw [list,get _ (by unfold GetBlobParameters.electraForkEpochOffset configSize; decide),
    get _ (by unfold GetBlobParameters.maxBlobsPerBlockElectraOffset configSize; decide)]

def params (a : Args) (tmp : Nat) : GetBlobParameters.Args := ⟨tmp,a.source,tmp+8⟩

theorem enter (e : Entry m a) (hf : a.era = .fulu) (s : SameSchedule m n a.source)
    {tmp : Nat} (aligned : tmp % 8 = 0) (fit : Fits tmp 24) (apart : Apart tmp 24 a.source configSize) :
    GetBlobParameters.entry n (params a tmp) := by
  have source : Fits a.source configSize := by simpa only [sourceBytes,hf,ite_true] using e.sourceFit
  unfold GetBlobParameters.entry params
  dsimp only
  refine ⟨aligned,by unfold Fits at *; omega,e.sourceAlign,source,by omega,by unfold Fits at *; omega,
    by unfold Apart; omega,by unfold Apart at *; omega,s.count ▸ e.count hf,?_⟩
  intro i j lt less
  rw [← s.count] at less
  rw [← s.first _ (Nat.lt_trans lt less),← s.first j less]
  exact e.sorted hf _ _ lt less

theorem returned (hf : a.era = .fulu) (s : SameSchedule m n a.source)
    {tmp st : Nat} {f : Memory} (ep : u64At n tmp = epoch m a)
    (ok : GetBlobParameters.result n (params a tmp) st f) :
    st = Status.OK ∧ HoldsU64 f (tmp+16) (limit m a) := by
  refine ⟨ok.1,?_⟩
  have val := ok.2.2
  unfold GetBlobParameters.ref params at val
  dsimp only at val
  rw [ep,← s.config] at val
  simpa only [limit,cfg,hf,ite_true] using val


inductive Route where
  | indexHigh | empty | mismatch | badProofs | valid
  deriving DecidableEq

def route (m : Memory) (a : Args) : Route :=
  if index m a < 128 then
    if cells m a = 0 then .empty
    else if cells m a = commits m a then
      if cells m a = proofs m a then .valid else .badProofs
    else .mismatch
  else .indexHigh

theorem result_gloas (e : Entry m a) (hf : a.era = .gloas) :
    (ref m a).toNat = if route m a = .valid then 1 else 0 := by
  rw [ref_eq_shape e]
  simp only [route,shape,hf,reduceCtorEq,ite_false]
  split
  · rename_i hi
    split
    · rename_i hz
      by_cases cm : commits m a = 0 <;> simp [hi,hz,cm,Ne.symm]
    · rename_i nz
      split
      · rename_i eq
        rw [← eq]
        split <;> simp_all
      · rename_i ne
        simp [hi,ne]
  · rename_i hi
    simp [hi]

def gloasSpec : Spec Args :=
  { spec with entry := fun m a => a.era = .gloas ∧ Entry m a
              callees := []
              stackBound := fun isa _ _ => GetBlobParameters.stackBytes isa }

theorem sameRoute (e : Entry m a) (hf : a.era = .gloas)
    (h : ∀ p, readable m a p → m p = n p) : route m a = route n a := by
  have sc := fun off le => u64_same (off := off) e.sideFit (fun p hp => h p (.inl hp)) le
  have src := fun off le => u64_same (off := off) e.sourceFit (fun p hp => h p (.inr hp)) le
  have size : sideBytes a = 48 := by simp [sideBytes,hf]
  have bytes : sourceBytes a = 216 := by simp [sourceBytes,hf]
  simp only [route,index,cells,commits,proofs,hf,reduceCtorEq,ite_false,sc 8 (by omega),
    sc 24 (by omega),sc 40 (by omega),src 208 (by omega)]


abbrev ControlTrace (contract : Spec Args) (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), contract.entry m₁ a → contract.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂


inductive Outcome where
  | high | empty | excess | mismatch | badProofs | valid
  deriving DecidableEq

def outcome (m : Memory) (a : Args) : Outcome :=
  if index m a < 128 then
    if commits m a = 0 then .empty
    else if commits m a ≤ limit m a then
      if cells m a = commits m a then
        if proofs m a = commits m a then .valid else .badProofs
      else .mismatch
    else .excess
  else .high

def fuluSpec : Spec Args :=
  { spec with entry := fun m a => a.era = .fulu ∧ Entry m a
              stackBound := fun isa _ _ => if isa = .x86_64 then 72 else 128 }

theorem result_fulu (e : Entry m a) (hf : a.era = .fulu) :
    (ref m a).toNat = if outcome m a = .valid then 1 else 0 := by
  rw [ref_eq_shape e]
  simp only [outcome,shape,hf,ite_true]
  split
  · rename_i hi
    split
    · rename_i hz; simp [hz]
    · rename_i nz
      split
      · rename_i lt
        split
        · rename_i eq
          split
          · rename_i yes; simp [hi,nz,lt,eq,yes]
          · rename_i no; simp [hi,nz,lt,eq,Ne.symm no]
        · rename_i ne; simp [ne]
      · rename_i gt; simp [gt]
  · rename_i hi; simp [hi]

theorem sourceSize (hf : a.era = .fulu) : sourceBytes a = configSize := by simp [sourceBytes,hf]
theorem sideSize (hf : a.era = .fulu) : sideBytes a = 72 := by simp [sideBytes,hf]

theorem sameInputs (e : Entry m a) (hf : a.era = .fulu)
    (h : ∀ p, readable m a p → m p = n p) :
    epoch m a = epoch n a ∧ SameSchedule m n a.source ∧ outcome m a = outcome n a := by
  have size := sideSize hf
  have sc := fun off le => u64_same (off := off) e.sideFit (fun p hp => h p (.inl hp)) le
  have cfgEq := schedule e hf (n := n) (fun p hp => h p (.inr (by rw [sourceSize hf];exact hp)))
  have ep : epoch m a = epoch n a := by simp only [epoch,slot,sc 64 (by omega)]
  refine ⟨ep,cfgEq,?_⟩
  simp only [outcome,index,cells,commits,proofs,hf,ite_true,sc 8 (by omega),sc 24 (by omega),
    sc 40 (by omega),sc 56 (by omega),limit,cfg,ep,cfgEq.config]

theorem epochShift (m : Memory) (a : Args) :
    addr (slot m a) >>> ComputeEpochAtSlot.log2SlotsPerEpoch a.preset = addr (epoch m a) := by
  have bound : slot m a < 2^64 := GetBlobParameters.u64At_lt _ _
  have small := ComputeEpochAtSlot.ref_lt a.preset _ bound
  unfold epoch
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt small,ComputeEpochAtSlot.ref_eq_shift _ _ bound]

theorem limit_lt (m : Memory) (a : Args) : limit m a < 2^64 := UInt64.toNat_lt _

theorem scheduledResult (hf : a.era = .fulu) (s : SameSchedule m n a.source)
    {tmp st : Nat} {f : Memory} (ep : u64At n tmp = epoch m a)
    (h : GetBlobParameters.entry n (params a tmp))
    (ok : st = Status.OK)
    (first : HoldsU64 f (tmp+8) (GetBlobParameters.scanSchedule n a.source (u64At n tmp)
        (blobScheduleCount n a.source)).1)
    (last : HoldsU64 f (tmp+8+8) (GetBlobParameters.scanSchedule n a.source (u64At n tmp)
        (blobScheduleCount n a.source)).2) :
    HoldsU64 f (tmp+16) (limit m a) :=
  (returned hf s ep (st := st) (f := f) ((GetBlobParameters.result_iff_scan
    h.2.2.2.2.2.2.2.2.2).mpr ⟨ok,first,last⟩)).2



end Lantern.Reference.VerifyDataColumnSidecar
