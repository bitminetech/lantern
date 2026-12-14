import LanternReference.PubkeyCacheInit
import LanternReference.SaturatingSub

/-!
Composition of the checked sizer, the external mapping contract, header setup,
and publication in the pubkey arm of `lantern_app_state_cache`.
-/
namespace Lantern.Reference.PubkeyCacheInit.Caller

open Lantern.Models Lantern.Reference
set_option maxHeartbeats 3000000

structure Request where
  preset : Preset
  fork : Fork
  validators : Nat
  sizeSlot : Nat
  configSlot : Nat
  previous : Nat

def Request.sizing (r : Request) : PubkeyCacheSize.Args :=
  ⟨r.preset, r.fork, r.validators, r.sizeSlot⟩

def Request.initializer (r : Request) (cache extent : Nat) : Args :=
  ⟨r.preset, r.fork, r.validators, cache, extent⟩

/-- Successful external mapping gives the app an exclusive, live, writable region
for the requested extent. The region stays live through the header store, the
initializer and publication. The ownership and byte-frame facts are assumptions
on that external operation. -/
structure Mapping (r : Request) (sized mapped : Memory) (cache extent : Nat) : Prop where
  nonnull : 0 < cache
  aligns : cache % 8 = 0
  fits : Fits cache extent
  countApart : Apart r.validators 8 cache extent
  slotApart : Apart r.sizeSlot 8 cache extent
  configApart : Apart r.configSlot 8 cache extent
  frame : ∀ q, ¬Within cache extent q → mapped q = sized q

/-- The app writes one u64 at the start of its fresh allocation. Its local
pending-pointer slot is separate from the input count and the mapped region. -/
structure Header (r : Request) (mapped prepared : Memory) (cache extent : Nat) : Prop where
  word : HoldsU64 prepared cache extent
  count : SameBytes mapped prepared r.validators 8

inductive Outcome
  | fallback (previous : Nat)
  | published (cache extent : Nat)
  deriving DecidableEq, Repr

/-- Control flow of the application arm, with the external mapper abstracted.
Sizing failure and null allocation take the same publication-free continuation. -/
inductive Path (r : Request) (before sized : Memory) : Outcome → Prop
  | sizeError (code : Nat) (checked : PubkeyCacheSize.result before r.sizing code sized)
      (failed : code ≠ Status.OK) : Path r before sized (.fallback r.previous)
  | noMap (checked : PubkeyCacheSize.result before r.sizing Status.OK sized)
      (returned : Nat) (null : returned = 0) : Path r before sized (.fallback r.previous)
  | publish {cache extent : Nat} {mapped prepared final : Memory} (status : Nat)
      (checked : PubkeyCacheSize.result before r.sizing Status.OK sized)
      (size : extent = u64At sized r.sizeSlot)
      (extentMap : Mapping r sized mapped cache extent)
      (emptySlot : r.previous = 0)
      (header : Header r mapped prepared cache extent)
      (init : result prepared (r.initializer cache extent) status final) :
      Path r before sized (.published cache extent)

private theorem requestSize {r : Request} {before sized : Memory} {extent : Nat}
    (checked : PubkeyCacheSize.result before r.sizing Status.OK sized)
    (size : extent = u64At sized r.sizeSlot) :
    extent = PubkeyCacheSize.exactSize r.preset (u64At before r.validators) := by
  rw [PubkeyCacheSize.result_iff] at checked
  split at checked
  · exact size.trans checked.2.2
  · simp [Status.OK, Status.INVALID_OVERFLOW] at checked

theorem sizerPreservesCount {r : Request} {before : Memory} {run : Lantern.Contract.Run}
    {isa : Isa} {stepBound : Memory → PubkeyCacheSize.Args → Nat} {stack : Address → Prop}
    (entry : PubkeyCacheSize.entry before r.sizing)
    (bound : ∀ q, Within r.validators 8 q → ¬stack q)
    (sized : PubkeyCacheSize.spec.Guarantees isa stepBound stack before r.sizing run) :
    SameBytes before run.after r.validators 8 := by
  intro i hi
  have qi : Within r.validators 8 (addr (r.validators + i)) := by
    have hf := entry.2.1
    change Fits r.validators 8 at hf
    unfold Fits at hf
    unfold Within addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have apart := entry.2.2.2.2
  change Apart r.validators 8 r.sizeSlot 8 at apart
  refine sized.unchanged _ ?_ (fun impossible => impossible) (bound _ qi)
  change ¬Within r.sizeSlot 8 (addr (r.validators + i))
  unfold Apart at apart
  unfold Within at qi ⊢
  omega

private theorem countUnchanged {r : Request} {before sized mapped prepared : Memory} {cache extent : Nat}
    (sizingEntry : PubkeyCacheSize.entry before r.sizing)
    (sizerFrame : SameBytes before sized r.validators 8)
    (range : Mapping r sized mapped cache extent)
    (header : Header r mapped prepared cache extent) :
    u64At prepared r.validators = u64At before r.validators := by
  apply SaturatingSub.u64At_of_sameBytes
  intro i hi
  have qi : Within r.validators 8 (addr (r.validators + i)) := by
    unfold Within addr
    have fits := sizingEntry.2.1
    change Fits r.validators 8 at fits
    unfold Fits at fits
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hm : ¬Within cache extent (addr (r.validators + i)) := by
    have apart := range.countApart
    unfold Apart at apart
    unfold Within at qi ⊢
    omega
  exact (header.count i hi).trans ((range.frame _ hm).trans (sizerFrame i hi))

/-- The exact mapped size and header build the actual initializer's entry contract,
and the checked sizer is still about the same stack count. -/
theorem prepare {r : Request} {before sized mapped prepared : Memory} {cache extent : Nat}
    (sizingEntry : PubkeyCacheSize.entry before r.sizing)
    (sizerFrame : SameBytes before sized r.validators 8)
    (checked : PubkeyCacheSize.result before r.sizing Status.OK sized)
    (size : extent = u64At sized r.sizeSlot)
    (range : Mapping r sized mapped cache extent)
    (header : Header r mapped prepared cache extent) :
    Entry prepared (r.initializer cache extent) ∧ u64At prepared r.validators = u64At before r.validators := by
  refine ⟨⟨sizingEntry.1, sizingEntry.2.1, range.aligns, range.fits, ?_, range.countApart, header.word.2⟩,
    countUnchanged sizingEntry sizerFrame range header⟩
  have headerSize : 8 ≤ PubkeyCacheSize.fixedBytes r.preset := by
    have total : ∀ p, 8 ≤ PubkeyCacheSize.fixedBytes p := by intro p; cases p <;> decide
    exact total r.preset
  have total := requestSize checked size
  change 8 ≤ extent
  rw [total]
  exact Nat.le_trans headerSize (Nat.le_add_right _ _)

/-- The initialized block can transfer ownership to the config. Its header still
contains the actual extent, every requested entry was cleared, and untouched bytes
inside and outside the allocation retain their prepared value. -/
theorem publication {r : Request} {before sized mapped prepared final : Memory} {cache extent status : Nat}
    (sizingEntry : PubkeyCacheSize.entry before r.sizing)
    (sizerFrame : SameBytes before sized r.validators 8)
    (checked : PubkeyCacheSize.result before r.sizing Status.OK sized)
    (size : extent = u64At sized r.sizeSlot)
    (range : Mapping r sized mapped cache extent)
    (header : Header r mapped prepared cache extent)
    (init : result prepared (r.initializer cache extent) status final) :
    status = Status.OK ∧
      final = applyWrites prepared cache
        (fixedWrites r.preset (u64At before r.validators) ++ entryWrites r.preset (u64At before r.validators)) ∧
      SameBytes prepared final cache 8 ∧
      (∀ q, ¬Within cache extent q → final q = prepared q) := by
  obtain ⟨entry, count⟩ := prepare sizingEntry sizerFrame checked size range header
  have ok := callerSizerBridge before sized prepared final (r.initializer cache extent)
    r.sizeSlot status checked count size init
  obtain ⟨_, out⟩ := (result_iff _ _ _ _).1 init
  refine ⟨ok, ?_, ?_, ?_⟩
  · rw [out, outputs]
    change (if statusFor r.preset (u64At prepared r.validators) extent = Status.OK then
      applyWrites prepared cache (fixedWrites r.preset (u64At prepared r.validators) ++
        entryWrites r.preset (u64At prepared r.validators)) else prepared) = _
    have initStatus : status = statusFor r.preset (u64At prepared r.validators) extent := ((result_iff _ _ _ _).1 init).1
    rw [← initStatus, ite_eq_left ok, count]
  · intro i hi
    have bytes : Within cache 8 (addr (cache + i)) := by
      unfold Within addr
      have hf := entry.cacheFit
      change Fits cache extent at hf
      unfold Fits at hf
      have hn := entry.headerFit
      change 8 ≤ extent at hn
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [out]
    exact keepsExtent prepared (r.initializer cache extent) bytes
  · intro q h
    rw [out]
    exact outputUnchanged prepared (r.initializer cache extent) q h

/-- An overflow or null map leaves the previous config pointer. A publication
owns precisely the newly acquired live allocation and comes from a successful
initializer run with the checked extent. -/
theorem noUninitializedPublication {r : Request} {before sized : Memory} {outcome : Outcome}
    (sizingEntry : PubkeyCacheSize.entry before r.sizing)
    (sizerFrame : SameBytes before sized r.validators 8)
    (execution : Path r before sized outcome) :
    match outcome with
    | .fallback previous => previous = r.previous
    | .published cache extent =>
        ∃ mapped prepared final, r.previous = 0 ∧ Mapping r sized mapped cache extent ∧
          Entry prepared (r.initializer cache extent) ∧ result prepared (r.initializer cache extent) Status.OK final := by
  cases execution with
  | sizeError => rfl
  | noMap => rfl
  | @publish cache extent mapped prepared final status checked size mappedRange emptySlot header init =>
    have ent := (prepare sizingEntry sizerFrame checked size mappedRange header).1
    have ok := (publication sizingEntry sizerFrame checked size mappedRange header init).1
    exact ⟨mapped, prepared, final, emptySlot, mappedRange, ent, ok ▸ init⟩

end Lantern.Reference.PubkeyCacheInit.Caller
