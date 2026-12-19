import LanternProofs.SlotsRoom.Access

namespace Lantern.Reference.SlotsRoom
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {z : Part} {rs : List Part} {ns : List Nat}

open SaturatingSub (u64At_lt)
abbrev cap := 2^64

theorem Entry.nowLt (he : Entry m a) : a.now < cap := he.nowEq ▸ u64At_lt m _
theorem Entry.targetLt (he : Entry m a) : a.target < cap := he.targetEq ▸ u64At_lt m _
theorem Entry.availableLt (he : Entry m a) : a.available < cap := he.scratchSize ▸ u64At_lt m _
theorem Entry.floorLt (he : Entry m a) : a.floor < cap := he.floorEq ▸ u64At_lt m _
theorem Entry.extentLt (he : Entry m a) : a.extent < cap := he.stateSize ▸ u64At_lt m _

theorem epochSteps (he : Entry m a) : a.epochs =
    (a.target / 2^epochShift a.preset) - (a.now / 2^epochShift a.preset) := by
  rw [Args.epochs,ComputeEpochAtSlot.ref_eq_div _ _ he.targetLt,
    ComputeEpochAtSlot.ref_eq_div _ _ he.nowLt,ComputeEpochAtSlot.slotsPerEpoch_eq_pow]
  rfl

theorem batchSteps (a : Args) : a.batches =
    (a.target / 2^batchShift a.preset) - (a.now / 2^batchShift a.preset) := by
  have eq (p : Preset) : (GenesisSize.ethPreset p).SLOTS_PER_HISTORICAL_ROOT.toNat = 2^batchShift p := by
    cases p <;> decide
  rw [Args.batches,eq]

theorem Entry.epochsLt (he : Entry m a) : a.epochs < cap := by
  rw [epochSteps he]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le ..) (Nat.div_le_self ..)) he.targetLt

theorem Entry.batchesLt (he : Entry m a) : a.batches < cap := by
  rw [batchSteps a]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le ..) (Nat.div_le_self ..)) he.targetLt

theorem Part.Valid.freeLt (v : z.Valid m a) (he : Entry m a) : z.free < cap := by
  have := v.endFit
  have := he.extentLt
  unfold Part.free
  omega

theorem limitTest (v : z.Valid m a) : n ≤ z.row.limit ↔ n*z.row.growth < cap := by
  rw [Row.limit,Nat.le_div_iff_mul_le v.positive]
  unfold cap
  omega

theorem capacityTest (v : z.Valid m a) (he : Entry m a) (n : Nat) :
    z.fits n ↔ n ≤ z.row.limit ∧ n*z.row.growth ≤ z.free := by
  rw [limitTest v,Part.fits]
  have := v.freeLt he
  omega

theorem afterDeposit (f : Fork) (p : Preset) (h : deposits f = true) :
    ∃ row rest, rows p f = row :: ⟨registry p,registry p+16,128,rate p f⟩ :: rest := by
  unfold rows
  simp only [h,ite_true,List.cons_append]
  exact ⟨_,_,rfl⟩

theorem projectedBound (he : Entry m a) (ok : rooms a.epochs a.batches a.parts) :
    a.projected * 128 ≤ a.extent := by
  by_cases active : deposits a.fork = true
  · obtain ⟨row,tail,h⟩ := afterDeposit a.fork a.preset active
    have fields := he.fields.trans h
    generalize e : a.parts = parts at fields ok
    cases parts with
    | nil => cases fields
    | cons q rest =>
      cases rest with
      | nil => simp at fields
      | cons z zs =>
        have shape : z.row = ⟨registry a.preset,registry a.preset+16,128,rate a.preset a.fork⟩ :=
          (List.cons.inj (List.cons.inj fields).2).1
        have cur := he.start
        rw [e] at cur
        have v := cur.next.valid
        have eq : z.count = a.validators := by
          rw [← v.countEq,← he.countEq,shape,Args.reg,Nat.add_assoc]
        have goal : z.fits a.epochs := ok.2.1
        have room := v.room
        have endFit := v.endFit
        simp only [Part.fits,Row.growth,Part.free,Part.used,shape,eq] at goal room
        rw [Args.projected,Nat.add_mul,show rate a.preset a.fork * a.epochs * 128 =
          a.epochs * (128 * rate a.preset a.fork) by ac_rfl]
        omega
  · simpa [Args.projected,rate,active] using he.regSize

theorem scratchEq (a : Args) :
    (rate a.preset a.fork*a.epochs+a.validators)*(8*lists a.fork)+base a.preset a.fork = a.need := by
  rw [Args.need,Args.projected,base,Nat.add_comm (rate _ _ * _), Nat.mul_add,
    Nat.mul_comm (lists a.fork) 24,Nat.mul_comm (lists a.fork) (8*_),
    Nat.mul_comm 8 (a.validators+_), Nat.mul_assoc]
  omega

theorem needLt (he : Entry m a) (ok : rooms a.epochs a.batches a.parts) : a.need < cap := by
  have overheadBound (p : Preset) (f : Fork) : overhead p f ≤ 100000 := by
    cases p <;> cases f <;> decide
  have := overheadBound a.preset a.fork
  have := projectedBound he ok
  have := he.extentLt
  unfold Args.need lists cap at *
  split <;> omega

theorem Walk.len (w : Walk m a p ns) (he : Entry m a) : ns.length < cap := by
  have h (b : Nat) (xs : List Nat) (v : Nested m b xs) : xs.length ≤ xs.sum := by
    induction xs generalizing b with
    | nil => simp
    | cons n xs ih =>
      obtain ⟨_,le,_,tail⟩ := v
      have := ih _ tail
      rw [List.length_cons,List.sum_cons]
      omega
  have := h _ _ w.remain
  have := w.lo
  have := w.hi
  have := he.extentLt
  omega

theorem Pending.len (v : Pending m a) : a.sizes.length < cap := v.count ▸ u64At_lt m _
theorem Pending.roomLt (v : Pending m a) (he : Entry m a) : a.current-a.prior < cap := by
  have := v.endFit
  have := he.extentLt
  omega

end Lantern.Reference.SlotsRoom
