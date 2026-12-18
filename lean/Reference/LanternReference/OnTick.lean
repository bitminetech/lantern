import LanternReference.OnTickPerSlot

/-!
Closed form of ETHLIB's fork-choice clock. The induction below proves that
catching up any number of skipped slots costs only one boost reset and at most
one pair of checkpoint updates. It includes the final fractional-slot tick.
-/

namespace Lantern.Reference.OnTick

open Lantern.Models
open Lantern.Reference.OnTickPerSlot
open EthLib.Consensus (Store Config Checkpoint ForkChoiceError)

set_option maxHeartbeats 2000000

variable {f : EthLib.Base.Fork}

private theorem getCurrentSlot_ok {p : Preset} {t g d : Nat}
    (ht : t < 2 ^ 64) (hg : g < 2 ^ 64) (hd : d < 2 ^ 64)
    (hle : g ≤ t) (hnz : d ≠ 0)
    (s : EthLib.Consensus.Store (toEthLibPreset p) f)
    (hs_t : s.timeMs = UInt64.ofNat t) (hs_g : s.genesisTimeMs = UInt64.ofNat g)
    (c : EthLib.Consensus.Config) (hc_d : c.SLOT_DURATION_MS = UInt64.ofNat d) :
    s.getCurrentSlot c = .ok (UInt64.ofNat ((t - g) / d)) := by
  have ht_u : (UInt64.ofNat t).toNat = t := UInt64.toNat_ofNat_of_lt' ht
  have hg_u : (UInt64.ofNat g).toNat = g := UInt64.toNat_ofNat_of_lt' hg
  have hd_u : (UInt64.ofNat d).toNat = d := UInt64.toNat_ofNat_of_lt' hd
  have hle_u : UInt64.ofNat g ≤ UInt64.ofNat t := by
    change (UInt64.ofNat g).toNat ≤ (UInt64.ofNat t).toNat; rw [hg_u, ht_u]; exact hle
  have hd_ne : UInt64.ofNat d ≠ 0 := by
    intro h0; apply hnz; have := congrArg UInt64.toNat h0; simpa [hd_u] using this
  have hdiv_nat : ((UInt64.ofNat t - UInt64.ofNat g) / UInt64.ofNat d).toNat = (t - g) / d := by
    rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ hle_u, ht_u, hg_u, hd_u]
  have hdiv_lt : (t - g) / d < 2 ^ 64 := by
    have := Nat.div_le_self (t - g) d; omega
  have hdiv_bv : (UInt64.ofNat t - UInt64.ofNat g) / UInt64.ofNat d = UInt64.ofNat ((t - g) / d) :=
    UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      change ((UInt64.ofNat t - UInt64.ofNat g) / UInt64.ofNat d).toNat = (UInt64.ofNat ((t - g) / d)).toNat
      rw [hdiv_nat, UInt64.toNat_ofNat_of_lt' hdiv_lt]))
  unfold EthLib.Consensus.Store.getCurrentSlot EthLib.Consensus.computeSlotAtTimeMs
  rw [hs_t, hs_g, hc_d]
  change Except.mapError EthLib.Consensus.ForkChoiceError.arith
    (EthLib.Base.Uint64.subChecked (UInt64.ofNat t) (UInt64.ofNat g) >>=
      fun diff => EthLib.Base.Uint64.divChecked diff (UInt64.ofNat d)) = _
  simp only [EthLib.Base.Uint64.subChecked, hle_u, ↓reduceIte, Bind.bind, Except.bind,
    EthLib.Base.Uint64.divChecked, hd_ne, Except.mapError, hdiv_bv]

private theorem getCurrentSlot_underflow {p : Preset} {t g : Nat}
    (ht : t < 2 ^ 64) (hg : g < 2 ^ 64) (hlt : t < g)
    (s : EthLib.Consensus.Store (toEthLibPreset p) f)
    (hs_t : s.timeMs = UInt64.ofNat t) (hs_g : s.genesisTimeMs = UInt64.ofNat g)
    (c : EthLib.Consensus.Config) :
    s.getCurrentSlot c =
      .error (.arith (.underflow (UInt64.ofNat t) (UInt64.ofNat g))) := by
  have ht_u : (UInt64.ofNat t).toNat = t := UInt64.toNat_ofNat_of_lt' ht
  have hg_u : (UInt64.ofNat g).toNat = g := UInt64.toNat_ofNat_of_lt' hg
  have hnot : ¬(UInt64.ofNat g ≤ UInt64.ofNat t) := by
    change ¬((UInt64.ofNat g).toNat ≤ (UInt64.ofNat t).toNat); rw [hg_u, ht_u]; omega
  unfold EthLib.Consensus.Store.getCurrentSlot EthLib.Consensus.computeSlotAtTimeMs
  rw [hs_t, hs_g]
  change Except.mapError EthLib.Consensus.ForkChoiceError.arith
    (EthLib.Base.Uint64.subChecked (UInt64.ofNat t) (UInt64.ofNat g) >>=
      fun diff => EthLib.Base.Uint64.divChecked diff c.SLOT_DURATION_MS) = _
  simp [EthLib.Base.Uint64.subChecked, hnot, Bind.bind, Except.bind, Except.mapError]

private theorem computeSlotsSinceEpochStart_eq {p : Preset} {s : Nat} (hs : s < 2 ^ 64) :
    EthLib.Consensus.computeSlotsSinceEpochStart (toEthLibPreset p) (UInt64.ofNat s) =
      .ok (UInt64.ofNat (s % slotsPerEpoch p)) := by
  have hs_u : (UInt64.ofNat s).toNat = s := UInt64.toNat_ofNat_of_lt' hs
  have hspe_u : ((toEthLibPreset p).SLOTS_PER_EPOCH).toNat = slotsPerEpoch p := by
    rw [toEthLibPreset_slotsPerEpoch]
    exact UInt64.toNat_ofNat_of_lt' (slotsPerEpoch_lt p)
  have hpos := slotsPerEpoch_pos p
  have hspe_lt := slotsPerEpoch_lt p
  have hepoch : (EthLib.Consensus.computeEpochAtSlot (toEthLibPreset p) (UInt64.ofNat s)).toNat =
      s / slotsPerEpoch p := by
    unfold EthLib.Consensus.computeEpochAtSlot
    rw [UInt64.toNat_div, hs_u, hspe_u]
  have hmul_lt : (s / slotsPerEpoch p) * slotsPerEpoch p < 2 ^ 64 := by
    have := Nat.div_mul_le_self s (slotsPerEpoch p)
    omega
  have hmul_ok : EthLib.Consensus.computeStartSlotAtEpoch (toEthLibPreset p)
      (EthLib.Consensus.computeEpochAtSlot (toEthLibPreset p) (UInt64.ofNat s)) =
      .ok (UInt64.ofNat ((s / slotsPerEpoch p) * slotsPerEpoch p)) := by
    unfold EthLib.Consensus.computeStartSlotAtEpoch EthLib.Base.Uint64.mulChecked
    have hlt : (EthLib.Consensus.computeEpochAtSlot (toEthLibPreset p) (UInt64.ofNat s)).toNat *
        (toEthLibPreset p).SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
      rw [hepoch, hspe_u]; exact hmul_lt
    simp only [hlt, ↓reduceIte]
    congr 1
    apply UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq _)
    change ((EthLib.Consensus.computeEpochAtSlot (toEthLibPreset p) (UInt64.ofNat s)) *
        (toEthLibPreset p).SLOTS_PER_EPOCH).toNat =
      (UInt64.ofNat ((s / slotsPerEpoch p) * slotsPerEpoch p)).toNat
    rw [UInt64.toNat_mul, hepoch, hspe_u, Nat.mod_eq_of_lt hmul_lt,
      UInt64.toNat_ofNat_of_lt' hmul_lt]
  unfold EthLib.Consensus.computeSlotsSinceEpochStart
  change (do
    let start ← EthLib.Consensus.computeStartSlotAtEpoch (toEthLibPreset p)
      (EthLib.Consensus.computeEpochAtSlot (toEthLibPreset p) (UInt64.ofNat s))
    pure (UInt64.ofNat s - start)) = _
  rw [hmul_ok]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  congr 1
  have hle : UInt64.ofNat ((s / slotsPerEpoch p) * slotsPerEpoch p) ≤ UInt64.ofNat s := by
    change (UInt64.ofNat ((s / slotsPerEpoch p) * slotsPerEpoch p)).toNat ≤ (UInt64.ofNat s).toNat
    rw [UInt64.toNat_ofNat_of_lt' hmul_lt, hs_u]
    exact Nat.div_mul_le_self s (slotsPerEpoch p)
  have hmod_lt : s % slotsPerEpoch p < 2 ^ 64 := by
    have := Nat.mod_lt s hpos; omega
  apply UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq _)
  change (UInt64.ofNat s - UInt64.ofNat ((s / slotsPerEpoch p) * slotsPerEpoch p)).toNat =
    (UInt64.ofNat (s % slotsPerEpoch p)).toNat
  rw [UInt64.toNat_sub_of_le _ _ hle, hs_u, UInt64.toNat_ofNat_of_lt' hmul_lt,
    UInt64.toNat_ofNat_of_lt' hmod_lt]
  have hdivmod := Nat.div_add_mod s (slotsPerEpoch p)
  rw [Nat.mul_comm] at hdivmod
  omega


/-- Checkpoints advance only across a boundary and only to a strictly newer epoch. -/
def promote (b : Prop) [Decidable b] (j u : Checkpoint) : Checkpoint :=
  if b ∧ j.epoch < u.epoch then u else j

def advance (p : Preset) (s : Store (toEthLibPreset p) f)
    (i j t : Nat) : Store (toEthLibPreset p) f :=
  let crossed := i / slotsPerEpoch p < j / slotsPerEpoch p
  { s with timeMs := UInt64.ofNat t
           proposerBoostRoot := if i < j then Vector.replicate 32 0 else s.proposerBoostRoot
           justifiedCheckpoint := promote crossed s.justifiedCheckpoint s.unrealizedJustifiedCheckpoint
           finalizedCheckpoint := promote crossed s.finalizedCheckpoint s.unrealizedFinalizedCheckpoint }

private theorem promote_twice (i j k : Nat) (h : i ≤ j) (h' : j ≤ k) (a b : Checkpoint) :
    promote (j < k) (promote (i < j) a b) b = promote (i < k) a b := by
  by_cases h₁ : i < j
  · have h₂ : i < k := by omega
    by_cases e : a.epoch < b.epoch <;> simp [promote, h₁, h₂, e]
  · have : i = j := by omega
    subst i
    simp [promote]

private theorem compose (p : Preset) (s : Store (toEthLibPreset p) f) (i j u t : Nat)
    (h : i < j) :
    advance p (advance p s i (i+1) u) (i+1) j t = advance p s i j t := by
  have h₁ := Nat.div_le_div_right (c := slotsPerEpoch p) (Nat.le_succ i)
  have h₂ := Nat.div_le_div_right (c := slotsPerEpoch p) (show i+1 ≤ j by omega)
  simp only [advance, Nat.lt_succ_self, h, ↓reduceIte, ite_self, promote_twice _ _ _ h₁ h₂]

private theorem tick {p : Preset}
    (s0 : Store (toEthLibPreset p) f)
    (c : Config) (prev cur t : Nat)
    (hprev : prev < 2 ^ 64) (hcur : cur < 2 ^ 64)
    (hget1 : s0.getCurrentSlot c = .ok (UInt64.ofNat prev))
    (hget2 : ({ s0 with timeMs := UInt64.ofNat t }).getCurrentSlot c = .ok (UInt64.ofNat cur))
    (hstep : cur ≤ prev + 1) :
    s0.onTickPerSlot c (UInt64.ofNat t) = .ok (advance p s0 prev cur t) := by
  have hprev_u : (UInt64.ofNat prev).toNat = prev := UInt64.toNat_ofNat_of_lt' hprev
  have hcur_u : (UInt64.ofNat cur).toNat = cur := UInt64.toNat_ofNat_of_lt' hcur
  have hlt_slot : (UInt64.ofNat prev < UInt64.ofNat cur) ↔ prev < cur := by
    change (UInt64.ofNat prev).toNat < (UInt64.ofNat cur).toNat ↔ _
    rw [hprev_u, hcur_u]
  have hcs := computeSlotsSinceEpochStart_eq (p := p) hcur
  have hmod_lt : cur % slotsPerEpoch p < 2 ^ 64 := by
    have := Nat.mod_lt cur (slotsPerEpoch_pos p)
    have := slotsPerEpoch_lt p
    omega
  have hmod0_iff : (UInt64.ofNat (cur % slotsPerEpoch p) = 0) ↔ cur % slotsPerEpoch p = 0 := by
    constructor
    · intro h; have h' := congrArg UInt64.toNat h; rwa [UInt64.toNat_ofNat_of_lt' hmod_lt] at h'
    · intro h; simp [h]
  have hon : s0.onTickPerSlot c (UInt64.ofNat t) =
      if UInt64.ofNat prev < UInt64.ofNat cur ∧ UInt64.ofNat (cur % slotsPerEpoch p) = 0 then
        .ok ((if UInt64.ofNat prev < UInt64.ofNat cur then
          { s0 with timeMs := UInt64.ofNat t, proposerBoostRoot := Vector.replicate 32 0 }
        else { s0 with timeMs := UInt64.ofNat t }).updateCheckpoints
          (if UInt64.ofNat prev < UInt64.ofNat cur then
            { s0 with timeMs := UInt64.ofNat t, proposerBoostRoot := Vector.replicate 32 0 }
          else { s0 with timeMs := UInt64.ofNat t }).unrealizedJustifiedCheckpoint
          (if UInt64.ofNat prev < UInt64.ofNat cur then
            { s0 with timeMs := UInt64.ofNat t, proposerBoostRoot := Vector.replicate 32 0 }
          else { s0 with timeMs := UInt64.ofNat t }).unrealizedFinalizedCheckpoint)
      else .ok (if UInt64.ofNat prev < UInt64.ofNat cur then
        { s0 with timeMs := UInt64.ofNat t, proposerBoostRoot := Vector.replicate 32 0 }
      else { s0 with timeMs := UInt64.ofNat t }) := by
    unfold EthLib.Consensus.Store.onTickPerSlot
    change s0.getCurrentSlot c >>= _ = _
    rw [hget1]
    change ({ s0 with timeMs := UInt64.ofNat t }).getCurrentSlot c >>= _ = _
    rw [hget2]
    change (Except.mapError EthLib.Consensus.ForkChoiceError.arith
      (EthLib.Consensus.computeSlotsSinceEpochStart (toEthLibPreset p) (UInt64.ofNat cur)) >>= _) = _
    rw [hcs]
    rfl
  have hb : (prev < cur ∧ cur % slotsPerEpoch p = 0) ↔
      prev / slotsPerEpoch p < cur / slotsPerEpoch p := by
    cases p <;> simp only [slotsPerEpoch] <;> omega
  rw [hon]
  simp only [hlt_slot, hmod0_iff, hb]
  by_cases h : prev / slotsPerEpoch p < cur / slotsPerEpoch p
  · have hn := (hb.mpr h).1
    by_cases hj : s0.justifiedCheckpoint.epoch < s0.unrealizedJustifiedCheckpoint.epoch <;>
      by_cases hf : s0.finalizedCheckpoint.epoch < s0.unrealizedFinalizedCheckpoint.epoch <;>
      simp [advance, promote, Store.updateCheckpoints, h, hn, hj, hf]
  · by_cases hn : prev < cur <;> simp [advance, promote, h, hn]

private theorem start_ok {g d i : Nat} (c : Config) (hc : c.SLOT_DURATION_MS = UInt64.ofNat d)
    (hd : d < 2^64) (hi : i < 2^64) (hb : g + i*d < 2^64) :
    EthLib.Consensus.computeTimeAtSlotMs c (UInt64.ofNat g) (UInt64.ofNat i) =
      .ok (UInt64.ofNat (g+i*d)) := by
  have hg : g < 2^64 := by omega
  have hm : i*d < 2^64 := by omega
  have hmul : UInt64.ofNat i * UInt64.ofNat d = UInt64.ofNat (i*d) := by
    apply UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq _)
    change (UInt64.ofNat i * UInt64.ofNat d).toNat = (UInt64.ofNat (i*d)).toNat
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat_of_lt' hi, UInt64.toNat_ofNat_of_lt' hd,
      Nat.mod_eq_of_lt hm, UInt64.toNat_ofNat_of_lt' hm]
  simp only [EthLib.Consensus.computeTimeAtSlotMs, hc, EthLib.Base.Uint64.mulChecked,
    UInt64.toNat_ofNat_of_lt' hi, UInt64.toNat_ofNat_of_lt' hd, hm, ↓reduceIte,
    Bind.bind, Except.bind, hmul, EthLib.Base.Uint64.addChecked, UInt64.toNat_ofNat_of_lt' hg,
    UInt64.toNat_ofNat_of_lt' hm, hb]
  congr 1
  apply UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq _)
  change (UInt64.ofNat g + UInt64.ofNat (i*d)).toNat = (UInt64.ofNat (g+i*d)).toNat
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' hg, UInt64.toNat_ofNat_of_lt' hm,
    Nat.mod_eq_of_lt hb, UInt64.toNat_ofNat_of_lt' hb]


private theorem next_ok (i : Nat) (h : i+1 < 2^64) :
    EthLib.Base.Uint64.addChecked (UInt64.ofNat i) 1 = .ok (UInt64.ofNat (i+1)) := by
  have hi : i < 2^64 := by omega
  unfold EthLib.Base.Uint64.addChecked
  rw [UInt64.toNat_ofNat_of_lt' hi, show (1 : UInt64).toNat = 1 from rfl, ite_eq_left h]
  congr 1
  apply UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq _)
  change (UInt64.ofNat i + 1).toNat = (UInt64.ofNat (i+1)).toNat
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' hi, UInt64.toNat_ofNat_of_lt' h]
  exact Nat.mod_eq_of_lt h

private theorem finish {p : Preset} {t g d j : Nat} (c : Config)
    (hc : c.SLOT_DURATION_MS = UInt64.ofNat d)
    (ht : t < 2^64) (hd : d < 2^64) (hnz : d ≠ 0) (hgt : g ≤ t)
    (hj : j = (t-g)/d)
    (s : Store (toEthLibPreset p) f) (hs : s.genesisTimeMs = UInt64.ofNat g)
    (i : Nat) (hi : i < 2^64) (hget : s.getCurrentSlot c = .ok (UInt64.ofNat i)) :
    (Store.catchUp c s (UInt64.ofNat j) >>= fun r => r.onTickPerSlot c (UInt64.ofNat t)) =
      .ok (advance p s i j t) := by
  have hg : g < 2^64 := by omega
  have hj' : j < 2^64 := by have := Nat.div_le_self (t-g) d; omega
  have hu := UInt64.toNat_ofNat_of_lt' hi
  have hv := UInt64.toNat_ofNat_of_lt' hj'
  have hlt : UInt64.ofNat i < UInt64.ofNat j ↔ i < j := by
    change (UInt64.ofNat i).toNat < (UInt64.ofNat j).toNat ↔ _
    rw [hu, hv]
  rw [Store.catchUp, hget]
  by_cases h : i < j
  · have hi' : i+1 < 2^64 := by omega
    have hb : g + (i+1)*d < 2^64 := by
      have hm := Nat.mul_le_mul_right d (show i+1 ≤ j from h)
      rw [hj] at hm
      have := Nat.div_mul_le_self (t-g) d
      omega
    let u := g + (i+1)*d
    have he : (u-g)/d = i+1 := by
      dsimp [u]
      rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hnz)]
    have hs' (r : Store (toEthLibPreset p) f) (hrt : r.timeMs = UInt64.ofNat u)
        (hrg : r.genesisTimeMs = UInt64.ofNat g) :
        r.getCurrentSlot c = .ok (UInt64.ofNat (i+1)) := by
      rw [getCurrentSlot_ok hb hg hd (Nat.le_add_right _ _) hnz r hrt hrg c hc, he]
    have hstep := tick s c i (i+1) u hi hi' hget (hs' _ rfl hs) (Nat.le_refl _)
    have hnew := hs' (advance p s i (i+1) u) rfl hs
    have hcloser : (advance p s i (i+1) u).slotsBefore c (UInt64.ofNat j) <
        s.slotsBefore c (UInt64.ofNat j) := by
      simp only [Store.slotsBefore, hnew, hget, hu, hv, UInt64.toNat_ofNat_of_lt' hi']
      omega
    have ih := finish c hc ht hd hnz hgt hj (advance p s i (i+1) u) hs (i+1) hi' hnew
    simp only [Bind.bind, Except.bind, hlt.mpr h, ↓reduceIte, next_ok i hi',
      Except.mapError, hs, start_ok c hc hd hi' hb, ← show u = g + (i+1)*d from rfl, hstep, hcloser]
    rw [compose p s i j u t h] at ih
    exact ih
  · have hent := getCurrentSlot_ok ht hg hd hgt hnz
      ({s with timeMs := UInt64.ofNat t}) rfl hs c hc
    rw [← hj] at hent
    simp only [Bind.bind, Except.bind, mt hlt.mp h, ↓reduceIte]
    exact tick s c i j t hi hj' hget hent (by omega)
termination_by j-i
decreasing_by omega

/-- The closed form holds for the entire store at every ETHLIB fork. -/
theorem onTick_ok {p : Preset} {o t g d : Nat}
    (s : Store (toEthLibPreset p) f) (c : Config)
    (ho : o < 2^64) (ht : t < 2^64) (hd : d < 2^64) (hnz : d ≠ 0)
    (hgo : g ≤ o) (hgt : g ≤ t)
    (hs : s.genesisTimeMs = UInt64.ofNat g) (hs' : s.timeMs = UInt64.ofNat o)
    (hc : c.SLOT_DURATION_MS = UInt64.ofNat d) :
    s.onTick c (UInt64.ofNat t) = .ok (advance p s ((o-g)/d) ((t-g)/d) t) := by
  have hg : g < 2^64 := by omega
  have hto := getCurrentSlot_ok ht hg hd hgt hnz
    ({s with timeMs := UInt64.ofNat t}) rfl hs c hc
  have hfrom := getCurrentSlot_ok ho hg hd hgo hnz s hs' hs c hc
  unfold Store.onTick
  change ({s with timeMs := UInt64.ofNat t}).getCurrentSlot c >>= _ = _
  rw [hto]
  exact finish c hc ht hd hnz hgt rfl s hs _ (by have := Nat.div_le_self (o-g) d; omega) hfrom


theorem onTick_before {p : Preset} {o t g d : Nat}
    (s : Store (toEthLibPreset p) f) (c : Config)
    (ho : o < 2^64) (ht : t < 2^64) (hg : g < 2^64) (hd : d < 2^64) (hnz : d ≠ 0)
    (hbad : t < g ∨ o < g)
    (hs : s.genesisTimeMs = UInt64.ofNat g) (hs' : s.timeMs = UInt64.ofNat o)
    (hc : c.SLOT_DURATION_MS = UInt64.ofNat d) :
    ∃ err, s.onTick c (UInt64.ofNat t) = .error (.arith err) := by
  unfold Store.onTick
  change ∃ err, ({s with timeMs := UInt64.ofNat t}).getCurrentSlot c >>= _ = _
  by_cases h : t < g
  · rw [getCurrentSlot_underflow ht hg h ({s with timeMs := UInt64.ofNat t}) rfl hs c]
    exact ⟨_, rfl⟩
  · rw [getCurrentSlot_ok ht hg hd (by omega) hnz ({s with timeMs := UInt64.ofNat t}) rfl hs c hc]
    change ∃ err, (Store.catchUp c s (UInt64.ofNat ((t-g)/d)) >>= _) = _
    rw [Store.catchUp, getCurrentSlot_underflow ho hg (by omega) s hs' hs c]
    exact ⟨_, rfl⟩


open Lantern.Contract

structure Args where
  preset : Preset
  fork : Fork
  store : Nat
  time : Nat
  verdict : Nat
  storeBytes : Nat
  deriving Repr, DecidableEq

def argsList (a : Args) := [a.store,a.time,a.verdict]

structure Entry (m : Memory) (a : Args) : Prop where
  storeFit : Fits a.store a.storeBytes
  timeFit : Fits a.time 8
  verdictFit : Fits a.verdict 8
  storeAligned : a.store % 8 = 0
  timeAligned : a.time % 8 = 0
  verdictAligned : a.verdict % 8 = 0
  storeSize : u64At m a.store = a.storeBytes
  fixed : 2224 ≤ a.storeBytes
  storeTime : Apart a.store a.storeBytes a.time 8
  storeVerdict : Apart a.store a.storeBytes a.verdict 8
  timeVerdict : Apart a.time 8 a.verdict 8
  duration : u64At m (a.store+416) ≠ 0

def readable (a : Args) (p : Address) :=
  Within a.store a.storeBytes p ∨ Within a.time 8 p

def writable (a : Args) (p : Address) :=
  Within a.verdict 8 p ∨ Within (a.store+8) 8 p ∨
  Within (a.store+24) 80 p ∨ Within (a.store+184) 32 p

def argumentByte (a : Args) (p : Address) := readable a p ∨ Within a.verdict 8 p

def ethFork : Fork → EthLib.Base.Fork
  | .phase0 => .phase0
  | .altair => .altair
  | .bellatrix => .bellatrix
  | .capella => .shapella
  | .deneb => .dencun
  | .electra => .pectra
  | .fulu => .fusaka
  | .gloas => .glamsterdam

/-- Only the clock, boost and checkpoint fields are observed. The two theorems
above quantify over arbitrary values for every other ETHLIB field. -/
@[irreducible] def projected (m : Memory) (a : Args) :
    Store (toEthLibPreset a.preset) (ethFork a.fork) where
  timeMs := UInt64.ofNat (u64At m (a.store+8))
  genesisTimeMs := UInt64.ofNat (u64At m (a.store+16))
  justifiedCheckpoint := UpdateCheckpoints.checkpointAt m (a.store+24)
  finalizedCheckpoint := UpdateCheckpoints.checkpointAt m (a.store+64)
  unrealizedJustifiedCheckpoint := UpdateCheckpoints.checkpointAt m (a.store+104)
  unrealizedFinalizedCheckpoint := UpdateCheckpoints.checkpointAt m (a.store+144)
  proposerBoostRoot := rootAt m (a.store+184)
  equivocatingIndices := []
  blocks := ∅
  blockStates := ∅
  blockTimeliness := ∅
  ptcTimeliness := fun _ => ∅
  checkpointStates := ∅
  latestMessages := ∅
  unrealizedJustifications := ∅
  payloads := fun _ => ∅
  payloadTimelinessVote := fun _ => ∅
  payloadDataAvailabilityVote := fun _ => ∅
  inclusionLists := fun _ => .empty
  payloadInclusionListSatisfaction := fun _ => ∅

def ref (m : Memory) (a : Args) :=
  (projected m a).onTick (configAt m ⟨a.preset,a.store,u64At m a.time⟩)
    (UInt64.ofNat (u64At m a.time))

def result (m : Memory) (a : Args) (status : Nat) (b : Memory) : Prop :=
  status = Status.OK ∧
  match ref m a with
  | .error _ => HoldsU64 b a.verdict Status.INVALID_OVERFLOW ∧ SameBytes m b a.store a.storeBytes
  | .ok x =>
      HoldsU64 b a.verdict 0 ∧ HoldsU64 b (a.store+8) x.timeMs.toNat ∧
      HoldsRoot b (a.store+184) x.proposerBoostRoot ∧
      UpdateCheckpoints.HoldsCheckpoint b (a.store+24) x.justifiedCheckpoint ∧
      UpdateCheckpoints.HoldsCheckpoint b (a.store+64) x.finalizedCheckpoint

def spec : Spec Args where
  name := "lantern_on_tick"
  entry := Entry
  readable _ := readable
  writable _ := writable
  state _ a := Within a.store a.storeBytes
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ _ _ := False
  callees := []
  effects _ _ _ es := es = []
  stackBound isa _ _ := OnTickPerSlot.stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s b _ _ h
  change result m a s b at h
  rw [h.1]
  decide


end Lantern.Reference.OnTick
