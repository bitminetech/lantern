import LanternProofs.ARM64.lantern_base64url.Loop

/-!
Top-level `Lantern.Contract.Spec.Equal`, `PublicTrace`, `nonVacuity`, and
register-return theorems for `lantern_base64url` on ARM64 (`AArch64`).
-/
namespace Lantern.ARM64.lantern_base64url

open Arm64
open Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.Base64Url
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.lantern_base64url

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  stepCount a.n

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private theorem runEnv_of_entry_adm {e m a}
    (hentry : spec.entry m a) (hadm : machine.admissible e m a) :
    RunEnv e m a := by
  rcases hadm with ⟨hfix, hadm_base⟩
  have hbound : e.stackBytes = 0 := hadm_base.stackBytes
  exact ⟨hfix, by simpa [machine, spec, hbound] using hadm_base, hentry⟩

/-! ## Event-list structural properties (`length`, `calls`, `stackUse`, `dataBytes`) -/

private theorem bodyEvents_length (base sp : BitVec 64) (m : Lantern.Reference.Memory) (bytes off out wOff : Nat) :
    (bodyEvents base sp m bytes off out wOff).length = 22 := by
  simp [bodyEvents]

private theorem tailEvents_length (base sp : BitVec 64) (m : Lantern.Reference.Memory) (bytes off rem out wOff : Nat) :
    (tailEvents base sp m bytes off rem out wOff).length =
      if rem = 0 then 4 else if rem = 1 then 16 else 21 := by
  unfold tailEvents
  rcases (show rem = 0 ∨ rem = 1 ∨ (rem ≠ 0 ∧ rem ≠ 1) by omega) with rfl | rfl | ⟨h0, h1⟩
  · rfl
  · simp
  · simp only [h0, h1, ↓reduceIte, List.length_cons, List.length_nil]

private theorem loopEvents_length (base sp : BitVec 64) (m : Lantern.Reference.Memory) (bytes n out : Nat) :
    ∀ q off wOff, (n - off) / 3 = q →
      (loopEvents base sp m bytes n out q off wOff).length =
        22 * q + (if (n - off) % 3 = 0 then 4 else if (n - off) % 3 = 1 then 16 else 21) := by
  intro q
  induction q with
  | zero =>
    intro off wOff hq
    rw [loopEvents.eq_1, tailEvents_length]
    have hlt : n - off < 3 := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mul_zero, Nat.zero_add]
  | succ q' ih =>
    intro off wOff hq
    have hdiv : (n - (off + 3)) / 3 = q' := by omega
    have hmod : (n - (off + 3)) % 3 = (n - off) % 3 := by omega
    rw [loopEvents.eq_2, List.length_append, bodyEvents_length, ih (off + 3) (wOff + 4) hdiv, hmod]
    omega

private theorem fullEvents_length (base sp : BitVec 64) (m : Lantern.Reference.Memory) (a : Args) :
    (fullEvents base sp m a).length = stepCount a.n := by
  rw [fullEvents, List.length_append, List.length_cons, List.length_cons, List.length_nil]
  rw [loopEvents_length base sp m a.bytes a.n a.out (a.n / 3) 0 0 (by simp)]
  simp [stepCount]
  omega

private theorem calls_append (e : Env) (xs ys : List Lantern.Proofs.ARM64.Contract.Event) :
    calls e (xs ++ ys) = calls e xs ++ calls e ys := by
  simp [calls]

private theorem calls_nil_of_none (e : Env) (evs : List Lantern.Proofs.ARM64.Contract.Event)
    (h : ∀ ev ∈ evs, ev.target = none) :
    calls e evs = [] := by
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
    simp only [calls, List.filterMap_cons]
    rw [h ev (by simp), Option.map_none]
    exact ih fun ev' hev' => h ev' (by simp [hev'])

private theorem bodyEvents_targets_none (base sp : BitVec 64) (m : Lantern.Reference.Memory) (bytes off out wOff : Nat) :
    ∀ ev ∈ bodyEvents base sp m bytes off out wOff, ev.target = none := by
  intro ev hev
  dsimp only [bodyEvents] at hev
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem tailEvents_targets_none (base sp : BitVec 64) (m : Lantern.Reference.Memory) (bytes off rem out wOff : Nat) :
    ∀ ev ∈ tailEvents base sp m bytes off rem out wOff, ev.target = none := by
  intro ev hev
  dsimp only [tailEvents] at hev
  rcases (show rem = 0 ∨ rem = 1 ∨ (rem ≠ 0 ∧ rem ≠ 1) by omega) with rfl | rfl | ⟨h0, h1⟩
  · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;> rfl
  · simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [h0, h1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem fullEvents_targets_none (base sp : BitVec 64) (m : Lantern.Reference.Memory) (a : Args) :
    ∀ ev ∈ fullEvents base sp m a, ev.target = none := by
  have hloop : ∀ q off wOff ev, ev ∈ loopEvents base sp m a.bytes a.n a.out q off wOff → ev.target = none := by
    intro q
    induction q with
    | zero =>
      intro off wOff ev hev
      rw [loopEvents.eq_1] at hev
      exact tailEvents_targets_none base sp m a.bytes off (a.n - off) a.out wOff ev hev
    | succ q' ih =>
      intro off wOff ev hev
      rw [loopEvents.eq_2, List.mem_append] at hev
      rcases hev with hb | hr
      · exact bodyEvents_targets_none base sp m a.bytes off a.out wOff ev hb
      · exact ih (off + 3) (wOff + 4) ev hr
  intro ev hev
  dsimp only [fullEvents] at hev
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with (rfl | rfl) | hl
  · rfl
  · rfl
  · exact hloop _ _ _ ev hl

private theorem fullEvents_calls (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    calls e (fullEvents e.base e.state.sp m a) = [] :=
  calls_nil_of_none e _ (fullEvents_targets_none e.base e.state.sp m a)

private theorem foldl_max_zero (xs : List Nat) (h : ∀ x ∈ xs, x = 0) :
    xs.foldl max 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : x = 0 := h x (by simp)
    simp only [List.foldl_cons, hx, Nat.max_self]
    exact ih fun y hy => h y (by simp [hy])

private theorem stackUse_zero_of_low (e : Env) (evs : List Lantern.Proofs.ARM64.Contract.Event)
    (h : ∀ ev ∈ evs, ev.low = e.state.sp) :
    stackUse e evs = 0 := by
  unfold stackUse
  apply foldl_max_zero
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨ev, hev, rfl⟩
  rw [h ev hev, BitVec.sub_self, BitVec.toNat_zero]

private theorem bodyEvents_low (base sp : BitVec 64) (m : Lantern.Reference.Memory) (bytes off out wOff : Nat) :
    ∀ ev ∈ bodyEvents base sp m bytes off out wOff, ev.low = sp := by
  intro ev hev
  dsimp only [bodyEvents] at hev
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem tailEvents_low (base sp : BitVec 64) (m : Lantern.Reference.Memory) (bytes off rem out wOff : Nat) :
    ∀ ev ∈ tailEvents base sp m bytes off rem out wOff, ev.low = sp := by
  intro ev hev
  dsimp only [tailEvents] at hev
  rcases (show rem = 0 ∨ rem = 1 ∨ (rem ≠ 0 ∧ rem ≠ 1) by omega) with rfl | rfl | ⟨h0, h1⟩
  · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;> rfl
  · simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [h0, h1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem fullEvents_stackUse (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    stackUse e (fullEvents e.base e.state.sp m a) = 0 := by
  apply stackUse_zero_of_low
  have hloop : ∀ q off wOff ev, ev ∈ loopEvents e.base e.state.sp m a.bytes a.n a.out q off wOff →
      ev.low = e.state.sp := by
    intro q
    induction q with
    | zero =>
      intro off wOff ev hev
      rw [loopEvents.eq_1] at hev
      exact tailEvents_low e.base e.state.sp m a.bytes off (a.n - off) a.out wOff ev hev
    | succ q' ih =>
      intro off wOff ev hev
      rw [loopEvents.eq_2, List.mem_append] at hev
      rcases hev with hb | hr
      · exact bodyEvents_low e.base e.state.sp m a.bytes off a.out wOff ev hb
      · exact ih (off + 3) (wOff + 4) ev hr
  intro ev hev
  dsimp only [fullEvents] at hev
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with (rfl | rfl) | hl
  · rfl
  · rfl
  · exact hloop _ _ _ ev hl

/-! ## `dataBytes` for reads and writes -/

private theorem dataBytes_append (e : Env) (w : Bool) (xs ys : List Lantern.Proofs.ARM64.Contract.Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  simp only [dataBytes, List.flatMap_append, List.filter_append]

private theorem dataBytes_cons_noAccess (e : Env) (w : Bool) (pc sp : BitVec 64) (evs : List Lantern.Proofs.ARM64.Contract.Event) :
    dataBytes e w (evNoAccess pc sp :: evs) = dataBytes e w evs := by
  rfl

private theorem dataBytes_cons_load_true (e : Env) (pc sp addr : BitVec 64) (evs : List Lantern.Proofs.ARM64.Contract.Event) :
    dataBytes e true (evLoad pc sp addr :: evs) = dataBytes e true evs := by
  simp [dataBytes, evLoad]

private theorem dataBytes_cons_store_false (e : Env) (pc sp addr : BitVec 64) (evs : List Lantern.Proofs.ARM64.Contract.Event) :
    dataBytes e false (evStore pc sp addr :: evs) = dataBytes e false evs := by
  simp [dataBytes, evStore]

private theorem dataBytes_cons_load_false (e : Env) (pc sp addr : BitVec 64) (evs : List Lantern.Proofs.ARM64.Contract.Event) :
    dataBytes e false (evLoad pc sp addr :: evs) =
      (if !decide (Lantern.Proofs.ARM64.Contract.stack e addr) && !decide (Lantern.Proofs.ARM64.Contract.image e addr) then [addr] else []) ++
        dataBytes e false evs := by
  by_cases hc : (!decide (Lantern.Proofs.ARM64.Contract.stack e addr) &&
      !decide (Lantern.Proofs.ARM64.Contract.image e addr)) = true <;>
    simp [dataBytes, evLoad, DataAccess.addresses, hc]

private theorem dataBytes_cons_store_true (e : Env) (pc sp addr : BitVec 64) (evs : List Lantern.Proofs.ARM64.Contract.Event) :
    dataBytes e true (evStore pc sp addr :: evs) =
      (if !decide (Lantern.Proofs.ARM64.Contract.stack e addr) && !decide (Lantern.Proofs.ARM64.Contract.image e addr) then [addr] else []) ++
        dataBytes e true evs := by
  by_cases hc : (!decide (Lantern.Proofs.ARM64.Contract.stack e addr) &&
      !decide (Lantern.Proofs.ARM64.Contract.image e addr)) = true <;>
    simp [dataBytes, evStore, DataAccess.addresses, hc]

private theorem rodata_in_image (e : Env) (hfix : fixEnv e) (hplaced : Fits e.base.toNat e.textBytes)
    {k : Nat} (hk : k < 64) :
    Lantern.Proofs.ARM64.Contract.image e (e.base + 172#64 + BitVec.ofNat 64 k) := by
  unfold Lantern.Proofs.ARM64.Contract.image Within
  have htext : e.textBytes = 236 := hfix.2.1
  rw [htext] at hplaced ⊢
  unfold Fits at hplaced
  have hadd : e.base + 172#64 + BitVec.ofNat 64 k = e.base + BitVec.ofNat 64 (172 + k) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  rw [hadd, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 172 + k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : e.base.toNat + (172 + k) < 2 ^ 64)]
  omega

private theorem rodata_load_nil (e : Env) (hfix : fixEnv e) (hplaced : Fits e.base.toNat e.textBytes)
    (pc sp : BitVec 64) {k : Nat} (hk : k < 64) (evs : List Lantern.Proofs.ARM64.Contract.Event) :
    dataBytes e false (evLoad pc sp (e.base + 172#64 + BitVec.ofNat 64 k) :: evs) = dataBytes e false evs := by
  rw [dataBytes_cons_load_false]
  have himg : decide (Lantern.Proofs.ARM64.Contract.image e (e.base + 172#64 + BitVec.ofNat 64 k)) = true :=
    decide_eq_true (rodata_in_image e hfix hplaced hk)
  simp [himg]

private theorem bv_add_zero_ofNat (a off : Nat) :
    BitVec.ofNat 64 (a + off) + 0#64 = BitVec.ofNat 64 (a + (off + 0)) := by
  bv_omega

private theorem bv_add_one_ofNat (a off : Nat) :
    BitVec.ofNat 64 (a + off) + 1#64 = BitVec.ofNat 64 (a + (off + 1)) := by
  bv_omega

private theorem bv_add_two_ofNat (a off : Nat) :
    BitVec.ofNat 64 (a + off) + 2#64 = BitVec.ofNat 64 (a + (off + 2)) := by
  bv_omega

private theorem bv_add_three_ofNat (a off : Nat) :
    BitVec.ofNat 64 (a + off) + 3#64 = BitVec.ofNat 64 (a + (off + 3)) := by
  bv_omega

private theorem bodyEvents_dataBytes_false (e : Env) (hfix : fixEnv e) (hplaced : Fits e.base.toNat e.textBytes)
    (sp : BitVec 64) (m : Lantern.Reference.Memory) (bytes off out wOff : Nat) :
    dataBytes e false (bodyEvents e.base sp m bytes off out wOff) =
      (([0, 1, 2].map fun j => BitVec.ofNat 64 (bytes + (off + j))).filter fun q =>
        !decide (Lantern.Proofs.ARM64.Contract.stack e q) && !decide (Lantern.Proofs.ARM64.Contract.image e q)) := by
  let b0 := (m (BitVec.ofNat 64 (bytes + off))).toNat
  let b1 := (m (BitVec.ofNat 64 (bytes + off + 1))).toNat
  let b2 := (m (BitVec.ofNat 64 (bytes + off + 2))).toNat
  let w := b0 * 2 ^ 16 + b1 * 2 ^ 8 + b2
  have hk0 : w / 2 ^ 18 < 64 := by
    have : b0 < 256 := (m _).isLt; have : b1 < 256 := (m _).isLt; have : b2 < 256 := (m _).isLt
    omega
  have hk1 : w / 2 ^ 12 % 64 < 64 := Nat.mod_lt _ (by decide)
  have hk2 : w / 2 ^ 6 % 64 < 64 := Nat.mod_lt _ (by decide)
  have hk3 : w % 64 < 64 := Nat.mod_lt _ (by decide)
  dsimp only [bodyEvents]
  rw [dataBytes_cons_noAccess, dataBytes_cons_noAccess]
  rw [dataBytes_cons_load_false, dataBytes_cons_load_false, dataBytes_cons_load_false]
  rw [dataBytes_cons_noAccess, dataBytes_cons_noAccess, dataBytes_cons_noAccess,
    dataBytes_cons_noAccess, dataBytes_cons_noAccess]
  rw [rodata_load_nil e hfix hplaced _ sp hk0, dataBytes_cons_store_false, dataBytes_cons_noAccess]
  rw [rodata_load_nil e hfix hplaced _ sp hk1, dataBytes_cons_store_false, dataBytes_cons_noAccess]
  rw [rodata_load_nil e hfix hplaced _ sp hk2, dataBytes_cons_store_false, dataBytes_cons_noAccess]
  rw [rodata_load_nil e hfix hplaced _ sp hk3, dataBytes_cons_store_false, dataBytes_cons_noAccess]
  have hnil : dataBytes e false ([] : List Lantern.Proofs.ARM64.Contract.Event) = [] := rfl
  rw [hnil, bv_add_zero_ofNat, bv_add_one_ofNat, bv_add_two_ofNat]
  simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, List.append_nil]
  split <;> split <;> split <;> simp

private theorem bodyEvents_dataBytes_true (e : Env) (sp : BitVec 64) (m : Lantern.Reference.Memory)
    (bytes off out wOff : Nat) :
    dataBytes e true (bodyEvents e.base sp m bytes off out wOff) =
      (([0, 1, 2, 3].map fun j => BitVec.ofNat 64 (out + (wOff + j))).filter fun q =>
        !decide (Lantern.Proofs.ARM64.Contract.stack e q) && !decide (Lantern.Proofs.ARM64.Contract.image e q)) := by
  dsimp only [bodyEvents]
  rw [dataBytes_cons_noAccess, dataBytes_cons_noAccess,
    dataBytes_cons_load_true, dataBytes_cons_load_true, dataBytes_cons_load_true,
    dataBytes_cons_noAccess, dataBytes_cons_noAccess, dataBytes_cons_noAccess,
    dataBytes_cons_noAccess, dataBytes_cons_noAccess,
    dataBytes_cons_load_true, dataBytes_cons_store_true, dataBytes_cons_noAccess,
    dataBytes_cons_load_true, dataBytes_cons_store_true, dataBytes_cons_noAccess,
    dataBytes_cons_load_true, dataBytes_cons_store_true, dataBytes_cons_noAccess,
    dataBytes_cons_load_true, dataBytes_cons_store_true, dataBytes_cons_noAccess]
  have hnil : dataBytes e true ([] : List Lantern.Proofs.ARM64.Contract.Event) = [] := rfl
  rw [hnil, bv_add_one_ofNat, bv_add_two_ofNat, bv_add_three_ofNat,
    show BitVec.ofNat 64 (out + wOff) = BitVec.ofNat 64 (out + (wOff + 0)) from rfl]
  simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, List.append_nil]
  split <;> split <;> split <;> split <;> simp

private theorem tailEvents_dataBytes_false (e : Env) (hfix : fixEnv e) (hplaced : Fits e.base.toNat e.textBytes)
    (sp : BitVec 64) (m : Lantern.Reference.Memory) (bytes off rem out wOff : Nat) (hrem : rem < 3) :
    dataBytes e false (tailEvents e.base sp m bytes off rem out wOff) =
      (((List.range rem).map fun j => BitVec.ofNat 64 (bytes + (off + j))).filter fun q =>
        !decide (Lantern.Proofs.ARM64.Contract.stack e q) && !decide (Lantern.Proofs.ARM64.Contract.image e q)) := by
  rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 by omega) with rfl | rfl | rfl
  · dsimp only [tailEvents]
    simp only [↓reduceIte]
    rfl
  · let b0 := (m (BitVec.ofNat 64 (bytes + off))).toNat
    let w := b0 * 2 ^ 16
    have hk0 : w / 2 ^ 18 < 64 := by have : b0 < 256 := (m _).isLt; omega
    have hk1 : w / 2 ^ 12 % 64 < 64 := Nat.mod_lt _ (by decide)
    dsimp only [tailEvents]
    simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte]
    rw [dataBytes_cons_noAccess, dataBytes_cons_noAccess, dataBytes_cons_noAccess,
      dataBytes_cons_load_false,
      dataBytes_cons_noAccess, dataBytes_cons_noAccess, dataBytes_cons_noAccess, dataBytes_cons_noAccess,
      rodata_load_nil e hfix hplaced _ sp hk0, dataBytes_cons_store_false, dataBytes_cons_noAccess,
      rodata_load_nil e hfix hplaced _ sp hk1, dataBytes_cons_store_false,
      dataBytes_cons_noAccess, dataBytes_cons_noAccess, dataBytes_cons_noAccess]
    have hnil : dataBytes e false ([] : List Lantern.Proofs.ARM64.Contract.Event) = [] := rfl
    rw [hnil, bv_add_zero_ofNat]
    simp only [List.range_one, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, List.append_nil]
  · let b0 := (m (BitVec.ofNat 64 (bytes + off))).toNat
    let b1 := (m (BitVec.ofNat 64 (bytes + off + 1))).toNat
    let w := b0 * 2 ^ 16 + b1 * 2 ^ 8
    have hk0 : w / 2 ^ 18 < 64 := by have : b0 < 256 := (m _).isLt; have : b1 < 256 := (m _).isLt; omega
    have hk1 : w / 2 ^ 12 % 64 < 64 := Nat.mod_lt _ (by decide)
    have hk2 : w / 2 ^ 6 % 64 < 64 := Nat.mod_lt _ (by decide)
    dsimp only [tailEvents]
    simp only [show ¬((2 : Nat) = 0) by decide, show ¬((2 : Nat) = 1) by decide, ↓reduceIte]
    rw [dataBytes_cons_noAccess, dataBytes_cons_noAccess, dataBytes_cons_noAccess,
      dataBytes_cons_load_false,
      dataBytes_cons_noAccess, dataBytes_cons_noAccess, dataBytes_cons_noAccess,
      dataBytes_cons_load_false,
      dataBytes_cons_noAccess, dataBytes_cons_noAccess,
      rodata_load_nil e hfix hplaced _ sp hk0, dataBytes_cons_store_false, dataBytes_cons_noAccess,
      rodata_load_nil e hfix hplaced _ sp hk1, dataBytes_cons_store_false,
      dataBytes_cons_noAccess, dataBytes_cons_noAccess, dataBytes_cons_noAccess,
      rodata_load_nil e hfix hplaced _ sp hk2, dataBytes_cons_store_false, dataBytes_cons_noAccess]
    have hnil : dataBytes e false ([] : List Lantern.Proofs.ARM64.Contract.Event) = [] := rfl
    rw [hnil, bv_add_zero_ofNat, bv_add_one_ofNat]
    simp only [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil,
      List.filter_cons, List.filter_nil, List.append_nil]
    split <;> split <;> simp

private theorem tailEvents_dataBytes_true (e : Env) (sp : BitVec 64) (m : Lantern.Reference.Memory)
    (bytes off rem out wOff : Nat) (hrem : rem < 3) :
    dataBytes e true (tailEvents e.base sp m bytes off rem out wOff) =
      (((List.range (encodedLen rem)).map fun j => BitVec.ofNat 64 (out + (wOff + j))).filter fun q =>
        !decide (Lantern.Proofs.ARM64.Contract.stack e q) && !decide (Lantern.Proofs.ARM64.Contract.image e q)) := by
  rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 by omega) with rfl | rfl | rfl
  · dsimp only [tailEvents]
    simp only [↓reduceIte]
    rfl
  · dsimp only [tailEvents]
    simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte]
    rw [dataBytes_cons_noAccess, dataBytes_cons_noAccess, dataBytes_cons_noAccess,
      dataBytes_cons_load_true,
      dataBytes_cons_noAccess, dataBytes_cons_noAccess, dataBytes_cons_noAccess, dataBytes_cons_noAccess,
      dataBytes_cons_load_true, dataBytes_cons_store_true, dataBytes_cons_noAccess,
      dataBytes_cons_load_true, dataBytes_cons_store_true,
      dataBytes_cons_noAccess, dataBytes_cons_noAccess, dataBytes_cons_noAccess]
    have hnil : dataBytes e true ([] : List Lantern.Proofs.ARM64.Contract.Event) = [] := rfl
    rw [hnil, bv_add_one_ofNat,
      show BitVec.ofNat 64 (out + wOff) = BitVec.ofNat 64 (out + (wOff + 0)) from rfl]
    simp only [show encodedLen 1 = 2 from rfl, show List.range 2 = [0, 1] from rfl,
      List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, List.append_nil]
    split <;> split <;> simp
  · dsimp only [tailEvents]
    simp only [show ¬((2 : Nat) = 0) by decide, show ¬((2 : Nat) = 1) by decide, ↓reduceIte]
    rw [dataBytes_cons_noAccess, dataBytes_cons_noAccess, dataBytes_cons_noAccess,
      dataBytes_cons_load_true,
      dataBytes_cons_noAccess, dataBytes_cons_noAccess, dataBytes_cons_noAccess,
      dataBytes_cons_load_true,
      dataBytes_cons_noAccess, dataBytes_cons_noAccess,
      dataBytes_cons_load_true, dataBytes_cons_store_true, dataBytes_cons_noAccess,
      dataBytes_cons_load_true, dataBytes_cons_store_true,
      dataBytes_cons_noAccess, dataBytes_cons_noAccess, dataBytes_cons_noAccess,
      dataBytes_cons_load_true, dataBytes_cons_store_true, dataBytes_cons_noAccess]
    have hnil : dataBytes e true ([] : List Lantern.Proofs.ARM64.Contract.Event) = [] := rfl
    rw [hnil, bv_add_one_ofNat, bv_add_two_ofNat,
      show BitVec.ofNat 64 (out + wOff) = BitVec.ofNat 64 (out + (wOff + 0)) from rfl]
    simp only [show encodedLen 2 = 3 from rfl, show List.range 3 = [0, 1, 2] from rfl,
      List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, List.append_nil]
    split <;> split <;> split <;> simp

private theorem loopEvents_dataBytes_false (e : Env) (hfix : fixEnv e) (hplaced : Fits e.base.toNat e.textBytes)
    (sp : BitVec 64) (m : Lantern.Reference.Memory) (bytes n out : Nat) :
    ∀ q off wOff, (n - off) / 3 = q →
      dataBytes e false (loopEvents e.base sp m bytes n out q off wOff) =
        (((List.range (n - off)).map fun j => BitVec.ofNat 64 (bytes + (off + j))).filter fun q =>
          !decide (Lantern.Proofs.ARM64.Contract.stack e q) && !decide (Lantern.Proofs.ARM64.Contract.image e q)) := by
  intro q
  induction q with
  | zero =>
    intro off wOff hq
    rw [loopEvents.eq_1]
    exact tailEvents_dataBytes_false e hfix hplaced sp m bytes off (n - off) out wOff (by omega)
  | succ q' ih =>
    intro off wOff hq
    have hge : 3 ≤ n - off := by omega
    have hsplit : n - off = 3 + (n - (off + 3)) := by omega
    rw [loopEvents.eq_2, dataBytes_append, bodyEvents_dataBytes_false e hfix hplaced,
      ih (off + 3) (wOff + 4) (by omega), hsplit, List.range_add]
    simp only [List.map_append, List.filter_append, List.map_map, show List.range 3 = [0, 1, 2] from rfl]
    congr 1
    simp only [Function.comp_def]
    congr 2
    funext j
    rw [show off + (3 + j) = (off + 3) + j by omega]

private theorem loopEvents_dataBytes_true (e : Env) (sp : BitVec 64) (m : Lantern.Reference.Memory)
    (bytes n out : Nat) :
    ∀ q off wOff, (n - off) / 3 = q →
      dataBytes e true (loopEvents e.base sp m bytes n out q off wOff) =
        (((List.range (encodedLen (n - off))).map fun j => BitVec.ofNat 64 (out + (wOff + j))).filter fun q =>
          !decide (Lantern.Proofs.ARM64.Contract.stack e q) && !decide (Lantern.Proofs.ARM64.Contract.image e q)) := by
  intro q
  induction q with
  | zero =>
    intro off wOff hq
    rw [loopEvents.eq_1]
    exact tailEvents_dataBytes_true e sp m bytes off (n - off) out wOff (by omega)
  | succ q' ih =>
    intro off wOff hq
    have hge : 3 ≤ n - off := by omega
    have hsplit : n - off = (n - (off + 3)) + 3 := by omega
    have henc : encodedLen (n - off) = 4 + encodedLen (n - (off + 3)) := by
      rw [hsplit]; simp only [encodedLen]; omega
    rw [loopEvents.eq_2, dataBytes_append, bodyEvents_dataBytes_true,
      ih (off + 3) (wOff + 4) (by omega), henc, List.range_add]
    simp only [List.map_append, List.filter_append, List.map_map, show List.range 4 = [0, 1, 2, 3] from rfl]
    congr 1
    simp only [Function.comp_def]
    congr 2
    funext j
    rw [show wOff + (4 + j) = (wOff + 4) + j by omega]

private theorem fullEvents_dataBytes_false (e : Env) (hfix : fixEnv e) (hplaced : Fits e.base.toNat e.textBytes)
    (m : Lantern.Reference.Memory) (a : Args) :
    dataBytes e false (fullEvents e.base e.state.sp m a) =
      (((List.range a.n).map fun j => BitVec.ofNat 64 (a.bytes + j)).filter fun q =>
        !decide (Lantern.Proofs.ARM64.Contract.stack e q) && !decide (Lantern.Proofs.ARM64.Contract.image e q)) := by
  dsimp only [fullEvents, List.cons_append, List.nil_append]
  rw [dataBytes_cons_noAccess, dataBytes_cons_noAccess,
    loopEvents_dataBytes_false e hfix hplaced e.state.sp m a.bytes a.n a.out (a.n / 3) 0 0 (by simp)]
  simp

private theorem fullEvents_dataBytes_true (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    dataBytes e true (fullEvents e.base e.state.sp m a) =
      (((List.range (encodedLen a.n)).map fun j => BitVec.ofNat 64 (a.out + j)).filter fun q =>
        !decide (Lantern.Proofs.ARM64.Contract.stack e q) && !decide (Lantern.Proofs.ARM64.Contract.image e q)) := by
  dsimp only [fullEvents, List.cons_append, List.nil_append]
  rw [dataBytes_cons_noAccess, dataBytes_cons_noAccess,
    loopEvents_dataBytes_true e e.state.sp m a.bytes a.n a.out (a.n / 3) 0 0 (by simp)]
  simp

/-! ## Top-level `return_end`, `equal`, `publicTrace`, and `nonVacuity` -/

theorem return_end :
    ∀ e m a f run, spec.entry m a → machine.admissible e m a →
      machine.exec e f run → f.readReg64 (argReg 2) = BitVec.ofNat 64 (a.out + encodedLen a.n) := by
  intro e m a f run hentry hadm hexec
  change Lantern.Proofs.ARM64.Contract.Env at e
  have hrunEnv := runEnv_of_entry_adm hentry hadm
  obtain ⟨f0, hwalk0, _, _, _, hfx2, _⟩ := exec_full hrunEnv
  rcases hexec with ⟨evs', hwalk', _⟩
  have hwalk0' : DWalk e.prog e.mkEvent 0 e.state f0 (fullEvents e.base e.state.sp m a) := by
    rw [hrunEnv.hfix.2.2.2.2.2.2.2]; exact hwalk0
  obtain ⟨hf_eq, _⟩ := DWalk.unique hwalk' hwalk0'
  rw [hf_eq]
  exact hfx2

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hentry hadm
  change Lantern.Proofs.ARM64.Contract.Env at e
  have hrunEnv := runEnv_of_entry_adm hentry hadm
  have hfix := hrunEnv.hfix
  have hadm_base := hrunEnv.hadm
  obtain ⟨f, hwalk, _, hfpc, hfmem, _, hfpres⟩ := exec_full hrunEnv
  have hwalk_e : DWalk e.prog e.mkEvent 0 e.state f (fullEvents e.base e.state.sp m a) := by
    rw [hfix.2.2.2.2.2.2.2]; exact hwalk
  refine ⟨⟨f, project e f (fullEvents e.base e.state.sp m a),
      fullEvents e.base e.state.sp m a, hwalk_e, rfl⟩, ?_⟩
  intro f' run' hexec'
  rcases hexec' with ⟨evs', hwalk', hproj⟩
  obtain ⟨hf_eq, hevs_eq⟩ := DWalk.unique hwalk' hwalk_e
  subst hf_eq; subst hevs_eq
  rw [hproj]
  refine ⟨?_, ⟨hfpc, hfpres.1, ?_, ?_⟩⟩
  · refine
      { result := ?_
        writes := ?_
        reads := ?_
        unchanged := ?_
        rollback := ?_
        noFailedEffects := ?_
        calls := ?_
        stack := ?_
        steps := ?_
        effects := ?_ }
    · -- 1. Reference behaviour: result
      unfold Lantern.Reference.Base64Url.spec
      dsimp only [project]
      apply holdsBytes_of_encodeRange
      intro j hj
      rw [hfmem]
      have hfits_d : a.out + (bvEncodeRange m a.bytes a.n).length ≤ 2 ^ 64 := by
        rw [bvEncodeRange_length]; exact hentry.2.2.2.2.1
      have hlen : j < (bvEncodeRange m a.bytes a.n).length := by
        rw [bvEncodeRange_length]; exact hj
      have hw := mem_writeBytes_read8_eq e.state.mem (BitVec.ofNat 64 a.out)
        (bvEncodeRange m a.bytes a.n) (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact hfits_d) j hlen
      apply UInt8.eq_of_toBitVec_eq
      rw [← bvEncodeRange_eq_at m a.bytes a.n j hj]
      have haddr : BitVec.ofNat 64 (a.out + j) = BitVec.ofNat 64 a.out + BitVec.ofNat 64 j := by bv_omega
      change (e.state.mem.writeBytes (BitVec.ofNat 64 a.out)
          (bvEncodeRange m a.bytes a.n)).read8 (BitVec.ofNat 64 (a.out + j)) = _
      rw [haddr, hw]
    · -- 3. Lantern.Reference.Memory safety: writes
      intro p hp
      dsimp only [project] at hp
      rw [fullEvents_dataBytes_true] at hp
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      left
      unfold Lantern.Reference.Base64Url.spec Within
      dsimp only
      have hfits : Fits a.out (encodedLen a.n) := hentry.2.2.2.2.1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)]
      omega
    · -- 3. Lantern.Reference.Memory safety: reads
      intro p hp
      dsimp only [project] at hp
      rw [fullEvents_dataBytes_false e hfix hadm_base.placed] at hp
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      left
      unfold Lantern.Reference.Base64Url.spec Within
      dsimp only
      have hfits : Fits a.bytes a.n := hentry.2.2.2.1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)]
      omega
    · -- 1/3. Frame: unchanged outside writable & stack
      intro p hnw _ _
      dsimp only [project]
      rw [hfmem]
      have hfits : Fits a.out (encodedLen a.n) := hentry.2.2.2.2.1
      have hout : ∀ j < (bvEncodeRange m a.bytes a.n).length, BitVec.ofNat 64 a.out + BitVec.ofNat 64 j ≠ p := by
        intro j hj heq
        rw [bvEncodeRange_length] at hj
        apply hnw
        unfold Lantern.Reference.Base64Url.spec Within
        dsimp only
        rw [← heq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold Fits at hfits; omega),
          Nat.mod_eq_of_lt (by unfold Fits at hfits; omega),
          Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)]
        omega
      rw [mem_writeBytes_read8_ne e.state.mem (BitVec.ofNat 64 a.out) (bvEncodeRange m a.bytes a.n) p hout]
      exact hadm_base.memory p
    · -- 2. State preservation: rollback
      intro _ p hp
      cases hp
    · -- 2/7. No failed effects
      intro _; rfl
    · -- 4. Calls
      intro c hc
      dsimp only [project] at hc
      rw [fullEvents_calls] at hc
      cases hc
    · -- 5. Stack bound
      dsimp only [project]
      rw [fullEvents_stackUse]
      exact Nat.le_refl _
    · -- 5. Step bound
      dsimp only [project, stepBound]
      rw [fullEvents_length]
      exact Nat.le_refl _
    · -- 7. Effects
      rfl
  · -- Returned callee-saved X19..X29
    intro k hk19 hk29
    have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hk1 : BitVec.ofNat 5 k ≠ 1#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hk2 : BitVec.ofNat 5 k ≠ 2#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hk9 : BitVec.ofNat 5 k ≠ 9#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hk10 : BitVec.ofNat 5 k ≠ 10#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hk11 : BitVec.ofNat 5 k ≠ 11#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hk13 : BitVec.ofNat 5 k ≠ 13#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    exact hfpres.2 (BitVec.ofNat 5 k) hk0 hk1 hk2 hk9 hk10 hk11 hk13
  · -- Returned X18 untouched
    exact hfpres.2 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hentry1 hentry2 hadm1 hadm2 hpub _ hexec1 hexec2
  change Lantern.Proofs.ARM64.Contract.Env at e₁ e₂
  have hrun1 := runEnv_of_entry_adm hentry1 hadm1
  have hrun2 := runEnv_of_entry_adm hentry2 hadm2
  obtain ⟨f₁', hwalk1', _⟩ := exec_full hrun1
  obtain ⟨f₂', hwalk2', _⟩ := exec_full hrun2
  rcases hexec1 with ⟨evs1, hwalk1, rfl⟩
  rcases hexec2 with ⟨evs2, hwalk2, rfl⟩
  have hwalk1'' : DWalk e₁.prog e₁.mkEvent 0 e₁.state f₁' (fullEvents e₁.base e₁.state.sp m₁ a) := by
    rw [hrun1.hfix.2.2.2.2.2.2.2]; exact hwalk1'
  have hwalk2'' : DWalk e₂.prog e₂.mkEvent 0 e₂.state f₂' (fullEvents e₂.base e₂.state.sp m₂ a) := by
    rw [hrun2.hfix.2.2.2.2.2.2.2]; exact hwalk2'
  obtain ⟨_, hevs1⟩ := DWalk.unique hwalk1 hwalk1''
  obtain ⟨_, hevs2⟩ := DWalk.unique hwalk2 hwalk2''
  subst hevs1; subst hevs2
  have hpred : ∀ q : Lantern.Reference.Address,
      (!decide (Lantern.Proofs.ARM64.Contract.stack e₁ q) && !decide (Lantern.Proofs.ARM64.Contract.image e₁ q)) =
      (!decide (Lantern.Proofs.ARM64.Contract.stack e₂ q) && !decide (Lantern.Proofs.ARM64.Contract.image e₂ q)) := by
    intro q
    have hst : Lantern.Proofs.ARM64.Contract.stack e₁ q ↔ Lantern.Proofs.ARM64.Contract.stack e₂ q := by
      unfold Lantern.Proofs.ARM64.Contract.stack
      rw [hpub.2.2.2.1, hpub.2.2.2.2.2.1]
    have him : Lantern.Proofs.ARM64.Contract.image e₁ q ↔ Lantern.Proofs.ARM64.Contract.image e₂ q := by
      unfold Lantern.Proofs.ARM64.Contract.image
      rw [hpub.1, hpub.2.1]
    have hs_dec : decide (Lantern.Proofs.ARM64.Contract.stack e₁ q) = decide (Lantern.Proofs.ARM64.Contract.stack e₂ q) := by
      by_cases h : Lantern.Proofs.ARM64.Contract.stack e₁ q
      · simp [h, hst.mp h]
      · simp [h, mt hst.mpr h]
    have hi_dec : decide (Lantern.Proofs.ARM64.Contract.image e₁ q) = decide (Lantern.Proofs.ARM64.Contract.image e₂ q) := by
      by_cases h : Lantern.Proofs.ARM64.Contract.image e₁ q
      · simp [h, him.mp h]
      · simp [h, mt him.mpr h]
    rw [hs_dec, hi_dec]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project]
    rw [fullEvents_dataBytes_false e₁ hrun1.hfix hrun1.hadm.placed,
      fullEvents_dataBytes_false e₂ hrun2.hfix hrun2.hadm.placed]
    congr 1; funext q; exact hpred q
  · dsimp only [project]
    rw [fullEvents_dataBytes_true, fullEvents_dataBytes_true]
    congr 1; funext q; exact hpred q
  · dsimp only [project]
    rw [fullEvents_calls, fullEvents_calls]
  · dsimp only [project]
    rw [fullEvents_length, fullEvents_length]

private def nvBase : BitVec 64 := 0x100000#64
private def nvSp : BitVec 64 := 0x400000#64

private def nvMem : Arm64.Memory :=
  { cells := fun p =>
      if nvBase.toNat ≤ p.toNat ∧ p.toNat < nvBase.toNat + 236 then
        some (some Perm.rx, imageCodeBytes[p.toNat - nvBase.toNat]!)
      else
        some (some Perm.rw, 0#8) }

private theorem nvMem_codeLoaded :
    ({ base := nvBase, code := imageCodeBytes, externs := fun _ => none : Arm64.Program }).CodeLoaded nvMem := by
  refine codeLoaded_intro rfl ?_ ?_
  · dsimp only
    rw [show nvBase.toNat = 0x100000 from rfl, imageCodeBytes_length, show textSize = 236 from rfl]
    omega
  intro i hi
  have hlen : i < 236 := by
    change i < imageCodeBytes.length at hi
    rwa [imageCodeBytes_length, show textSize = 236 from rfl] at hi
  have hbase : nvBase.toNat = 0x100000 := rfl
  have haddr : (nvBase + BitVec.ofNat 64 i).toNat = nvBase.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hbase,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcond : nvBase.toNat ≤ (nvBase + BitVec.ofNat 64 i).toNat ∧
      (nvBase + BitVec.ofNat 64 i).toNat < nvBase.toNat + 236 := by
    rw [haddr]; omega
  have hsub : (nvBase + BitVec.ofNat 64 i).toNat - nvBase.toNat = i := by
    rw [haddr]; omega
  have hget : imageCodeBytes[i]! = imageCodeBytes[i] := getElem!_pos imageCodeBytes i hi
  have hcell : nvMem.cells (nvBase + BitVec.ofNat 64 i) =
      some (some Perm.rx, imageCodeBytes[i]) := by
    dsimp only [nvMem]
    simp only [hcond.1, hcond.2, and_self, ↓reduceIte, hsub]
    rw [hget]
  refine ⟨?_, ?_, ?_⟩
  · simp [Arm64.Memory.read8, hcell]; rfl
  · simp [Arm64.Memory.perm, hcell]; rfl
  · simp [Arm64.Memory.isLazyFree, hcell]; rfl

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x200000, 0, 0x300000⟩
  let m : Lantern.Reference.Memory := fun p => nvMem.read8 p
  let prog : Arm64.Program := { base := nvBase, code := imageCodeBytes, externs := fun _ => none }
  let regs0 : RegFile :=
    { regs := fun r =>
        if r = 0#5 then BitVec.ofNat 64 a.bytes
        else if r = 1#5 then BitVec.ofNat 64 a.n
        else if r = 2#5 then BitVec.ofNat 64 a.out
        else 0#64 }
  let st0 : Arm64.State :=
    { regs := regs0
      sp := nvSp
      pc := nvBase
      mem := nvMem
      status := .Running }
  let e : Lantern.Proofs.ARM64.Contract.Env :=
    { state := st0
      prog := prog
      base := nvBase
      textBytes := textSize
      calleeName := fun _ => ""
      mkEvent := mkEvent
      stackBytes := 0
      entryOffset := 0 }
  have hentry : spec.entry m a := by
    simp only [spec, a, encodedLen, Fits, Apart]
    decide
  refine ⟨e, m, a, hentry, ⟨rfl, rfl, (by decide), rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  refine
    { loaded := nvMem_codeLoaded
      placed := by change (0x100000#64 : BitVec 64).toNat + textSize ≤ 2 ^ 64; rw [show textSize = 236 from rfl]; decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := ?_
      argFit := ?_
      spAligned := by change (0x400000#64 : BitVec 64).toNat % 16 = 0; decide
      stackBytes := rfl
      stackRoom := by change 0 ≤ (0x400000#64 : BitVec 64).toNat; omega
      stackApart := ?_
      dataApart := ?_
      stackPerm := ?_
      readPerm := ?_
      writePerm := ?_ }
  · intro i hi
    simp only [argsList, List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp [e, st0, regs0, argsList, a, argReg, Arm64.State.readReg64, RegFile.read]
  · intro x hx
    simp only [argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · intro p hp
    unfold Lantern.Proofs.ARM64.Contract.stack at hp
    change nvSp.toNat - 0 ≤ p.toNat ∧ p.toNat < nvSp.toNat at hp
    omega
  · intro p hp
    simp only [spec, encodedLen, a, Within] at hp
    omega
  · intro p hp
    unfold Lantern.Proofs.ARM64.Contract.stack at hp
    change nvSp.toNat - 0 ≤ p.toNat ∧ p.toNat < nvSp.toNat at hp
    omega
  · intro p hp
    simp only [spec, a, Within] at hp
    omega
  · intro p hp
    simp only [spec, encodedLen, a, Within] at hp
    omega

end Lantern.ARM64.lantern_base64url
