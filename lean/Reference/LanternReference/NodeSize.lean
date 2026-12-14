import EthLib.Base.Uint64
import LanternReference.DbSize
import LanternReference.SeenSize

/-! The portable Node layout in docs/reference/node.md, using the pinned EthLib
little-endian decoding and checked Uint64 arithmetic. -/

namespace Lantern.Reference.NodeSize

open Lantern.Models Lantern.Contract EthLib.Base

set_option maxHeartbeats 4000000

inductive Field where
  | blocks | checkpoints | powBlocks | peers | streams | requestBytes
  | p2pOut | messages | blobs | engineBytes | dbSlots | dbRoots | apiStreams
  | pool | proposers | eth1Blocks | eth1Deposits | responses | responseBytes
  deriving DecidableEq, Repr

def Field.offset : Field → Nat
  | .blocks => 0
  | .checkpoints => 8
  | .powBlocks => 16
  | .peers => 24
  | .streams => 32
  | .requestBytes => 40
  | .p2pOut => 48
  | .messages => 56
  | .blobs => 64
  | .engineBytes => 72
  | .dbSlots => 80
  | .dbRoots => 88
  | .apiStreams => 96
  | .pool => 104
  | .proposers => 112
  | .eth1Blocks => 120
  | .eth1Deposits => 128
  | .responses => 136
  | .responseBytes => 144

abbrev Room := Field → UInt64
abbrev roomBytes : Nat := 152
abbrev resultBytes : Nat := 8
abbrev streamFixed : Nat := 88
abbrev responseFixed : Nat := 32
abbrev listFixed : Nat := 24
abbrev rawBytesLimit : Nat := 2 ^ 32

/-- The fixed Node fields, Config, ApiIdentity, subnet timers and metrics.
Both presets use the same counts and portable field widths here. -/
abbrev fixedBytes : Nat := 728 + (408 + 512 + 496 + 512) + 936 + 2032 + 8 * (4 + 64) + 16 + 88

structure Args where
  preset : Preset
  room : Nat
  size : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.room, a.size]

def decodeRoom (m : Memory) (p : Nat) : Room :=
  fun f => UInt64.ofNat (SeenSize.ethRead m (p + f.offset) 8)

theorem decodeField (m : Memory) (p : Nat) (f : Field) :
    (decodeRoom m p f).toNat = u64At m (p + f.offset) := by
  simp only [decodeRoom, SeenSize.ethRead_eq, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (DbSize.u64At_lt m (p + f.offset))

inductive PartSize where
  | scaled (count : UInt64) (stride : Nat)
  | bytes (size : Nat)

def PartSize.exact : PartSize → Nat
  | .scaled count stride => count.toNat * stride
  | .bytes size => size

def PartSize.checked : PartSize → Except ArithError UInt64
  | .scaled count stride => do
    let width ← Uint64.ofNatChecked stride
    Uint64.mulChecked count width
  | .bytes size => Uint64.ofNatChecked size

def PartSize.strideFits : PartSize → Prop
  | .scaled _ stride => stride < 2 ^ 64
  | .bytes _ => True

def streamStride (r : Room) : Nat := roundUp8 (streamFixed + (r .requestBytes).toNat)
def responseStride (r : Room) : Nat := roundUp8 (responseFixed + (r .responseBytes).toNat)
def listBytes (n : Nat) : Nat := roundUp8 (listFixed + n)

/-- The portable Node parts in layout order, including their embedded headers. -/
def layout (r : Room) : List PartSize :=
  [.scaled (r .blocks) 248,
   .scaled (r .checkpoints) 48,
   .scaled (r .powBlocks) 96,
   .scaled (r .peers) 240,
   .scaled (r .streams) (streamStride r),
   .scaled (r .messages) 96,
   .scaled (r .blobs) 72,
   .scaled (r .apiStreams) 720,
   .scaled (r .pool) 96,
   .scaled (r .proposers) 136,
   .bytes (listBytes (r .p2pOut).toNat),
   .bytes (listBytes (r .engineBytes).toNat),
   .bytes (DbSize.exactSize (r .dbSlots).toNat (r .dbRoots).toNat),
   .scaled (r .eth1Blocks) 88,
   .scaled (r .eth1Deposits) 200,
   .scaled (r .eth1Deposits) 32,
   .scaled (r .eth1Deposits) 48,
   .scaled (r .responses) (responseStride r)]

def exactSize (r : Room) : Nat := fixedBytes + ((layout r).map PartSize.exact).sum

def validFields (r : Room) : Prop :=
  (r .requestBytes).toNat < rawBytesLimit ∧ (r .responseBytes).toNat < rawBytesLimit ∧
  (r .dbRoots).toNat.isPowerOfTwo

instance (r : Room) : Decidable (validFields r) :=
  inferInstanceAs (Decidable ((r .requestBytes).toNat < rawBytesLimit ∧
    (r .responseBytes).toNat < rawBytesLimit ∧ (r .dbRoots).toNat.isPowerOfTwo))

def accepts (r : Room) : Prop := validFields r ∧ exactSize r < 2 ^ 64

instance (r : Room) : Decidable (accepts r) := inferInstanceAs (Decidable (validFields r ∧ exactSize r < 2 ^ 64))

private def checkedLayout (parts : List PartSize) (acc : UInt64) : Except ArithError UInt64 :=
  match parts with
  | [] => .ok acc
  | part :: rest => do
    let amount ← part.checked
    let next ← Uint64.addChecked acc amount
    checkedLayout rest next

def checkedSize (r : Room) : Except ArithError UInt64 :=
  if validFields r then checkedLayout (layout r) (UInt64.ofNat fixedBytes) else .error .overflow

private theorem ofNatChecked_eq (x : Nat) :
    Uint64.ofNatChecked x = if x < 2 ^ 64 then .ok (UInt64.ofNat x) else .error .overflow := by
  by_cases hx : x < 2 ^ 64
  · have hWord : UInt64.ofNatLT x hx = UInt64.ofNat x := by
      apply UInt64.toNat_inj.1
      rw [UInt64.toNat_ofNatLT, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hx]
    simp [Uint64.ofNatChecked, Uint64.ofNat?, hx, hWord]
  · simp [Uint64.ofNatChecked, Uint64.ofNat?, hx]

private theorem partChecked_eq (part : PartSize) (h : part.strideFits) :
    part.checked = if part.exact < 2 ^ 64 then .ok (UInt64.ofNat part.exact) else .error .overflow := by
  cases part with
  | bytes n => exact ofNatChecked_eq n
  | scaled count stride =>
    change stride < 2 ^ 64 at h
    simp only [PartSize.checked, PartSize.exact, ofNatChecked_eq, h, ite_true, Bind.bind,
      Except.bind, Uint64.mulChecked, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
    by_cases hp : count.toNat * stride < 2 ^ 64
    · simp only [hp, ite_true]
      apply congrArg Except.ok
      apply UInt64.toNat_inj.1
      rw [UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
    · simp only [hp, ite_false]

private theorem checkedLayout_eq (parts : List PartSize) (acc : UInt64)
    (h : ∀ p ∈ parts, PartSize.strideFits p) :
    checkedLayout parts acc =
      if acc.toNat + (parts.map PartSize.exact).sum < 2 ^ 64 then
        .ok (UInt64.ofNat (acc.toNat + (parts.map PartSize.exact).sum))
      else .error .overflow := by
  induction parts generalizing acc with
  | nil =>
    have ha : acc.toNat < 2 ^ 64 := acc.toBitVec.isLt
    simp [checkedLayout, ha]
  | cons p rest ih =>
    simp only [checkedLayout, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    rw [partChecked_eq p (h p (List.mem_cons_self))]
    by_cases hp : p.exact < 2 ^ 64
    · simp only [hp, ite_true, Bind.bind, Except.bind, Uint64.addChecked, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hp]
      by_cases hs : acc.toNat + p.exact < 2 ^ 64
      · simp only [hs, ite_true]
        rw [ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))]
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hs]
      · have hn : ¬acc.toNat + p.exact + (rest.map PartSize.exact).sum < 2 ^ 64 := by omega
        simp [hs, hn]
    · have hn : ¬acc.toNat + p.exact + (rest.map PartSize.exact).sum < 2 ^ 64 := by omega
      simp [hp, hn, Bind.bind, Except.bind]

theorem checkedSize_eq (r : Room) :
    checkedSize r = if accepts r then .ok (UInt64.ofNat (exactSize r)) else .error .overflow := by
  by_cases hv : validFields r
  · simp only [checkedSize, accepts, hv, ite_true, true_and, exactSize]
    rw [checkedLayout_eq]
    · rfl
    · have hStream : streamStride r < 2 ^ 64 := by
        have hs := hv.1
        simp only [streamStride, roundUp8, streamFixed, rawBytesLimit] at *
        omega
      have hResponse : responseStride r < 2 ^ 64 := by
        have hr := hv.2.1
        simp only [responseStride, roundUp8, responseFixed, rawBytesLimit] at *
        omega
      simp only [layout, List.mem_cons, List.not_mem_nil, or_false]
      intro p hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hStream | exact hResponse | simp only [PartSize.strideFits] <;> decide
  · simp [checkedSize, accepts, hv]

def entry (_m : Memory) (a : Args) : Prop :=
  a.room % 8 = 0 ∧ Fits a.room roomBytes ∧
  a.size % 8 = 0 ∧ Fits a.size resultBytes ∧ Apart a.room roomBytes a.size resultBytes

def readable (_m : Memory) (a : Args) (p : Address) : Prop := Within a.room roomBytes p
def writable (_m : Memory) (a : Args) (p : Address) : Prop := Within a.size resultBytes p

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  match checkedSize (decodeRoom m a.room) with
  | .ok size => status = Status.OK ∧ HoldsU64 m' a.size size.toNat
  | .error _ => status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.size resultBytes

def spec : Spec Args where
  name := "lantern_node_size"
  entry := entry
  readable := readable
  writable := writable
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ actions => actions = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem result_iff (m : Memory) (a : Args) (status : Nat) (m' : Memory) :
    result m a status m' ↔
      if accepts (decodeRoom m a.room) then
        status = Status.OK ∧ HoldsU64 m' a.size (exactSize (decodeRoom m a.room))
      else status = Status.INVALID_OVERFLOW ∧ SameBytes m m' a.size resultBytes := by
  unfold result
  rw [checkedSize_eq]
  by_cases h : accepts (decodeRoom m a.room)
  · simp only [h, ite_true, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h.2]
  · simp only [h, ite_false]

set_option linter.constructorNameAsVariable false in
theorem capacity : spec.CapacityRulesOutTooSmall := by
  unfold Spec.CapacityRulesOutTooSmall
  intro m a status m' _ _ h
  simp only [spec, result] at h
  generalize checkedSize (decodeRoom m a.room) = outcome at h
  cases outcome with
  | ok word =>
    have hs : status = 0 := h.1
    exact Nat.ne_of_lt (by rw [hs]; decide)
  | error reason =>
    have hs : status = 4 := h.1
    exact Nat.ne_of_gt (by rw [hs]; decide)

theorem inRoom {a : Args} {j : Nat} (hFit : Fits a.room roomBytes) (hj : j < roomBytes) :
    Within a.room roomBytes (addr (a.room + j)) := by
  unfold Fits at hFit
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem fieldFits (f : Field) : f.offset + 8 ≤ roomBytes := by cases f <;> decide

theorem dbPart_agrees (r : Room) (h : accepts r) :
    DbSize.checkedSize (r .dbSlots) (r .dbRoots) =
      .ok (UInt64.ofNat (DbSize.exactSize (r .dbSlots).toNat (r .dbRoots).toNat)) := by
  rw [DbSize.checkedSize_eq]
  have hdb : DbSize.exactSize (r .dbSlots).toNat (r .dbRoots).toNat ≤ exactSize r := by
    simp only [exactSize, layout, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, PartSize.exact]
    omega
  rw [ite_eq_left ⟨h.1.2.2, Nat.lt_of_le_of_lt hdb h.2⟩]

theorem exactSize_aligned (r : Room) : exactSize r % 8 = 0 := by
  simp only [exactSize, layout, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, PartSize.exact,
    streamStride, responseStride, listBytes, roundUp8, DbSize.exactSize,
    DbSize.fixedBytes, DbSize.slotStride, DbSize.rootStride, fixedBytes]
  have hs (x y : Nat) : (x * (y * 8)) % 8 = 0 := by
    rw [← Nat.mul_assoc, Nat.mul_mod_left]
  generalize (r Field.streams).toNat = s
  generalize (r Field.responses).toNat = t
  generalize (streamFixed + (r Field.requestBytes).toNat + 7) / 8 = u
  generalize (responseFixed + (r Field.responseBytes).toNat + 7) / 8 = v
  have hsu := hs s u
  have htv := hs t v
  omega

end Lantern.Reference.NodeSize
