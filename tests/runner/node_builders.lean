import LanternReference.NodeBuilders

/-! Replay the generated binary fixtures against the registered reference relation. -/
namespace NodeBuildersVectors

open Lantern.Reference Lantern.Reference.NodeBuilders
open EthLib.Consensus

private structure Patch where
  offset : Nat
  bytes : ByteArray

private structure Vector where
  fork : Lantern.Models.Fork
  control : Nat
  stream : Nat
  extent : Nat
  before : ByteArray
  after : ByteArray
  status : Nat
  patches : List Patch

private abbrev Parser := StateT Nat (Except String)

private def take (input : ByteArray) (count : Nat) : Parser ByteArray := do
  let pos ← get
  if pos + count > input.size then throw s!"truncated corpus at byte {pos}"
  set (pos + count)
  return input.extract pos (pos + count)

private def word (input : ByteArray) : Parser Nat := do
  let bytes ← take input 8
  return (List.range 8).foldl (fun n i => n + bytes[i]!.toNat * 256 ^ i) 0

private def readFork (input : ByteArray) : Parser Lantern.Models.Fork := do
  match ← word input with
  | 0 => return .phase0
  | 1 => return .altair
  | 2 => return .bellatrix
  | 3 => return .capella
  | 4 => return .deneb
  | 5 => return .electra
  | 6 => return .fulu
  | 7 => return .gloas
  | n => throw s!"invalid fork {n}"

private def readVector (input : ByteArray) : Parser Vector := do
  let fork ← readFork input
  let control ← word input
  let stream ← word input
  let http10 ← word input
  let _scratch ← word input
  let extent ← word input
  let patchCount ← word input
  let status ← word input
  let requestSize ← word input
  if control > 1 || stream > 1 || http10 > 1 ||
      extent == 0 || extent > 0x330000 || extent % 8 != 0 ||
      (requestSize != 0 && requestSize != 280) then
    throw "invalid vector header"
  let before ← take input outBytes
  let after ← take input outBytes
  let _ ← take input requestSize
  let mut patches := []
  let mut next := 0
  for _ in [:patchCount] do
    let offset ← word input
    let size ← word input
    if offset < next || size == 0 || offset + size > extent then throw "invalid state patch"
    let bytes ← take input size
    patches := ⟨offset, bytes⟩ :: patches
    next := offset + size
  return ⟨fork, control, stream, extent, before, after, status, patches.reverse⟩

private def patchByte (patches : List Patch) (index : Nat) : UInt8 :=
  match patches with
  | [] => 0
  | patch :: rest =>
    if patch.offset ≤ index ∧ index < patch.offset + patch.bytes.size then
      patch.bytes[index - patch.offset]!
    else patchByte rest index

private def memory (a : Args) (patches : List Patch) (out : ByteArray) (p : Address) : BitVec 8 :=
  let n := p.toNat
  if a.out ≤ n ∧ n < a.out + outBytes then (out[n - a.out]!).toBitVec
  else if a.state ≤ n ∧ n < a.state + a.stateBytes then
    (patchByte patches (n - a.state)).toBitVec
  else 0

private theorem sameState (a : Args) (patches : List Patch) (before after : ByteArray)
    (fit : Fits a.state a.stateBytes) (disjoint : a.state + a.stateBytes ≤ a.out) :
    SameBytes (memory a patches before) (memory a patches after) a.state a.stateBytes := by
  intro i hi
  have atState : (addr (a.state + i)).toNat = a.state + i := by
    apply Nat.mod_eq_of_lt
    unfold Fits at fit
    omega
  have noOut : ¬(a.out ≤ a.state + i ∧ a.state + i < a.out + outBytes) := by omega
  simp only [memory, atState, ite_eq_right noOut]

private theorem readLE_lt (m : Memory) (a : Nat) : ∀ width, readLE m a width < 256 ^ width
  | 0 => by simp [readLE]
  | width + 1 => by
    have rest := readLE_lt m (a + 1) width
    have first := (byteAt m a).toBitVec.isLt
    change (byteAt m a).toNat < 256 at first
    simp only [readLE, Nat.pow_succ]
    omega

private theorem wordHolds (m : Memory) (a : Nat) :
    HoldsU64 m a (UInt64.ofNat (u64At m a)).toNat := by
  have bound : u64At m a < 2 ^ 64 := readLE_lt m a 8
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt bound]
  exact ⟨bound, rfl⟩

private def decodeBuilder (m : Memory) (start : Nat) : Builder :=
  { pubkey := ⟨Vector.ofFn (fun i => byteAt m (start + i.val))⟩
    version := byteAt m (start + 48)
    executionAddress := Vector.ofFn (fun i => byteAt m (start + 49 + i.val))
    balance := UInt64.ofNat (u64At m (start + 72))
    depositEpoch := UInt64.ofNat (u64At m (start + 80))
    withdrawableEpoch := UInt64.ofNat (u64At m (start + 88)) }

private theorem builderHolds (m : Memory) (start : Nat) :
    HoldsBuilder m start (decodeBuilder m start) := by
  refine ⟨?_, rfl, ?_, wordHolds m _, wordHolds m _, wordHolds m _⟩
  · intro i
    simp [decodeBuilder, _root_.Vector.getElem_ofFn]
  · intro i
    simp [decodeBuilder, _root_.Vector.getElem_ofFn]

private theorem registryExists (m : Memory) (a : Args) :
    ∃ builders : Builders, HoldsRegistry m a builders := by
  let entry (i : Fin (partCount m a)) :=
    decodeBuilder m (a.state + partOffset m a + stride * i.val)
  refine ⟨⟨Array.ofFn entry⟩, by simp, ?_⟩
  intro i
  simpa [entry] using builderHolds m (a.state + partOffset m a + stride * i.val)

private def decideActive (m : Memory) (a : Args) : Decidable (ActiveLayout m a) := by
  have equivalent :
      (partOffset m a % 8 = 0 ∧ partEnd m a % 8 = 0 ∧
        fixedBytes a.preset a.fork ≤ partOffset m a ∧
        partOffset m a + stride * partCount m a ≤ partEnd m a ∧ partEnd m a ≤ a.stateBytes)
      ↔ ActiveLayout m a :=
    ⟨fun ⟨first, last, header, fits, finish⟩ =>
      ⟨first, last, header, fits, finish, registryExists m a⟩,
     fun h => ⟨h.offsetAligned, h.endAligned, h.startsAfterFixed, h.fitsBeforeNext, h.nextFits⟩⟩
  exact decidable_of_iff _ equivalent

private def decideEntry (m : Memory) (a : Args) : Decidable (spec.entry m a) := by
  letI := decideActive m a
  have equivalent :
      (a.state % 8 = 0 ∧ a.out % 8 = 0 ∧ Fits a.state a.stateBytes ∧ Fits a.out outBytes ∧
        Apart a.out outBytes a.state a.stateBytes ∧ HoldsU64 m a.state a.stateBytes ∧
        fixedBytes a.preset a.fork ≤ a.stateBytes ∧ (hasBuilders a.fork = true → ActiveLayout m a))
      ↔ spec.entry m a :=
    ⟨fun ⟨sa, oa, sf, ofit, disjoint, size, header, active⟩ =>
      ⟨sa, oa, sf, ofit, disjoint, size, header, active⟩,
     fun h => ⟨h.stateAligned, h.outAligned, h.stateFits, h.outFits, h.apart, h.stateSized,
       h.fixedFits, h.active⟩⟩
  haveI (address size : Nat) : Decidable (Fits address size) := inferInstanceAs (Decidable (_ ≤ _))
  haveI : Decidable (Apart a.out outBytes a.state a.stateBytes) :=
    inferInstanceAs (Decidable (_ ≤ _ ∨ _ ≤ _))
  haveI : Decidable (HoldsU64 m a.state a.stateBytes) :=
    inferInstanceAs (Decidable (_ < _ ∧ _ = _))
  exact decidable_of_iff _ equivalent

private def decideSameBytes (m after : Memory) (base size : Nat) :
    Decidable (SameBytes m after base size) :=
  decidable_of_iff (∀ i : Fin size, after (addr (base + i.val)) = m (addr (base + i.val)))
    ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.isLt⟩

private def decideResult (m after : Memory) (a : Args) (status : Nat)
    (unchanged : SameBytes m after a.state a.stateBytes) : Decidable (spec.result m a status after) := by
  letI := decideSameBytes m after a.out outBytes
  letI (base n : Nat) : Decidable (HoldsU64 after base n) :=
    inferInstanceAs (Decidable (_ < _ ∧ _ = _))
  letI : Decidable (SameBytes m after a.state a.stateBytes) := isTrue unchanged
  change Decidable (SameBytes m after a.state a.stateBytes ∧ _)
  exact instDecidableAnd

private def checkVector (preset : Lantern.Models.Preset) (v : Vector) : Except String String := do
  let a : Args := ⟨v.fork, preset, 0x81000000, v.extent, 0x82000000⟩
  let m := memory a v.patches v.before
  let after := memory a v.patches v.after
  letI := decideEntry m a
  if h : spec.entry m a then do
    if apart : a.state + a.stateBytes ≤ a.out then do
      letI := decideResult m after a v.status (sameState a v.patches v.before v.after h.stateFits apart)
      unless decide (spec.result m a v.status after) do
        throw s!"reference rejected status {v.status} or final output bytes"
      let view := if hasBuilders a.fork then
        s!"offset={partOffset m a},count={partCount m a},stride={stride}"
      else s!"output=preserved,paint={v.before[0]!.toNat}"
      return s!"fork={repr v.fork} control={v.control} stream={v.stream} status={v.status} {view}"
    else throw "replay addresses are not separated"
  else throw "reference entry predicate rejected the input"

private def checkCorpus (input : ByteArray) : Parser (String × List String) := do
  let magic ← take input 8
  unless magic == "NODEBLD1".toUTF8 do throw "invalid corpus magic"
  let (label, preset) ← match ← word input with
    | 0 => pure ("minimal", Lantern.Models.Preset.minimal)
    | 1 => pure ("mainnet", Lantern.Models.Preset.mainnet)
    | n => throw s!"invalid preset {n}"
  let count ← word input
  if count == 0 then throw "empty corpus"
  let mut results := []
  for index in [:count] do
    let v ← readVector input
    match checkVector preset v with
    | .ok result => results := s!"{label} vector={index} {result}" :: results
    | .error e => throw s!"{label}, vector {index}, fork {repr v.fork}: {e}"
  let used ← get
  if used != input.size then throw "trailing bytes in corpus"
  return (label, results.reverse)

end NodeBuildersVectors

def main (files : List String) : IO Unit := do
  if files.isEmpty then throw (IO.userError "expected at least one generated vector file")
  for file in files do
    let input ← IO.FS.readBinFile file
    match NodeBuildersVectors.checkCorpus input 0 with
    | .ok ((preset, results), _) =>
      for result in results do IO.println result
      IO.println s!"{preset}: {results.length} Node builder vectors satisfy the Lean entry and result predicates"
    | .error e => throw (IO.userError s!"{file}: {e}")
