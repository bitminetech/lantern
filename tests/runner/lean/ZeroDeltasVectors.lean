import LanternReference.ZeroDeltas

/-! Replay the guarded IndexList initializer vectors against the registered reference. -/
namespace ZeroDeltasVectors

open Lantern.Reference Lantern.Reference.ZeroDeltas

private def memory (image : ByteArray) (p : Address) : BitVec 8 :=
  (image[p.toNat]?.getD 0).toBitVec

private def writeAllowed (m : Memory) (a : Args) (status : Nat) (p : Address) : Prop :=
  status = Status.OK ∧ writable m a p ∧ initialized m a p

private instance (m : Memory) (a : Args) (status : Nat) (p : Address) :
    Decidable (writeAllowed m a status p) := by
  unfold writeAllowed writable initialized
  infer_instance

private def frameCheck (before after : ByteArray) (a : Args) (status : Nat) : Bool :=
  (List.range (max before.size after.size)).all fun i =>
    let p := addr i
    decide (writeAllowed (memory before) a status p) ||
      decide (memory after p = memory before p)

private theorem frameCheck_iff (before after : ByteArray) (a : Args) (status : Nat) :
    frameCheck before after a status = true ↔
      ∀ p, ¬writeAllowed (memory before) a status p → memory after p = memory before p := by
  simp only [frameCheck, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro check p outside
    by_cases h : p.toNat < max before.size after.size
    · have hit := check p.toNat (List.mem_range.mpr h)
      rw [show addr p.toNat = p by apply BitVec.eq_of_toNat_eq; exact Nat.mod_eq_of_lt p.isLt] at hit
      exact hit.resolve_left outside
    · have le := Nat.le_of_not_gt h
      have beforeEnd := Nat.not_lt_of_ge (Nat.le_trans (Nat.le_max_left _ _) le)
      have afterEnd := Nat.not_lt_of_ge (Nat.le_trans (Nat.le_max_right _ _) le)
      simp [memory, getElem?_neg before p.toNat beforeEnd, getElem?_neg after p.toNat afterEnd]
  · intro check i _
    by_cases h : writeAllowed (memory before) a status (addr i)
    · exact Or.inl h
    · exact Or.inr (check _ h)

private def zeroCheck (m : Memory) (base size : Nat) : Bool :=
  (List.range size).all fun i => decide (m (addr (base + i)) = 0#8)

private theorem zeroCheck_iff (m : Memory) (base size : Nat) :
    zeroCheck m base size = true ↔ Zero.ZeroBytes m base size := by
  simp [zeroCheck, Zero.ZeroBytes, List.all_eq_true]

private def resultCheck (before after : ByteArray) (a : Args) (status : Nat) : Bool :=
  let m := memory before
  let out := memory after
  decide (status = expectedStatus m a) &&
    (if status = Status.OK then
      decide (listOffset out a.list = 24) &&
      decide (listCount out a.list = count m a) &&
      zeroCheck out (a.list + 24) (8 * count m a)
    else true) &&
    frameCheck before after a status

/-- Check the registered result and frame every other byte in the memory image. -/
private theorem resultCheck_iff (before after : ByteArray) (a : Args) (status : Nat) :
    resultCheck before after a status = true ↔
      spec.result (memory before) a status (memory after) ∧
      ∀ p, ¬writable (memory before) a p → memory after p = memory before p := by
  by_cases ok : status = Status.OK <;>
    simp only [resultCheck, Bool.and_eq_true, decide_eq_true_eq, frameCheck_iff, zeroCheck_iff,
      spec, result, writeAllowed, ok, ite_true, ite_false, true_and, false_and, not_false_eq_true]
  · constructor
    · rintro ⟨⟨hs, ⟨ho, hc⟩, hz⟩, hf⟩
      exact ⟨⟨hs, ho, hc, hz, fun p hw hi => hf p (fun h => hi h.2)⟩,
        fun p hw => hf p (fun h => hw h.1)⟩
    · rintro ⟨⟨hs, ho, hc, hz, hwithin⟩, houtside⟩
      refine ⟨⟨hs, ⟨ho, hc⟩, hz⟩, fun p hn => ?_⟩
      by_cases hw : writable (memory before) a p
      · exact hwithin p hw (fun hi => hn ⟨hw, hi⟩)
      · exact houtside p hw
  · constructor
    · rintro ⟨⟨hs, _⟩, hf⟩
      exact ⟨⟨hs, fun p _ => hf p trivial⟩, fun p _ => hf p trivial⟩
    · rintro ⟨⟨hs, hwithin⟩, houtside⟩
      refine ⟨⟨hs, trivial⟩, fun p _ => ?_⟩
      by_cases hw : writable (memory before) a p
      · exact hwithin p hw
      · exact houtside p hw

private def entryCheck (before : ByteArray) (a : Args) : Bool :=
  decide (a.countPtr % 8 = 0) && decide (a.countPtr + 8 ≤ before.size) &&
  decide (a.list % 8 = 0) && decide (a.list + a.extent ≤ before.size) &&
  decide (8 ≤ a.extent) && decide (listSize (memory before) a.list = a.extent) &&
  decide (a.list + a.extent ≤ a.countPtr ∨ a.countPtr + 8 ≤ a.list)

private theorem entryCheck_sound (before : ByteArray) (a : Args) (bound : before.size ≤ 2 ^ 64)
    (h : entryCheck before a = true) : spec.entry (memory before) a := by
  simp only [entryCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨halign, hcount⟩, hlalign⟩, hlist⟩, hextent⟩, hsize⟩, hdisj⟩ := h
  exact ⟨halign, Nat.le_trans hcount bound, hlalign, Nat.le_trans hlist bound,
    hextent, hsize, hdisj⟩

private def word (input : ByteArray) (offset : Nat) : Nat :=
  u64At (memory input) offset

private def checkFile (file : String) : IO Unit := do
  let bytes ← IO.FS.readBinFile file
  unless bytes.size ≥ 24 && bytes.extract 0 8 == "LANTDLTA".toUTF8 do
    throw (IO.userError "Invalid zero-deltas reference vector header")
  let cases := word bytes 8
  let page := word bytes 16
  let imageSize := 2 * page
  let recordSize := 32 + 2 * imageSize
  unless cases > 0 && [4096, 8192, 16384, 32768, 65536].contains page &&
      bytes.size == 24 + cases * recordSize do
    throw (IO.userError "Invalid zero-deltas reference vector size")
  let minimalLimit := EthLib.Consensus.Preset.minimal.VALIDATOR_REGISTRY_LIMIT.toNat
  unless minimalLimit == validatorLimit do
    throw (IO.userError "The zero-deltas presets disagree on the registry limit")
  let mut success := 0
  let mut short := 0
  let mut invalidIndexCases := 0
  for i in [:cases] do
    let offset := 24 + i * recordSize
    let a : Args := ⟨word bytes offset, word bytes (offset + 8), word bytes (offset + 16)⟩
    let status := word bytes (offset + 24)
    let before := bytes.extract (offset + 32) (offset + 32 + imageSize)
    let after := bytes.extract (offset + 32 + imageSize) (offset + recordSize)
    unless entryCheck before a do
      throw (IO.userError s!"Invalid entry in zero-deltas vector {i + 1}")
    unless resultCheck before after a status do
      throw (IO.userError s!"Zero-deltas result disagrees with vector {i + 1}")
    if status == Status.OK then
      let deltas := expectedDeltas (count (memory before) a)
      unless listCount (memory after) a.list == deltas.size &&
          (List.range deltas.size).all (fun j =>
            u64At (memory after) (a.list + 24 + 8 * j) == (deltas[j]!).toNat) do
        throw (IO.userError s!"The ETHLIB initializer disagrees with vector {i + 1}")
      success := success + 1
    else if status == Status.BUFFER_TOO_SMALL then
      short := short + 1
    else if status == invalidIndex then
      invalidIndexCases := invalidIndexCases + 1
  unless success > 0 && short > 0 && invalidIndexCases > 0 do
    throw (IO.userError "Zero-deltas reference vectors lack success or logical failure coverage")
  IO.println s!"PASS {cases} lantern_zero_deltas vectors per preset (mainnet and minimal, {page}-byte pages)"
  IO.println s!"PASS {success} initialized lists, {short} buffer-too-small rollbacks, {invalidIndexCases} invalid-index rollbacks and {cases} complete input/output frames"

end ZeroDeltasVectors

def main : List String → IO UInt32
  | [file] => do
    ZeroDeltasVectors.checkFile file
    pure 0
  | _ => do
    IO.eprintln "Usage: lake env lean --run tests/runner/lean/ZeroDeltasVectors.lean VECTOR_FILE"
    pure 2
