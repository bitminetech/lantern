import LanternReference.AllZero

/-! Replay the exact guarded memory fixtures and the Bellatrix caller projections. -/
namespace AllZeroVectors

open Lantern.Reference
open Lantern.Reference.AllZero

private def memory (image : ByteArray) (p : Address) : BitVec 8 :=
  (image[p.toNat]?.getD 0).toBitVec

private def decideWithin (out : Nat) (p : Address) : Decidable (Within out 8 p) := by
  unfold Within
  infer_instance

private def frameCheck (before after : ByteArray) (a : Args) : Bool :=
  (List.range (max before.size after.size)).all fun i =>
    let p := addr i
    @decide _ (decideWithin a.out p) || decide (memory after p = memory before p)

private theorem frameCheck_iff (before after : ByteArray) (a : Args) :
    frameCheck before after a = true ↔
      ∀ p, ¬writable (memory before) a p → memory after p = memory before p := by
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
    by_cases h : writable (memory before) a (addr i)
    · exact Or.inl h
    · exact Or.inr (check _ h)

private def decideOutput (after : Memory) (out value : Nat) : Decidable (HoldsU64 after out value) := by
  unfold HoldsU64
  infer_instance

private def resultCheck (before after : ByteArray) (a : Args) (status : Nat) : Bool :=
  decide (status = Status.OK) &&
    @decide _ (decideOutput (memory after) a.out (flag (memory before) a)) &&
    frameCheck before after a

private theorem resultCheck_iff (before after : ByteArray) (a : Args) (status : Nat) :
    resultCheck before after a status = true ↔
      spec.result (memory before) a status (memory after) := by
  simp only [resultCheck, Bool.and_eq_true, decide_eq_true_eq, frameCheck_iff, spec, result, and_assoc]

private def word (input : ByteArray) (offset : Nat) : Nat :=
  (List.range 8).foldl (fun n i => n + input[offset + i]!.toNat * 256 ^ i) 0

private def sharedSpansZero (record : ByteArray) (offset : Nat) : Bool :=
  let first := allZero (record.extract offset (offset + 404))
  let second := allZero (record.extract (offset + 404) (offset + 436))
  let third := allZero (record.extract (offset + 436) (offset + 500))
  first && second && third

private def callersAgree (record : ByteArray) : Bool :=
  let headerZero := sharedSpansZero record 56
  let txRootZero := allZero (record.extract 556 588)
  let payloadZero := sharedSpansZero record 588
  let complete := !(headerZero && txRootZero && word record 32 == 0)
  let payloadEmpty := payloadZero && word record 40 == 0 && word record 48 == 0
  let block := !complete && !payloadEmpty
  let enabled := block || complete
  word record 8 == complete.toNat && word record 16 == block.toNat &&
    word record 24 == enabled.toNat

private def checkFile (file : String) : IO Unit := do
  let bytes ← IO.FS.readBinFile file
  unless bytes.size ≥ 32 && bytes.extract 0 8 == "LANTALZ1".toUTF8 do
    throw (IO.userError "Invalid all-zero reference vector header")
  let page := word bytes 8
  let cases := word bytes 16
  let callers := word bytes 24
  let callerSize := 56 + 532 + 500
  let leafOffset := 32 + callers * callerSize
  let lengthSlot := page + 8
  let outSlot := lengthSlot + 8 + 32
  let imageSize := outSlot + 8 + 32
  let leafSize := 40 + 2 * imageSize
  unless (page == 4096 || page == 16384 || page == 65536) &&
      cases == 80 && callers == 79 && bytes.size == leafOffset + cases * leafSize do
    throw (IO.userError "Invalid all-zero reference vector sizes")
  for i in [:callers] do
    let offset := 32 + i * callerSize
    unless callersAgree (bytes.extract offset (offset + callerSize)) do
      throw (IO.userError s!"All-zero caller reference disagrees with vector {i + 1}")

  let mut empty := 0
  let mut sharedRead := 0
  let mut emptyLenAlias := 0
  let mut emptyOutAlias := 0
  let mut emptyAtGuard := 0
  for i in [:cases] do
    let offset := leafOffset + i * leafSize
    let a : Args := ⟨word bytes offset, word bytes (offset + 8), word bytes (offset + 16)⟩
    let extent := word bytes (offset + 24)
    let status := word bytes (offset + 32)
    let before := bytes.extract (offset + 40) (offset + 40 + imageSize)
    let after := bytes.extract (offset + 40 + imageSize) (offset + leafSize)
    unless a.bytes % 8 == 0 && a.length % 8 == 0 && a.out == outSlot &&
        (a.length + 8 ≤ page || a.length == lengthSlot) &&
        (a.bytes + extent ≤ page || (extent == 0 && (a.bytes == lengthSlot || a.bytes == outSlot))) &&
        count (memory before) a == extent do
      throw (IO.userError s!"Invalid placement or length in all-zero vector {i + 1}")
    unless resultCheck before after a status do
      throw (IO.userError s!"All-zero reference result disagrees with vector {i + 1}")
    if resultCheck before after a (status + 1) then
      throw (IO.userError s!"All-zero reference accepted a changed status in vector {i + 1}")
    if resultCheck before (after.set! a.out (after[a.out]! + 1)) a status then
      throw (IO.userError s!"All-zero reference accepted a changed flag in vector {i + 1}")
    if resultCheck before (after.set! a.length (after[a.length]! + 1)) a status then
      throw (IO.userError s!"All-zero reference accepted a changed length byte in vector {i + 1}")
    if resultCheck before (after.set! (a.out + 8) (after[a.out + 8]! + 1)) a status then
      throw (IO.userError s!"All-zero reference accepted a changed output guard in vector {i + 1}")
    if extent == 0 then
      empty := empty + 1
      emptyLenAlias := emptyLenAlias + (a.bytes == a.length).toNat
      emptyOutAlias := emptyOutAlias + (a.bytes == a.out).toNat
      emptyAtGuard := emptyAtGuard + (a.bytes == page).toNat
    else if a.bytes < a.length + 8 && a.length < a.bytes + extent then
      sharedRead := sharedRead + 1
  unless empty == 3 && sharedRead == 2 && emptyLenAlias == 1 &&
      emptyOutAlias == 1 && emptyAtGuard == 1 do
    throw (IO.userError "All-zero vectors lack empty or overlapping input coverage")
  IO.println s!"PASS {cases} lantern_all_zero fixtures against pinned EthLib on {page}-byte pages"
  IO.println s!"PASS rejected {cases} each of wrong status, flag, length byte and output guard"
  IO.println s!"PASS {callers} Bellatrix complete/block/enabled projections against the pinned byte predicate"

end AllZeroVectors

def main : List String → IO UInt32
  | [file] => do
    AllZeroVectors.checkFile file
    pure 0
  | _ => do
    IO.eprintln "Usage: lake env lean --run tests/runner/lean/AllZeroVectors.lean VECTOR_FILE"
    pure 2
