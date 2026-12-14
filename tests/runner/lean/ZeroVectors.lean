import LanternReference.Zero

/-! Check the native zero leaf vectors against the registered EthLib-backed result. -/
namespace ZeroVectors

open Lantern.Reference
open Lantern.Reference.Zero

private def memory (image : ByteArray) (p : Address) : BitVec 8 :=
  (image[p.toNat]?.getD 0).toBitVec

private def decideWithin (dst extent : Nat) (p : Address) : Decidable (Within dst extent p) := by
  unfold Within
  infer_instance

private def frameCheck (before after : ByteArray) (a : Args) : Bool :=
  let extent := count (memory before) a
  (List.range (max before.size after.size)).all fun i =>
    let p := addr i
    @decide _ (decideWithin a.dst extent p) || decide (memory after p = memory before p)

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

private def decideExpected (m : Memory) (a : Args) (out : Memory) :
    Decidable (expected m a out) := by
  unfold expected
  infer_instance

private def resultCheck (before after : ByteArray) (a : Args) (status : Nat) : Bool :=
  decide (status = Status.OK) &&
    @decide _ (decideExpected (memory before) a (memory after)) &&
    frameCheck before after a

private theorem resultCheck_iff (before after : ByteArray) (a : Args) (status : Nat) :
    resultCheck before after a status = true ↔
      spec.result (memory before) a status (memory after) := by
  simp only [resultCheck, Bool.and_eq_true, decide_eq_true_eq, frameCheck_iff, spec, result, and_assoc]

private def word (input : ByteArray) (offset : Nat) : Nat :=
  (List.range 8).foldl (fun n i => n + input[offset + i]!.toNat * 256 ^ i) 0

private def checkFile (file : String) : IO Unit := do
  let bytes ← IO.FS.readBinFile file
  unless bytes.size ≥ 24 && bytes.extract 0 8 == "LANTZERO".toUTF8 do
    throw (IO.userError "Invalid zero reference vector header")
  let cases := word bytes 8
  let imageSize := word bytes 16
  let recordSize := 32 + 2 * imageSize
  unless cases > 0 && imageSize == 5 * 4096 && bytes.size == 24 + cases * recordSize do
    throw (IO.userError "Invalid zero reference vector size")
  let mut empty := 0
  let mut aliased := 0
  let mut nonzeroChecks := 0
  for i in [:cases] do
    let offset := 24 + i * recordSize
    let a : Args := ⟨word bytes offset, word bytes (offset + 8)⟩
    let extent := word bytes (offset + 16)
    let status := word bytes (offset + 24)
    let before := bytes.extract (offset + 32) (offset + 32 + imageSize)
    let after := bytes.extract (offset + 32 + imageSize) (offset + recordSize)
    unless a.length % 8 == 0 && a.dst % 8 == 0 &&
        a.length + 8 ≤ imageSize && a.dst + extent ≤ imageSize &&
        (extent == 0 || a.dst + extent ≤ a.length || a.length + 8 ≤ a.dst) do
      throw (IO.userError s!"Invalid pointers in zero reference vector {i + 1}")
    unless count (memory before) a == extent do
      throw (IO.userError s!"Zero reference count disagrees with vector {i + 1}")
    unless resultCheck before after a status do
      throw (IO.userError s!"Zero reference result disagrees with vector {i + 1}")
    if resultCheck before after a (status + 1) then
      throw (IO.userError s!"Zero reference accepted a changed status in vector {i + 1}")
    let changedWord := after.set! a.length (after[a.length]! + 1)
    if resultCheck before changedWord a status then
      throw (IO.userError s!"Zero reference accepted a changed input word in vector {i + 1}")
    if extent == 0 then
      empty := empty + 1
      if a.dst == a.length then
        aliased := aliased + 1
    else
      if resultCheck before (after.set! a.dst 1) a status then
        throw (IO.userError s!"Zero reference accepted nonzero output in vector {i + 1}")
      nonzeroChecks := nonzeroChecks + 1
  unless empty > 1 && aliased == 1 && nonzeroChecks > 0 do
    throw (IO.userError "Zero reference vectors lack empty, aliased or nonempty coverage")
  IO.println s!"PASS {cases} lantern_zero vectors against the pinned EthLib reference ({empty} empty, {aliased} aliased)"
  IO.println s!"PASS {cases} rejected status changes, {cases} rejected length-word changes and {nonzeroChecks} rejected nonzero outputs"

end ZeroVectors

def main : List String → IO UInt32
  | [file] => do
    ZeroVectors.checkFile file
    pure 0
  | _ => do
    IO.eprintln "Usage: lake env lean --run tests/runner/lean/ZeroVectors.lean VECTOR_FILE"
    pure 2
