import LanternReference.GetPendingBalanceToWithdrawForBuilder

/-! Evaluate the direct ABI vectors against the pinned EthLib accessor and the proof reference. -/
open Lantern.Reference Lantern.Models
open Lantern.Reference.GetPendingBalanceToWithdrawForBuilder

private structure VectorCase where
  name : String
  index : Nat
  aliasIndex : Bool
  withdrawals : List (Nat × Nat)
  payments : List (Nat × Nat × Nat)
  status : Nat
  total : Nat

private def word (s : String) : Except String Nat := do
  let some n := s.toNat? | throw s!"invalid decimal word {s}"
  if n < 2 ^ 64 then return n else throw s!"word out of range {s}"

private def list (s : String) (row : String → Except String α) : Except String (List α) :=
  if s.isEmpty then .ok [] else (s.splitOn ",").mapM row

private def parse (line : String) : Except String VectorCase := do
  let [name, index, alias, withdrawals, payments, status, total] := line.splitOn "|"
    | throw s!"invalid vector {line}"
  let withdrawals ← list withdrawals fun row => do
    let [index, amount] := row.splitOn ":" | throw s!"invalid withdrawal {row}"
    return (← word index, ← word amount)
  let payments ← list payments fun row => do
    let [slot, index, amount] := row.splitOn ":" | throw s!"invalid payment {row}"
    return (← word slot, ← word index, ← word amount)
  if alias != "0" && alias != "1" then throw s!"invalid alias flag in {name}"
  return ⟨name, ← word index, alias == "1", withdrawals, payments, ← word status, ← word total⟩

private def put64 (m : Memory) (p value : Nat) : Memory :=
  fun q =>
    if p ≤ q.toNat ∧ q.toNat < p + 8 then
      BitVec.ofNat 8 (value / 256 ^ (q.toNat - p))
    else m q

private def paymentSlot (p : Preset) (n : Nat) : Nat :=
  if n = 255 then paymentsCount p - 1 else if n = 254 then paymentsCount p / 2 else n

private def stateBytes (a : Args) (v : VectorCase) : Memory := Id.run do
  let fixed := ABI.fixedStateBytes a.preset
  let used := fixed + withdrawalMemBytes * v.withdrawals.length
  let mut m := put64 (fun _ => 0) a.state used
  m := put64 m (a.state + builderPendingWithdrawalsOffset a.preset) fixed
  m := put64 m (a.state + builderPendingWithdrawalsCountOffset a.preset) v.withdrawals.length
  if !v.aliasIndex then m := put64 m a.builderIndex v.index
  for ((index, amount), i) in v.withdrawals.zipIdx do
    let row := a.state + fixed + withdrawalMemBytes * i
    m := put64 m (row + withdrawalBuilderIndexOffset) index
    m := put64 m (row + withdrawalAmountOffset) amount
  for (slot, index, amount) in v.payments do
    let row := paymentAddr a (paymentSlot a.preset slot)
    m := put64 m (row + paymentBuilderIndexOffset) index
    m := put64 m (row + paymentAmountOffset) amount
  return m

private def check (p : Preset) (v : VectorCase) : IO Unit := do
  let state := 0x100000
  let index := if v.aliasIndex then state + ABI.fixedStateBytes p + withdrawalBuilderIndexOffset else 0x500000
  let a : Args := ⟨p, state, index, 0x600000⟩
  let m := stateBytes a v
  unless builderIndexVal m a == v.index do
    throw <| IO.userError s!"{v.name}: index mismatch"
  unless v.payments.all (fun (slot, _, _) => paymentSlot p slot < paymentsCount p) do
    throw <| IO.userError s!"{v.name}: payment outside vector"
  let expected := (v.status, v.total)
  let eth := match ethLibPendingBalance m a with
    | .ok n => (0, n)
    | .error (.balanceOverflow _) => (4, 0)
    | .error _ => (1, 0)
  let ref := match twoPhaseOutcome m a with
    | some n => (0, n)
    | none => (4, 0)
  unless eth == expected && ref == expected do
    throw <| IO.userError s!"{v.name}: expected {expected}, EthLib {eth}, proof reference {ref}"

def main : IO Unit := do
  let source ← IO.FS.lines "tests/generator/direct/pending_builder_balance.txt"
  let mut count := 0
  for line in source do
    if line.isEmpty || line.startsWith "#" then continue
    let v ← IO.ofExcept (parse line)
    for p in [Preset.mainnet, Preset.minimal] do check p v
    count := count + 1
  IO.println s!"{count} direct vectors per preset match pinned EthLib and the proof reference"
