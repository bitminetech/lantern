import Lean.Data.Json
import LanternReference.GetBuilderBidLimit

/-! Evaluate the pinned EthLib bid limit and Lantern adapter on Gloas ABI vectors. -/

open Lantern.Reference Lantern.Reference.GetBuilderBidLimit
open Lantern.Models (Preset)
private structure VectorCase where
  name : String
  balances : List Nat
  index : Nat
  withdrawals : List (Nat × Nat) := []
  payments : List (Nat × Nat) := []
  status : Nat := 0
  limit : Nat := 0

  deriving Lean.FromJson

private def paymentSlot (p : Preset) (i : Nat) : Nat :=
  if i = 0 then 0 else paymentsCount p - 1

private def fixtureMemory (a : Args) (v : VectorCase) : Memory :=
  let head := ABI.fixedStateBytes a.preset
  let withdraw := head + builderMemBytes * v.balances.length
  let baseFields :=
    [(a.builderIndexPtr, v.index), (a.state, withdraw + withdrawalMemBytes * v.withdrawals.length),
     (a.state + buildersOffset a.preset, head),
     (a.state + buildersCountOffset a.preset, v.balances.length),
     (a.state + builderPendingWithdrawalsOffset a.preset, withdraw),
     (a.state + builderPendingWithdrawalsCountOffset a.preset, v.withdrawals.length)]
  let builders := v.balances.zipIdx.map fun (amount, i) =>
    (a.state + head + builderMemBytes * i + builderBalanceOffset, amount)
  let withdrawals := v.withdrawals.zipIdx.flatMap fun ((index, amount), i) =>
    let base := a.state + withdraw + withdrawalMemBytes * i
    [(base + withdrawalAmountOffset, amount), (base + withdrawalBuilderIndexOffset, index)]
  let payments := v.payments.zipIdx.flatMap fun ((index, amount), i) =>
    let base := a.state + builderPendingPaymentsOffset a.preset + paymentMemBytes * paymentSlot a.preset i
    [(base + paymentAmountOffset, amount), (base + paymentBuilderIndexOffset, index)]
  let words := baseFields ++ builders ++ withdrawals ++ payments
  fun addr => match words.find? (fun (base, _) => base ≤ addr.toNat && addr.toNat < base + 8) with
  | none => 0
  | some (base, word) => BitVec.ofNat 8 (word >>> (8 * (addr.toNat - base)))

private def cNat (n : Nat) : String := s!"UINT64_C({n})"
private def cArray (capacity : Nat) (fields : List String) : String :=
  "{" ++ String.intercalate ", " (fields ++ List.replicate (capacity - fields.length) "0") ++ "}"

private def render (a : Args) (v : VectorCase) : IO String := do
  let args := { a with builderIndex := v.index }
  let m := fixtureMemory args v
  let expected ← match ethLibBidLimit m args with
    | .ok limit => pure (0, limit)
    | .error (.balanceOverflow _) => pure (4, 0)
    | .error _ => throw <| IO.userError s!"{v.name}: unexpected EthLib error"
  let adapter := match expectedResult m args with
    | .error code => (code, 0)
    | .ok limit => (0, limit)
  unless expected == (v.status, v.limit) && expected == adapter do
    throw <| IO.userError s!"{v.name}: pinned EthLib, Lantern, and the fixture disagree"
  let pairs := fun bound vals =>
    cArray bound ((vals.map fun (index, amount) => cArray 2 [cNat index, cNat amount]) ++
      List.replicate (bound - vals.length) "{0, 0}")
  let fields := ["\"" ++ v.name ++ "\"", cNat v.index, toString v.balances.length,
    toString v.withdrawals.length, toString v.payments.length, toString v.status,
    cNat v.limit, cArray 2 (v.balances.map cNat), pairs 3 v.withdrawals, pairs 2 v.payments]
  return "    {" ++ String.intercalate ", " fields ++ "},"

def main (args : List String) : IO UInt32 := do
  let [preset, input, path] := args | throw <| IO.userError "pass preset, input cases JSON, and output C header"
  let raw ← IO.FS.readFile input
  let cases : List VectorCase ← match Lean.Json.parse raw >>= Lean.fromJson? with
    | .ok cases => pure cases
    | .error error => throw <| IO.userError error
  let p ← match preset with
    | "mainnet" => pure Preset.mainnet
    | "minimal" => pure Preset.minimal
    | _ => throw <| IO.userError s!"unknown preset {preset}"
  let a : Args := ⟨p, 0x100000, 0, 0x600000, 0x600008, 0x400000⟩
  let rows ← cases.mapM (render a)
  IO.FS.writeFile path <|
    "/* Checked against pinned EthLib.Consensus.getBuilderBidLimit. */\n" ++
    s!"#define FIXED_STATE_BYTES {ABI.fixedStateBytes p}\n" ++
    s!"#define BUILDERS_HEADER {buildersOffset p}\n" ++
    s!"#define WITHDRAWALS_HEADER {builderPendingWithdrawalsOffset p}\n" ++
    s!"#define PAYMENTS_OFFSET {builderPendingPaymentsOffset p}\n" ++
    s!"#define PAYMENTS_COUNT {paymentsCount p}\n" ++
    "static const struct bid_vector vectors[] = {\n" ++ String.intercalate "\n" rows ++ "\n};\n"
  IO.println s!"{preset}: {rows.length} cases agreed with pinned EthLib"
  return 0
