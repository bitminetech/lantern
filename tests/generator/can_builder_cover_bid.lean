import LanternReference.CanBuilderCoverBid

/-! Evaluate the pinned EthLib accessor and Lantern adapter on Gloas ABI vectors. -/

open Lantern.Reference Lantern.Reference.CanBuilderCoverBid
open Lantern.Models (Preset)
open Lantern.Reference.GetPendingBalanceToWithdrawForBuilder
  (builderPendingPaymentsOffset paymentsCount paymentMemBytes paymentAmountOffset
   paymentBuilderIndexOffset withdrawalAmountOffset withdrawalBuilderIndexOffset)

private structure VectorCase where
  name : String
  balances : List Nat
  index : Nat
  bid : Nat
  withdrawals : List (Nat × Nat) := []
  payments : List (Nat × Nat) := []
  status : Nat := 0
  covered : Bool := false

private def cases : List VectorCase :=
  let d := minDepositAmount
  let maxWord := 2^64 - 1
  [ { name := "empty registry", balances := [], index := 0, bid := 0, status := 31 }
  , { name := "equal to builder count", balances := [d], index := 1, bid := 0, status := 31,
      withdrawals := [(1, maxWord), (1, 1)] }
  , { name := "maximum builder index", balances := [d], index := maxWord, bid := 0, status := 31 }
  , { name := "zero bid and minimum deposit", balances := [d], index := 0, bid := 0, covered := true }
  , { name := "zero bid and below minimum", balances := [d - 1], index := 0, bid := 0 }
  , { name := "one above available", balances := [d + 9], index := 0, bid := 10 }
  , { name := "exact available", balances := [d + 9], index := 0, bid := 9, covered := true }
  , { name := "maximum bid", balances := [maxWord], index := 0, bid := maxWord }
  , { name := "high unsigned balance", balances := [maxWord], index := 0, bid := maxWord - d, covered := true }
  , { name := "ignore other builders", balances := [1, d + 13], index := 1, bid := 13,
      withdrawals := [(0, maxWord)], payments := [(0, maxWord)], covered := true }
  , { name := "sum queues and endpoint payments", balances := [d + 33, 0], index := 0, bid := 9,
      withdrawals := [(0, 4), (1, maxWord), (0, 3)], payments := [(0, 8), (0, 9)], covered := true }
  , { name := "sum makes a bid unaffordable", balances := [0, d + 33], index := 1, bid := 10,
      withdrawals := [(1, 4), (0, maxWord), (1, 3)], payments := [(1, 8), (1, 9)] }
  , { name := "withdrawal sum overflow", balances := [maxWord], index := 0, bid := 0,
      withdrawals := [(0, maxWord), (0, 1)], status := 4 }
  , { name := "payment sum overflow", balances := [maxWord], index := 0, bid := 0,
      payments := [(0, maxWord), (0, 1)], status := 4 }
  , { name := "overflow between queues", balances := [maxWord], index := 0, bid := 0,
      withdrawals := [(0, maxWord)], payments := [(0, 1)], status := 4 }
  , { name := "deposit addition overflow", balances := [maxWord], index := 0, bid := 0,
      withdrawals := [(0, maxWord - d + 1)], status := 4 }
  , { name := "deposit addition reaches max", balances := [maxWord], index := 0, bid := 0,
      withdrawals := [(0, maxWord - d)], covered := true }
  , { name := "balance below balance reserve", balances := [d + 9], index := 0, bid := 0,
      withdrawals := [(0, 10)] } ]

private def paymentSlot (p : Preset) (i : Nat) : Nat :=
  if i = 0 then 0 else paymentsCount p - 1

private def fixtureMemory (a : Args) (v : VectorCase) : Memory :=
  let head := beaconStateMinBytes a.preset
  let withdraw := head + builderMemBytes * v.balances.length
  let baseFields :=
    [(a.builderIndex, v.index), (a.bidAmount, v.bid),
     (a.state + buildersOffset a.preset, head),
     (a.state + buildersCountOffset a.preset, v.balances.length),
     (a.state + beaconStateMinBytes a.preset - 16, withdraw),
     (a.state + beaconStateMinBytes a.preset - 8, v.withdrawals.length)]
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
  let m := fixtureMemory a v
  let (status, covered) ← match ethLibCanCover m a with
    | .ok covered => pure (0, covered)
    | .error (.builderIndexOutOfRange _) => pure (31, false)
    | .error (.arith .overflow) | .error (.balanceOverflow _) => pure (4, false)
    | .error _ => throw <| IO.userError s!"{v.name}: unexpected EthLib error"
  let outcome := match expectedOutcome m a with
    | .invalidIndex => (31, false)
    | .overflow => (4, false)
    | .ok covered => (0, covered)
  unless (status, covered) == outcome && status == v.status && covered == v.covered do
    throw <| IO.userError s!"{v.name}: expected {v.status}/{v.covered}, EthLib {status}/{covered}, Lantern {outcome}"
  let pairs := fun bound vals =>
    cArray bound ((vals.map fun (index, amount) => cArray 2 [cNat index, cNat amount]) ++
      List.replicate (bound - vals.length) "{0, 0}")
  let fields := ["\"" ++ v.name ++ "\"", cNat v.index, cNat v.bid, toString v.balances.length,
    toString v.withdrawals.length, toString v.payments.length, toString status,
    toString covered.toNat, cArray 2 (v.balances.map cNat), pairs 3 v.withdrawals, pairs 2 v.payments]
  return "  {" ++ String.intercalate ", " fields ++ "},"

def main (args : List String) : IO UInt32 := do
  let [preset, path] := args | throw <| IO.userError "pass mainnet or minimal and an output C header path"
  let p ← match preset with
    | "mainnet" => pure Preset.mainnet
    | "minimal" => pure Preset.minimal
    | _ => throw <| IO.userError s!"unknown preset {preset}"
  let a : Args := ⟨p, 0x100000, 0x600000, 0x600008, 0x600010⟩
  let rows ← cases.mapM (render a)
  IO.FS.writeFile path <|
    "/* Evaluated against pinned EthLib.Consensus.canBuilderCoverBid. */\n" ++
    s!"#define BUILDERS_HEADER {buildersOffset p}\n" ++
    s!"#define WITHDRAWALS_HEADER {beaconStateMinBytes p - 16}\n" ++
    s!"#define PAYMENTS_OFFSET {builderPendingPaymentsOffset p}\n" ++
    s!"#define PAYMENTS_COUNT {paymentsCount p}\n" ++
    "static const struct bid_vector vectors[] = {\n" ++ String.intercalate "\n" rows ++ "\n};\n"
  IO.println s!"{preset}: {rows.length} cases agreed with pinned EthLib"
  return 0
