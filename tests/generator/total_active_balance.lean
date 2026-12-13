import LanternReference.GetTotalActiveBalance

open Lantern.Reference Lantern.Reference.GetTotalActiveBalance
open Lantern.Models (Preset)

private structure Validator where
  balance : UInt64
  activation : UInt64
  exit : UInt64

private structure VectorCase where
  name : String
  slot : UInt64
  scratchBytes : Nat
  validators : List Validator
  status : Nat
  balance : UInt64

private def active (balance : UInt64) : Validator :=
  ⟨balance, 0, 18446744073709551615⟩

private def cases (p : Preset) : List VectorCase :=
  let slotsPerEpoch := (toEthLibPreset p).SLOTS_PER_EPOCH
  let epoch5 := 5 * slotsPerEpoch
  let u64max := 18446744073709551615
  let mixed := [⟨2000000000, 5, 6⟩, ⟨u64max, 1, 5⟩, ⟨u64max, 6, 8⟩, ⟨3000000000, 0, 6⟩]
  [⟨"empty-header-only", 0, 8, [], 1, 0⟩,
   ⟨"empty-one-byte-short", 0, 31, [], 1, 0⟩,
   ⟨"empty-exact", 0, 32, [], 0, 1000000000⟩,
   ⟨"lower-clamp", 0, 40, [active 999999999], 0, 1000000000⟩,
   ⟨"at-activation", epoch5, 40, [⟨2000000000, 5, 6⟩], 0, 2000000000⟩,
   ⟨"before-activation", epoch5 - 1, 40, [⟨2000000000, 5, 6⟩], 0, 1000000000⟩,
   ⟨"before-exit", 6 * slotsPerEpoch - 1, 40, [⟨2000000000, 5, 6⟩], 0, 2000000000⟩,
   ⟨"at-exit", 6 * slotsPerEpoch, 40, [⟨2000000000, 5, 6⟩], 0, 1000000000⟩,
   ⟨"mixed-exact", epoch5 + 2, 64, mixed, 0, 5000000000⟩,
   ⟨"mixed-short", epoch5 + 2, 63, mixed, 1, 0⟩,
   ⟨"mixed-extra-room", epoch5, 80, mixed, 0, 5000000000⟩,
   ⟨"unsigned-slot", u64max, 40, [active 1230000000], 0, 1230000000⟩,
   ⟨"maximum-total", 0, 48, [active (u64max - 1), active 1], 0, u64max⟩,
   ⟨"first-overflow", 0, 48, [active u64max, active 1], 4, 0⟩,
   ⟨"overflow-with-later-records", 0, 56, [active u64max, active u64max, active 7], 4, 0⟩,
   ⟨"scratch-failure-before-overflow", 0, 47, [active u64max, active 1], 1, 0⟩,
   ⟨"inactive-does-not-overflow", epoch5, 48, [active u64max, ⟨u64max, 0, 5⟩], 0, u64max⟩]

private def put64 (m : Memory) (a : Nat) (v : UInt64) : Memory :=
  fun q =>
    if a ≤ q.toNat ∧ q.toNat < a + 8 then
      BitVec.ofNat 8 (v.toNat / (256 ^ (q.toNat - a)))
    else m q

private def stateAddr : Nat := 0x200
private def scratchAddr : Nat := 0x700000
private def outputAddr : Nat := 0x800000
private def partsOff : Nat := 0x600000

private def fixture (p : Preset) (c : VectorCase) : Memory :=
  let stateBytes := partsOff + c.validators.length * validatorMemBytes
  let fields : List (Nat × UInt64) :=
    [(stateAddr, stateBytes.toUInt64),
     (stateAddr + beaconStateSlotOffset, c.slot),
     (stateAddr + validatorsOffset p, partsOff.toUInt64),
     (stateAddr + validatorsCountOffset p, c.validators.length.toUInt64),
     (stateAddr + validatorsOffset p + 16, stateBytes.toUInt64),
     (scratchAddr, c.scratchBytes.toUInt64)]
  let validators := c.validators.zipIdx.flatMap fun (v, i) =>
    let a := stateAddr + partsOff + validatorMemBytes * i
    [(a + validatorEffectiveBalanceOffset, v.balance),
     (a + validatorActivationEpochOffset, v.activation),
     (a + validatorExitEpochOffset, v.exit)]
  (fields ++ validators).foldl (fun m (a, v) => put64 m a v) (fun _ => 0)

private def emit (p : Preset) (c : VectorCase) : IO String := do
  let m := fixture p c
  let a : Args := ⟨p, stateAddr, scratchAddr, outputAddr, .phase0,
    partsOff + c.validators.length * validatorMemBytes, c.scratchBytes⟩
  let specResult := ethLibTotalActiveBalance p m stateAddr
  let status ←
    if scratchSize m a < requiredScratchSize m a then pure 1
    else match specResult with
    | .ok _ => pure 0
    | .error (.balanceOverflow _) => pure 4
    | .error _ => throw (IO.userError s!"Unexpected EthLib error for {c.name}")
  let balance := if status = 0 then specResult.toOption.getD 0 else 0
  unless status = c.status && balance = c.balance do
    throw (IO.userError s!"EthLib and expected result disagree for {c.name}")
  let rows := c.validators.map fun v =>
    "{" ++ s!"UINT64_C({v.balance}), UINT64_C({v.activation}), UINT64_C({v.exit})" ++ "}"
  let rows := if rows.isEmpty then ["{0, 0, 0}"] else rows
  return "    {\"" ++ c.name ++ "\", " ++
    s!"UINT64_C({c.slot}), {c.scratchBytes}, {c.validators.length}, {status}, UINT64_C({balance}), " ++
    "{" ++ String.intercalate ", " rows ++ "}}"

def main (args : List String) : IO UInt32 := do
  let [output] := args | throw (IO.userError "Pass the output C header path")
  let mainnet ← (cases .mainnet).mapM (emit .mainnet)
  let minimal ← (cases .minimal).mapM (emit .minimal)
  IO.FS.writeFile output <|
    "#ifdef TOTAL_ACTIVE_MINIMAL\nstatic const struct balance_vector vectors[] = {\n" ++
    String.intercalate ",\n" minimal ++ "\n};\n#else\nstatic const struct balance_vector vectors[] = {\n" ++
    String.intercalate ",\n" mainnet ++ "\n};\n#endif\n"
  IO.println s!"EthLib total-active-balance reference vectors: {mainnet.length + minimal.length}"
  return 0
