import LanternReference.AppendPendingDeposit

open Lantern.Models Lantern.Reference Lantern.Reference.AppendPendingDeposit
open EthLib.Serialization.Ssz
open EthLib.Consensus (PendingDeposit PendingDeposits appendWithinLimit)

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected pending deposit CSV")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 480 then throw (IO.userError "unexpected vector count")
  for row in rows do
    let some [count,gap,space,seed,status] := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError "invalid vector")
    if count > 31 || gap > 248 || space > 384 || gap%8 != 0 || space%8 != 0 || seed > 255 then
      throw (IO.userError "invalid input")
    let bytes := ByteArray.mk ((Array.range 192).map fun j =>
      UInt8.ofNat (if seed == 0 || seed == 255 then seed else seed + j*43))
    let .ok item := SszType.deserialize PendingDeposit bytes | throw (IO.userError "record decoding")
    let .ok encoded := SszType.serialize item | throw (IO.userError "record encoding")
    if encoded != bytes then throw (IO.userError "wrong field layout")
    for preset in [Preset.mainnet,.minimal] do
      for fork in [Fork.electra,.fulu,.gloas] do
        let start := NodePending.fixedBytes preset fork + gap
        let stop := start + 192*count + space
        let a : Args := ⟨preset,fork,0,stop,stop,start,count,stop⟩
        let items := Array.replicate count item
        if h : withinBound (limit a) items.size then
          let queue : PendingDeposits (NodePending.toEthLibPreset preset) (forkToEthLib fork) := ⟨items,h⟩
          let .ok after := appendWithinLimit queue item | throw (IO.userError "queue rejected")
          if after.data != items.push item || (if sufficient a then Status.OK else Status.BUFFER_TOO_SMALL) != status ||
             ((after.data.size*192 ≤ stop-start) != (status == 0)) then throw (IO.userError row)
        else throw (IO.userError "invalid live count")
  for preset in [Preset.mainnet,.minimal] do
    for fork in [Fork.electra,.fulu,.gloas] do
      let a : Args := ⟨preset,fork,0,0,0,0,2^27,0⟩
      if allowed a != (fork == .gloas) || !(allowed {a with count := 2^27-1}) then
        throw (IO.userError "wrong fork limit")
  IO.println s!"checked {rows.length} pending deposit vectors, both presets and three forks"
  return 0
