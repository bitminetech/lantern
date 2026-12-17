import EthLib.Consensus.Transition.Block
import EthLib.Consensus.Transition.Genesis

open EthLib EthLib.Consensus

private def vote (seed word : Nat) : Eth1Data :=
  let byte (i : Nat) := UInt8.ofNat ((seed + i*43) + if i = 8*word+7 then 1 else 0)
  ⟨Vector.ofFn fun i => byte i.val,
   (List.range 8).foldr (fun i acc => acc*256 + (byte (32+i)).toUInt64) 0,
   Vector.ofFn fun i => byte (40+i.val)⟩

private def check (p : Preset) (config : Config)
    (period n hits word seed room scratch status adopted : Nat) : IO Unit := do
  let v := vote seed 9
  let votes := Array.ofFn fun i : Fin n => if i.val < hits then v else vote seed word
  let slots := p.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * p.SLOTS_PER_EPOCH.toNat
  if period != slots then throw (IO.userError "wrong voting period")
  let z := Vector.replicate 32 (0 : UInt8)
  let s : BeaconState p .phase0 := emptyGenesisState config (by decide) 0 z 0 z
  let b : BeaconBlockBody p .phase0 := emptyBody (by decide)
  if h : votes.size ≤ slots then
    let st := { s with eth1DataVotes := fun _ => ⟨votes,h⟩ }
    let body := { b with eth1Data := fun _ => v }
    let tooSmall := room < 72 || scratch < 1048576
    match processEth1Data (by decide) st body with
    | .error (.tooManyEth1Votes count limit) =>
      if n != slots || count != n+1 || limit != slots || status != 1 || adopted != 0 then
        throw (IO.userError "period limit")
    | .error _ => throw (IO.userError "unexpected failure")
    | .ok t =>
      let selected := t.eth1Data (by decide)
      if (t.eth1DataVotes (by decide)).data != votes.push v ||
          (selected != v && selected != st.eth1Data (by decide)) ||
          status != (if tooSmall then 1 else 0) ||
          adopted != (if !tooSmall && selected == v then 1 else 0) then
        throw (IO.userError "incorrect vote transition")
  else throw (IO.userError "bad vote count")

def main (args : List String) : IO UInt32 := do
  let [path] := args | return 2
  let rows := (← IO.FS.readFile path).trimAscii.toString.splitOn "\n"
  if rows.length != 186 then throw (IO.userError "invalid case count")
  for row in rows do
    let some [period,n,hits,word,seed,room,scratch,status,adopted] := (row.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad row")
    let (p,c) := if period == 32 then (Preset.minimal, Config.minimal) else (Preset.mainnet, Config.mainnet)
    check p c period n hits word seed room scratch status adopted
  IO.println "checked 186 ETHLIB Eth1 vote transitions"
  return 0
