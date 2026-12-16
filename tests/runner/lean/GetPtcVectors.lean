import LanternReference.GetPtc

open Lantern.Reference Lantern.Models EthLib.Consensus

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected get_ptc CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 480 then throw (IO.userError "wrong vector count")
  for preset in [Lantern.Models.Preset.mainnet, .minimal] do
    let a : GetPtc.Args := ⟨preset,0,0,0,0⟩
    let win : PayloadTimelinessCommitteeWindow (GetPtc.toEthLibPreset preset) :=
      .ofVector (Vector.ofFn fun j => Vector.ofFn fun i =>
        UInt64.ofNat (2^63 + j.val*1024 + i.val))
    let st := GetPtc.stateAt (fun _ => 0) a
    for (row, k) in rows.zipIdx do
      let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
      let [cur, slot, fork, large, small] := fields | throw (IO.userError s!"fields {k}")
      let pos := if preset == .mainnet then large else small
      let cfg := { Config.mainnet with GLOAS_FORK_EPOCH := UInt64.ofNat fork }
      let state := { st with slot := UInt64.ofNat cur, ptcWindow := fun _ => win }
      match getPtc cfg state (by decide) (UInt64.ofNat slot) with
      | .ok c =>
        if pos == 999 then throw (IO.userError s!"unexpected success {k}")
        for i in [:c.size] do
          if c[i]! != UInt64.ofNat (2^63 + pos*1024 + i) then
            throw (IO.userError s!"wrong committee {k}/{i}")
      | .error (.ptcSlotOutOfRange _ _) =>
        if pos != 999 then throw (IO.userError s!"unexpected rejection {k}")
      | .error _ => throw (IO.userError s!"unexpected error {k}")
  IO.println s!"checked {rows.length} ETHLIB get_ptc vectors for both presets"
  return 0
