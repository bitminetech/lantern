import LanternReference.GetPtc

open Lantern.Reference Lantern.Models EthLib.Consensus

def vote (mode i n : Nat) : Bool :=
  match mode with
  | 0 => false
  | 1 => true
  | 2 => i == 0
  | 3 => i+1 == n
  | 4 => i%64 == 0 || i%64 == 63
  | 5 => i%2 == 0
  | 6 => i%7 < 3
  | _ => (i*37+3)%101 < 61

def member (row i : Nat) : UInt64 :=
  UInt64.ofNat (row*1024 + (73*i+5)%97 + (if i%3 == 0 then 0 else 2^63))

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected payload index CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 480 then throw (IO.userError "wrong vector count")
  for preset in [Lantern.Models.Preset.mainnet, .minimal] do
    let a : GetPtc.Args := ⟨preset,0,0,0,0⟩
    let win : PayloadTimelinessCommitteeWindow (GetPtc.toEthLibPreset preset) :=
      .ofVector (Vector.ofFn fun j => Vector.ofFn fun i => member j.val i.val)
    let st := GetPtc.stateAt (fun _ => 0) a
    let n := (GetPtc.toEthLibPreset preset).PTC_SIZE.toNat
    for (row, k) in rows.zipIdx do
      let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
      let [cur, slot, fork, large, small, mode, room] := fields | throw (IO.userError s!"fields {k}")
      if mode != k%8 || room != k%11 then throw (IO.userError s!"scenario {k}")
      let pos := if preset == .mainnet then large else small
      let cfg := { Config.mainnet with GLOAS_FORK_EPOCH := UInt64.ofNat fork }
      let state := { st with slot := UInt64.ofNat cur, ptcWindow := fun _ => win }
      let att : PayloadAttestation (GetPtc.toEthLibPreset preset) :=
        ⟨⟨Vector.ofFn fun i => vote mode i.val n⟩,
         ⟨Vector.ofFn fun i => UInt8.ofNat (i.val+mode), UInt64.ofNat slot, true, false⟩,
         Vector.ofFn fun i => UInt8.ofNat (i.val+48+mode)⟩
      match getIndexedPayloadAttestation cfg state (by decide) att with
      | .ok value =>
        if pos == 999 then throw (IO.userError s!"unexpected success {k}")
        let expected := ((List.range n).filter (vote mode · n)).map (member pos)
        if value.attestingIndices.data.toList != expected.mergeSort (· ≤ ·) ||
            value.data != att.data || value.signature != att.signature then
          throw (IO.userError s!"wrong indexed vote {k}")
      | .error (.ptcSlotOutOfRange _ _) =>
        if pos != 999 then throw (IO.userError s!"unexpected rejection {k}")
      | .error _ => throw (IO.userError s!"unexpected error {k}")
  IO.println s!"checked {rows.length*2} ETHLIB indexed payload cases"
  return 0
