import LanternReference.ParticipationRecordUpdates

open Lantern.Reference Lantern.Reference.ParticipationRecordUpdates

private def octet (n j : Nat) := BitVec.ofNat 8 (n / 256^j)

private def record (preset : Lantern.Models.Preset) (seed i : Nat) :
    EthLib.Consensus.PendingAttestation (toEthLibPreset preset) where
  aggregationBits := ⟨Array.replicate (8*(8+8*((seed+i)%4))) true, by
    rw [Array.size_replicate]
    have h : 256 ≤ (toEthLibPreset preset).MAX_VALIDATORS_PER_COMMITTEE.toNat := by cases preset <;> decide
    omega⟩
  data := ⟨UInt64.ofNat (seed+i),0,Vector.replicate 32 0,⟨0,Vector.replicate 32 0⟩,⟨0,Vector.replicate 32 0⟩⟩
  inclusionDelay := 1
  proposerIndex := UInt64.ofNat i

private def word (n : Nat) := Array.ofFn (fun i : Fin 8 => octet n i.val)

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "expected participation CSV path")
  let rows := (← IO.FS.readFile path).splitOn "\n" |>.filter (· ≠ "")
  if rows.length != 680 then throw (IO.userError "wrong vector count")
  for preset in [Lantern.Models.Preset.mainnet, .minimal] do
    let p := head preset
    let a : Args := ⟨preset,0,0,0,0,0,0,0⟩
    for (row, k) in rows.zipIdx do
      let some fields := (row.splitOn ",").mapM String.toNat? | throw (IO.userError s!"parse {k}")
      let [nc, seed, rp, rc, status] := fields | throw (IO.userError s!"fields {k}")
      let start := p+8192
      let records := Array.ofFn (fun i : Fin nc => record preset seed i.val)
      let bytes := records.foldl (fun acc r =>
        let n := r.aggregationBits.bits.size
        let len := 168 + n/8
        acc ++ word len ++ word 168 ++ word n ++ word r.data.slot.toNat ++
          Array.replicate 120 0 ++ word r.inclusionDelay.toNat ++ word r.proposerIndex.toNat ++
          Array.replicate (n/8) 255) #[]
      let m : Memory := fun q =>
        let i := q.toNat
        if i ≥ start+rp then bytes[i-start-rp]?.getD 0
        else if i ≥ p+24 then octet nc (i-p-24)
        else if i ≥ p+16 then octet (start+rp) (i-p-16)
        else if i ≥ p then octet start (i-p)
        else 0
      if count m a != nc || span m a != rc || bytes.size != rc ||
          decide (sufficient m a) != (status == 0) then throw (IO.userError s!"capacity {k}")
      if h : records.size ≤ (toEthLibPreset preset).MAX_ATTESTATIONS.toNat *
          (toEthLibPreset preset).SLOTS_PER_EPOCH.toNat then
        let state := { GetCurrentEpoch.stateAt preset (fun _ => 0) 0 with
          currentEpochAttestations := fun _ => ⟨records,h⟩ }
        let .ok t := ref state (by decide) | throw (IO.userError s!"transition {k}")
        if (t.previousEpochAttestations (by decide)).data != records ||
            !(t.currentEpochAttestations (by decide)).data.isEmpty then throw (IO.userError s!"rotation {k}")
      else throw (IO.userError s!"list too long {k}")
  IO.println s!"checked {rows.length} ETHLIB participation record vectors for both presets"
  return 0
