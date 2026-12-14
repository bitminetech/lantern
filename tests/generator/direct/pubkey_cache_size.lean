import LanternReference.PubkeyCacheSize

open Lantern.Models Lantern.Reference.PubkeyCacheSize

def expectedRow (p : Preset) (n status bytes : Nat) : Bool :=
  match checkedSize p (UInt64.ofNat n) with
  | .ok size => status == 0 && size.toNat == bytes
  | .error .overflow => status == 4 && bytes == 0xABA79F5BE204D139
  | _ => false

def checkVector (p : Preset) (line : String) : Bool :=
  match (line.splitOn ",").map String.toNat? with
  | [some n, some status, some bytes] => n < 2 ^ 64 && expectedRow p n status bytes
  | _ => false

def main : List String → IO UInt32
  | [source, presetName] => do
    let preset ← match presetName with
      | "mainnet" => pure Preset.mainnet
      | "minimal" => pure Preset.minimal
      | _ => throw (IO.userError "unknown preset")
    let rows := (← IO.FS.lines source).filter fun line => !line.isEmpty
    if rows.isEmpty || !rows.all (checkVector preset) then
      throw (IO.userError s!"{source}: checked cache-size reference mismatch")
    IO.println s!"{presetName}: {rows.size} cache-size reference vectors passed"
    return 0
  | _ => throw (IO.userError "expected input file and preset")
