import LanternProofs.ARM64.StorePrune.Safe

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

def copyLog (e : Setup) (a : Args) (i dst : Nat) : Nat → Nat → List Event
  | 0, _ => []
  | n+1, k => [ev e 82 (rd (row a i+8*k) 8), ev e 83 (wr (row a dst+8*k) 8), ev e 84, ev e 85] ++ copyLog e a i dst n (k+1)

def chunkLog (e : Setup) (a : Args) : Chunk → List Event
  | .capacityTest => [ev e 7, ev e 8 (rd (a.store+272) 8), ev e 9 (rd (a.scratch) 8), ev e 10, ev e 11, ev e 12, ev e 13, ev e 14, ev e 15, ev e 16] ++
      (if required a ≤ a.room then [] else [ev e 119])
  | .prepare => [ev e 17, ev e 18, ev e 19, ev e 20 (rd (a.store+264) 8), ev e 21, ev e 22, ev e 23, ev e 24 (rd (a.store+72) 8 ++ rd (a.store+80) 8), ev e 25 (rd (a.store+88) 8 ++ rd (a.store+96) 8), ev e 26]
  | .scan i w => [ev e 27, ev e 28, ev e 29, ev e 30 (rd (row a i+0) 8 ++ rd (row a i+8) 8), ev e 31, ev e 32, ev e 33] ++
      (if w < 2 then [] else [ev e 34 (rd (row a i+16) 8 ++ rd (row a i+24) 8), ev e 35, ev e 36, ev e 37])
  | .absent => [ev e 27, ev e 111]
  | .initialize => [ev e 38, ev e 39]
  | .mark i f p live =>
      [ev e 40, ev e 41, ev e 42, ev e 43, ev e 44] ++
      (if i < f then [] else [ev e 45] ++
        (if i = f then [] else [ev e 46, ev e 47 (rd (row a i+80) 8), ev e 48, ev e 49] ++
          (if p = missing then [] else [ev e 50, ev e 51] ++
            (if p < f then [] else [ev e 52 (rd (cell a p) 8), ev e 53, ev e 54])))) ++
      (if live then [ev e 55, ev e 56] else []) ++ [ev e 57 (wr (cell a i) 8), ev e 58, ev e 59]
  | .beginCopy => [ev e 40, ev e 41, ev e 60]
  | .skip i => [ev e 61, ev e 62, ev e 63 (rd (cell a i) 8), ev e 64, ev e 65, ev e 88, ev e 89]
  | .relocate i f dst p y =>
      [ev e 61, ev e 62, ev e 63 (rd (cell a i) 8), ev e 64, ev e 65, ev e 66, ev e 67, ev e 68, ev e 69, ev e 70] ++ (if i = f then [] else [ev e 71 (rd (row a i+80) 8), ev e 72 (rd (cell a p) 8)]) ++
      [ev e 73 (rd (row a i+264) 8), ev e 74, ev e 75] ++ (if y = missing then [] else [ev e 76 (rd (cell a y) 8)]) ++
      [ev e 77, ev e 78] ++
      (if i = dst then [] else [ev e 79, ev e 80, ev e 81] ++ copyLog e a i dst (stride a.preset/8) 0) ++
      [ev e 86 (wr (row a dst+80) 8), ev e 87 (wr (row a dst+264) 8), ev e 88, ev e 89]
  | .beginVotes => [ev e 61, ev e 62, ev e 90 (rd (a.store+280) 8), ev e 91 (rd (a.store+288) 8), ev e 92]
  | .vote i p => [ev e 93, ev e 94 (rd (voter a i+8) 8), ev e 95, ev e 96] ++
      (if p < a.blocks then [ev e 97 (rd (cell a p) 8), ev e 98 (wr (voter a i+8) 8)] else []) ++ [ev e 99, ev e 100, ev e 101]
  | .publish => [ev e 93, ev e 102 (wr (a.store+272) 8), ev e 103]

def tapeLog (e : Setup) (a : Args) (xs : List Chunk) := xs.flatMap (chunkLog e a)

end Lantern.Proofs.ARM64.StorePrune
