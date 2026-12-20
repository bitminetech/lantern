import LanternProofs.X86_64.StorePrune.Safe

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

def copyLog (e : Setup) (_a : Args) (_i _dst : Nat) : Nat → Nat → Log
  | 0, _ => [entry e 304 i304]
  | n+1, k => [entry e 304 i304] ++ copyLog e _a _i _dst n (k+1)

def chunkLog (e : Setup) (a : Args) : Chunk → Log
  | .capacityTest => [entry e 14 i14, entry e 17 i17, entry e 24 i24, entry e 27 i27, entry e 35 i35, entry e 38 i38] ++
      (if required a ≤ a.room then [] else [entry e 416 i416])
  | .prepare => [entry e 44 i44, entry e 48 i48, entry e 52 i52, entry e 55 i55, entry e 59 i59, entry e 62 i62, entry e 69 i69, entry e 72 i72, entry e 76 i76]
  | .scan _i w => [entry e 79 i79, entry e 82 i82, entry e 88 i88, entry e 91 (i91 e.pr), entry e 98 i98, entry e 101 i101, entry e 104 i104, entry e 107 i107] ++
      (if w = 0 then [] else [entry e 109 i109, entry e 113 i113, entry e 117 i117] ++
        (if w = 1 then [] else [entry e 119 i119, entry e 123 i123, entry e 127 i127] ++
          (if w = 2 then [] else [entry e 129 i129, entry e 133 i133, entry e 137 i137])))
  | .absent => [entry e 79 i79, entry e 82 i82, entry e 396 i396]
  | .initialize => [entry e 139 i139, entry e 142 i142]
  | .mark i f p live =>
      [entry e 145 i145, entry e 148 i148, entry e 150 i150, entry e 157 i157, entry e 160 i160] ++
      (if i < f then [] else [entry e 162 i162] ++
        (if i = f then [] else [entry e 164 (i164 e.pr), entry e 171 i171, entry e 174 i174, entry e 178 i178, entry e 182 i182] ++
          (if p = missing then [] else [entry e 184 i184, entry e 187 i187] ++
            (if p < f then [] else [entry e 189 i189, entry e 195 i195])))) ++
      (if live then [entry e 197 i197, entry e 200 i200] else []) ++ [entry e 203 i203, entry e 208 i208, entry e 211 i211]
  | .beginCopy => [entry e 145 i145, entry e 148 i148, entry e 213 i213]
  | .skip _i => [entry e 216 i216, entry e 219 i219, entry e 221 i221, entry e 226 i226, entry e 230 i230, entry e 318 i318, entry e 321 i321]
  | .relocate i f dst _p y =>
      [entry e 216 i216, entry e 219 i219, entry e 221 i221, entry e 226 i226, entry e 230 i230, entry e 232 (i232 e.pr), entry e 239 i239, entry e 242 (i242 e.pr), entry e 249 i249, entry e 252 i252, entry e 255 i255, entry e 262 i262, entry e 265 i265] ++ (if i = f then [] else [entry e 267 i267, entry e 271 i271]) ++
      [entry e 276 i276, entry e 283 i283, entry e 287 i287] ++ (if y = missing then [] else [entry e 289 i289]) ++
      [entry e 294 i294, entry e 297 i297] ++
      (if i = dst then [] else [entry e 299 (i299 e.pr)] ++ copyLog e a i dst (stride a.preset/8) 0) ++
      [entry e 307 i307, entry e 311 i311, entry e 318 i318, entry e 321 i321]
  | .beginVotes => [entry e 216 i216, entry e 219 i219, entry e 323 i323, entry e 330 i330, entry e 337 i337]
  | .vote _i p => [entry e 340 i340, entry e 343 i343, entry e 345 i345, entry e 349 i349, entry e 352 i352] ++
      (if p < a.blocks then [entry e 354 i354, entry e 359 i359] else []) ++ [entry e 363 i363, entry e 367 i367, entry e 370 i370]
  | .publish => [entry e 340 i340, entry e 343 i343, entry e 372 i372, entry e 379 i379]

def tapeLog (e : Setup) (a : Args) (xs : List Chunk) := xs.flatMap (chunkLog e a)

def copyData (a : Args) (i dst : Nat) : Nat → Nat → List DataAccess
  | 0, _ => []
  | n+1, k => [rd (row a i+8*k) 8, wr (row a dst+8*k) 8] ++ copyData a i dst n (k+1)

def chunkData (a : Args) : Chunk → List DataAccess
  | .capacityTest => [rd (a.store+272) 8, rd (a.scratch) 8] ++
      (if required a ≤ a.room then [] else [])
  | .prepare => [rd (a.store+264) 8]
  | .scan i w => [rd (row a i+0) 8, rd (a.store+72) 8] ++
      (if w = 0 then [] else [rd (row a i+8) 8, rd (a.store+80) 8] ++
        (if w = 1 then [] else [rd (row a i+16) 8, rd (a.store+88) 8] ++
          (if w = 2 then [] else [rd (row a i+24) 8, rd (a.store+96) 8])))
  | .absent => []
  | .initialize => []
  | .mark i f p live =>
      [] ++
      (if i < f then [] else [] ++
        (if i = f then [] else [rd (row a i+80) 8] ++
          (if p = missing then [] else [] ++
            (if p < f then [] else [rd (cell a p) 8])))) ++
      (if live then [] else []) ++ [wr (cell a i) 8]
  | .beginCopy => []
  | .skip i => [rd (cell a i) 8]
  | .relocate i f dst p y =>
      [rd (cell a i) 8] ++ (if i = f then [] else [rd (row a i+80) 8, rd (cell a p) 8]) ++
      [rd (row a i+264) 8] ++ (if y = missing then [] else [rd (cell a y) 8]) ++
      [] ++
      (if i = dst then [] else [] ++ copyData a i dst (stride a.preset/8) 0) ++
      [wr (row a dst+80) 8, wr (row a dst+264) 8]
  | .beginVotes => [rd (a.store+288) 8, rd (a.store+280) 8]
  | .vote i p => [rd (voter a i+8) 8] ++
      (if p < a.blocks then [rd (cell a p) 8, wr (voter a i+8) 8] else []) ++ []
  | .publish => [wr (a.store+272) 8]

def tapeData (a : Args) (xs : List Chunk) := xs.flatMap (chunkData a)

end Lantern.Proofs.X86_64.StorePrune
