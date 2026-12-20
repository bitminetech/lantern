import LanternProofs.RISCV64.StorePrune.Safe

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (isRetInst)
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

def copyLog (e : Setup) (a : Args) (i dst : Nat) : Nat → Nat → List Event
  | 0, _ => []
  | n+1, k => [rwEvent e 290 false (row a i+8*k) 8, rwEvent e 294 true (row a dst+8*k) 8, quiet e 298, quiet e 300, quiet e 302, quiet e 304] ++ copyLog e a i dst n (k+1)

def chunkLog (e : Setup) (a : Args) : Chunk → List Event
  | .capacityTest => [quiet e 24, rwEvent e 26 false (a.store+272) 8, rwEvent e 30 false (a.scratch) 8, quiet e 34, quiet e 38, quiet e 42, quiet e 44, quiet e 46] ++
      (if required a ≤ a.room then [] else [quiet e 424])
  | .prepare => [quiet e 50, quiet e 54, quiet e 58, rwEvent e 62 false (a.store+264) 8, quiet e 66, quiet e 68, rwEvent e 72 false (a.store+72) 8, rwEvent e 76 false (a.store+80) 8, rwEvent e 80 false (a.store+88) 8, rwEvent e 84 false (a.store+96) 8, quiet e 88, quiet e 92]
  | .scan i w => [quiet e 94, quiet e 98, quiet e 100, quiet e 104, rwEvent e 106 false (row a i+0) 8, quiet e 110] ++
      (if w = 0 then [] else [rwEvent e 114 false (row a i+8) 8, quiet e 118] ++
        (if w = 1 then [] else [rwEvent e 122 false (row a i+16) 8, quiet e 126] ++
          (if w = 2 then [] else [rwEvent e 130 false (row a i+24) 8, quiet e 134])))
  | .absent => [quiet e 94, quiet e 394]
  | .initialize => [quiet e 138, quiet e 140]
  | .mark i f p live =>
      [quiet e 142, quiet e 146, quiet e 148] ++
      (if i < f then [] else [quiet e 152] ++
        (if i = f then [] else [quiet e 156, quiet e 160, rwEvent e 162 false (row a i+80) 8, quiet e 166, quiet e 168] ++
          (if p = missing then [] else [quiet e 172] ++
            (if p < f then [] else [quiet e 176, quiet e 180, rwEvent e 182 false (cell a p) 8, quiet e 186, quiet e 188])))) ++
      (if live then [quiet e 192, quiet e 194] else []) ++ [quiet e 196, quiet e 200, rwEvent e 202 true (cell a i) 8, quiet e 206, quiet e 208]
  | .beginCopy => [quiet e 142, quiet e 210]
  | .skip i => [quiet e 212, quiet e 216, quiet e 220, rwEvent e 222 false (cell a i) 8, quiet e 226, quiet e 228, quiet e 316, quiet e 318]
  | .relocate i f dst p y =>
      [quiet e 212, quiet e 216, quiet e 220, rwEvent e 222 false (cell a i) 8, quiet e 226, quiet e 228, quiet e 232, quiet e 236, quiet e 238, quiet e 242, quiet e 244, quiet e 246] ++ (if i = f then [] else [rwEvent e 250 false (row a i+80) 8, quiet e 254, quiet e 256, rwEvent e 258 false (cell a p) 8]) ++
      [rwEvent e 262 false (row a i+264) 8, quiet e 266, quiet e 268] ++ (if y = missing then [] else [quiet e 272, quiet e 274, rwEvent e 276 false (cell a y) 8]) ++
      [quiet e 278] ++
      (if i = dst then [] else [quiet e 282, quiet e 286, quiet e 288] ++ copyLog e a i dst (stride a.preset/8) 0) ++
      [rwEvent e 308 true (row a dst+80) 8, rwEvent e 312 true (row a dst+264) 8, quiet e 316, quiet e 318]
  | .beginVotes => [quiet e 212, rwEvent e 320 false (a.store+288) 8, rwEvent e 324 false (a.store+280) 8, quiet e 328]
  | .vote i p => [quiet e 330, rwEvent e 334 false (voter a i+8) 8, quiet e 338] ++
      (if p < a.blocks then [quiet e 342, quiet e 344, rwEvent e 346 false (cell a p) 8, rwEvent e 350 true (voter a i+8) 8] else []) ++ [quiet e 354, quiet e 358, quiet e 360]
  | .publish => [quiet e 330, rwEvent e 362 true (a.store+272) 8, quiet e 366]

def tapeLog (e : Setup) (a : Args) (xs : List Chunk) := xs.flatMap (chunkLog e a)

end Lantern.Proofs.RISCV64.StorePrune
