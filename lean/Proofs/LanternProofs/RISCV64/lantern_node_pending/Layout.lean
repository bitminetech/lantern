import LanternProofs.RISCV64.lantern_node_pending.Points

namespace Lantern.Proofs.RISCV64.lantern_node_pending

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def kinds (f : Fork) : List Kind :=
  ([.deposits, .partialWithdrawals, .consolidations, .builderPayments, .builderWithdrawals] :
    List Kind).filter (available f)

def absentOffset (f : Fork) : Nat :=
  if active f then if f == .gloas then 28 else 16 else 0

def caseOffset (p : Preset) (f : Fork) (k : Kind) : Nat :=
  (if p == .mainnet then if f == .gloas then [34, 48, 60, 72, 90] else [22, 36, 48]
   else if f == .gloas then [34, 46, 56, 66, 80] else [22, 34, 44])[k.number]!

def descOffset (p : Preset) (f : Fork) : Nat :=
  if p == .mainnet then if f == .gloas then 102 else 58
  else if f == .gloas then 90 else 52

def storeOffset (p : Preset) (f : Fork) : Nat := descOffset p f + 12

def testOffset (k : Kind) : Nat := 6 * k.number - 2

def upperBytes (p : Preset) : Nat := if p == .mainnet then 4 else 2

def upperImm (p : Preset) (f : Fork) (k : Kind) : Nat := (field p f k + 2048) / 4096

def lowerImm (p : Preset) (f : Fork) (k : Kind) : BitVec 12 := BitVec.ofNat 12 (field p f k)

def lowOffset (p : Preset) (f : Fork) (k : Kind) : Nat := caseOffset p f k + upperBytes p

def setupOffset (p : Preset) (f : Fork) (k : Kind) : Nat := lowOffset p f k + 4

def countBytes (p : Preset) (k : Kind) : Nat :=
  if k = .builderPayments then if p == .mainnet then 4 else 2 else 0

def strideOffset (p : Preset) (f : Fork) (k : Kind) : Nat :=
  setupOffset p f k + countBytes p k

def strideBytes (k : Kind) : Nat :=
  if k = .partialWithdrawals ∨ k = .consolidations then 2 else 4

def jumpOffset (p : Preset) (f : Fork) (k : Kind) : Nat := strideOffset p f k + strideBytes k

def jumpTarget (p : Preset) (f : Fork) (k : Kind) : Nat :=
  if k = .builderPayments then storeOffset p f else descOffset p f

def hasJump (f : Fork) (k : Kind) : Bool :=
  decide (k ≠ .builderWithdrawals ∧ (k ≠ .consolidations ∨ f = .gloas))

theorem findKind (f : Fork) (n : Nat) :
    (kinds f).find? (fun k => n == k.number) = select f n := by
  by_cases h : 4 < n
  · rw [select_above f n h]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    cases f <;> simp [kinds, available, Kind.since, forkToEthLib, Kind.number, h0, h1, h2, h3, h4]
  · have h' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases h' with rfl | rfl | rfl | rfl | rfl <;> cases f <;> decide

theorem activeOfAvailable (f : Fork) (k : Kind) (h : available f k = true) :
    active f = true := by cases f <;> cases k <;> (first | contradiction | decide)

theorem kindAt (p : Preset) (f : Fork) (h : active f = true) :
    2 ≤ textBytes p f ∧ lHalf p f 0 = 0x618c := by
  cases p <;> cases f <;> (first | contradiction | decide)

theorem lowerValue (p : Preset) (f : Fork) (k : Kind) (h : available f k = true) :
    addr (upperImm p f k * 4096) + (lowerImm p f k).signExtend 64 = addr (field p f k) := by
  cases p <;> cases f <;> cases k <;> (first | contradiction | decide)

theorem forwardBranch (p : Preset) (f : Fork) (k : Kind) (h : available f k = true) :
    testOffset k + 2 ≤ caseOffset p f k := by
  cases p <;> cases f <;> cases k <;> (first | contradiction | decide)

theorem straightDescriptor (p : Preset) (f : Fork) (k : Kind)
    (h : available f k = true) (hj : hasJump f k = false) :
    jumpOffset p f k = descOffset p f := by
  cases p <;> cases f <;> cases k <;> (first | contradiction | decide)

theorem zeroAt (p : Preset) (f : Fork) (h : active f = true) :
    let d := BitVec.ofNat 8 ((caseOffset p f .deposits - 2) / 2)
    HalfAt p f 2 (zeroBranch d) ∧ ((d +++ 0#1).signExtend 13).signExtend 64 = addr (caseOffset p f .deposits - 2) ∧
      (addr (caseOffset p f .deposits - 2)).toNat % 2 = 0 := by
  cases p <;> cases f
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_c991⟩, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_c991⟩, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_c185⟩, by decide, by decide⟩
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_c991⟩, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_c991⟩, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_c185⟩, by decide, by decide⟩
theorem noneAt (p : Preset) (f : Fork) :
    WordAt p f (absentOffset f) (addi 10 0 (BitVec.ofNat 12 noStateAnswer)) ∧
    HalfAt p f (absentOffset f + 4) cret := by
  cases p <;> cases f
  · exact ⟨⟨by decide, by decide, by decide, decode_04200513⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_04200513⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_04200513⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_04200513⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_04200513⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_04200513⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_04200513⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_04200513⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_04200513⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_04200513⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_04200513⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_04200513⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_04200513⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_04200513⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_04200513⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_04200513⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
theorem descAt (p : Preset) (f : Fork) (h : active f = true) :
    let i := descOffset p f
    WordAt p f i descriptor ∧ WordAt p f (i + 4) (ldu 6 0) ∧ WordAt p f (i + 8) (ldu 7 8) := by
  cases p <;> cases f
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_006508b3⟩, ⟨by decide, by decide, by decide, decode_0008b303⟩, ⟨by decide, by decide, by decide, decode_0088b383⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_006508b3⟩, ⟨by decide, by decide, by decide, decode_0008b303⟩, ⟨by decide, by decide, by decide, decode_0088b383⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_006508b3⟩, ⟨by decide, by decide, by decide, decode_0008b303⟩, ⟨by decide, by decide, by decide, decode_0088b383⟩⟩
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_006508b3⟩, ⟨by decide, by decide, by decide, decode_0008b303⟩, ⟨by decide, by decide, by decide, decode_0088b383⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_006508b3⟩, ⟨by decide, by decide, by decide, decode_0008b303⟩, ⟨by decide, by decide, by decide, decode_0088b383⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_006508b3⟩, ⟨by decide, by decide, by decide, decode_0008b303⟩, ⟨by decide, by decide, by decide, decode_0088b383⟩⟩
theorem outputAt (p : Preset) (f : Fork) (h : active f = true) :
    let i := storeOffset p f
    WordAt p f i (st 6 0) ∧ WordAt p f (i + 4) (st 7 8) ∧ WordAt p f (i + 8) (st 28 16) ∧
      HalfAt p f (i + 12) (cli 10 0) ∧ HalfAt p f (i + 14) cret := by
  cases p <;> cases f
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_00663023⟩, ⟨by decide, by decide, by decide, decode_00763423⟩, ⟨by decide, by decide, by decide, decode_01c63823⟩, ⟨by decide, by decide, by decide, decode_4501⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_00663023⟩, ⟨by decide, by decide, by decide, decode_00763423⟩, ⟨by decide, by decide, by decide, decode_01c63823⟩, ⟨by decide, by decide, by decide, decode_4501⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_00663023⟩, ⟨by decide, by decide, by decide, decode_00763423⟩, ⟨by decide, by decide, by decide, decode_01c63823⟩, ⟨by decide, by decide, by decide, decode_4501⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_00663023⟩, ⟨by decide, by decide, by decide, decode_00763423⟩, ⟨by decide, by decide, by decide, decode_01c63823⟩, ⟨by decide, by decide, by decide, decode_4501⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_00663023⟩, ⟨by decide, by decide, by decide, decode_00763423⟩, ⟨by decide, by decide, by decide, decode_01c63823⟩, ⟨by decide, by decide, by decide, decode_4501⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_00663023⟩, ⟨by decide, by decide, by decide, decode_00763423⟩, ⟨by decide, by decide, by decide, decode_01c63823⟩, ⟨by decide, by decide, by decide, decode_4501⟩, ⟨by decide, by decide, by decide, decode_8082⟩⟩
theorem payAt (p : Preset) (f : Fork) (h : available f .builderPayments = true) :
    let i := setupOffset p f .builderPayments
    if p == .mainnet then WordAt p f i (addi 7 0 (BitVec.ofNat 12 (paymentCount p)))
      else HalfAt p f i (cli 7 (BitVec.ofNat 6 (paymentCount p))) := by
  cases p <;> cases f
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_04000393⟩
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_43c1⟩
theorem testAt (p : Preset) (f : Fork) (k : Kind)
    (h : available f k = true) (nz : k ≠ .deposits) :
    let i := testOffset k
    let d := BitVec.ofNat 13 (caseOffset p f k - (i + 2))
    HalfAt p f i (cli 5 (BitVec.ofNat 6 k.number)) ∧ WordAt p f (i + 2) (equalBranch d) ∧
      d.signExtend 64 = addr (caseOffset p f k - (i + 2)) ∧ (d.signExtend 64).toNat % 2 = 0 := by
  cases p <;> cases f <;> cases k
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_4285⟩, ⟨by decide, by decide, by decide, decode_00558f63⟩, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_4289⟩, ⟨by decide, by decide, by decide, decode_02558263⟩, by decide, by decide⟩
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_4285⟩, ⟨by decide, by decide, by decide, decode_00558f63⟩, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_4289⟩, ⟨by decide, by decide, by decide, decode_02558263⟩, by decide, by decide⟩
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_4285⟩, ⟨by decide, by decide, by decide, decode_02558563⟩, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_4289⟩, ⟨by decide, by decide, by decide, decode_02558863⟩, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_428d⟩, ⟨by decide, by decide, by decide, decode_02558b63⟩, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_4291⟩, ⟨by decide, by decide, by decide, decode_04558163⟩, by decide, by decide⟩
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_4285⟩, ⟨by decide, by decide, by decide, decode_00558e63⟩, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_4289⟩, ⟨by decide, by decide, by decide, decode_02558063⟩, by decide, by decide⟩
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_4285⟩, ⟨by decide, by decide, by decide, decode_00558e63⟩, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_4289⟩, ⟨by decide, by decide, by decide, decode_02558063⟩, by decide, by decide⟩
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_4285⟩, ⟨by decide, by decide, by decide, decode_02558463⟩, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_4289⟩, ⟨by decide, by decide, by decide, decode_02558663⟩, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_428d⟩, ⟨by decide, by decide, by decide, decode_02558863⟩, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_4291⟩, ⟨by decide, by decide, by decide, decode_02558c63⟩, by decide, by decide⟩
theorem upperAt (p : Preset) (f : Fork) (k : Kind) (h : available f k = true) :
    let u := upperImm p f k
    if p == .mainnet then WordAt p f (caseOffset p f k) (lui (BitVec.ofNat 20 u))
    else HalfAt p f (caseOffset p f k) (clui (BitVec.ofNat 6 u)) := by
  cases p <;> cases f <;> cases k
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_0029c337⟩
  · exact ⟨by decide, by decide, by decide, decode_0029c337⟩
  · exact ⟨by decide, by decide, by decide, decode_0029c337⟩
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_0029c337⟩
  · exact ⟨by decide, by decide, by decide, decode_0029c337⟩
  · exact ⟨by decide, by decide, by decide, decode_0029c337⟩
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_0029c337⟩
  · exact ⟨by decide, by decide, by decide, decode_0029c337⟩
  · exact ⟨by decide, by decide, by decide, decode_0029c337⟩
  · exact ⟨by decide, by decide, by decide, decode_0029d337⟩
  · exact ⟨by decide, by decide, by decide, decode_0029d337⟩
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_630d⟩
  · exact ⟨by decide, by decide, by decide, decode_630d⟩
  · exact ⟨by decide, by decide, by decide, decode_630d⟩
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_630d⟩
  · exact ⟨by decide, by decide, by decide, decode_630d⟩
  · exact ⟨by decide, by decide, by decide, decode_630d⟩
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_630d⟩
  · exact ⟨by decide, by decide, by decide, decode_630d⟩
  · exact ⟨by decide, by decide, by decide, decode_630d⟩
  · exact ⟨by decide, by decide, by decide, decode_630d⟩
  · exact ⟨by decide, by decide, by decide, decode_630d⟩
theorem lowerAt (p : Preset) (f : Fork) (k : Kind) (h : available f k = true) :
    WordAt p f (lowOffset p f k) (addi 6 6 (lowerImm p f k)) := by
  cases p <;> cases f <;> cases k
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_2b830313⟩
  · exact ⟨by decide, by decide, by decide, decode_2c830313⟩
  · exact ⟨by decide, by decide, by decide, decode_2d830313⟩
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_2b830313⟩
  · exact ⟨by decide, by decide, by decide, decode_2c830313⟩
  · exact ⟨by decide, by decide, by decide, decode_2d830313⟩
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_2c830313⟩
  · exact ⟨by decide, by decide, by decide, decode_2d830313⟩
  · exact ⟨by decide, by decide, by decide, decode_2e830313⟩
  · exact ⟨by decide, by decide, by decide, decode_91030313⟩
  · exact ⟨by decide, by decide, by decide, decode_71030313⟩
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_8b830313⟩
  · exact ⟨by decide, by decide, by decide, decode_8c830313⟩
  · exact ⟨by decide, by decide, by decide, decode_8d830313⟩
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_8b830313⟩
  · exact ⟨by decide, by decide, by decide, decode_8c830313⟩
  · exact ⟨by decide, by decide, by decide, decode_8d830313⟩
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_8c830313⟩
  · exact ⟨by decide, by decide, by decide, decode_8d830313⟩
  · exact ⟨by decide, by decide, by decide, decode_8e830313⟩
  · exact ⟨by decide, by decide, by decide, decode_99830313⟩
  · exact ⟨by decide, by decide, by decide, decode_d1830313⟩
theorem strideAt (p : Preset) (f : Fork) (k : Kind) (h : available f k = true) :
    let i := strideOffset p f k
    if strideBytes k = 2 then HalfAt p f i (cli 28 (BitVec.ofNat 6 (stride k)))
    else WordAt p f i (addi 28 0 (BitVec.ofNat 12 (stride k))) := by
  cases p <;> cases f <;> cases k
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_0c000e13⟩
  · exact ⟨by decide, by decide, by decide, decode_4e61⟩
  · exact ⟨by decide, by decide, by decide, decode_4e41⟩
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_0c000e13⟩
  · exact ⟨by decide, by decide, by decide, decode_4e61⟩
  · exact ⟨by decide, by decide, by decide, decode_4e41⟩
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_0c000e13⟩
  · exact ⟨by decide, by decide, by decide, decode_4e61⟩
  · exact ⟨by decide, by decide, by decide, decode_4e41⟩
  · exact ⟨by decide, by decide, by decide, decode_03800e13⟩
  · exact ⟨by decide, by decide, by decide, decode_02800e13⟩
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_0c000e13⟩
  · exact ⟨by decide, by decide, by decide, decode_4e61⟩
  · exact ⟨by decide, by decide, by decide, decode_4e41⟩
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_0c000e13⟩
  · exact ⟨by decide, by decide, by decide, decode_4e61⟩
  · exact ⟨by decide, by decide, by decide, decode_4e41⟩
  · contradiction
  · contradiction
  · exact ⟨by decide, by decide, by decide, decode_0c000e13⟩
  · exact ⟨by decide, by decide, by decide, decode_4e61⟩
  · exact ⟨by decide, by decide, by decide, decode_4e41⟩
  · exact ⟨by decide, by decide, by decide, decode_03800e13⟩
  · exact ⟨by decide, by decide, by decide, decode_02800e13⟩
theorem branchAt (p : Preset) (f : Fork) (k : Kind)
    (h : available f k = true) (hj : hasJump f k = true) :
    let i := jumpOffset p f k
    let j := jumpTarget p f k
    let d := BitVec.ofNat 11 ((j - i) / 2)
    HalfAt p f i (jump d) ∧ i ≤ j ∧
    ((d +++ 0#1).signExtend 21).signExtend 64 = addr (j - i) ∧ (addr (j - i)).toNat % 2 = 0 := by
  cases p <;> cases f <;> cases k
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_a821⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_a031⟩, by decide, by decide, by decide⟩
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_a821⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_a031⟩, by decide, by decide, by decide⟩
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_a825⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_a035⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_a005⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_a829⟩, by decide, by decide, by decide⟩
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_a811⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_a029⟩, by decide, by decide, by decide⟩
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_a811⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_a029⟩, by decide, by decide, by decide⟩
  · contradiction
  · contradiction
  · contradiction
  · exact ⟨⟨by decide, by decide, by decide, decode_a03d⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_a015⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_a829⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨by decide, by decide, by decide, decode_a821⟩, by decide, by decide, by decide⟩
  · contradiction

end Lantern.Proofs.RISCV64.lantern_node_pending
