import LanternProofs.ARM64.lantern_node_pending.Route

namespace Lantern.Proofs.ARM64.lantern_node_pending

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def immediate (d n : Nat) : Instr := movz d (BitVec.ofNat 16 n)

def immPoint (ha : Match e a) (p : Point e i tr) (d n : Nat)
    (hd : d < 18) (h0 : d ≠ 0) (h2 : d ≠ 2) (fit : n < 2 ^ 16)
    (lookup : At a.preset a.fork i (immediate d n)) :
    Point e (i + 1) (tr ++ [atIndex e i []]) := by
  have hs := moveZero e.prog p.state d (BitVec.ofNat 16 n)
  have hv : (BitVec.ofNat 16 n).zeroExtend 64 = addr n := by
    apply BitVec.eq_of_toNat_eq
    have hi : n < 2^64 := by omega
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt hi]
  rw [hv] at hs
  exact p.putReg ha lookup.1 lookup.2 rfl rfl rfl rfl hs hd h0 h2

def jumpPoint (ha : Match e a) (p : Point e i tr) (le : i ≤ j)
    (lookup : At a.preset a.fork i (jump i j)) : Point e j (tr ++ [atIndex e i []]) := by
  have hs : e.prog.evalInst (jump i j) p.state = p.state.setPC (e.base + addr (4 * j)) := by
    change p.state.setPC (p.state.pc + branchDisp i j) = _
    rw [forwardPC p le]
  exact p.jump ha lookup.1 lookup.2 rfl rfl rfl rfl hs

theorem offsetAt (p : Preset) (f : Fork) (k : Kind) (h : available f k = true) :
    At p f (caseIndex p f k) (immediate 9 (field p f k)) ∧
    (if p == .mainnet then At p f (caseIndex p f k + 1)
      (movk 9 (BitVec.ofNat 16 (field p f k / 65536))) else field p f k < 65536) := by
  cases p <;> cases f <;> cases k <;> (first | contradiction | decide)

theorem literalHi (p : Preset) (f : Fork) (k : Kind) :
    ((addr (field p f k % 65536) &&& 0xffffffff0000ffff) |||
       ((BitVec.ofNat 16 (field p f k / 65536)).zeroExtend 64 <<< 16)) =
      addr (field p f k) := by
  cases p <;> cases f <;> cases k <;> decide

structure FieldPoint (e : Env) (a : Args) (k : Kind) (tr : List Event) where
  pt : Point e (caseIndex a.preset a.fork k + fieldWords a.preset) tr
  fieldReg : value pt.state 9 = addr (field a.preset a.fork k)
  mem : pt.state.mem = e.state.mem

def fieldEvents (e : Env) (p : Preset) (f : Fork) (k : Kind) : List Event :=
  [atIndex e (caseIndex p f k) []] ++
    if p == .mainnet then [atIndex e (caseIndex p f k + 1) []] else []

def enterField (ha : Match e a) (p : Point e (caseIndex a.preset a.fork k) tr)
    (h : available a.fork k = true) (mem : p.state.mem = e.state.mem) :
    FieldPoint e a k (tr ++ fieldEvents e a.preset a.fork k) := by
  let n := field a.preset a.fork k
  obtain ⟨u, endAt⟩ := offsetAt a.preset a.fork k h
  have fit : n % 65536 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have heq : immediate 9 (n % 65536) = immediate 9 n := by
    unfold immediate
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, Nat.mod_mod]
  have atFirst : At a.preset a.fork (caseIndex a.preset a.fork k) (immediate 9 (n % 65536)) := heq.symm ▸ u
  let q := immPoint ha p 9 (n % 65536) (by decide) (by decide) (by decide) fit atFirst
  have low : value q.state 9 = addr (n % 65536) := putValue _ _ _ (by decide)
  cases presetEq : (a.preset == .mainnet) with
  | false =>
    have nfit : n < 65536 := by simpa only [presetEq, Bool.false_eq_true, ite_false] using endAt
    have reg : value q.state 9 = addr n := by rw [low, Nat.mod_eq_of_lt nfit]
    refine ⟨q.reindex ?_ ?_, reg, mem⟩ <;> simp [fieldWords, fieldEvents, presetEq]
  | true =>
    have atHigh : At a.preset a.fork (caseIndex a.preset a.fork k + 1)
        (movk 9 (BitVec.ofNat 16 (n / 65536))) := by simpa only [presetEq, ite_true] using endAt
    have hs := moveHigh e.prog q.state 9 (BitVec.ofNat 16 (n / 65536))
    change q.state.readReg64 (r 9) = addr (n % 65536) at low
    have lit : ((addr (n % 65536) &&& 0xffffffff0000ffff) |||
      ((BitVec.ofNat 16 (n / 65536)).zeroExtend 64 <<< 16)) = addr n := literalHi a.preset a.fork k
    rw [low, lit] at hs
    let r := q.putReg (acc := []) ha atHigh.1 atHigh.2 rfl rfl rfl rfl hs (by decide) (by decide) (by decide)
    refine ⟨r.reindex ?_ ?_, putValue _ _ _ (by decide), mem⟩
    · simp [fieldWords, presetEq]
    · simp [fieldEvents, presetEq, List.append_assoc]

def noJump (f : Fork) (k : Kind) : Prop :=
  k = .builderWithdrawals ∨ (k = .consolidations ∧ f ≠ .gloas)

instance (f : Fork) (k : Kind) : Decidable (noJump f k) := by
  unfold noJump
  infer_instance

def restIndex (p : Preset) (f : Fork) (k : Kind) : Nat := caseIndex p f k + fieldWords p

theorem countAt (p : Preset) (f : Fork) (h : available f .builderPayments = true) :
    At p f (restIndex p f .builderPayments) (immediate 10 (paymentCount p)) ∧
      paymentCount p < 2 ^ 16 := by
  cases p <;> cases f <;> (first | contradiction | decide)

theorem strideAt (p : Preset) (f : Fork) (k : Kind) (h : available f k = true) :
    At p f (restIndex p f k + if k = .builderPayments then 1 else 0) (immediate 11 (stride k)) := by
  cases p <;> cases f <;> cases k <;> (first | contradiction | decide)

theorem strideFits (k : Kind) : stride k < 2 ^ 16 := by cases k <;> decide

theorem descFall (p : Preset) (f : Fork) (k : Kind) (h : available f k = true) (hn : noJump f k) :
    restIndex p f k + 1 = descIndex p f := by
  cases p <;> cases f <;> cases k <;> (first | contradiction | decide | simp [noJump] at hn)

theorem descJump (p : Preset) (f : Fork) (k : Kind) (h : available f k = true)
    (hp : k ≠ .builderPayments) (hn : ¬noJump f k) :
    let src := restIndex p f k + 1
    let dst := descIndex p f
    At p f src (jump src dst) ∧ src ≤ dst := by
  cases p <;> cases f <;> cases k <;> (first | contradiction | decide | simp [noJump] at hn)

theorem payJump (p : Preset) (f : Fork) (h : available f .builderPayments = true) :
    let src := restIndex p f .builderPayments + 2
    let dst := storeIndex p f
    At p f src (jump src dst) ∧ src ≤ dst := by
  cases p <;> cases f <;> (first | contradiction | decide)

end Lantern.Proofs.ARM64.lantern_node_pending
