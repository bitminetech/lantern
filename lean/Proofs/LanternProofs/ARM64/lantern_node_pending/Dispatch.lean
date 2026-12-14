import LanternProofs.ARM64.lantern_node_pending.Points

namespace Lantern.Proofs.ARM64.lantern_node_pending

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def At (p : Preset) (f : Fork) (i : Nat) (ins : Instr) : Prop :=
  i < (words p f).size ∧ (instructions p f)[i]! = ins

instance (p : Preset) (f : Fork) (i : Nat) (ins : Instr) : Decidable (At p f i ins) := by
  unfold At
  infer_instance

theorem activeAt (p : Preset) (f : Fork) (h : active f = true) :
    At p f 0 kindLoad ∧ At p f 1 (branch p f .deposits) ∧ 1 ≤ caseIndex p f .deposits := by
  cases p <;> cases f <;> (first | contradiction | decide)

theorem compareAt (p : Preset) (f : Fork) (k : Kind) (ha : available f k = true)
    (hz : k ≠ .deposits) :
    At p f (compareIndex k) (compare k) ∧ At p f (branchIndex k) (branch p f k) ∧
      branchIndex k ≤ caseIndex p f k := by
  cases p <;> cases f <;> cases k <;> (first | contradiction | decide)

theorem readValue (s : State) (m : Lantern.Reference.Memory) (n : Nat)
    (agree : ∀ p, s.mem.read8 p = m p) : s.mem.read64 (addr n) = addr (u64At m n) := by
  have ha := read64_toNat_eq_u64At s.mem m agree n
  apply BitVec.eq_of_toNat_eq
  rw [ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Lantern.Reference.SaturatingSub.u64At_lt m n)]

structure TestPoint (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat)
    (trace : List Event) where
  pt : Point e i trace
  kind : value pt.state 1 = addr (u64At m a.kind)
  mem : pt.state.mem = e.state.mem

def kindEvent (e : Env) (a : Args) : Event := atIndex e 0 [⟨false, addr a.kind, 8⟩]

def loadKind (ha : admitted e m a) (he : Entry m a) (h : active a.fork = true) :
    TestPoint e m a 1 [kindEvent e a] := by
  let p := enter ha
  have perm : p.state.mem.canRead (value p.state 1 + 0#64) 8 = true := by
    simp only [BitVec.add_zero, show value p.state 1 = addr a.kind from argKind ha]
    exact canRead8_of_canRead1 _ _ (fun _ hi => ha.2.readPerm _ (kindAllows he hi))
  have step := readStep e.prog p.state 1 1 0 perm
  simp only [BitVec.add_zero, show value p.state 1 = addr a.kind from argKind ha,
    readValue p.state m a.kind ha.2.memory] at step
  have access : dataAccesses kindLoad p.state = [⟨false, addr a.kind, 8⟩] := by
    change [(⟨false, value p.state 1 + 0#64, 8⟩ : DataAccess)] = _
    simp only [BitVec.add_zero, show value p.state 1 = addr a.kind from argKind ha]
  obtain ⟨lookup, _, _⟩ := activeAt a.preset a.fork h
  refine ⟨p.putReg (d := 1) (v := addr (u64At m a.kind)) ha.1 lookup.1 lookup.2 rfl rfl access rfl ?_
    (by decide) (by decide) (by decide), putValue _ 1 _ (by decide), rfl⟩
  simpa only [kindLoad, show (0 : BitVec 64) = 0#64 by rfl, BitVec.add_zero,
    show value p.state 1 = addr a.kind from argKind ha,
    readValue p.state m a.kind ha.2.memory] using step

def cmpState (s : State) (k : Kind) : State :=
  (s.setPState (evalAddSub .W64 .SUBS (value s 1) (addr k.number) none).2.get!).advancePC

theorem realCompare (p : Program) (s : State) (k : Kind) :
    p.evalInst (compare k) s = cmpState s k := by
  have hwz : ∀ v, s.writeReg .W64 .xzr v = s := fun _ => by simp [State.writeReg, State.writeReg64]
  cases k <;> simp [compare, cmpState, Program.evalInst, execInstWithSvc, execAddSubImm,
    State.readReg, State.writeReg, hwz, Kind.number, evalAddSub] <;> rfl

private theorem sub_carry64_res (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  have hx := x.isLt
  have hy := y.isLt
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := BitVec.toNat_not
  apply BitVec.eq_of_toNat_eq; unfold AddWithCarry64; dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat % 2 ^ 64 = (x - y).toNat
  have hx65 : (x.setWidth 65).toNat = x.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnot, Nat.mod_eq_of_lt (by omega)]
  have h1 : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 1 + ((2 ^ 64 - 1 - y.toNat) + x.toNat) := by
    have hsum : ((~~~y).setWidth 65 + x.setWidth 65).toNat = (2 ^ 64 - 1 - y.toNat) + x.toNat := by
      rw [BitVec.toNat_add, hny65, hx65, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, show (1#65 : BitVec 65).toNat = 1 from rfl, hsum, Nat.mod_eq_of_lt (by omega)]
  rw [h1, BitVec.toNat_sub]; omega

private theorem addWithCarry64_z_eq (x y : BitVec 64) (c : Bool) :
    (AddWithCarry64 x y c).2.z = ((AddWithCarry64 x y c).1 == 0#64) := rfl

theorem cmpZero (s : State) (k : Kind) : (cmpState s k).pstate.z = decide (value s 1 = addr k.number) := by
  change ((evalAddSub .W64 .SUBS (value s 1) (addr k.number) none).2.get!).z = _
  let x := value s 1
  let y := addr k.number
  change ((evalAddSub .W64 .SUBS x y none).2.get!).z = decide (x = y)
  have hz : (x - y = 0#64) ↔ x = y := by bv_omega
  dsimp only [evalAddSub]
  simp only [Option.get!_some, ↓reduceIte, addWithCarry64_z_eq, sub_carry64_res]
  by_cases h : x = y
  · simp [h]
  · simp [h, show x - y ≠ 0#64 from fun hc => h (hz.mp hc)]

def comparePoint (ha : Match e a) (p : TestPoint e m a (compareIndex k) tr)
    (hk : available a.fork k = true) (hz : k ≠ .deposits) :
    TestPoint e m a (branchIndex k) (tr ++ [atIndex e (compareIndex k) []]) := by
  obtain ⟨atCmp, _, _⟩ := compareAt a.preset a.fork k hk hz
  have walk := p.pt.next ha atCmp.1 atCmp.2 rfl rfl rfl rfl (realCompare e.prog p.pt.state k)
  exact ⟨⟨cmpState p.pt.state k, pcNext p.pt.pc, p.pt.sp, p.pt.live, p.pt.loaded,
    p.pt.saved, p.pt.fp, p.pt.stateArg, p.pt.outArg, walk⟩, p.kind, p.mem⟩

theorem equalStep (p : Program) (s : State) (d : BitVec 64) :
    p.evalInst (.bCond .EQ d) s = s.setPC (if s.pstate.z then s.pc + d else s.pc + 4) := by
  cases h : s.pstate.z <;>
    simp [Program.evalInst, execInstWithSvc, ConditionHolds, h, State.advancePC, State.setPC]

theorem zeroStep (p : Program) (s : State) (d : BitVec 64) :
    p.evalInst (.cbz .W64 false (r 1) d) s =
      s.setPC (if value s 1 = 0 then s.pc + d else s.pc + 4) := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq]
  split <;> rfl

theorem kindTest (m : Lantern.Reference.Memory) (a : Args) (k : Kind) :
    addr (u64At m a.kind) = addr k.number ↔ u64At m a.kind = k.number := by
  have hn := Lantern.Reference.SaturatingSub.u64At_lt m a.kind
  have hk : k.number < 2 ^ 64 := by cases k <;> decide
  constructor
  · intro h
    have hh := congrArg BitVec.toNat h
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk] using hh
  · intro h; rw [h]

def doBranch (ha : Match e a) (p : TestPoint e m a (branchIndex k) tr)
    (eligible : At a.preset a.fork (branchIndex k) (branch a.preset a.fork k))
    (le : branchIndex k ≤ caseIndex a.preset a.fork k)
    (nz : k ≠ .deposits → p.pt.state.pstate.z = decide (u64At m a.kind = k.number)) :
    TestPoint e m a
      (if u64At m a.kind = k.number then caseIndex a.preset a.fork k else branchIndex k + 1)
      (tr ++ [atIndex e (branchIndex k) []]) := by
  let i := branchIndex k
  let j := caseIndex a.preset a.fork k
  let d := branchDisp i j
  have yesPC : p.pt.state.pc + d = e.base + addr (4 * j) := forwardPC p.pt le
  have noPC : p.pt.state.pc + 4 = e.base + addr (4 * (i + 1)) := pcNext p.pt.pc
  by_cases hz : k = .deposits
  · have ins : branch a.preset a.fork k = .cbz .W64 false (r 1) d := by
      simp only [branch, d, i, j, hz, ↓reduceIte]
    have eq : value p.pt.state 1 = 0 ↔ u64At m a.kind = k.number := by
      rw [p.kind]
      have eq := kindTest m a k
      rw [hz] at eq ⊢
      exact eq
    have step := zeroStep e.prog p.pt.state d
    simp only [eq, yesPC, noPC] at step
    have atPc := eligible.2.trans ins
    let q := p.pt.jump ha (ins := .cbz .W64 false (r 1) d)
      (dst := if u64At m a.kind = k.number then j else i + 1)
      eligible.1 atPc rfl rfl rfl rfl (by simpa only [apply_ite] using step)
    exact ⟨q, (by change value (p.pt.state.setPC _) 1 = _; exact p.kind),
      (by change (p.pt.state.setPC _).mem = _; exact p.mem)⟩
  · have ins : branch a.preset a.fork k = .bCond .EQ d := by
      simp only [branch, d, i, j, hz, ↓reduceIte]
    have step := equalStep e.prog p.pt.state d
    simp only [nz hz, decide_eq_true_eq, yesPC, noPC] at step
    have atPc := eligible.2.trans ins
    let q := p.pt.jump ha (ins := .bCond .EQ d)
      (dst := if u64At m a.kind = k.number then j else i + 1)
      eligible.1 atPc rfl rfl rfl rfl (by simpa only [apply_ite] using step)
    exact ⟨q, (by change value (p.pt.state.setPC _) 1 = _; exact p.kind),
      (by change (p.pt.state.setPC _).mem = _; exact p.mem)⟩

end Lantern.Proofs.ARM64.lantern_node_pending
