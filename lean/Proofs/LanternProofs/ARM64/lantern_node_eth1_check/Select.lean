import LanternProofs.ARM64.lantern_node_eth1_check.Body
import LanternReference.SaturatingSub

namespace Lantern.Proofs.ARM64.lantern_node_eth1_check

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option linter.unusedSimpArgs false

private theorem sub_carry64_sum (x y : BitVec 64) :
    (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hny : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hny]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have h165 : (1#65 : BitVec 65).toNat = 1 := rfl
  have hinner : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hny65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, h165, hinner, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sub_carry64_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  unfold AddWithCarry64
  dsimp only
  change ((1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 == 0#64) = decide (x = y)
  have hx := x.isLt; have hy := y.isLt
  have hres : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).truncate 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [BitVec.truncate]
    rw [BitVec.toNat_setWidth, sub_carry64_sum, BitVec.toNat_sub]
  rw [hres]
  by_cases h : x = y
  · subst h; simp
  · have hne : x - y ≠ 0#64 := fun heq => h (by bv_omega)
    simp [h, beq_false_of_ne hne]


def compared (s : State) : State :=
  (s.setPState (AddWithCarry64 (value s 9) (~~~(value s 11)) true).2).advancePC

theorem compareStep (p : Program) (s : State) : p.evalInst compare s = compared s := by
  unfold Program.evalInst execInstWithSvc execAddSubShift compared
  simp [shiftVal, shift64, evalAddSub, State.writeReg, State.readReg, argReg]
  rfl

theorem chooseStep (p : Program) (s : State) :
    p.evalInst choose s = put s 10 (if s.pstate.z then 0 else 1) := by
  unfold Program.evalInst execInstWithSvc execCondSelect
  cases hs : s.pstate.z <;> simp [ConditionHolds, hs, State.readReg, State.readReg64, State.writeReg, put]

theorem compareAt {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i : Nat}
    (ha : admitted e m a) (h : BodyCursor e s i) (deposit : value s 9 = addr (index m a))
    (start : value s 11 = addr (requestsStart m a)) (active : compares a.fork = true)
    (within : i+1 < (words a.preset a.fork).size)
    (c₀ : (instructions a.preset a.fork)[i]! = compare)
    (c₁ : (instructions a.preset a.fork)[i+1]! = choose) :
    ∃ t, BodyCursor e t (i+2) ∧ value t 9 = addr (index m a) ∧
      value t 10 = addr (bridge m a) ∧ Prefix e s t [frameEvent e i [], frameEvent e (i+1) []] := by
  let mid := compared s
  let flag := addr (bridge m a)
  have zero : mid.pstate.z = decide (index m a = requestsStart m a) := by
    change (AddWithCarry64 (value s 9) (~~~(value s 11)) true).2.z = _
    rw [sub_carry64_z, deposit, start]
    have same : addr (index m a) = addr (requestsStart m a) ↔ index m a = requestsStart m a := by
      constructor
      · intro h
        have n := congrArg BitVec.toNat h
        simpa only [addr, index, requestsStart, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (SaturatingSub.u64At_lt m _)] using n
      · exact congrArg addr
    simp [same]
  have still : deprecated a.fork = false := by
    have hf : a.fork = .electra := by simpa [compares_eq] using active
    rw [hf]
    decide
  have cond : (if mid.pstate.z then 0 else 1) = flag := by
    rw [zero]
    unfold flag bridge bridgeFlag
    by_cases eq : index m a = requestsStart m a <;> simp [eq, still, active, addr]
  have mCursor : BodyCursor e mid (i+1) :=
    ⟨pcNext h.pc, h.live, h.sp, h.fp, h.kept, h.memory⟩
  have w₀ : Prefix e s mid [frameEvent e i []] :=
    stepAt ha.1 h.live h.memory.permissions.loaded h.pc (by omega) c₀ rfl rfl
    (by simp [event, dataAccesses, frameEvent, h.sp, h.pc]) (compareStep _ _)
  have w₁ : Prefix e mid (put mid 10 flag) [frameEvent e (i+1) []] :=
    writeRegAt ha.1 mCursor within c₁ 10 flag rfl rfl
      (by simp [event, dataAccesses, frameEvent, mCursor.sp, mCursor.pc])
      (by rw [chooseStep, cond])
  exact ⟨put mid 10 flag, mCursor.put 10 (by decide) _, (putOther _ _ _ _ (by decide) (by decide)
    (by decide)).trans deposit, putValue _ _ _ (by decide), Prefix.append w₀ w₁⟩

def flagEvents (e : Env) (a : Args) : List Event :=
  let n := indexEnd a.preset
  if compares a.fork then
    (if a.preset == .mainnet then [frameEvent e n [], frameEvent e (n+1) []] else []) ++
    [frameEvent e (flagEnd a.preset a.fork-3) (loadAccess a (requestsOffset a.preset)),
     frameEvent e (flagEnd a.preset a.fork-2) [], frameEvent e (flagEnd a.preset a.fork-1) []]
  else if deprecated a.fork then [frameEvent e n []] else []

private theorem electraDecode (p : Preset) :
    let n := indexEnd p
    let last := flagEnd p .electra
    last < (words p .electra).size ∧
    (instructions p .electra)[last-2]! = compare ∧ (instructions p .electra)[last-1]! = choose ∧
    (if p == .mainnet then
      (instructions p .electra)[n]! = movz 16 0xc288 ∧
      (instructions p .electra)[n+1]! = movk 16 0x29 ∧
      (instructions p .electra)[n+2]! = offsetLoad 11
    else (instructions p .electra)[n]! = directLoad 11 (requestsOffset p)) := by cases p <;> decide

theorem selectFlag {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    (he : Entry m a) (ha : admitted e m a) (h : BodyCursor e s (indexEnd a.preset))
    (deposit : value s 9 = addr (index m a)) (opened : value s 10 = 1) :
    ∃ t, BodyCursor e t (flagEnd a.preset a.fork) ∧ value t 9 = addr (index m a) ∧
      value t 10 = addr (bridge m a) ∧ Prefix e s t (flagEvents e a) := by
  cases active : compares a.fork with
  | false =>
    cases dep : deprecated a.fork with
    | false =>
      refine ⟨s, ?_, deposit, ?_, ?_⟩
      · simpa [flagEnd, flagInstructions, active, dep] using h
      · simp [opened, bridge, bridgeFlag, active, dep, addr]
      · simpa [flagEvents, active, dep] using Prefix.nil e s
    | true =>
      have code (p : Preset) (f : Fork) (hh : deprecated f = true) :
          indexEnd p < (words p f).size ∧ (instructions p f)[indexEnd p]! = movz 10 0 := by
        cases p <;> cases f <;> (try contradiction) <;> decide
      obtain ⟨within, dec⟩ := code a.preset a.fork dep
      have moved := movAt ha.1 h within 10 0 dec
      refine ⟨put s 10 0, ?_, (putOther _ _ _ _ (by decide) (by decide) (by decide)).trans deposit, ?_, ?_⟩
      · simpa [flagEnd, flagInstructions, active, dep] using h.put 10 (by decide) 0
      · simp [putValue, bridge, bridgeFlag, dep, addr]
      · simpa [flagEvents, active, dep] using moved
  | true =>
    have fork : a.fork = .electra := by simpa [compares_eq] using active
    have room := Nat.le_trans (requestsBound a.preset a.fork active) he.fixedFits
    have ⟨_, cmp, choose, load⟩ := electraDecode a.preset
    cases p : a.preset with
    | mainnet =>
      have i : indexEnd a.preset = 11 := by rw [p]; rfl
      have j : flagEnd a.preset a.fork = 16 := by rw [p, fork]; rfl
      have hw : 16 < (words a.preset a.fork).size := by
        rw [p, fork]
        decide
      have a₀ : (instructions a.preset a.fork)[11]! = movz 16 0xc288 ∧
          (instructions a.preset a.fork)[12]! = movk 16 0x29 ∧
          (instructions a.preset a.fork)[13]! = offsetLoad 11 := by
        simpa only [p, fork, show (Preset.mainnet == .mainnet) = true by decide, ite_true,
          show indexEnd .mainnet = 11 by rfl] using load
      have ac : (instructions a.preset a.fork)[14]! = compare := by
        simpa only [p, fork, show flagEnd .mainnet .electra = 16 by rfl] using cmp
      have an : (instructions a.preset a.fork)[15]! = Lantern.Proofs.ARM64.lantern_node_eth1_check.choose := by
        simpa only [p, fork, show flagEnd .mainnet .electra = 16 by rfl] using choose
      have h' : BodyCursor e s 11 := i ▸ h
      obtain ⟨t, ht, input, keep, trail⟩ := readOffsetAt he ha h' 11 (requestsOffset a.preset)
        (by decide) (by decide) room 0xc288 0x29 (by rw [p]; decide) (by omega) a₀.1 a₀.2.1 a₀.2.2
      obtain ⟨u, hu, dv, flag, final⟩ := compareAt ha ht
        ((keep 9 (by decide) (by decide) (by decide)).trans deposit) input active (by omega) ac an
      refine ⟨u, ?_, dv, flag, ?_⟩
      · rw [fork]
        exact hu
      · simpa [flagEvents, active, fork, show compares .electra = true by decide, show indexEnd .mainnet = 11 by rfl,
          show flagEnd .mainnet .electra = 16 by rfl, p] using Prefix.append trail final
    | minimal =>
      have i : indexEnd a.preset = 9 := by rw [p]; rfl
      have j : flagEnd a.preset a.fork = 12 := by rw [p, fork]; rfl
      have hw : 12 < (words a.preset a.fork).size := by
        rw [p, fork]
        decide
      have al : (instructions a.preset a.fork)[9]! = directLoad 11 (requestsOffset a.preset) := by
        simpa only [p, fork, show (Preset.minimal == .mainnet) = false by decide, Bool.false_eq_true, ite_false,
          show indexEnd .minimal = 9 by rfl] using load
      have ac : (instructions a.preset a.fork)[10]! = compare := by
        simpa only [p, fork, show flagEnd .minimal .electra = 12 by rfl] using cmp
      have an : (instructions a.preset a.fork)[11]! = Lantern.Proofs.ARM64.lantern_node_eth1_check.choose := by
        simpa only [p, fork, show flagEnd .minimal .electra = 12 by rfl] using choose
      have h' : BodyCursor e s 9 := i ▸ h
      obtain ⟨t, ht, input, keep, trail⟩ := readDirectAt he ha h' 11 (requestsOffset a.preset)
        (by decide) (by decide) room (by omega) al
      obtain ⟨u, hu, dv, flag, final⟩ := compareAt ha ht
        ((keep 9 (by decide) (by decide)).trans deposit) input active (by omega) ac an
      refine ⟨u, ?_, dv, flag, ?_⟩
      · rw [fork]
        exact hu
      · simpa [flagEvents, active, fork, show compares .electra = true by decide, show indexEnd .minimal = 9 by rfl,
          show flagEnd .minimal .electra = 12 by rfl, p] using Prefix.append trail final

end Lantern.Proofs.ARM64.lantern_node_eth1_check
