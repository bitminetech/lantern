import LanternProofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.Input

namespace Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Reference Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem pcAdvance (b : BitVec 64) (k n : Nat) :
    b + addr (4*k) + addr (4*n) = b + addr (4*(k+n)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

theorem countDecode (p : Preset) (j : Fin 4) :
    countIndex p+j.val < (words p).size ∧
    (instructions p)[countIndex p+j.val]! = [load 9 0 0, load 10 20 0, adds 9 9 10, bcs 124][j.val]! := by
  cases p <;> decide +revert

def fieldEvent (e : Env) (idx b off : Nat) : Event :=
  instructionEvent e idx (stackBase e) [⟨false, addr (b+off), 8⟩]

def countEvents (e : Env) (a : Args) : List Event :=
  [fieldEvent e (countIndex a.preset) a.depositCount 0] ++
    [fieldEvent e (countIndex a.preset+1) a.room 0] ++
    [instructionEvent e (countIndex a.preset+2) (stackBase e) []] ++
    [instructionEvent e (countIndex a.preset+3) (stackBase e) []]

theorem argLoad {e : Env} {p : Preset} {idx : Nat} (hm : Match e p) (c : BodyState e p idx)
    (dst src : BitVec 5) (b off n : Nat) (hr : dst ≠ 18) (hvalid : dst ≠ 31)
    (hsrc : value c.cursor.state src = addr b)
    (hf : e.prog.fetchMem c.cursor.state.mem c.cursor.state.pc =
      some (.ldr .W64 .X64 false (g dst) (.Offset (g src) (addr off))))
    (hcan : c.cursor.state.mem.canRead (addr (b+off)) 8 = true)
    (hread : c.cursor.state.mem.read64 (addr (b+off)) = addr n) :
    ∃ v : BodyState e p (idx+1), ∃ ev,
      Chunk e c.cursor.state ev v.cursor.state ∧ ev = [fieldEvent e idx b off] ∧ value v.cursor.state dst = addr n ∧
      (∀ k, k ≠ dst → value v.cursor.state k = value c.cursor.state k) := by
  let i := Instr.ldr .W64 .X64 false (g dst) (.Offset (g src) (addr off))
  have hsem : e.prog.evalInst i c.cursor.state =
      (c.cursor.state.writeReg64 (g dst) (addr n)).advancePC := by
    rw [evalLoad, hsrc, ← BitVec.ofNat_add, hread]
    rw [hsrc, ← BitVec.ofNat_add]
    exact hcan
  obtain ⟨v, hv, hw⟩ := retireWrite c dst _ hf rfl rfl hr hsem
  refine ⟨v, _, hw, ?_, ?_, ?_⟩
  · have hc : dataAccesses i c.cursor.state = [⟨false, addr (b+off), 8⟩] := by
      change [DataAccess.mk false (value c.cursor.state src + addr off) 8] = _
      rw [hsrc, ← BitVec.ofNat_add]
    rw [eventOfCursor hm c.cursor c.ready.sp hc rfl]
    rfl
  · rw [hv, value_advance]
    exact value_write_same _ _ hvalid _
  · intro k hk
    rw [hv, value_advance]
    exact value_write_diff _ _ _ hk _

theorem countBranch {e : Env} {p : Preset} (ha : Match e p)
    (q : BodyState e p (countIndex p+3)) (n : Nat)
    (hcg : q.cursor.state.pstate.c = decide (2^64 ≤ n)) :
    ∃ t : BodyState e p (if 2^64 ≤ n then failIndex p else Term.validators.start p), ∃ ev,
      Chunk e q.cursor.state ev t.cursor.state ∧
      ev = [instructionEvent e (countIndex p+3) (stackBase e) []] ∧
      ∀ k, value t.cursor.state k = value q.cursor.state k := by
  let idx := countIndex p
  have hf3 : e.prog.fetchMem q.cursor.state.mem q.cursor.state.pc = some (bcs 124) :=
    q.cursor.atInstr ha (countDecode p ⟨3, by decide⟩).1 (countDecode p ⟨3, by decide⟩).2
  let dest := if 2^64 ≤ n then failIndex p else Term.validators.start p
  let pc := e.base + addr (4*dest)
  let afterTest := q.cursor.state.setPC pc
  have hp3 : e.prog.evalInst (bcs 124) q.cursor.state = afterTest := by
    rw [evalCarry, hcg]
    unfold afterTest pc dest
    by_cases h : 2^64 ≤ n
    · simp only [h, ite_true, decide_true]
      rw [q.cursor.pc, show (124 : BitVec 64) = addr (4*31) from rfl, pcAdvance]
      have forallPresets (p : Preset) : countIndex p+3+31 = failIndex p := by cases p <;> decide
      have hk : idx+3+31 = failIndex p := forallPresets p
      rw [hk]
    · simp only [h, ite_false, decide_false, Bool.false_eq_true]
      change q.cursor.state.setPC (q.cursor.state.pc + addr (4*1)) = _
      rw [q.cursor.pc, pcAdvance]
      have forallPresets (p : Preset) : countIndex p+3+1 = Term.validators.start p := by cases p <;> decide
      have hk : idx+3+1 = Term.validators.start p := forallPresets p
      rw [hk]
  obtain ⟨t, ht, htb⟩ := q.retire hf3 rfl rfl hp3 (show afterTest.pc = e.base + addr (4*dest) from rfl)
    rfl rfl rfl rfl rfl
  exact ⟨t, [e.mkEvent (bcs 124) q.cursor.state], htb,
    congrArg List.singleton (eventOfCursor ha q.cursor q.ready.sp (ac := []) rfl rfl),
    fun k => by rw [ht]; rfl⟩

theorem checkedCount {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : entry m a) (s : BodyState e a.preset (countIndex a.preset))
    (hd : value s.cursor.state 0 = addr a.depositCount) (hr : value s.cursor.state 20 = addr a.room)
    (ho : value s.cursor.state 21 = addr a.size) (hfix : value s.cursor.state 24 = addr (fixedBytes a.preset)) :
    let x := Counts.fromMemory m a
    let n := validatorCount x
    ∃ t : BodyState e a.preset (if 2^64 ≤ n then failIndex a.preset else Term.validators.start a.preset),
      ∃ ev, Chunk e s.cursor.state ev t.cursor.state ∧ ev = countEvents e a ∧ value t.cursor.state 9 = addr n ∧
      value t.cursor.state 20 = addr a.room ∧ value t.cursor.state 21 = addr a.size ∧
      value t.cursor.state 24 = addr (fixedBytes a.preset) := by
  let x := Counts.fromMemory m a
  let n := validatorCount x
  let idx := countIndex a.preset
  have h0 := inputRead ha s.memory (off := 0) (len := 8) he.2.1 (by decide)
    (fun q h => Or.inl h)
  have hf0 := s.cursor.atInstr ha.1 (countDecode a.preset ⟨0, by decide⟩).1
    (countDecode a.preset ⟨0, by decide⟩).2
  have hf0' : e.prog.fetchMem s.cursor.state.mem s.cursor.state.pc = some (load 9 0 0) := hf0
  obtain ⟨v, ev0, hv, hev0, hx, hr0⟩ := argLoad ha.1 s 9 0 a.depositCount 0 _ (by decide) (by decide) hd hf0' h0.1 h0.2
  have hroom := (hr0 20 (by decide)).trans hr
  have h1 := inputRead ha v.memory (off := 0) (len := 80) he.2.2.2.1 (by decide)
    (fun q h => Or.inr h)
  have hf1 : e.prog.fetchMem v.cursor.state.mem v.cursor.state.pc = some (load 10 20 0) :=
    v.cursor.atInstr ha.1 (countDecode a.preset ⟨1, by decide⟩).1 (countDecode a.preset ⟨1, by decide⟩).2
  obtain ⟨w, ev1, hw, hev1, hy, hr1⟩ := argLoad ha.1 v 10 20 a.room 0 _ (by decide) (by decide) hroom hf1 h1.1 h1.2
  let cold := w.cursor.state
  have hx' : value cold 9 = addr (u64At m a.depositCount) := (hr1 9 (by decide)).trans hx
  have hy' : value cold 10 = addr (u64At m a.room) := hy
  let fl := (AddWithCarry64 (addr (u64At m a.depositCount)) (addr (u64At m a.room)) false).2
  let hot := ((cold.writeReg64 (g 9) (addr n)).setPState fl).advancePC
  have hf2 : e.prog.fetchMem cold.mem cold.pc = some (adds 9 9 10) :=
    w.cursor.atInstr ha.1 (countDecode a.preset ⟨2, by decide⟩).1 (countDecode a.preset ⟨2, by decide⟩).2
  have hsem : e.prog.evalInst (adds 9 9 10) cold = hot := by
    change e.prog.evalInst (.addSubShift .W64 .ADDS (g 9) (g 9) (g 10) .LSL 0) cold = hot
    rw [evalAdds, hx', hy', ← BitVec.ofNat_add]
    rfl
  have hp2 : hot.pc = e.base + addr (4*(idx+3)) := by
    change cold.pc + addr (4*1) = _
    rw [w.cursor.pc, pcAdvance]
  have h18 : value hot 18 = value cold 18 := by
    unfold hot
    rw [value_advance, value_flags]
    exact value_write_diff _ 9 18 (by decide) _
  obtain ⟨q, hq, hqa⟩ := w.retire hf2 rfl rfl hsem hp2 rfl rfl rfl h18 rfl
  have hcg : q.cursor.state.pstate.c = decide (2^64 ≤ n) := by
    rw [hq]
    change fl.c = _
    rw [addWithCarry64_false_c, addr_exact (GenesisSize.u64At_lt _ _), addr_exact (GenesisSize.u64At_lt _ _)]
    rfl
  obtain ⟨t, ev3, htb, hev3, ht⟩ := countBranch ha.1 q n hcg
  have hchunk : Chunk e s.cursor.state (ev0 ++ ev1 ++ [e.mkEvent (adds 9 9 10) cold] ++ ev3)
      t.cursor.state := ((hv.append hw).append hqa).append htb
  have outReg (k : BitVec 5) (hk : k ≠ 9) (hk' : k ≠ 10) :
      value t.cursor.state k = value s.cursor.state k := by
    rw [ht, hq, value_advance, value_flags, value_write_diff _ _ _ hk, hr1 _ hk', hr0 _ hk]
  refine ⟨t, _, hchunk, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hev0, hev1, eventOfCursor ha.1 w.cursor w.ready.sp (ac := []) rfl rfl, hev3]
    rfl
  · rw [ht, hq, value_advance, value_flags]
    exact value_write_same _ _ (by decide) _
  · exact (outReg 20 (by decide) (by decide)).trans hr
  · exact (outReg 21 (by decide) (by decide)).trans ho
  · exact (outReg 24 (by decide) (by decide)).trans hfix

end Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size
