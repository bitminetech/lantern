import LanternProofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.Replay

namespace Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Reference Lantern.Reference.GenesisSize

set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

inductive Term where
  | validators | votes | roots | attestations

def Term.lane : Term → Nat
  | .validators => 0
  | .votes => 7
  | .roots => 14
  | .attestations => 21

def Term.stride : Term → Nat
  | .validators => 136
  | .votes => 72
  | .roots => 32
  | .attestations => 848

def Term.start (t : Term) : Preset → Nat
  | .mainnet => 15 + t.lane
  | .minimal => 14 + t.lane

def failIndex : Preset → Nat
  | .mainnet => 45
  | .minimal => 44

def Term.highDisp (t : Term) : Nat := 112 - 4 * t.lane
def Term.sumDisp (t : Term) : Nat := 100 - 4 * t.lane

theorem Term.stride16 (t : Term) : t.stride < 2 ^ 16 := by cases t <;> decide

theorem Term.decoded (t : Term) (p : Preset) (i : Fin 6) :
    t.start p + i.val < (words p).size ∧
    (instructions p)[t.start p + i.val]! =
      (term (BitVec.ofNat 16 t.stride) (addr t.highDisp) (addr t.sumDisp))[i.val]! := by
  cases t <;> cases p <;> decide +revert

private theorem rawPc (b : BitVec 64) (n off : Nat) :
    b + addr n + addr off = b + addr (n+off) := by
  rw [BitVec.add_assoc]
  exact congrArg (b + ·) (BitVec.ofNat_add _ _).symm

private theorem stepPc (b : BitVec 64) (k : Nat) :
    b + addr (4*k) + 4 = b + addr (4*(k+1)) := by
  rw [show 4 * (k+1) = 4*k+4 by omega]
  exact rawPc b (4*k) 4

private theorem highPc (b : BitVec 64) (t : Term) (p : Preset) :
    b + addr (4*(t.start p+2)) + addr t.highDisp = b + addr (4*failIndex p) := by
  rw [rawPc]
  congr 1
  cases t <;> cases p <;> decide

private theorem sumPc (b : BitVec 64) (t : Term) (p : Preset) :
    b + addr (4*(t.start p+5)) + addr t.sumDisp = b + addr (4*failIndex p) := by
  rw [rawPc]
  congr 1
  cases t <;> cases p <;> decide

private theorem Term.fetch {e : Env} {p : Preset} (h : Match e p)
    (t : Term) (i : Fin 6) (s : Cursor e p (t.start p + i.val)) :
    e.prog.fetchMem s.state.mem s.state.pc = some
      (term (BitVec.ofNat 16 t.stride) (addr t.highDisp) (addr t.sumDisp))[i.val]! :=
  let hdec := t.decoded p i
  s.atInstr h hdec.1 hdec.2

theorem replayTerm {e : Env} {p : Preset} (h : Match e p) (t : Term)
    (c : Cursor e p (t.start p)) (n acc : Nat) (hn : n < 2^64) (ha : acc < 2^64)
    (hx : value c.state 9 = addr n) (hacc : value c.state 24 = addr acc) :
    let product := n * t.stride
    let total := acc + product
    ∃ q : Cursor e p (if 2^64 ≤ total then failIndex p else t.start p+6), ∃ ev,
      Chunk e c.state ev q.state ∧
      ev = instructionsEvents e (t.start p) (if 2^64 ≤ product then 3 else 6) c.state.sp ∧
      q.state.mem = c.state.mem ∧ q.state.sp = c.state.sp ∧
      floatingState q.state = floatingState c.state ∧
      (∀ k, k ≠ 9 → k ≠ 10 → k ≠ 13 → k ≠ 24 → value q.state k = value c.state k) ∧
      (total < 2^64 → value q.state 24 = addr total) := by
  dsimp only
  let mul := n * t.stride
  let total := acc + mul
  let k := t.start p
  let stride := BitVec.ofNat 16 t.stride
  have hstride : stride.setWidth 64 = addr t.stride := by cases t <;> decide
  have hstride64 : t.stride < 2^64 := by have := t.stride16; omega
  let s1 := (c.state.writeReg64 (g 13) (addr t.stride)).advancePC
  let c1 : Cursor e p (k+1) :=
    ⟨s1, c.running, c.loaded, by change c.state.pc + 4 = _; rw [c.pc, stepPc]⟩
  have hf0 := t.fetch h ⟨0, by decide⟩ c
  change e.prog.fetchMem c.state.mem c.state.pc = some (movZ 13 stride) at hf0
  have hi0 : e.prog.evalInst (movZ 13 stride) c.state = s1 := by
    change e.prog.evalInst (.moveWide .W64 .MOVZ (g 13) stride 0) c.state = s1
    rw [evalMovZ, hstride]
  have h0 := Chunk.one c.running hf0 (by rfl) (by rfl) hi0
  have h1x : value s1 9 = addr n := (value_write_diff _ 13 9 (by decide) _).trans hx
  have h1m : value s1 13 = addr t.stride := value_write_same _ 13 (by decide) _
  let mulHigh := Instr.dataProc3 .W64 .UMULH (g 10) (g 9) (g 13) .xzr
  let s2 := (s1.writeReg64 (g 10) (unsignedHigh (addr n) (addr t.stride))).advancePC
  let c2 : Cursor e p (k+2) :=
    ⟨s2, c.running, c.loaded, by change s1.pc + 4 = _; rw [c1.pc, stepPc]⟩
  have hf1 := t.fetch h ⟨1, by decide⟩ c1
  change e.prog.fetchMem s1.mem s1.pc = some mulHigh at hf1
  have hi1 : e.prog.evalInst mulHigh s1 = s2 := by rw [evalMulHigh, h1x, h1m]
  have h1 := Chunk.one c1.running hf1 (by rfl) (by rfl) hi1
  have h2h : value s2 10 = unsignedHigh (addr n) (addr t.stride) :=
    value_write_same _ 10 (by decide) _
  let testHigh := Instr.cbz .W64 true (g 10) (addr t.highDisp)
  have hf2 := t.fetch h ⟨2, by decide⟩ c2
  change e.prog.fetchMem s2.mem s2.pc = some testHigh at hf2
  by_cases hp : 2 ^ 64 ≤ mul
  · have htotal : 2^64 ≤ total := by dsimp [total]; omega
    have hv : (value s2 10 != 0) = true := by
      rw [h2h, high_nonzero hn hstride64]
      exact decide_eq_true hp
    let s3 := s2.setPC (s2.pc + addr t.highDisp)
    let c3 : Cursor e p (failIndex p) :=
      ⟨s3, c.running, c.loaded, by
        change s2.pc + addr t.highDisp = _; rw [c2.pc, highPc]⟩
    have hi2 : e.prog.evalInst testHigh s2 = s3 := by
      rw [evalNonzero, hv]
      rfl
    have h2 := Chunk.one c2.running hf2 (by rfl) (by rfl) hi2
    rw [show (if 2^64 ≤ acc+n*t.stride then failIndex p else k+6) = failIndex p from ite_eq_left htotal]
    refine ⟨c3, _, h0.append (h1.append h2), ?_, rfl, rfl, rfl, ?_, ?_⟩
    · rw [ite_eq_left hp, eventOfCursor h c rfl rfl rfl, eventOfCursor h c1 rfl rfl rfl,
        eventOfCursor h c2 rfl rfl rfl]
      rfl
    · intro j hj9 hj10 hj13 hj24
      change value (s1.writeReg64 (g 10) _) j = _
      rw [value_write_diff _ _ _ hj10]
      exact value_write_diff _ _ _ hj13 _
    · intro hlt
      omega
  · have hfit : mul < 2^64 := by omega
    have hv : (value s2 10 != 0) = false := by
      rw [h2h, high_nonzero hn hstride64]
      exact decide_eq_false hp
    let s3 := s2.advancePC
    let c3 : Cursor e p (k+3) :=
      ⟨s3, c.running, c.loaded, by change s2.pc + 4 = _; rw [c2.pc, stepPc]⟩
    have hi2 : e.prog.evalInst testHigh s2 = s3 := by
      rw [evalNonzero, hv]
      rfl
    have h2 := Chunk.one c2.running hf2 (by rfl) (by rfl) hi2
    have h3x : value s3 9 = addr n := (value_write_diff _ 10 9 (by decide) _).trans h1x
    have h3m : value s3 13 = addr t.stride := (value_write_diff _ 10 13 (by decide) _).trans h1m
    let mulLow := Instr.dataProc3 .W64 .MADD (g 9) (g 9) (g 13) .xzr
    let s4 := (s3.writeReg64 (g 9) (addr mul)).advancePC
    let c4 : Cursor e p (k+4) :=
      ⟨s4, c.running, c.loaded, by change s3.pc + 4 = _; rw [c3.pc, stepPc]⟩
    have hf3 := t.fetch h ⟨3, by decide⟩ c3
    change e.prog.fetchMem s3.mem s3.pc = some mulLow at hf3
    have hi3 : e.prog.evalInst mulLow s3 = s4 := by
      rw [evalMulLow, h3x, h3m, ← BitVec.ofNat_mul]
    have h3 := Chunk.one c3.running hf3 (by rfl) (by rfl) hi3
    have h4x : value s4 9 = addr mul := value_write_same _ 9 (by decide) _
    have h4a : value s4 24 = addr acc := by
      change value (s3.writeReg64 (g 9) _) 24 = _
      rw [value_write_diff _ _ _ (by decide)]
      change value (s1.writeReg64 (g 10) _) 24 = _
      rw [value_write_diff _ _ _ (by decide)]
      exact (value_write_diff _ 13 24 (by decide) _).trans hacc
    let flags := (AddWithCarry64 (addr acc) (addr mul) false).2
    let s5 := ((s4.writeReg64 (g 24) (addr total)).setPState flags).advancePC
    let c5 : Cursor e p (k+5) :=
      ⟨s5, c.running, c.loaded, by change s4.pc + 4 = _; rw [c4.pc, stepPc]⟩
    have hf4 := t.fetch h ⟨4, by decide⟩ c4
    change e.prog.fetchMem s4.mem s4.pc = some (adds 24 24 9) at hf4
    have hi4 : e.prog.evalInst (adds 24 24 9) s4 = s5 := by
      change e.prog.evalInst (.addSubShift .W64 .ADDS (g 24) (g 24) (g 9) .LSL 0) s4 = s5
      rw [evalAdds, h4a, h4x, ← BitVec.ofNat_add]
    have h4 := Chunk.one c4.running hf4 (by rfl) (by rfl) hi4
    have hv : s5.pstate.c = decide (2^64 ≤ total) := by
      change (AddWithCarry64 (addr acc) (addr mul) false).2.c = _
      rw [addWithCarry64_false_c, addr_exact ha, addr_exact hfit]
    have hf5 := t.fetch h ⟨5, by decide⟩ c5
    change e.prog.fetchMem s5.mem s5.pc = some (bcs (addr t.sumDisp)) at hf5
    let pc := e.base + addr (4*(if 2^64 ≤ total then failIndex p else k+6))
    let s6 := s5.setPC pc
    let c6 : Cursor e p (if 2^64 ≤ total then failIndex p else k+6) := ⟨s6, c.running, c.loaded, rfl⟩
    have hi5 : e.prog.evalInst (bcs (addr t.sumDisp)) s5 = s6 := by
      rw [evalCarry, hv]
      by_cases hs : 2^64 ≤ total
      · simp only [hs, decide_true, ite_true, pc, s6]
        rw [c5.pc, sumPc]
      · simp only [hs, decide_false, Bool.false_eq_true, ite_false, pc, s6]
        change s5.setPC (s5.pc+4) = _
        rw [c5.pc, stepPc]
    have h5 := Chunk.one c5.running hf5 (by rfl) (by rfl) hi5
    refine ⟨c6, _, h0.append (h1.append (h2.append (h3.append (h4.append h5)))), ?_, rfl, rfl, rfl, ?_, ?_⟩
    · rw [ite_eq_right hp, eventOfCursor h c rfl rfl rfl, eventOfCursor h c1 rfl rfl rfl,
        eventOfCursor h c2 rfl rfl rfl, eventOfCursor h c3 rfl rfl rfl, eventOfCursor h c4 rfl rfl rfl,
        eventOfCursor h c5 rfl rfl rfl]
      rfl
    · intro j hj9 hj10 hj13 hj24
      change value (s4.writeReg64 (g 24) _) j = _
      rw [value_write_diff _ _ _ hj24]
      change value (s3.writeReg64 (g 9) _) j = _
      rw [value_write_diff _ _ _ hj9]
      change value (s1.writeReg64 (g 10) _) j = _
      rw [value_write_diff _ _ _ hj10]
      exact value_write_diff _ _ _ hj13 _
    · intro _
      exact value_write_same _ _ (by decide) _

end Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size
