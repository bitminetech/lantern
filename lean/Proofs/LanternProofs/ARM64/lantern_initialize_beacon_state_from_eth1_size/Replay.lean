import LanternProofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.Semantics

namespace Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Reference Lantern.Reference.GenesisSize

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem addr_exact {n : Nat} (h : n < 2 ^ 64) : (addr n).toNat = n := by
  simp [addr, Nat.mod_eq_of_lt h]

theorem high_exact {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) :
    unsignedHigh (addr n) (addr m) = addr (n * m / 2 ^ 64) := by
  have hmul : n * m < 2 ^ 128 :=
    show n * m < (2 ^ 64) * (2 ^ 64) from Nat.mul_lt_mul'' hn hm
  have hdiv : n * m / 2 ^ 64 < 2 ^ 64 := by
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hmul
  apply BitVec.eq_of_toNat_eq
  change (((((addr n).setWidth 128 * (addr m).setWidth 128) >>> 64).setWidth 64)).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, addr_exact hn, addr_exact hm, Nat.mod_eq_of_lt
      (show n < 2 ^ 128 by omega), Nat.mod_eq_of_lt (show m < 2 ^ 128 by omega),
    Nat.mod_eq_of_lt hmul, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdiv, addr_exact hdiv]

theorem high_nonzero {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) :
    (unsignedHigh (addr n) (addr m) != 0) = decide (2 ^ 64 ≤ n * m) := by
  rw [high_exact hn hm]
  have hd : n * m / 2 ^ 64 < 2 ^ 64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mul_lt_mul'' hn hm)
  have hz : addr (n * m / 2 ^ 64) = 0 ↔ n * m / 2 ^ 64 = 0 := by
    constructor
    · intro he
      have hh := congrArg BitVec.toNat he
      rwa [addr_exact hd] at hh
    · intro he
      rw [he]
      rfl
  by_cases h : 2 ^ 64 ≤ n * m
  · rw [decide_eq_true h]
    exact bne_iff_ne.mpr (fun he => by have := hz.mp he; omega)
  · rw [hz.mpr (by omega), decide_eq_false h]
    decide

/-- A sequence of fetched, non-branching-depth ARM instructions before return. -/
inductive Chunk (e : Env) : State → List Event → State → Prop
  | nil (s : State) : Chunk e s [] s
  | step {s t : State} {i : Instr} {evs : List Event}
      (running : s.status = .Running) (fetched : e.prog.fetchMem s.mem s.pc = some i)
      (isRet : isReturn i = false) (isCall : isCall i = false)
      (rest : Chunk e (e.prog.evalInst i s) evs t) :
      Chunk e s (e.mkEvent i s :: evs) t

theorem Chunk.append {e : Env} {s t u : State} {x y : List Event}
    (h : Chunk e s x t) (k : Chunk e t y u) : Chunk e s (x ++ y) u := by
  induction h with
  | nil _ => exact k
  | step h0 hf hr hc _ ih => exact .step h0 hf hr hc (ih k)

theorem Chunk.close {e : Env} {s t u : State} {x y : List Event}
    (h : Chunk e s x t) (k : DWalk e.prog e.mkEvent 0 t u y) :
    DWalk e.prog e.mkEvent 0 s u (x ++ y) := by
  induction h with
  | nil _ => exact k
  | step h0 hf hr hc _ ih => exact dwalk_flat_step h0 hf hr hc (ih k)

theorem Chunk.one {e : Env} {s t : State} {i : Instr}
    (running : s.status = .Running) (fetched : e.prog.fetchMem s.mem s.pc = some i)
    (isRet : isReturn i = false) (isCall : isCall i = false)
    (eq : e.prog.evalInst i s = t) : Chunk e s [e.mkEvent i s] t := by
  cases eq
  exact .step running fetched isRet isCall (.nil _)

structure Cursor (e : Env) (p : Preset) (k : Nat) where
  state : State
  running : state.status = .Running
  loaded : e.prog.CodeLoaded state.mem
  pc : state.pc = e.base + addr (4 * k)

theorem Cursor.atInstr {e : Env} {p : Preset} {k : Nat} (h : Match e p)
    (s : Cursor e p k) {i : Instr} (hk : k < (words p).size)
    (hi : (instructions p)[k]! = i) : e.prog.fetchMem s.state.mem s.state.pc = some i := by
  rw [← hi]
  exact fetch h s.loaded (i := ⟨k, hk⟩) s.pc

def instructionEvent (e : Env) (idx : Nat) (sp : BitVec 64) (accesses : List DataAccess) : Event :=
  ⟨e.base + addr (4*idx), sp, accesses, none⟩

theorem eventOfCursor {e : Env} {p : Preset} {idx : Nat} (h : Match e p) (c : Cursor e p idx)
    {i : Instr} {sp : BitVec 64} {ac : List DataAccess} (hsp : c.state.sp = sp)
    (ha : dataAccesses i c.state = ac) (hcall : isCall i = false) :
    e.mkEvent i c.state = instructionEvent e idx sp ac := by
  rw [h.event]
  unfold event instructionEvent
  rw [c.pc,hsp,ha]
  cases i <;> simp_all [isCall]

def instructionsEvents (e : Env) (start n : Nat) (sp : BitVec 64) : List Event :=
  (List.range n).map fun j => instructionEvent e (start+j) sp []

theorem value_advance (s : State) (n : BitVec 5) :
    value s.advancePC n = value s n := rfl

theorem value_pc (s : State) (n : BitVec 5) (pc : BitVec 64) :
    value (s.setPC pc) n = value s n := rfl

theorem value_flags (s : State) (n : BitVec 5) (f : PState) :
    value (s.setPState f) n = value s n := rfl

theorem value_write_same (s : State) (n : BitVec 5) (h : n ≠ 31#5) (v : BitVec 64) :
    value (s.writeReg64 (g n) v) n = v := writeReg64_readReg64_same s n h v

theorem value_write_diff (s : State) (n k : BitVec 5) (h : k ≠ n) (v : BitVec 64) :
    value (s.writeReg64 (g n) v) k = value s k := writeReg64_readReg64_diff s n k v h

end Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size
