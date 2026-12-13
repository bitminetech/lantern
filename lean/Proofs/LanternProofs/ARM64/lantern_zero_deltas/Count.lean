import LanternProofs.ARM64.lantern_zero_deltas.Prefix

namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

/-- A straight-line fragment retains the same call-depth boundary for its continuation. -/
def Prefix (e : Env) (start finish : State) (events : List Event) : Prop :=
  ∀ d final suffix, DWalk e.prog e.mkEvent d finish final suffix →
    DWalk e.prog e.mkEvent d start final (events ++ suffix)

theorem Prefix.nil (e : Env) (s : State) : Prefix e s s [] :=
  fun _ _ _ h => h

theorem Prefix.push {e : Env} {s t u : State} {events : List Event} {i : Instr}
    (p : Prefix e s t events) (hlive : t.status = .Running)
    (hfetch : e.prog.fetchMem t.mem t.pc = some i)
    (hstep : e.prog.evalInst i t = u) (hret : isReturn i = false) (hcall : isCall i = false) :
    Prefix e s u (events ++ [e.mkEvent i t]) := by
  intro d f xs h
  rw [List.append_assoc]
  apply p
  rw [← hstep] at h
  apply DWalk.step hlive hfetch (by simp [hret])
  rw [depthAfter_flat _ hret hcall]
  exact h

theorem permitReadAfterWrite (m : Arm64.Memory) (p a v : BitVec 64)
    (h : m.canRead p 1 = true) : (m.write64 a v).canRead p 1 = true := by
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Bool.and_true, Bool.and_eq_true, Bool.not_eq_true] at h ⊢
  have hz : m.isLazyFree p = false := by
    cases hh : m.isLazyFree p
    · rfl
    · simp [hh] at h
  exact ⟨by rw [perm_write64]; exact h.1, by rw [isLazyFree_write64_false _ _ _ _ hz]; rfl⟩

theorem frameSafe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a)
    {p : BitVec 64} (hp : ¬stack e p) : (frameMem e).read8 p = e.state.mem.read8 p := by
  have hs := frameNat e m a ha
  have hl := e.state.sp.isLt
  have hr := ha.stackRoom
  have h8 : (frame e + 8#64).toNat = e.state.sp.toNat - 32 + 8 := by
    rw [BitVec.toNat_add, hs]
    apply Nat.mod_eq_of_lt
    change e.state.sp.toNat - 32 + 8 < 2 ^ 64
    omega
  have h0a : Fits (frame e).toNat 8 := by unfold Fits; rw [hs]; omega
  have h8a : Fits (frame e + 8#64).toNat 8 := by unfold Fits; rw [h8]; omega
  have hp0 : ¬Within (frame e).toNat 8 p := by
    unfold Within stack at *
    rw [ha.stackBytes] at hp
    rw [hs]
    omega
  have hp8 : ¬Within (frame e + 8#64).toNat 8 p := by
    unfold Within stack at *
    rw [ha.stackBytes] at hp
    rw [h8]
    omega
  have a0 : addr (frame e).toNat = frame e := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have a8 : addr (frame e + 8#64).toNat = frame e + 8#64 := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hz := read8_write64_outside e.state.mem _ h0a (reg e.state 29) p hp0
  have hq := read8_write64_outside (e.state.mem.write64 (frame e) (reg e.state 29)) _ h8a
    (reg e.state 30) p hp8
  rw [a0] at hz
  rw [a8] at hq
  exact hq.trans hz

theorem frameReadWord (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a)
    {ptr : Nat} (hf : Fits ptr 8) (hr : ∀ p, Within ptr 8 p → readable m a p) :
    (frameMem e).canRead (addr ptr) 8 = true ∧
      (frameMem e).read64 (addr ptr) = addr (u64At m ptr) := by
  constructor
  · apply canRead8_of_canRead1
    intro i hi
    exact permitReadAfterWrite _ _ _ _
      (permitReadAfterWrite _ _ _ _ (ha.readPerm _
        (hr _ (addr_within_sub hf (off := 0) (by omega) hi))))
  · have out (j : Nat) (hj : j < 8) :
        (frameMem e).read8 (addr (ptr + j)) = m (addr (ptr + j)) := by
      have hw : Within ptr 8 (addr (ptr + j)) := by
        have hs := addr_within_sub hf (off := 0) (by omega) hj
        simpa [addr, BitVec.ofNat_add] using hs
      refine (frameSafe e m a ha (fun hs => (ha.stackApart _ hs).2.1 (hr _ hw))).trans (ha.memory _)
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ (frameMem e).read8 (fun _ => rfl) ptr]
    have heq : u64At (frameMem e).read8 ptr = u64At m ptr := by
      apply AllZero.readLE_agree
      exact out
    rw [heq]
    have hn : u64At m ptr < 2 ^ 64 := Zero.count_lt m ⟨ptr, 0⟩
    exact (Nat.mod_eq_of_lt hn).symm

theorem loadWordStep (p : Program) (s : State) (x y : Nat)
    (hc : s.mem.canRead (reg s x) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false (r y) (.Offset (r x) 0)) s =
      (put s y (s.mem.read64 (reg s x))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 x))) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Arm64.Memory.readSized, State.writeReg, hc, r, reg, put, argReg]

theorem compareStep (p : Program) (s : State) (x y : Nat) :
    p.evalInst (.addSubShift .W64 .SUBS .xzr (r x) (r y) .LSL 0) s =
      (s.setPState (AddWithCarry64 (reg s x) (~~~(reg s y)) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, State.readReg, evalAddSub,
    State.writeReg, State.writeReg64, reg, r, argReg]

theorem branchCC (p : Program) (s : State) (disp : BitVec 64) :
    p.evalInst (.bCond .CC disp) s = s.setPC (if s.pstate.c then s.pc + 4 else s.pc + disp) := by
  cases hc : s.pstate.c <;> simp [Program.evalInst, execInstWithSvc, State.advancePC, State.setPC,
    ConditionHolds, hc]

end Lantern.Proofs.ARM64.lantern_zero_deltas
