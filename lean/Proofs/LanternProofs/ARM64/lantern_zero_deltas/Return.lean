import LanternProofs.ARM64.lantern_zero_deltas.Leaf

namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev afterRestore (e : Env) (s : State) :=
  (put (put (s.writeReg64 .sp e.state.sp) 29 (reg e.state 29)) 30 (reg e.state 30)).advancePC

abbrev returnedState (e : Env) (s : State) := (afterRestore e s).setPC (ret e)

def returnEvents (e : Env) (c : BitVec 64) (s : State) : List Event :=
  [e.mkEvent (inst e c 21) s, e.mkEvent (inst e c 22) (afterRestore e s)]

theorem restoreStep (p : Program) (s : State)
    (hsp : s.spAligned = true)
    (h₀ : s.mem.canRead s.sp 8 = true)
    (h₈ : s.mem.canRead (s.sp + 8#64) 8 = true) :
    p.evalInst (.ldp .W64 false (r 29) (r 30) (.PostIndex .sp 32)) s =
      (put (put (s.writeReg64 .sp (s.sp + 32#64)) 29 (s.mem.read64 s.sp)) 30
        (s.mem.read64 (s.sp + 8#64))).advancePC := by
  have hc : checkAddrSPAligned s (.PostIndex .sp 32) = true := by
    simpa [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg] using hsp
  have hv : evalAddrMode s (.PostIndex .sp 32) = (s.sp, some (.sp, s.sp + 32#64)) := rfl
  simp only [Program.evalInst, execInstWithSvc, execLdp, hc, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, hv, MemWidth.bytes, h₀, h₈, Bool.and_self, Arm64.Memory.readSized, State.writeReg,
    r, argReg, put]

theorem read64Equality (m₁ m₂ : Arm64.Memory) (a : BitVec 64)
    (h : ∀ j < 8, m₁.read8 (a + addr j) = m₂.read8 (a + addr j)) :
    m₁.read64 a = m₂.read64 a := by
  simp only [Arm64.Memory.read64]
  rw [show (0#64) = addr 0 from rfl, show (1#64) = addr 1 from rfl, show (2#64) = addr 2 from rfl,
    show (3#64) = addr 3 from rfl, show (4#64) = addr 4 from rfl, show (5#64) = addr 5 from rfl,
    show (6#64) = addr 6 from rfl, show (7#64) = addr 7 from rfl,
    h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem wordAfterWrite (mem : Arm64.Memory) (p : BitVec 64) (hp : Fits p.toNat 8) (v : BitVec 64) :
    (mem.write64 p v).read64 p = v := by
  have he : addr p.toNat = p := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hr := readLE_write64 mem p.toNat v hp
  rw [he, ← read64_toNat_eq_u64At _ _ (fun _ => rfl) p.toNat, he] at hr
  exact BitVec.eq_of_toNat_eq hr

theorem frameWords (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a) :
    (frameMem e).read64 (frame e) = reg e.state 29 ∧
      (frameMem e).read64 (frame e + 8#64) = reg e.state 30 := by
  have hr := ha.stackRoom
  have hs := e.state.sp.isLt
  have hf : Fits (frame e).toNat 8 := by unfold Fits; rw [frameNat e m a ha]; omega
  have h8 : (frame e + 8#64).toNat = e.state.sp.toNat - 32 + 8 := by
    rw [BitVec.toNat_add, frameNat e m a ha, show (8#64).toNat = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have hf8 : Fits (frame e + 8#64).toNat 8 := by unfold Fits; rw [h8]; omega
  refine ⟨?_, wordAfterWrite _ _ hf8 _⟩
  have h : (frameMem e).read64 (frame e) =
      (e.state.mem.write64 (frame e) (reg e.state 29)).read64 (frame e) := by
    apply read64Equality
    intro j hj
    have e8 : addr (frame e + 8#64).toNat = frame e + 8#64 := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hp : ¬Within (frame e + 8#64).toNat 8 (frame e + addr j) := by
      unfold Within
      rw [h8, BitVec.toNat_add, frameNat e m a ha]
      rw [show (addr j).toNat = j from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hq := read8_write64_outside (e.state.mem.write64 (frame e) (reg e.state 29))
      _ hf8 (reg e.state 30) _ hp
    rwa [e8] at hq
  exact h.trans (wordAfterWrite _ _ hf _)

theorem frameCanRead (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a)
    (after : Arm64.Memory) (hread : ∀ p, e.state.mem.canRead p 1 = true → after.canRead p 1 = true)
    (off : Nat) (ho : off + 8 ≤ 32) :
    after.canRead (frame e + addr off) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  apply hread
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (ha.stackPerm _ (frameByte e m a ha (off + j) (by omega))).1

theorem returnSuffix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : Admitted e m a) {c : BitVec 64} (hm : Match e c) (s : State)
    (hs : s.status = .Running) (hp : s.pc = pc e 21)
    (hsp : s.sp = frame e) (hl : e.prog.CodeLoaded s.mem)
    (hread : ∀ p, e.state.mem.canRead p 1 = true → s.mem.canRead p 1 = true)
    (hkeep : ∀ p, Within (frame e).toNat 16 p → s.mem.read8 p = (frameMem e).read8 p) :
    DWalk e.prog e.mkEvent 0 s (returnedState e s) (returnEvents e c s) := by
  have hAlign : s.spAligned = true := by
    unfold State.spAligned
    rw [hsp]
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    change ((frame e).toNat &&& 15) = 0
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact frameAligned e m a ha
  have h0 : s.mem.canRead s.sp 8 = true := by
    rw [hsp, ← BitVec.add_zero (frame e)]
    exact frameCanRead e m a ha _ hread 0 (by decide)
  have h8 : s.mem.canRead (s.sp + 8#64) 8 = true := by
    rw [hsp]
    exact frameCanRead e m a ha _ hread 8 (by decide)
  have hw (off : Nat) (ho : off + 8 ≤ 16) :
      s.mem.read64 (frame e + addr off) = (frameMem e).read64 (frame e + addr off) := by
    apply read64Equality
    intro j hj
    apply hkeep
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h := (frame e).isLt
    have hs := e.state.sp.isLt
    have hr := ha.stackRoom
    unfold Within
    rw [BitVec.toNat_add, frameNat e m a ha,
      show (addr (off + j)).toNat = off + j from Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have h0w : s.mem.read64 (frame e) = reg e.state 29 := by
    have h := hw 0 (by decide)
    rw [show addr 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h.trans (frameWords e m a ha).1
  have h8w : s.mem.read64 (frame e + 8#64) = reg e.state 30 :=
    (hw 8 (by decide)).trans (frameWords e m a ha).2
  have heval : e.prog.evalInst (inst e c 21) s = afterRestore e s := by
    change e.prog.evalInst (.ldp .W64 false (r 29) (r 30) (.PostIndex .sp 32)) s = _
    rw [restoreStep _ _ hAlign h0 h8, hsp, h0w, h8w, BitVec.sub_add_cancel]
  have hp22 : (afterRestore e s).pc = pc e 22 := pcAdvance e hp
  have hlink : reg (afterRestore e s) 30 = ret e := writeReg64_readReg64_same _ 30 (by decide) _
  have hret : e.prog.evalInst (inst e c 22) (afterRestore e s) = returnedState e s := by
    change e.prog.evalInst (.ret (r 30)) (afterRestore e s) = returnedState e s
    change (afterRestore e s).setPC (reg (afterRestore e s) 30) = _
    rw [hlink]
  have hres : DWalk e.prog e.mkEvent 0 (afterRestore e s) (returnedState e s) [e.mkEvent (inst e c 22) (afterRestore e s)] := by
    have hAlive : (e.prog.evalInst (inst e c 22) (afterRestore e s)).status = .Running := by
      rw [hret]
      exact hs
    have hLoaded : e.prog.CodeLoaded (afterRestore e s).mem := hl
    have hFetch := fetch e hm (s := afterRestore e s) hLoaded ⟨22, by decide⟩ hp22
    have hRunning : (afterRestore e s).status = .Running := hs
    have hIsRet : isReturn (inst e c 22) = true := rfl
    have h := DWalk.last (mkEv := e.mkEvent) hRunning hFetch hIsRet hAlive
    rwa [hret] at h
  have ht : DWalk e.prog e.mkEvent 0 (e.prog.evalInst (inst e c 21) s) (returnedState e s)
      [e.mkEvent (inst e c 22) (afterRestore e s)] := by rwa [heval]
  exact DWalk.step hs (fetch e hm hl ⟨21, by decide⟩ hp) (fun h => Bool.noConfusion h.1) ht

end Lantern.Proofs.ARM64.lantern_zero_deltas
