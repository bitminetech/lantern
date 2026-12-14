import LanternProofs.ARM64.lantern_node_eth1_check.Facts

namespace Lantern.Proofs.ARM64.lantern_node_eth1_check

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option linter.unusedSimpArgs false

abbrev slot (e : Env) (n : Nat) := addr (stackBase e + n)

theorem slotAdd (e : Env) (n k : Nat) : slot e n + addr k = slot e (n + k) := by
  simp only [addr, BitVec.ofNat_add, BitVec.add_assoc]

theorem slotLow (e : Env) (n : Nat) : low e + addr n = slot e n := by
  simp only [low, addr, BitVec.ofNat_add]

theorem readElsewhere (mem : Arm64.Memory) (dst src : Nat) (hDst : Fits dst 8)
    (hSrc : Fits src 8) (separate : dst + 8 ≤ src ∨ src + 8 ≤ dst) (v : BitVec 64) :
    (mem.write64 (addr dst) v).read64 (addr src) = mem.read64 (addr src) := by
  apply read64_eq_of_read8_eq
  intro j hj
  apply read8_write64_outside mem dst hDst v
  have hf := hSrc
  unfold Fits at hf
  rw [addr_add_nat _ _ (by omega)]
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

def pairMemory (e : Env) (mem : Arm64.Memory) (reg n : Nat) : Arm64.Memory :=
  (mem.write64 (slot e n) (value e.state reg)).write64 (slot e (n+8)) (value e.state (reg+1))

inductive Saved (e : Env) : Nat → Nat → Prop
  | first : Saved e 0 29
  | link : Saved e 8 30
  | pair (n : Nat) (h : n < 10) : Saved e (16 + 8*n) (19+n)

theorem savedBound {e : Env} {n k : Nat} (h : Saved e n k) : n + 8 ≤ 96 := by
  cases h <;> omega

theorem savedAligned {e : Env} {n k : Nat} (h : Saved e n k) : n % 8 = 0 := by
  cases h <;> omega

structure StackMem (e : Env) (mem : Arm64.Memory) (extent : Nat) : Prop where
  permissions : MemRel e mem
  outside : ∀ q, ¬stack e q → mem.read8 q = e.state.mem.read8 q
  saved : ∀ n k, Saved e n k → n + 8 ≤ extent → mem.read64 (slot e n) = value e.state k

theorem StackMem.start {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    StackMem e e.state.mem 0 := ⟨MemRel.entry ha, fun _ _ => rfl, fun _ _ _ h => (by omega : False).elim⟩

theorem StackMem.writePair {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {mem : Arm64.Memory} {n reg : Nat} (h : StackMem e mem n)
    (hn : n + 16 ≤ 96) (al : n % 8 = 0) (s₀ : Saved e n reg) (s₁ : Saved e (n+8) (reg+1)) :
    StackMem e (pairMemory e mem reg n) (n+16) := by
  have m0 := h.permissions.stackWrite ha (off := n) (by omega) (value e.state reg)
  have m1 := m0.stackWrite ha (off := n+8) (by omega) (value e.state (reg+1))
  refine ⟨m1, ?_, ?_⟩
  · intro q out
    unfold pairMemory
    rw [read8_write64_outside _ _ (frameFits e (by omega : n+8+8 ≤ 96)) _ _ (fun hh => out
        (stackByte ha (by omega : n+8+8 ≤ 96) hh)),
      read8_write64_outside _ _ (frameFits e (by omega : n+8 ≤ 96)) _ _ (fun hh => out
        (stackByte ha (by omega : n+8 ≤ 96) hh)), h.outside _ out]
  · intro off k s new
    have aln := savedAligned s
    have ub := savedBound s
    have uniq {i j i' l : Nat} (x : Saved e i j) (y : Saved e i' l) (same : i = i') : j = l := by
      cases x <;> cases y <;> omega
    rcases (show off + 8 ≤ n ∨ off = n ∨ off = n+8 by omega) with old | eq | eq
    · unfold pairMemory
      rw [readElsewhere _ _ _ (frameFits e (by omega : n+8+8 ≤ 96)) (frameFits e ub)
          (Or.inr (by omega)),
        readElsewhere _ _ _ (frameFits e (by omega : n+8 ≤ 96)) (frameFits e ub)
          (Or.inr (by omega)), h.saved _ _ s old]
    · subst off
      have eq := uniq s s₀ rfl
      subst k
      unfold pairMemory
      rw [readElsewhere _ _ _ (frameFits e (by omega : n+8+8 ≤ 96)) (frameFits e ub)
          (Or.inr (by omega))]
      apply read64_write64
      have hf := frameFits e ub
      have lim : stackBase e + n < 2^64 := by unfold Fits at hf; omega
      simpa only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lim] using hf
    · subst off
      have eq := uniq s s₁ rfl
      subst k
      unfold pairMemory
      apply read64_write64
      have hf := frameFits e ub
      have lim : stackBase e + (n+8) < 2^64 := by unfold Fits at hf; omega
      simpa only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lim] using hf

def frameEvent (e : Env) (i : Nat) (ds : List DataAccess) : Event :=
  ⟨e.base + addr (4*i), low e, ds, none⟩

def pairAccess (e : Env) (wr : Bool) (n : Nat) : List DataAccess :=
  [⟨wr, slot e n, 8⟩, ⟨wr, slot e (n+8), 8⟩]

structure FrameCursor (e : Env) (s : State) (i n : Nat) : Prop where
  pc : s.pc = e.base + addr (4*i)
  live : s.status = .Running
  sp : s.sp = low e
  fp : floatingState s = floatingState e.state
  regs : ∀ k, k < 32 → k ≠ 29 → value s k = value e.state k
  memory : StackMem e s.mem n

theorem armSpAligned (s : State) (hs : s.sp.toNat % 16 = 0) :
    s.spAligned = true := by
  unfold State.spAligned
  apply decide_eq_true
  apply BitVec.eq_of_toNat_eq
  change (s.sp &&& (15#64)).toNat = 0
  rw [BitVec.toNat_and]
  change s.sp.toNat &&& 15 = 0
  rw [Nat.and_two_pow_sub_one_eq_mod _ 4]
  exact hs

theorem lowAligned {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    (low e).toNat % 16 = 0 := by
  have hsp := ha.2.spAligned
  have room := ha.2.stackRoom
  have limit := e.state.sp.isLt
  have bf : e.state.sp.toNat - 96 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) limit
  unfold low addr stackBase
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bf]
  omega

theorem savedInstruction (p : Preset) (f : Fork) {i : Nat} (hi : i < 7) :
    i < (words p f).size ∧ (instructions p f)[i]! = saves[i]! := by
  revert i
  cases p <;> cases f <;> decide +revert

theorem pushFirst {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    ∃ t, FrameCursor e t 1 16 ∧ Prefix e e.state t [frameEvent e 0 (pairAccess e true 0)] := by
  let s := e.state
  let mem := pairMemory e s.mem 29 0
  let t := ((s.setMem mem).writeReg64 .sp (low e)).advancePC
  have memory : StackMem e mem 16 :=
    (StackMem.start ha).writePair ha (by decide) (by decide) .first .link
  have ea : s.sp + (0xffffffffffffffa0#64) = low e := by simpa [BitVec.sub_eq_add_neg] using (lowEq ha).symm
  have first : s.mem.canWrite (s.sp + (0xffffffffffffffa0#64)) 8 = true := by
    rw [ea]
    simpa only [Nat.add_zero, low] using (MemRel.entry ha).stackCanWrite ha 0 (by decide)
  have second : s.mem.canWrite (s.sp + (0xffffffffffffffa0#64) + 8) 8 = true := by
    rw [ea, ← show addr 8 = (8 : BitVec 64) by rfl, slotLow]
    exact (MemRel.entry ha).stackCanWrite ha 8 (by decide)
  have step : e.prog.evalInst saveFirst s = t := by
    unfold Program.evalInst
    rw [show saveFirst = .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (0xffffffffffffffa0#64)) from rfl]
    rw [step_stp_sp_pre (svc := evalSvc e.prog.svc) (29#5) (30#5) (0xffffffffffffffa0#64) s (armSpAligned s ha.2.spAligned) first second, ea]
    change (((s.setMem ((s.mem.write64 (low e) (value s 29)).write64
      (low e + addr 8) (value s 30))).writeReg64 .sp (low e)).advancePC) = _
    rw [slotLow]
    rfl
  have pc : t.pc = e.base + addr (4*1) := pcNext (pcEntry ha)
  have h := savedInstruction a.preset a.fork (i := 0) (by decide)
  refine ⟨t, ⟨pc, ha.2.running, rfl, rfl, fun _ _ _ => rfl, memory⟩, ?_⟩
  refine stepAt ha.1 ha.2.running ha.2.loaded (pcEntry ha) h.1 (show _ = saveFirst from h.2) rfl rfl ?_ step
  change Event.mk s.pc (s.sp + (0xffffffffffffffa0#64)) [⟨true, s.sp + (0xffffffffffffffa0#64), 8⟩, ⟨true, s.sp + (0xffffffffffffffa0#64) + 8, 8⟩] none = _
  rw [pcEntry ha, ea, ← show addr 8 = (8 : BitVec 64) by rfl, slotLow]
  rfl

theorem setFramePointer {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {s : State} (h : FrameCursor e s 1 16) :
    ∃ t, FrameCursor e t 2 16 ∧ Prefix e s t [frameEvent e 1 []] := by
  let t := put s 29 s.sp
  have step : e.prog.evalInst setFp s = t := step_add_imm_zero _ _ _
  have code := savedInstruction a.preset a.fork (i := 1) (by decide)
  refine ⟨t, ⟨pcNext h.pc, h.live, h.sp, h.fp, ?_, h.memory⟩, ?_⟩
  · intro k hk ne
    exact (putOther _ _ _ _ (by decide) hk ne).trans (h.regs k hk ne)
  · refine stepAt ha.1 h.live h.memory.permissions.loaded h.pc code.1 (show _ = setFp from code.2) rfl rfl ?_ step
    simp [event, frameEvent, dataAccesses, h.pc, h.sp]

def saveEvents (e : Env) : List Event :=
  [frameEvent e 0 (pairAccess e true 0), frameEvent e 1 []] ++
    (List.range 5).map fun i => frameEvent e (i+2) (pairAccess e true (16*(i+1)))

theorem pushPair {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {s : State} {i : Nat} (hi : i < 5) (h : FrameCursor e s (i+2) (16*(i+1))) :
    ∃ t, FrameCursor e t (i+3) (16*(i+2)) ∧
      Prefix e s t [frameEvent e (i+2) (pairAccess e true (16*(i+1)))] := by
  let n := 16*(i+1)
  let k := 19+2*i
  have hn : n + 16 ≤ 96 := by dsimp [n]; omega
  have hk : k < 29 := by dsimp [k]; omega
  let mem := pairMemory e s.mem k n
  let t := putMem s mem
  have wrote := h.memory.writePair ha (reg := k) hn (by omega)
    (show Saved e n k from by
      have eq : n = 16+8*(2*i) := by dsimp [n]; omega
      rw [eq]; exact .pair (2*i) (by omega))
    (show Saved e (n+8) (k+1) from by
      have eq : n+8 = 16+8*(2*i+1) := by dsimp [n]; omega
      rw [eq, show k+1 = 19+(2*i+1) by dsimp [k]; omega]
      exact .pair (2*i+1) (by omega))
  have memRel : StackMem e t.mem (16*(i+2)) := by
    change StackMem e mem _
    rwa [show 16*(i+2) = n+16 by dsimp [n]; omega]
  have loc : s.sp + addr n = slot e n := h.sp ▸ slotLow e n
  have nextLoc : s.sp + addr n + 8 = slot e (n+8) := by
    rw [loc]
    exact slotAdd e n 8
  have al := armSpAligned s (h.sp.symm ▸ lowAligned ha)
  have can0 : s.mem.canWrite (s.sp + addr n) 8 = true := by
    rw [loc]
    exact h.memory.permissions.stackCanWrite ha n (by omega)
  have can1 : s.mem.canWrite (s.sp + addr n + 8) 8 = true := by
    rw [nextLoc]
    exact h.memory.permissions.stackCanWrite ha (n+8) (by omega)
  have step : e.prog.evalInst (savePair k n) s = t := by
    change Arm64.execInstWithSvc (evalSvc e.prog.svc)
      (.stp .W64 (.gpr (BitVec.ofNat 5 k)) (.gpr (BitVec.ofNat 5 (k+1))) (.Offset .sp (addr n))) s = _
    rw [step_stp_sp_off _ _ _ _ al can0 can1, loc, show slot e n + 8#64 = slot e (n+8) from slotAdd e n 8]
    change putMem s ((s.mem.write64 (slot e n) (value s k)).write64 (slot e (n+8)) (value s (k+1))) = _
    rw [h.regs k (by omega) (by omega), h.regs (k+1) (by omega) (by dsimp [k] at *; omega)]
    rfl
  have decoded (j : Fin 5) : saves[j.val+2]! = savePair (19+2*j.val) (16*(j.val+1)) := by decide +revert
  have code := savedInstruction a.preset a.fork (i := i+2) (by omega)
  refine ⟨t, ⟨pcNext h.pc, h.live, h.sp, h.fp, h.regs, memRel⟩, ?_⟩
  refine stepAt ha.1 h.live h.memory.permissions.loaded h.pc code.1 (code.2.trans (decoded ⟨i, hi⟩))
    rfl rfl ?_ step
  change Event.mk s.pc s.sp [⟨true, s.sp + addr n, 8⟩, ⟨true, s.sp + addr n + 8, 8⟩] none = _
  rw [loc, show slot e n + 8 = slot e (n+8) from slotAdd e n 8, h.sp, h.pc]
  rfl

theorem enter {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    ∃ t, FrameCursor e t 7 96 ∧ Prefix e e.state t (saveEvents e) := by
  obtain ⟨_, h₁, w₁⟩ := pushFirst ha
  obtain ⟨_, h₂, w₂⟩ := setFramePointer ha h₁
  obtain ⟨_, h₃, w₃⟩ := pushPair ha (i := 0) (by decide) h₂
  obtain ⟨_, h₄, w₄⟩ := pushPair ha (i := 1) (by decide) h₃
  obtain ⟨_, h₅, w₅⟩ := pushPair ha (i := 2) (by decide) h₄
  obtain ⟨_, h₆, w₆⟩ := pushPair ha (i := 3) (by decide) h₅
  obtain ⟨t, h₇, w₇⟩ := pushPair ha (i := 4) (by decide) h₆
  refine ⟨t, h₇, ?_⟩
  change Prefix e e.state t ([frameEvent e 0 (pairAccess e true 0), frameEvent e 1 [], frameEvent e 2 (pairAccess e true 16), frameEvent e 3 (pairAccess e true 32), frameEvent e 4 (pairAccess e true 48), frameEvent e 5 (pairAccess e true 64), frameEvent e 6 (pairAccess e true 80)])
  exact Prefix.append (Prefix.append (Prefix.append (Prefix.append (Prefix.append (Prefix.append w₁ w₂) w₃) w₄) w₅) w₆) w₇

end Lantern.Proofs.ARM64.lantern_node_eth1_check
