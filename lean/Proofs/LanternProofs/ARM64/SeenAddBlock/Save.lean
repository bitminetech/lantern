import LanternProofs.ARM64.SeenAddBlock.Frame

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

theorem readLE_eq_of_within (m1 m2 : Lantern.Reference.Memory) (a k : Nat)
    (h : ∀ j < k, m1 (BitVec.ofNat 64 (a + j)) = m2 (BitVec.ofNat 64 (a + j))) :
    readLE m1 a k = readLE m2 a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    unfold readLE byteAt
    have h0 : m1 (BitVec.ofNat 64 a) = m2 (BitVec.ofNat 64 a) := by simpa using h 0 (by omega)
    rw [h0]; congr 1
    rw [ih (a + 1) (fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show a + 1 + j = a + (j + 1) from by omega])]

structure FrameMemory (e : Env) (m : Lantern.Reference.Memory) (mem : Arm64.Memory) : Prop where
  preserved : ∀ p, ¬stack e p → mem.read8 p = m p
  readPerm : ∀ p, e.state.mem.canRead p 1 = true → mem.canRead p 1 = true
  writePerm : ∀ p, e.state.mem.canWrite p 1 = true → mem.canWrite p 1 = true
  loaded : e.prog.CodeLoaded mem
  perm : ∀ p, mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → mem.isLazyFree p = false

theorem entryMemory {e m a} (ha : Admit e m a) : FrameMemory e m e.state.mem :=
  ⟨fun p _ => ha.entry.memory p, fun _ h => h, fun _ h => h, ha.entry.loaded,fun _ => rfl,fun _ h => h⟩

theorem FrameMemory.store {e m a m₀} {s : State} (ha : Admit e m a) (hm : FrameMemory e m₀ s.mem)
    {k : Nat} (hk : k + 8 ≤ 112) (value : Lantern.Reference.Address) :
    FrameMemory e m₀ (s.mem.write64 (addr (frameBase e a + k)) value) := by
  refine ⟨?_, fun p h => readPerm64 _ _ _ _ (hm.readPerm p h), ?_, storeKeepsCode ha hm.loaded hk value,
    fun q => (perm_write64 ..).trans (hm.perm q),
    fun q h => isLazyFree_write64_false _ _ _ _ (hm.lazy q h)⟩
  · intro p hp
    rw [read8_write64_outside _ _ (slotFits ha hk) _ p (fun hw => hp (slotInside ha hk p hw))]
    exact hm.preserved _ hp
  · intro p h
    rw [writePerm64]
    exact hm.writePerm p h

theorem slotCanWrite {e m a mem₀} {mem : Arm64.Memory} (ha : Admit e m a) (hm : FrameMemory e mem₀ mem)
    {k : Nat} (hk : k + 8 ≤ 112) : mem.canWrite (addr (frameBase e a + k)) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  exact hm.writePerm _ (ha.entry.stackPerm _ (slotByte e ha hk hj)).2

theorem slotCanRead {e m a mem₀} {mem : Arm64.Memory} (ha : Admit e m a) (hm : FrameMemory e mem₀ mem)
    {k : Nat} (hk : k + 8 ≤ 112) : mem.canRead (addr (frameBase e a + k)) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  exact hm.readPerm _ (ha.entry.stackPerm _ (slotByte e ha hk hj)).1

theorem frameSpAligned {e m a} {s : State} (ha : Admit e m a) (hs : s.sp = addr (frameBase e a)) :
    s.spAligned = true := by
  apply stateSpAligned
  have hfit := slotFits ha (by decide : 0 + 8 ≤ 112)
  unfold Fits at hfit
  have hn : (addr (frameBase e a)).toNat = frameBase e a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hs, hn]
  exact frameAlign ha

theorem frameAddress (e : Env) (a : Args) (k : Nat) :
    addr (frameBase e a) + addr k = addr (frameBase e a + k) :=
  (BitVec.ofNat_add _ _).symm

theorem nextWord (e : Env) (a : Args) (k : Nat) :
    addr (frameBase e a + k) + 8#64 = addr (frameBase e a + (k + 8)) := by
  have h : addr (frameBase e a + k) + addr 8 = addr (frameBase e a + k + 8) :=
    (BitVec.ofNat_add _ _).symm
  rw [Nat.add_assoc] at h
  exact h


def reserveEvent (e : Env) (a : Args) : Event :=
  ⟨wrapperPC e 0, e.state.sp,
    [⟨true, addr (frameBase e a), 8⟩, ⟨true, addr (frameBase e a+8), 8⟩], none⟩

def saveTrace (e : Env) (a : Args) := [reserveEvent e a,row e a 4]



theorem evalReserve (prog : Program) (s : State) (hal : s.spAligned = true)
    (hw : s.mem.canWrite (s.sp + (-112#64)) 8 = true)
    (hw' : s.mem.canWrite (s.sp + (-112#64) + 8#64) 8 = true) :
    prog.evalInst i0 s =
      ((s.setMem ((s.mem.write64 (s.sp + (-112#64)) (s.readReg64 (.gpr 29#5))).write64
        (s.sp + (-112#64) + 8#64) (s.readReg64 (.gpr 30#5)))).writeReg64 .sp (s.sp + (-112#64))).advancePC := by
  dsimp only [i0, Arm64.Program.evalInst, execInstWithSvc, execStp]
  rw [show checkAddrSPAligned s (.PreIndex .sp (-112#64)) = true from hal]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hw, hw', Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl


theorem initialFrameAddress {e m a} (ha : Admit e m a) :
    e.state.sp + (-112#64) = addr (frameBase e a) := by
  have addrEq : addr (frameBase e a) + 112#64 = e.state.sp := by
    rw [show (112#64 : BitVec 64) = addr (own a) from rfl,frameAddress,(room ha).1,addr,BitVec.ofNat_toNat]
    rfl
  rw [← addrEq,BitVec.add_assoc,show 112#64 + -112#64 = 0#64 by decide,BitVec.add_zero]


theorem openFrame {e m a} (ha : Admit e m a) :
    ∃ s ev, Prefix e e.state s ev ∧ ev.length = 1 ∧ s.pc = wrapperPC e 4 ∧
      s.sp = addr (frameBase e a) ∧ s.status = .Running ∧ FrameMemory e m s.mem ∧
      s.mem = (e.state.mem.write64 (addr (frameBase e a)) (e.state.readReg64 (.gpr 29#5))).write64
        (addr (frameBase e a + 8)) (e.state.readReg64 (.gpr 30#5)) ∧
      (∀ j : BitVec 5, s.readReg64 (.gpr j) = e.state.readReg64 (.gpr j)) ∧
      floatingState s = floatingState e.state ∧ ev = [reserveEvent e a] := by
  let e₁ := e.state.setMem (e.state.mem.write64 (addr (frameBase e a)) (e.state.readReg64 (.gpr 29#5)))
  let smem := e₁.mem.write64 (addr (frameBase e a + 8)) (e.state.readReg64 (.gpr 30#5))
  let s := ((e.state.setMem smem).writeReg64 .sp (addr (frameBase e a))).advancePC
  have h₁ : FrameMemory e m e₁.mem := (entryMemory ha).store ha (k := 0) (by decide) _
  have hs : e.state.sp + (-112#64) = addr (frameBase e a) := initialFrameAddress ha
  have hs' : e.state.sp + (-112#64) + 8#64 = addr (frameBase e a + 8) := by
    rw [hs]
    exact (BitVec.ofNat_add _ _).symm
  have hw₀ : e.state.mem.canWrite (addr (frameBase e a)) 8 = true := slotCanWrite ha (entryMemory ha) (k := 0) (by decide)
  have hw₁ := slotCanWrite ha (entryMemory ha) (k := 8) (by decide)
  have hstep : e.prog.evalInst i0 e.state = s := by
    rw [evalReserve _ _ (stateSpAligned ha.entry.spAligned) (hs ▸ hw₀) (hs' ▸ hw₁), hs', hs]
    rfl
  have hpc : e.state.pc = wrapperPC e 0 := by
    rw [ha.entry.pc, ha.matching.offset]
    rfl
  refine ⟨s, [e.mkEvent i0 e.state], flatOne ha.matching ha.entry.loaded ha.entry.running hpc
    (by decide) (by decide) (dec0) rfl rfl hstep,
    rfl, ?_, rfl, ha.entry.running, h₁.store ha (k := 8) (by decide) _, rfl, fun _ => rfl, rfl, ?_⟩
  · change e.state.pc + 4#64 = _
    rw [hpc, advancePc]
  · rw [ha.matching.mkEvent]
    change ([⟨e.state.pc, e.state.sp, [⟨true, e.state.sp + (-112#64), 8⟩,
      ⟨true, e.state.sp + (-112#64) + 8#64, 8⟩], none⟩] : List Event) = _
    rw [hpc, hs', hs]
    rfl
theorem readWordAgree (m n : Arm64.Memory) (base : Nat)
    (h : ∀ j, j < 8 → m.read8 (addr (base+j)) = n.read8 (addr (base+j))) :
    m.read64 (addr base) = n.read64 (addr base) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ (fun _ => rfl), read64_toNat_eq_u64At _ _ (fun _ => rfl)]
  exact readLE_eq_of_within _ _ _ _ h

theorem readStored (m : Arm64.Memory) (base : Nat) (v : Lantern.Reference.Address) (h : Fits base 8) :
    (m.write64 (addr base) v).read64 (addr base) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ (fun _ => rfl)]
  exact readLE_write64 _ _ _ h

theorem readBeforeWrite (m : Arm64.Memory) {base slot : Nat} (v : Lantern.Reference.Address)
    (hf : Fits slot 8) (hb : Fits base 8) (hd : Apart base 8 slot 8) :
    (m.write64 (addr slot) v).read64 (addr base) = m.read64 (addr base) := by
  apply readWordAgree
  intro j hj
  apply read8_write64_outside _ _ hf
  intro h
  have hb' := within_addr hb hj
  unfold Within at h hb'
  rcases hd with h | h <;> omega

def savedReg (k : Nat) : Reg := .gpr (BitVec.ofNat 5 (if k < 2 then 29 + k else 17 + k))

def SavedWords (e : Env) (a : Args) (s : State) (n : Nat) : Prop :=
  ∀ k, k < n → s.mem.read64 (addr (frameBase e a + 8*k)) = e.state.readReg64 (savedReg k)

def putFrameReg : Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0 false

theorem setFrameReg {e m a} (ha : Admit e m a) :
    ∃ f ev, Prefix e e.state f ev ∧ ev.length = 2 ∧ f.pc = wrapperPC e 8 ∧
      f.sp = addr (frameBase e a) ∧ f.status = .Running ∧ FrameMemory e m f.mem ∧
      SavedWords e a f 2 ∧
      (∀ j : BitVec 5, j ≠ 29#5 → f.readReg64 (.gpr j) = e.state.readReg64 (.gpr j)) ∧
      floatingState f = floatingState e.state ∧ ev = saveTrace e a := by
  obtain ⟨s, ev, hr, hn, hp, hsp, hl, hm, hs, hregs, hfp, hev⟩ := openFrame ha
  let f := (s.writeReg64 (.gpr 29#5) s.sp).advancePC
  have hstep : e.prog.evalInst putFrameReg s = f := by
    rw [putFrameReg, evalAdd]
    change (s.writeReg64 (.gpr 29#5) (s.sp + 0#64)).advancePC = _
    rw [BitVec.add_zero]
  have h := flatOne ha.matching hm.loaded hl hp (by decide)
    (by decide) (dec1) rfl rfl hstep
  refine ⟨f, ev ++ _, hr.append h, by simp [hn], ?_, hsp, hl, hm, ?_, ?_, hfp, ?_⟩
  · change s.pc + 4#64 = _
    rw [hp, advancePc]
  · intro k hk
    change s.mem.read64 _ = _
    rw [hs]
    have hf₀ : Fits (frameBase e a) 8 := by simpa using (slotFits ha (k := 0) (by decide))
    have hf₁ : Fits (frameBase e a + 8) 8 := slotFits ha (k := 8) (by decide)
    match k with
    | 0 =>
      change ((e.state.mem.write64 (addr (frameBase e a)) (e.state.readReg64 (.gpr 29#5))).write64
        (addr (frameBase e a + 8)) (e.state.readReg64 (.gpr 30#5))).read64 (addr (frameBase e a)) = _
      rw [readBeforeWrite _ _ hf₁ hf₀ (.inl (Nat.le_refl _)), readStored _ _ _ hf₀]
      rfl
    | 1 =>
      change ((e.state.mem.write64 (addr (frameBase e a)) (e.state.readReg64 (.gpr 29#5))).write64
        (addr (frameBase e a + 8)) (e.state.readReg64 (.gpr 30#5))).read64 (addr (frameBase e a + 8)) = _
      rw [readStored _ _ _ hf₁]
      rfl
    | k + 2 => omega
  · intro j hj
    change (s.writeReg64 (.gpr 29#5) _).readReg64 (.gpr j) = _
    rw [writeReg64_readReg64_diff _ _ _ _ hj, hregs]
  · rw [hev, ha.matching.mkEvent]
    change [reserveEvent e a, ⟨s.pc, s.sp, [], none⟩] = _
    rw [hp, hsp]
    rfl

end Lantern.Proofs.ARM64.SeenAddBlock
