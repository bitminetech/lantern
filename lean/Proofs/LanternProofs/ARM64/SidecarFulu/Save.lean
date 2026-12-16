import LanternProofs.ARM64.SidecarFulu.Program

namespace Lantern.Proofs.ARM64.SidecarFulu

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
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
    {k : Nat} (hk : k + 8 ≤ 128) (value : Lantern.Reference.Address) :
    FrameMemory e m₀ (s.mem.write64 (addr (frameBase e + k)) value) := by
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
    {k : Nat} (hk : k + 8 ≤ 128) : mem.canWrite (addr (frameBase e + k)) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  exact hm.writePerm _ (ha.entry.stackPerm _ (slotByte e ha hk hj)).2

theorem slotCanRead {e m a mem₀} {mem : Arm64.Memory} (ha : Admit e m a) (hm : FrameMemory e mem₀ mem)
    {k : Nat} (hk : k + 8 ≤ 128) : mem.canRead (addr (frameBase e + k)) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  exact hm.readPerm _ (ha.entry.stackPerm _ (slotByte e ha hk hj)).1

theorem frameSpAligned {e m a} {s : State} (ha : Admit e m a) (hs : s.sp = addr (frameBase e)) :
    s.spAligned = true := by
  apply stateSpAligned
  have hfit := slotFits ha (by decide : 0 + 8 ≤ 128)
  unfold Fits at hfit
  have hn : (addr (frameBase e)).toNat = frameBase e := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hs, hn]
  exact (frameAlign ha).1

theorem frameAddress (e : Env) (k : Nat) :
    addr (frameBase e) + addr k = addr (frameBase e + k) :=
  (BitVec.ofNat_add _ _).symm

theorem nextWord (e : Env) (k : Nat) :
    addr (frameBase e + k) + 8#64 = addr (frameBase e + (k + 8)) := by
  have h : addr (frameBase e + k) + addr 8 = addr (frameBase e + k + 8) :=
    (BitVec.ofNat_add _ _).symm
  rw [Nat.add_assoc] at h
  exact h

def reserveEvent (e : Env) : Event :=
  ⟨wrapperPC e 0, e.state.sp,
    [⟨true, addr (frameBase e), 8⟩, ⟨true, addr (frameBase e+8), 8⟩], none⟩

def saveRow (e : Env) (k : Nat) : Event :=
  row e (8 + 4*k) [⟨true, addr (frameBase e + 16*(k+1)), 8⟩,
    ⟨true, addr (frameBase e + (16*(k+1)+8)), 8⟩]

def saveTrace (e : Env) : Nat → List Event
  | 0 => [reserveEvent e, row e 4]
  | n+1 => saveTrace e n ++ [saveRow e n]

def reserveFrame : Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-128#64))

theorem evalReserve (prog : Program) (s : State) (hal : s.spAligned = true)
    (hw : s.mem.canWrite (s.sp + (-128#64)) 8 = true)
    (hw' : s.mem.canWrite (s.sp + (-128#64) + 8#64) 8 = true) :
    prog.evalInst reserveFrame s =
      ((s.setMem ((s.mem.write64 (s.sp + (-128#64)) (s.readReg64 (.gpr 29#5))).write64
        (s.sp + (-128#64) + 8#64) (s.readReg64 (.gpr 30#5)))).writeReg64 .sp (s.sp + (-128#64))).advancePC := by
  dsimp only [reserveFrame, Arm64.Program.evalInst, execInstWithSvc, execStp]
  rw [show checkAddrSPAligned s (.PreIndex .sp (-128#64)) = true from hal]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hw, hw', Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

theorem initialFrameAddress {e m a} (ha : Admit e m a) :
    e.state.sp + (-128#64) = addr (frameBase e) := by
  have hr := ha.entry.stackRoom
  have hb : e.state.sp = addr e.state.sp.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt e.state.sp.isLt]
  have hsum : frameBase e + 128 = e.state.sp.toNat := by unfold frameBase; omega
  have hs : addr (frameBase e) + 128#64 = addr e.state.sp.toNat :=
    (BitVec.ofNat_add _ _).symm.trans (congrArg addr hsum)
  have hb' : e.state.sp = addr (frameBase e) + 128#64 := hb.trans hs.symm
  rw [hb', BitVec.add_assoc, show 128#64 + (-128#64) = 0#64 by decide, BitVec.add_zero]

theorem openFrame {e m a} (ha : Admit e m a) :
    ∃ s ev, Prefix e e.state s ev ∧ ev.length = 1 ∧ s.pc = wrapperPC e 4 ∧
      s.sp = addr (frameBase e) ∧ s.status = .Running ∧ FrameMemory e m s.mem ∧
      s.mem = (e.state.mem.write64 (addr (frameBase e)) (e.state.readReg64 (.gpr 29#5))).write64
        (addr (frameBase e + 8)) (e.state.readReg64 (.gpr 30#5)) ∧
      (∀ j : BitVec 5, s.readReg64 (.gpr j) = e.state.readReg64 (.gpr j)) ∧
      floatingState s = floatingState e.state ∧ ev = [reserveEvent e] := by
  let e₁ := e.state.setMem (e.state.mem.write64 (addr (frameBase e)) (e.state.readReg64 (.gpr 29#5)))
  let smem := e₁.mem.write64 (addr (frameBase e + 8)) (e.state.readReg64 (.gpr 30#5))
  let s := ((e.state.setMem smem).writeReg64 .sp (addr (frameBase e))).advancePC
  have h₁ : FrameMemory e m e₁.mem := (entryMemory ha).store ha (k := 0) (by decide) _
  have hs : e.state.sp + (-128#64) = addr (frameBase e) := initialFrameAddress ha
  have hs' : e.state.sp + (-128#64) + 8#64 = addr (frameBase e + 8) := by
    rw [hs]
    exact (BitVec.ofNat_add _ _).symm
  have hw₀ : e.state.mem.canWrite (addr (frameBase e)) 8 = true := slotCanWrite ha (entryMemory ha) (k := 0) (by decide)
  have hw₁ := slotCanWrite ha (entryMemory ha) (k := 8) (by decide)
  have hstep : e.prog.evalInst reserveFrame e.state = s := by
    rw [evalReserve _ _ (stateSpAligned ha.entry.spAligned) (hs ▸ hw₀) (hs' ▸ hw₁), hs', hs]
    rfl
  have hpc : e.state.pc = wrapperPC e 0 := by
    rw [ha.entry.pc, ha.matching.offset]
    rfl
  refine ⟨s, [e.mkEvent reserveFrame e.state], flatOne ha.matching ha.entry.loaded ha.entry.running hpc
    (by decide) (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl hstep,
    rfl, ?_, rfl, ha.entry.running, h₁.store ha (k := 8) (by decide) _, rfl, fun _ => rfl, rfl, ?_⟩
  · change e.state.pc + 4#64 = _
    rw [hpc, advancePc]
  · rw [ha.matching.mkEvent]
    change ([⟨e.state.pc, e.state.sp, [⟨true, e.state.sp + (-128#64), 8⟩,
      ⟨true, e.state.sp + (-128#64) + 8#64, 8⟩], none⟩] : List Event) = _
    rw [hpc, hs', hs]
    rfl

def savePair (k : Nat) : Instr :=
  .stp .W64 (.gpr (BitVec.ofNat 5 (17 + 2 * k))) (.gpr (BitVec.ofNat 5 (18 + 2 * k)))
    (.Offset .sp (addr (16 * k)))

theorem evalSavePair (prog : Program) (s : State) (k : Nat) (hal : s.spAligned = true)
    (hw : s.mem.canWrite (s.sp + addr (16*k)) 8 = true)
    (hw' : s.mem.canWrite (s.sp + addr (16*k) + 8#64) 8 = true) :
    prog.evalInst (savePair k) s =
      (s.setMem ((s.mem.write64 (s.sp + addr (16*k)) (s.readReg64 (.gpr (BitVec.ofNat 5 (17+2*k))))).write64
        (s.sp + addr (16*k) + 8#64) (s.readReg64 (.gpr (BitVec.ofNat 5 (18+2*k)))))).advancePC := by
  dsimp only [savePair, Arm64.Program.evalInst, execInstWithSvc, execStp]
  rw [show checkAddrSPAligned s (.Offset .sp (addr (16*k))) = true from hal]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hw, hw', Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

theorem savePairDecoded (p : Preset) (k : Fin 5) :
    let o := 8 + 4 * k.val
    (o / 4 < (words p).size ∧ o ≠ 88) ∧ Arm64.decode (words p)[o / 4]! = some (savePair (k.val + 1)) := by
  cases p <;> decide +revert

theorem savePairRun {e m a} {s : State} (ha : Admit e m a) (hm : FrameMemory e m s.mem)
    (hsp : s.sp = addr (frameBase e)) (hr : s.status = .Running) (k : Fin 5)
    (hpc : s.pc = wrapperPC e (8 + 4 * k.val)) :
    ∃ f ev, Prefix e s f ev ∧ ev.length = 1 ∧ f.pc = wrapperPC e (8 + 4 * (k.val + 1)) ∧
      f.sp = s.sp ∧ f.status = .Running ∧ FrameMemory e m f.mem ∧
      f.mem = (s.mem.write64 (addr (frameBase e + 16 * (k.val + 1)))
        (s.readReg64 (.gpr (BitVec.ofNat 5 (19 + 2*k.val))))).write64
        (addr (frameBase e + (16 * (k.val + 1) + 8)))
        (s.readReg64 (.gpr (BitVec.ofNat 5 (20 + 2*k.val)))) ∧
      (∀ j : BitVec 5, f.readReg64 (.gpr j) = s.readReg64 (.gpr j)) ∧
      floatingState f = floatingState s ∧ ev = [saveRow e k.val] := by
  let o := 16 * (k.val + 1)
  let r₀ := s.readReg64 (.gpr (BitVec.ofNat 5 (19 + 2*k.val)))
  let r₁ := s.readReg64 (.gpr (BitVec.ofNat 5 (20 + 2*k.val)))
  let b := s.setMem (s.mem.write64 (addr (frameBase e + o)) r₀)
  let f := (b.setMem (b.mem.write64 (addr (frameBase e + (o + 8))) r₁)).advancePC
  have hfit₀ : o + 8 ≤ 128 := by have := k.isLt; unfold o; omega
  have hfit₁ : o + 8 + 8 ≤ 128 := by have := k.isLt; unfold o; omega
  have hw₀ := slotCanWrite ha hm hfit₀
  have hw₁ := slotCanWrite ha hm hfit₁
  have haddr : s.sp + addr o = addr (frameBase e + o) := by rw [hsp, frameAddress]
  have haddr' : s.sp + addr o + 8#64 = addr (frameBase e + (o + 8)) := by rw [haddr, nextWord]
  have hstep : e.prog.evalInst (savePair (k.val+1)) s = f := by
    rw [evalSavePair _ _ _ (frameSpAligned ha hsp) (haddr ▸ hw₀) (haddr' ▸ hw₁), haddr', haddr]
    have hr₀ : 17 + 2*(k.val+1) = 19 + 2*k.val := by omega
    have hr₁ : 18 + 2*(k.val+1) = 20 + 2*k.val := by omega
    rw [hr₀, hr₁]
    rfl
  have hmem₀ : FrameMemory e m b.mem := hm.store ha hfit₀ r₀
  have hmem := hmem₀.store ha hfit₁ r₁
  refine ⟨f, [e.mkEvent (savePair (k.val + 1)) s], flatOne ha.matching hm.loaded hr hpc
    (by have := k.isLt; omega)
    (savePairDecoded a.preset k).1 (savePairDecoded a.preset k).2 rfl rfl hstep,
    rfl, ?_, rfl, hr, hmem, rfl, fun _ => rfl, rfl, ?_⟩
  · change s.pc + 4#64 = _
    rw [hpc, advancePc]
    congr 1
  · rw [ha.matching.mkEvent]
    change ([⟨s.pc, s.sp, [⟨true, s.sp + addr o, 8⟩, ⟨true, s.sp + addr o + 8#64, 8⟩], none⟩] : List Event) = _
    rw [haddr', haddr, hsp, hpc]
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

def SavedWords (e : Env) (s : State) (n : Nat) : Prop :=
  ∀ k, k < n → s.mem.read64 (addr (frameBase e + 8*k)) = e.state.readReg64 (savedReg k)

def putFrameReg : Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0 false

theorem setFrameReg {e m a} (ha : Admit e m a) :
    ∃ f ev, Prefix e e.state f ev ∧ ev.length = 2 ∧ f.pc = wrapperPC e 8 ∧
      f.sp = addr (frameBase e) ∧ f.status = .Running ∧ FrameMemory e m f.mem ∧
      SavedWords e f 2 ∧
      (∀ j : BitVec 5, j ≠ 29#5 → f.readReg64 (.gpr j) = e.state.readReg64 (.gpr j)) ∧
      floatingState f = floatingState e.state ∧ ev = saveTrace e 0 := by
  obtain ⟨s, ev, hr, hn, hp, hsp, hl, hm, hs, hregs, hfp, hev⟩ := openFrame ha
  let f := (s.writeReg64 (.gpr 29#5) s.sp).advancePC
  have hstep : e.prog.evalInst putFrameReg s = f := by
    rw [putFrameReg, evalAdd]
    change (s.writeReg64 (.gpr 29#5) (s.sp + 0#64)).advancePC = _
    rw [BitVec.add_zero]
  have h := flatOne ha.matching hm.loaded hl hp (by decide)
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl hstep
  refine ⟨f, ev ++ _, hr.append h, by simp [hn], ?_, hsp, hl, hm, ?_, ?_, hfp, ?_⟩
  · change s.pc + 4#64 = _
    rw [hp, advancePc]
  · intro k hk
    change s.mem.read64 _ = _
    rw [hs]
    have hf₀ : Fits (frameBase e) 8 := by simpa using (slotFits ha (k := 0) (by decide))
    have hf₁ : Fits (frameBase e + 8) 8 := slotFits ha (k := 8) (by decide)
    match k with
    | 0 =>
      change ((e.state.mem.write64 (addr (frameBase e)) (e.state.readReg64 (.gpr 29#5))).write64
        (addr (frameBase e + 8)) (e.state.readReg64 (.gpr 30#5))).read64 (addr (frameBase e)) = _
      rw [readBeforeWrite _ _ hf₁ hf₀ (.inl (Nat.le_refl _)), readStored _ _ _ hf₀]
      rfl
    | 1 =>
      change ((e.state.mem.write64 (addr (frameBase e)) (e.state.readReg64 (.gpr 29#5))).write64
        (addr (frameBase e + 8)) (e.state.readReg64 (.gpr 30#5))).read64 (addr (frameBase e + 8)) = _
      rw [readStored _ _ _ hf₁]
      rfl
    | k + 2 => omega
  · intro j hj
    change (s.writeReg64 (.gpr 29#5) _).readReg64 (.gpr j) = _
    rw [writeReg64_readReg64_diff _ _ _ _ hj, hregs]
  · rw [hev, ha.matching.mkEvent]
    change [reserveEvent e, ⟨s.pc, s.sp, [], none⟩] = _
    rw [hp, hsp]
    rfl

theorem saveRegisters {e m a} (ha : Admit e m a) (n : Nat) (hn : n ≤ 5) :
    ∃ f ev, Prefix e e.state f ev ∧ ev.length = 2 + n ∧ f.pc = wrapperPC e (8 + 4*n) ∧
      f.sp = addr (frameBase e) ∧ f.status = .Running ∧ FrameMemory e m f.mem ∧ SavedWords e f (2 + 2*n) ∧
      (∀ j : BitVec 5, j ≠ 29#5 → f.readReg64 (.gpr j) = e.state.readReg64 (.gpr j)) ∧
      floatingState f = floatingState e.state ∧ ev = saveTrace e n := by
  induction n with
  | zero =>
    obtain ⟨s, ev, hp, hn, hpc, hsp, hr, hm, hs, hg, hf, hev⟩ := setFrameReg ha
    exact ⟨s, ev, hp, hn, hpc, hsp, hr, hm, hs, hg, hf, hev⟩
  | succ n ih =>
    obtain ⟨s, ev, hp, hl, hpc, hsp, hr, hm, hsave, hregs, hfp, hev⟩ := ih (by omega)
    obtain ⟨f, tail, ht, htl, hc, hs, hr, hm, hmem, hfg, hff, hevt⟩ :=
      savePairRun ha hm hsp hr ⟨n, by omega⟩ hpc
    refine ⟨f, ev ++ tail, hp.append ht, ?_, hc, hs.trans hsp, hr, hm, ?_,
      fun j hj => (hfg j).trans (hregs j hj), hff.trans hfp, by rw [hev, hevt, saveTrace]⟩
    · simp only [List.length_append, hl, htl]; omega
    · intro k hk
      let k₀ := 2 + 2*n
      let b := frameBase e
      have h₀ : 16 * (n+1) = 8*k₀ := by unfold k₀; omega
      have h₁ : 16 * (n+1) + 8 = 8*(k₀+1) := by unfold k₀; omega
      have hm' : f.mem = (s.mem.write64 (addr (b + 8*k₀))
          (s.readReg64 (.gpr (BitVec.ofNat 5 (19 + 2*n))))).write64
          (addr (b + 8*(k₀+1))) (s.readReg64 (.gpr (BitVec.ofNat 5 (20 + 2*n)))) := by
        change f.mem = (s.mem.write64 (addr (b+16*(n+1))) _).write64 (addr (b+(16*(n+1)+8))) _ at hmem
        rw [h₁, h₀] at hmem
        exact hmem
      have fit₀ : Fits (b + 8*k₀) 8 := slotFits ha (by unfold k₀; omega)
      have fit₁ : Fits (b + 8*(k₀+1)) 8 := slotFits ha (by unfold k₀; omega)
      rw [hm']
      by_cases h : k < k₀
      · have hfit : Fits (b + 8*k) 8 := slotFits ha (by unfold k₀ at h; omega)
        rw [readBeforeWrite _ _ fit₁ hfit (.inl (by omega)),
          readBeforeWrite _ _ fit₀ hfit (.inl (by omega)), hsave k h]
      · have hh : k = k₀ ∨ k = k₀ + 1 := by unfold k₀ at *; omega
        have r₀ : BitVec.ofNat 5 (19+2*n) ≠ 29#5 := by
          intro eq
          have ht := congrArg BitVec.toNat eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          change 19+2*n = 29 at ht
          omega
        have r₁ : BitVec.ofNat 5 (20+2*n) ≠ 29#5 := by
          intro eq
          have ht := congrArg BitVec.toNat eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          change 20+2*n = 29 at ht
          omega
        rcases hh with rfl | rfl
        · rw [readBeforeWrite _ _ fit₁ fit₀ (.inl (by omega)), readStored _ _ _ fit₀, hregs _ r₀]
          unfold savedReg k₀
          rw [ite_eq_right (by omega : ¬ 2 + 2*n < 2)]
          congr 3
          omega
        · rw [readStored _ _ _ fit₁, hregs _ r₁]
          unfold savedReg k₀
          rw [ite_eq_right (by omega : ¬ 2 + 2*n + 1 < 2)]
          congr 3
          omega

end Lantern.Proofs.ARM64.SidecarFulu
