import LanternProofs.ARM64.lantern_seen_floors.Loop

namespace Lantern.Proofs.ARM64.lantern_seen_floors

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenFloors Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

def readEvent (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, e.state.sp, [⟨false, addr p, 8⟩], none⟩

def inputWords (m : Lantern.Reference.Memory) (a : Args) :=
  (addr (timeMs m a), addr (genesisMs m a), addr (durationMs m a))

def startTrace (e : Env) (a : Args) : List Event :=
  [quietEvent e 0, readEvent e 1 a.timeView, readEvent e 2 (a.timeView + 8),
    quietEvent e 3, quietEvent e 4]

def bodyTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  startTrace e a ++ if timeMs m a < genesisMs m a then []
  else [readEvent e 5 (a.timeView + durationOffset), quietEvent e 6] ++
    if durationMs m a = 0 then []
    else [quietEvent e 7, quietEvent e 8] ++ allRounds e (inputWords m a).2.2
      ⟨(inputWords m a).1 - (inputWords m a).2.1, 0, 0⟩ 64

private theorem wordValue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (p : Nat) :
    e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt m p)]

theorem readPerm {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {base len off : Nat} (fits : Fits base len)
    (within : off + 8 ≤ len) (allowed : ∀ p, Within base len p → readable m a p) :
    e.state.mem.canRead (addr (base + off)) 8 = true :=
  canRead8_of_canRead1 _ _ (fun _j hj => ha.2.readPerm _ (allowed _ (addr_within_sub fits within hj)))

private theorem fitTime {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) :
    Fits a.timeView 16 := by
  have h := he.viewFits
  change a.timeView + 416 ≤ 2^64 at h
  unfold Fits
  omega

private theorem fitDuration {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) :
    Fits (a.timeView + durationOffset) 8 := by
  simpa only [Fits, viewBytes, Nat.add_assoc] using he.viewFits

private theorem viewArg {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) : get e.state 0 = addr a.timeView :=
  ha.2.argRegs 0 (by simp [argsList])

theorem readWordStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Fin 37} {s : State} (pos : At e s i.val)
    {reg off : Nat} (code : (instrs a.preset)[i.val]! = load reg (addr off))
    (perm : e.state.mem.canRead (addr (a.timeView + off)) 8 = true) :
    Fragment e s ((put s reg (addr (u64At m (a.timeView + off)))).advancePC)
      [readEvent e i.val (a.timeView + off)] := by
  have location : get s 0 + addr off = addr (a.timeView + off) := by
    rw [pos.frame.regs 0 (by decide), viewArg ha]
    exact (BitVec.ofNat_add ..).symm
  have permission : s.mem.canRead (get s 0 + addr off) 8 = true := by
    rwa [pos.frame.memory, location]
  apply fragmentStep (i := i) ha.1 (by rw [pos.frame.memory]; exact ha.2.loaded)
    (pos.frame.running.trans ha.2.running) pos.pc (by rw [code]; rfl) (by rw [code]; rfl)
  · unfold eval
    rw [code, loadStep _ _ _ _ permission, location, pos.frame.memory, wordValue _ _ _ ha]
  · rw [code]
    have observation : (event (load reg (addr off)) s).accesses =
        [⟨false, get s 0 + addr off, 8⟩] := by
      simp [event, dataAccesses, evalAddrMode, argReg, MemWidth.bytes]
      rfl
    exact Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.frame.stack, observation.trans (by rw [location]), rfl⟩

private theorem bodyWord {m : Lantern.Reference.Memory} {a : Args}
    (hle : genesisMs m a ≤ timeMs m a) (hd : 0 < durationMs m a) :
    (rounds (inputWords m a).2.2
      ⟨(inputWords m a).1 - (inputWords m a).2.1, 0, 0⟩ 64).quotient = addr (slot m a) := by
  have ht : (inputWords m a).1.toNat = timeMs m a :=
    Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt _ _)
  have hg : (inputWords m a).2.1.toNat = genesisMs m a :=
    Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt _ _)
  have hdu : (inputWords m a).2.2.toNat = durationMs m a :=
    Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt _ _)
  apply BitVec.eq_of_toNat_eq
  rw [quotient _ _ (hdu.symm ▸ hd), BitVec.toNat_sub_of_le (by change (inputWords m a).2.1.toNat ≤ (inputWords m a).1.toNat; rwa [hg, ht]),
    ht, hg, hdu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slot_fits _ _), slot_eq]

theorem executeBody (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    ∃ t : State, At e t 20 ∧ get t 14 = addr (slot m a) ∧
      Fragment e e.state t (bodyTrace e m a) := by
  let words := inputWords m a
  let s0 := e.state
  have p0 : At e s0 0 := ⟨CoreFrame.refl _, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  let s1 := (put s0 14 0).advancePC
  have p1 : At e s1 1 := (p0.write (d := 14) (by decide) _).next
  have w0 := quietStep (i := ⟨0, by decide⟩) ha p0.frame p0.pc (by rfl) (by rfl)
    (show eval a.preset e.prog 0 s0 = s1 from movZStep ..) ⟨rfl, rfl⟩
  let s2 := (put s1 9 words.1).advancePC
  have p2 : At e s2 2 := (p1.write (d := 9) (by decide) _).next
  have permT := readPerm ha (off := 0) (fitTime he) (by decide) (fun _ => Or.inl)
  have w1 : Fragment e s1 s2 [readEvent e 1 a.timeView] := by
    simpa only [s2, words, inputWords, timeMs, AppStoreSlot.timeMs, view, AppStoreSlot.timeOffset, Nat.add_zero] using
      readWordStep (i := ⟨1, by decide⟩) ha p1 rfl permT
  let s3 := (put s2 10 words.2.1).advancePC
  have p3 : At e s3 3 := (p2.write (d := 10) (by decide) _).next
  have permG := readPerm ha (off := 8) (fitTime he) (by decide) (fun _ => Or.inl)
  have w2 : Fragment e s2 s3 [readEvent e 2 (a.timeView + 8)] :=
    readWordStep (i := ⟨2, by decide⟩) ha p2 rfl permG
  let s4 := ((put s3 9 (get s3 9 - get s3 10)).setPState
    (AddWithCarry64 (get s3 9) (~~~get s3 10) true).2).advancePC
  have p4 : At e s4 4 := ((p3.write (d := 9) (by decide) _).flags _).next
  have w3 := quietStep (i := ⟨3, by decide⟩) ha p3.frame p3.pc (by rfl) (by rfl)
    (show eval a.preset e.prog 3 s3 = s4 from subsRegStep ..) ⟨rfl, rfl⟩
  have ht : (get s3 9).toNat = timeMs m a := by
    simp (config := {decide := true}) only [s3, s2, getNext, getPutSame, getPutOther]
    exact Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt _ _)
  have hg : (get s3 10).toNat = genesisMs m a := by
    simp (config := {decide := true}) only [s3, getNext, getPutSame]
    exact Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt _ _)
  have diff : get s4 9 = words.1 - words.2.1 := by
    simp (config := {decide := true}) only [s4, s3, s2, getNext, getFlags, getPutSame, getPutOther]
  have zero : get s4 14 = 0 := by
    simp (config := {decide := true}) only [s4, s3, s2, s1, getNext, getFlags, getPutOther, getPutSame]
  have before := fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 w3))
  have cf : s4.pstate.c = decide (genesisMs m a ≤ timeMs m a) := by
    change (AddWithCarry64 (get s3 9) (~~~get s3 10) true).2.c = _
    rw [subC, ht, hg]
  by_cases early : timeMs m a < genesisMs m a
  · have carry : s4.pstate.c = false := by rw [cf, decide_eq_false_iff_not]; omega
    let ret := s4.setPC (s4.pc + 64)
    have endPos : At e ret 20 := p4.forward 64 (by decide)
    have w4 := quietStep (i := ⟨4, by decide⟩) ha p4.frame p4.pc (by rfl) (by rfl)
      (show eval a.preset e.prog 4 s4 = ret by rw [show eval a.preset e.prog 4 s4 = _ from conditionLo _ _ 64, carry]; rfl)
      ⟨rfl, rfl⟩
    have numeric : slot m a = 0 := by simp [slot_eq, Nat.sub_eq_zero_of_le (Nat.le_of_lt early)]
    have qret : get ret 14 = get s4 14 := getPc ..
    have answer : get ret 14 = addr (slot m a) := by rw [qret, zero, numeric]; rfl
    exact ⟨ret, endPos, answer,
      by simpa [bodyTrace, startTrace, early] using fragmentAppend before w4⟩
  · have carry : s4.pstate.c = true := by rw [cf, decide_eq_true_eq]; omega
    let s5 := s4.advancePC
    have p5 : At e s5 5 := p4.next
    have w4 := quietStep (i := ⟨4, by decide⟩) ha p4.frame p4.pc (by rfl) (by rfl)
      (show eval a.preset e.prog 4 s4 = s5 by rw [show eval a.preset e.prog 4 s4 = _ from conditionLo _ _ 64, carry]; rfl)
      ⟨rfl, rfl⟩
    have permD := readPerm ha (off := 0) (fitDuration he) (by decide) (fun _ h => Or.inr (Or.inl h))
    let s6 := (put s5 10 words.2.2).advancePC
    have p6 : At e s6 6 := (p5.write (d := 10) (by decide) _).next
    have w5 : Fragment e s5 s6 [readEvent e 5 (a.timeView + durationOffset)] :=
      readWordStep (i := ⟨5, by decide⟩) ha p5 rfl (by simpa only [Nat.add_zero,durationOffset,AppStoreSlot.durationOffset,storeViewOffset,AppStoreSlot.storeViewOffset] using permD)
    have saved := fragmentAppend before (fragmentAppend w4 w5)
    have diff6 : get s6 9 = words.1 - words.2.1 := by
      simp (config := {decide := true}) only [s6, s5, getNext, getPutOther, diff]
    have zero6 : get s6 14 = 0 := by
      simp (config := {decide := true}) only [s6, s5, getNext, getPutOther, zero]
    have d6 : get s6 10 = words.2.2 := by
      simp (config := {decide := true}) only [s6, getNext, getPutSame]
    have d6nat : (get s6 10).toNat = durationMs m a := by
      rw [d6]
      exact Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt _ _)
    by_cases div0 : durationMs m a = 0
    · have val0 : get s6 10 = 0 := BitVec.eq_of_toNat_eq (d6nat.trans div0)
      let ret := s6.setPC (s6.pc + 56)
      have endPos : At e ret 20 := p6.forward 56 (by decide)
      have w6 := quietStep (i := ⟨6, by decide⟩) ha p6.frame p6.pc (by rfl) (by rfl)
        (show eval a.preset e.prog 6 s6 = ret by
          rw [show eval a.preset e.prog 6 s6 = _ from conditionZero _ _ 56, ite_eq_left val0])
        ⟨rfl, rfl⟩
      have numeric : slot m a = 0 := by simp [slot_eq, div0]
      have qret : get ret 14 = get s6 14 := getPc ..
      have answer : get ret 14 = addr (slot m a) := by rw [qret, zero6, numeric]; rfl
      exact ⟨ret, endPos, answer,
        by simpa [bodyTrace, startTrace, early, div0] using fragmentAppend saved w6⟩
    · have valN : get s6 10 ≠ 0 := by
        intro equal
        apply div0
        rw [← d6nat, equal]; rfl
      let s7 := s6.advancePC
      have p7 : At e s7 7 := p6.next
      have w6 := quietStep (i := ⟨6, by decide⟩) ha p6.frame p6.pc (by rfl) (by rfl)
        (show eval a.preset e.prog 6 s6 = s7 by
          rw [show eval a.preset e.prog 6 s6 = _ from conditionZero _ _ 56, ite_eq_right valN])
        ⟨rfl, rfl⟩
      let s8 := (put s7 11 0).advancePC
      have p8 : At e s8 8 := (p7.write (d := 11) (by decide) _).next
      have w7 := quietStep (i := ⟨7, by decide⟩) ha p7.frame p7.pc (by rfl) (by rfl)
        (show eval a.preset e.prog 7 s7 = s8 from movZStep ..) ⟨rfl, rfl⟩
      let s9 := (put s8 12 64).advancePC
      have p9 : At e s9 9 := (p8.write (d := 12) (by decide) _).next
      have w8 := quietStep (i := ⟨8, by decide⟩) ha p8.frame p8.pc (by rfl) (by rfl)
        (show eval a.preset e.prog 8 s8 = s9 from movZStep ..) ⟨rfl, rfl⟩
      have cnt : get s9 12 = addr 64 := by
        simp (config := {decide := true}) only [s9, getNext, getPutSame]
      have d9 : get s9 10 = words.2.2 := by
        simp (config := {decide := true}) only [s9, s8, s7, getNext, getPutOther, d6]
      have reg9 : loopRegisters s9 = ⟨words.1 - words.2.1, 0, 0⟩ := by
        simp (config := {decide := true}) only [loopRegisters, s9, s8, s7, getNext, getPutOther,
          getPutSame, diff6, zero6]
      obtain ⟨t, pt, vals, _, _, path⟩ := executeRounds ha p9 (by decide : 0 < 64) (by decide) cnt
      rw [d9, reg9] at vals path
      have value := (congrArg Registers.quotient vals).trans (bodyWord (m := m) (a := a) (by omega) (by omega))
      refine ⟨t, pt, value, ?_⟩
      simpa [bodyTrace, startTrace, early, div0] using
        fragmentAppend saved (fragmentAppend w6 (fragmentAppend w7 (fragmentAppend w8 path)))

end Lantern.Proofs.ARM64.lantern_seen_floors
