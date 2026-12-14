import LanternProofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.Frame
import LanternProofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.Term

namespace Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Reference Lantern.Reference.GenesisSize

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def restoreStart (p : Preset) : Nat := failIndex p + 1

structure EpilogueReady (e : Env) (s : State) : Prop where
  sp : s.sp = stackBase e
  saved : ∀ k < 12, s.mem.read64 (frameSlot e (8*k)) = value e.state (slotReg k)
  mapped : ∀ off ≤ 104, s.mem.canRead (frameSlot e off) 8 = true
  platform : value s 18 = value e.state 18
  floating : floatingState s = floatingState e.state

def restoreEvents (e : Env) (p : Preset) (k : Nat) : List Event :=
  (List.range k).map fun j =>
    instructionEvent e (restoreStart p+j) (stackBase e) (pairAccesses e false (16*(5-j)))

def epilogueEvents (e : Env) (p : Preset) : List Event :=
  restoreEvents e p 5 ++
    [instructionEvent e (restoreStart p+5) (stackBase e) (pairAccesses e false 0)] ++
    [instructionEvent e (restoreStart p+6) e.state.sp []]

structure RestorePrefix (e : Env) (p : Preset) (s : State) (k : Nat) where
  cursor : Cursor e p (restoreStart p + k)
  events : List Event
  run : Chunk e s events cursor.state
  observed : events = restoreEvents e p k
  ready : EpilogueReady e cursor.state
  memory : cursor.state.mem = s.mem
  preserved : value cursor.state 0 = value s 0
  regs : ∀ j, 19 ≤ j → j ≤ 28 → 29 - 2*k ≤ j →
    value cursor.state (BitVec.ofNat 5 j) = value e.state (BitVec.ofNat 5 j)

private theorem rpStep (b : BitVec 64) (k : Nat) :
    b + addr (4*k) + 4 = b + addr (4*(k+1)) := by
  rw [show 4*(k+1) = 4*k+4 by omega, BitVec.add_assoc]
  exact congrArg (b+·) (BitVec.ofNat_add _ _).symm

private theorem pairLdp (p : Preset) (k : Fin 5) :
    restoreStart p + k.val < (words p).size ∧
    (instructions p)[restoreStart p + k.val]! = .ldp .W64 false (g (BitVec.ofNat 5 (27-2*k.val)))
      (g (BitVec.ofNat 5 (28-2*k.val))) (.Offset .sp (addr (16*(5-k.val)))) := by
  cases p <;> decide +revert

private theorem frameAlign {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} (hsp : s.sp = stackBase e) : s.spAligned = true := by
  unfold State.spAligned
  apply beq_iff_eq.mpr
  apply low4Zero
  have ht : (stackBase e).toNat = e.state.sp.toNat-112 := by
    unfold stackBase
    have := ha.2.stackRoom
    bv_omega
  rw [hsp, ht]
  have := ha.2.spAligned
  have := ha.2.stackRoom
  omega

private theorem regNe {n k : Nat} (hn : n < 32) (hk : k < 32) (h : n ≠ k) :
    (BitVec.ofNat 5 n : BitVec 5) ≠ BitVec.ofNat 5 k := by
  intro he
  have hv := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk] at hv
  exact h hv

theorem restorePair {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s0 : State}
    (ha : admitted e m a) (k : Fin 5) (f : RestorePrefix e a.preset s0 k.val) :
    Nonempty (RestorePrefix e a.preset s0 (k.val+1)) := by
  let s := f.cursor.state
  let rn := 27-2*k.val
  let rm := 28-2*k.val
  let r0 := BitVec.ofNat 5 rn
  let r1 := BitVec.ofNat 5 rm
  let off := 16*(5-k.val)
  let i := Instr.ldp .W64 false (g r0) (g r1) (.Offset .sp (addr off))
  have hk := k.isLt
  have hd0 : rn < 32 := by unfold rn; omega
  have hd1 : rm < 32 := by unfold rm; omega
  obtain ⟨hsize, hdec⟩ := pairLdp a.preset k
  have hf : e.prog.fetchMem s.mem s.pc = some i := f.cursor.atInstr ha.1 hsize hdec
  have hal : checkAddrSPAligned s (.Offset .sp (addr off)) = true := by
    simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
    exact frameAlign ha f.ready.sp
  have eh0 : frameSlot e off = s.sp + addr off := by rw [f.ready.sp]; rfl
  have eh8 : frameSlot e (off+8) = s.sp + addr off + 8#64 := by
    rw [f.ready.sp]
    change stackBase e + addr (off+8) = _
    rw [BitVec.add_assoc]
    exact congrArg (stackBase e+·) (BitVec.ofNat_add _ _)
  have h0 := f.ready.mapped off (by unfold off; omega)
  have h8 := f.ready.mapped (off+8) (by unfold off; omega)
  have hs0 := f.ready.saved (2*(5-k.val)) (by omega)
  have hs1 := f.ready.saved (2*(5-k.val)+1) (by omega)
  have hz0 : slotReg (2*(5-k.val)) = r0 := by
    unfold slotReg r0 rn
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show 17+2*(5-k.val)=27-2*k.val by omega]
  have hz1 : slotReg (2*(5-k.val)+1) = r1 := by
    unfold slotReg r1 rm
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show 17+(2*(5-k.val)+1)=28-2*k.val by omega]
  rw [hz0, show 8*(2*(5-k.val)) = off by unfold off; omega, eh0] at hs0
  rw [hz1, show 8*(2*(5-k.val)+1) = off+8 by unfold off; omega, eh8] at hs1
  let t := ((s.writeReg64 (g r0) (value e.state r0)).writeReg64 (g r1) (value e.state r1)).advancePC
  have hsem : e.prog.evalInst i s = t := by
    rw [evalRestorePair e.prog s r0 r1 (addr off) hal (eh0 ▸ h0) (eh8 ▸ h8), hs0, hs1]
  have hr' (j : Nat) (hj : j < 32) (h0 : j ≠ rn) (h1 : j ≠ rm) :
      value t (BitVec.ofNat 5 j) = value s (BitVec.ofNat 5 j) := by
    change value ((s.writeReg64 (g r0) _).writeReg64 (g r1) _) (BitVec.ofNat 5 j) = _
    rw [value_write_diff _ _ _ (regNe hj hd1 h1), value_write_diff _ _ _ (regNe hj hd0 h0)]
  have h18 : value t 18 = value e.state 18 :=
    (hr' 18 (by decide) (by unfold rn; omega) (by unfold rm; omega)).trans f.ready.platform
  let d : Cursor e a.preset (restoreStart a.preset + (k.val+1)) :=
    ⟨t, f.cursor.running, f.cursor.loaded, by
      change s.pc + 4 = _
      rw [f.cursor.pc, rpStep, Nat.add_assoc]⟩
  let ev := [e.mkEvent i s]
  have hrun : Chunk e s ev t := Chunk.one f.cursor.running hf (by rfl) (by rfl) hsem
  refine ⟨⟨d, f.events ++ ev, f.run.append hrun, ?_, ⟨f.ready.sp, f.ready.saved, f.ready.mapped,
    h18, f.ready.floating⟩, f.memory, (hr' 0 (by decide) (by unfold rn; omega)
      (by unfold rm; omega)).trans f.preserved, ?_⟩⟩
  · have he : dataAccesses i s = pairAccesses e false off := by
      change [DataAccess.mk false (s.sp+addr off) 8, DataAccess.mk false (s.sp+addr off+8#64) 8] = _
      unfold pairAccesses
      rw [eh0, eh8]
    rw [f.observed, show ev = [instructionEvent e (restoreStart a.preset+k.val) (stackBase e)
      (pairAccesses e false off)] by unfold ev; rw [eventOfCursor ha.1 f.cursor f.ready.sp he rfl]]
    simp only [restoreEvents, List.range_succ, List.map_append, List.map_singleton]
    rfl
  · intro j hj0 hj1 hj2
    by_cases h0 : j = rn
    · rw [h0]
      change value ((s.writeReg64 (g r0) _).writeReg64 (g r1) _) r0 = value e.state r0
      rw [value_write_diff _ _ _ (regNe hd0 hd1 (by unfold rn rm; omega))]
      exact value_write_same _ _ (regNe hd0 (by decide) (by unfold rn; omega)) _
    · by_cases h1 : j = rm
      · rw [h1]
        exact value_write_same _ _ (regNe hd1 (by decide) (by unfold rm; omega)) _
      · exact (hr' j (by omega) h0 h1).trans (f.regs j hj0 hj1 (by unfold rn rm at *; omega))

theorem restoreTen {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (c : Cursor e a.preset (restoreStart a.preset))
    (h : EpilogueReady e c.state) : Nonempty (RestorePrefix e a.preset c.state 5) := by
  let f0 : RestorePrefix e a.preset c.state 0 :=
    ⟨c, [], .nil _, rfl, h, rfl, rfl, fun j h1 _ h2 => by omega⟩
  obtain ⟨f1⟩ := restorePair ha ⟨0, by decide⟩ f0
  obtain ⟨f2⟩ := restorePair ha ⟨1, by decide⟩ f1
  obtain ⟨f3⟩ := restorePair ha ⟨2, by decide⟩ f2
  obtain ⟨f4⟩ := restorePair ha ⟨3, by decide⟩ f3
  exact restorePair ha ⟨4, by decide⟩ f4

theorem finishRestore {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s0 : State}
    (ha : admitted e m a) (f : RestorePrefix e a.preset s0 5) :
    ∃ f' ev, DWalk e.prog e.mkEvent 0 s0 f' ev ∧ machine.returned e f' ∧
      f'.mem = s0.mem ∧ value f' 0 = value s0 0 ∧ ev = epilogueEvents e a.preset := by
  let s := f.cursor.state
  let i := Instr.ldp .W64 false (g 29) (g 30) (.PostIndex .sp 112)
  let retInstr := Instr.ret (g 30)
  have hf : e.prog.fetchMem s.mem s.pc = some i := f.cursor.atInstr ha.1
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
  have hal : checkAddrSPAligned s (.PostIndex .sp 112) = true := by
    simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
    exact frameAlign ha f.ready.sp
  have e0 : frameSlot e 0 = s.sp := by rw [f.ready.sp]; exact BitVec.add_zero _
  have e8 : frameSlot e 8 = s.sp + 8#64 := by rw [f.ready.sp]; rfl
  have h0 := f.ready.mapped 0 (by decide)
  have h8 := f.ready.mapped 8 (by decide)
  have hs0 := f.ready.saved 0 (by decide)
  have hs8 := f.ready.saved 1 (by decide)
  have hv0 : s.mem.read64 s.sp = value e.state 29 := by
    rw [← e0]
    exact hs0
  have hv8 : s.mem.read64 (s.sp+8#64) = value e.state 30 := by
    rw [← e8]
    exact hs8
  have hsp : s.sp + 112 = e.state.sp := by rw [f.ready.sp]; unfold stackBase; bv_omega
  let t := (((s.writeReg64 .sp e.state.sp).writeReg64 (g 29) (value e.state 29)).writeReg64
    (g 30) (value e.state 30)).advancePC
  have ht : e.prog.evalInst i s = t := by
    rw [evalLeave e.prog s hal (e0 ▸ h0) (e8 ▸ h8), hsp, hv0, hv8]
  let c : Cursor e a.preset (restoreStart a.preset+6) :=
    ⟨t, f.cursor.running, f.cursor.loaded, by change s.pc + 4 = _; rw [f.cursor.pc, rpStep]⟩
  have hret : e.prog.fetchMem t.mem t.pc = some retInstr := c.atInstr ha.1
    (by cases a.preset <;> decide) (by cases a.preset <;> decide)
  let endState := e.prog.evalInst retInstr t
  have hlast : DWalk e.prog e.mkEvent 0 t endState [e.mkEvent retInstr t] :=
    .last c.running hret rfl f.cursor.running
  have hload := Chunk.one f.cursor.running hf rfl rfl ht
  let evs := f.events ++ [e.mkEvent i s] ++ [e.mkEvent retInstr t]
  have evlen : evs = epilogueEvents e a.preset := by
    have he : dataAccesses i s = pairAccesses e false 0 := by
      change [DataAccess.mk false s.sp 8, DataAccess.mk false (s.sp+8#64) 8] = _
      unfold pairAccesses
      rw [e0, e8]
    unfold evs epilogueEvents
    rw [f.observed, eventOfCursor ha.1 f.cursor f.ready.sp he rfl,
      eventOfCursor ha.1 c (show t.sp = e.state.sp by rfl) (ac := []) rfl rfl]
  have hrun : DWalk e.prog e.mkEvent 0 s0 endState evs := (f.run.append hload).close hlast
  have hr0 := value_write_same (s.writeReg64 .sp e.state.sp) 29 (by decide) (value e.state 29)
  have hr1 := value_write_same ((s.writeReg64 .sp e.state.sp).writeReg64 (g 29) (value e.state 29))
    30 (by decide) (value e.state 30)
  have hne (j : BitVec 5) (hj0 : j ≠ 29) (hj1 : j ≠ 30) : value t j = value s j := by
    change value (((s.writeReg64 .sp e.state.sp).writeReg64 (g 29) _).writeReg64 (g 30) _) j = _
    rw [value_write_diff _ _ _ hj1, value_write_diff _ _ _ hj0]
    rfl
  refine ⟨endState, evs, hrun, ⟨⟨hr1, rfl, ?_, (hne 18 (by decide) (by decide)).trans f.ready.platform⟩,
    f.ready.floating⟩, f.memory, (hne 0 (by decide) (by decide)).trans f.preserved, evlen⟩
  intro k hlo hhi
  by_cases hk : k = 29
  · subst k
    change value (((s.writeReg64 .sp e.state.sp).writeReg64 (g 29) _).writeReg64 (g 30) _) 29 = _
    rw [value_write_diff _ _ _ (by decide)]
    exact hr0
  · change value t (BitVec.ofNat 5 k) = value e.state (BitVec.ofNat 5 k)
    exact (hne _ (regNe (by omega) (by decide) hk)
      (regNe (by omega) (by decide) (show k ≠ 30 by omega))).trans (f.regs k hlo (by omega) (by omega))

theorem replayRestore {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (c : Cursor e a.preset (restoreStart a.preset))
    (h : EpilogueReady e c.state) :
    ∃ f ev, DWalk e.prog e.mkEvent 0 c.state f ev ∧ machine.returned e f ∧
      f.mem = c.state.mem ∧ value f 0 = value c.state 0 ∧ ev = epilogueEvents e a.preset := by
  obtain ⟨f⟩ := restoreTen ha c h
  exact finishRestore ha f

end Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size
