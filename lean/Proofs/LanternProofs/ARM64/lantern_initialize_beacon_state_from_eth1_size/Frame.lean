import LanternProofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.FrameMemory

namespace Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Reference Lantern.Reference.GenesisSize

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def slotReg (n : Nat) : BitVec 5 :=
  if n = 0 then 29 else if n = 1 then 30 else BitVec.ofNat 5 (17+n)

private theorem addPC (b : BitVec 64) (k : Nat) :
    b + addr (4*k) + 4 = b + addr (4*(k+1)) := by
  rw [show 4*(k+1) = 4*k+4 by omega, BitVec.add_assoc]
  exact congrArg (b+·) (BitVec.ofNat_add _ _).symm

theorem low4Zero {sp : BitVec 64} (h : sp.toNat % 16 = 0) : sp &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change sp.toNat &&& (2^4-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

def pairAccesses (e : Env) (write : Bool) (off : Nat) : List DataAccess :=
  [⟨write,frameSlot e off,8⟩,⟨write,frameSlot e (off+8),8⟩]

def saveEvent (e : Env) (idx : Nat) : Event :=
  if idx = 0 then instructionEvent e 0 e.state.sp (pairAccesses e true 0)
  else if idx = 1 then instructionEvent e 1 (stackBase e) []
  else instructionEvent e idx (stackBase e) (pairAccesses e true (16*(idx-1)))

def saveEvents (e : Env) (idx : Nat) : List Event := (List.range idx).map (saveEvent e)

structure FramePrefix (e : Env) (p : Preset) (idx pairs : Nat) where
  cursor : Cursor e p idx
  events : List Event
  run : Chunk e e.state events cursor.state
  observed : events = saveEvents e idx
  sp : cursor.state.sp = stackBase e
  memory : FrameMemory e cursor.state.mem
  registers : ∀ k : BitVec 5, k ≠ 29#5 → value cursor.state k = value e.state k
  floating : floatingState cursor.state = floatingState e.state
  saved : ∀ k < 2*pairs, cursor.state.mem.read64 (frameSlot e (8*k)) = value e.state (slotReg k)

theorem savedPair (e : Env) (hsp : 112 ≤ e.state.sp.toNat) {k : Nat} (hk : k < 6)
    (mem : Arm64.Memory) (r0 r1 : BitVec 64) :
    let m := (mem.write64 (frameSlot e (16*k)) r0).write64 (frameSlot e (16*k+8)) r1
    m.read64 (frameSlot e (16*k)) = r0 ∧
    m.read64 (frameSlot e (16*k+8)) = r1 ∧
    (∀ j < 2*k, m.read64 (frameSlot e (8*j)) = mem.read64 (frameSlot e (8*j))) := by
  dsimp only
  refine ⟨?_, readSlotSaved e hsp (by omega) _ _, ?_⟩
  · rw [readOtherSlot e hsp (by omega) (by omega) (by omega)]
    exact readSlotSaved e hsp (by omega) mem r0
  · intro j hj
    rw [readOtherSlot e hsp (by omega) (by omega) (by omega),
      readOtherSlot e hsp (by omega) (by omega) (by omega)]

theorem enterFrame {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) : Nonempty (FramePrefix e a.preset 1 1) := by
  let s := e.state
  let i := Instr.stp .W64 (g 29) (g 30) (.PreIndex .sp (-112))
  have hpc : s.pc = e.base + addr (4*0) := by rw [ha.2.pc, ha.1.offset]
  let c : Cursor e a.preset 0 := ⟨s, ha.2.running, ha.2.loaded, hpc⟩
  have hf : e.prog.fetchMem s.mem s.pc = some i :=
    c.atInstr ha.1 (by cases a.preset <;> decide) (by cases a.preset <;> decide)
  have hal : checkAddrSPAligned s (.PreIndex .sp (-112)) = true := by
    simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, State.readReg64]
    unfold State.spAligned
    apply beq_iff_eq.mpr
    exact low4Zero ha.2.spAligned
  have hmem := FrameMemory.initial e
  have h0 := hmem.slotWrite ha (off := 0) (by decide)
  have h8 := hmem.slotWrite ha (off := 8) (by decide)
  have eh0 : frameSlot e 0 = s.sp-112 := BitVec.add_zero _
  have eh8 : frameSlot e 8 = s.sp-104 := by unfold frameSlot stackBase s addr; bv_omega
  have hsem := evalEnter e.prog s hal (eh0 ▸ h0) (eh8 ▸ h8)
  let mem := (s.mem.write64 (frameSlot e 0) (value s 29)).write64 (frameSlot e 8) (value s 30)
  let t := ((s.setMem mem).writeReg64 .sp (stackBase e)).advancePC
  have ht : e.prog.evalInst i s = t := by
    rw [hsem]
    unfold t mem
    rw [eh0, eh8]
    try rfl
  have hsave := savedPair e ha.2.stackRoom (k := 0) (by decide) s.mem (value s 29) (value s 30)
  have hfm : FrameMemory e t.mem := (hmem.save ha.2.stackBytes ha.2.stackRoom (off := 0) (by decide) _).save
    ha.2.stackBytes ha.2.stackRoom (off := 8) (by decide) _
  let d : Cursor e a.preset 1 :=
    ⟨t, ha.2.running, hfm.code ha, by change s.pc + 4 = _; rw [hpc, addPC]⟩
  refine ⟨⟨d, _, Chunk.one ha.2.running hf (by rfl) (by rfl) ht, ?_, rfl, hfm,
    fun _ _ => rfl, rfl, ?_⟩⟩
  · have he : dataAccesses i s = pairAccesses e true 0 := by
      simp only [i, dataAccesses, evalAddrMode, State.readReg64, pairAccesses]
      change [DataAccess.mk true (s.sp + (-112 : BitVec 64)) 8,
        DataAccess.mk true (s.sp + (-112 : BitVec 64)+8) 8] = _
      rw [eh0, eh8, show s.sp + (-112 : BitVec 64) = s.sp-112 by bv_omega,
        show s.sp-112+8 = s.sp-104 by bv_omega]
    rw [eventOfCursor ha.1 c rfl he rfl]
    rfl
  · intro k hk
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl
    · exact hsave.1
    · exact hsave.2.1

theorem framePointer {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (f : FramePrefix e a.preset 1 1) :
    Nonempty (FramePrefix e a.preset 2 1) := by
  let s := f.cursor.state
  let i := Instr.addSubImm .W64 .ADD (g 29) .sp 0 false
  let t := (s.writeReg64 (g 29) s.sp).advancePC
  have hf : e.prog.fetchMem s.mem s.pc = some i :=
    f.cursor.atInstr ha.1 (by cases a.preset <;> decide) (by cases a.preset <;> decide)
  let d : Cursor e a.preset 2 :=
    ⟨t, f.cursor.running, f.cursor.loaded, by change s.pc + 4 = _; rw [f.cursor.pc, addPC]⟩
  let ev := [e.mkEvent i s]
  have hr : Chunk e s ev t := Chunk.one f.cursor.running hf (by rfl) (by rfl) (evalFramePointer _ _)
  refine ⟨⟨d, f.events++ev, f.run.append hr, ?_, f.sp, f.memory, ?_, f.floating, f.saved⟩⟩
  · rw [f.observed, show ev = [instructionEvent e 1 (stackBase e) []] by
        unfold ev
        rw [eventOfCursor ha.1 f.cursor f.sp (ac := []) rfl rfl]]
    rfl
  · intro k hk
    exact (value_write_diff _ _ _ hk _).trans (f.registers k hk)

private theorem pairInstr (p : Preset) (k : Fin 5) :
    k.val+2 < (words p).size ∧
    (instructions p)[k.val+2]! = .stp .W64 (g (BitVec.ofNat 5 (19+2*k.val)))
      (g (BitVec.ofNat 5 (20+2*k.val))) (.Offset .sp (addr (16*(k.val+1)))) := by
  cases p <;> decide +revert

theorem savePair {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (k : Fin 5)
    (f : FramePrefix e a.preset (k.val+2) (k.val+1)) :
    Nonempty (FramePrefix e a.preset (k.val+3) (k.val+2)) := by
  let s := f.cursor.state
  let n := k.val+1
  let off := 16*n
  let r0 := BitVec.ofNat 5 (19+2*k.val)
  let r1 := BitVec.ofNat 5 (20+2*k.val)
  let i := Instr.stp .W64 (g r0) (g r1) (.Offset .sp (addr off))
  have hk := k.isLt
  have hr0 : r0 ≠ 29 := by
    intro eq
    have h := congrArg BitVec.toNat eq
    simp only [r0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 19 + 2*k.val < 32 by omega)] at h
    change _ = 29 at h
    omega
  have hr1 : r1 ≠ 29 := by
    intro eq
    have h := congrArg BitVec.toNat eq
    simp only [r1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 20 + 2*k.val < 32 by omega)] at h
    change _ = 29 at h
    omega
  obtain ⟨hsize, hdec⟩ := pairInstr a.preset k
  have hf : e.prog.fetchMem s.mem s.pc = some i :=
    f.cursor.atInstr ha.1 hsize hdec
  have hal : checkAddrSPAligned s (.Offset .sp (addr off)) = true := by
    simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, State.readReg64]
    unfold State.spAligned
    apply beq_iff_eq.mpr
    rw [f.sp]
    have he : (stackBase e).toNat = e.state.sp.toNat - 112 := by
      unfold stackBase
      have := ha.2.stackRoom
      bv_omega
    apply low4Zero
    rw [he]
    have := ha.2.spAligned
    have := ha.2.stackRoom
    omega
  have h0 := f.memory.slotWrite ha (off := off) (by dsimp [off,n]; omega)
  have h8 := f.memory.slotWrite ha (off := off+8) (by dsimp [off,n]; omega)
  have eh0 : frameSlot e off = s.sp + addr off := by rw [f.sp]; rfl
  have eh8 : frameSlot e (off+8) = s.sp + addr off + 8#64 := by
    rw [f.sp]
    change stackBase e + addr (off+8) = _
    rw [BitVec.add_assoc]
    exact congrArg (stackBase e+·) (BitVec.ofNat_add _ _)
  have hsem := evalSavePair e.prog s r0 r1 (addr off) hal (eh0 ▸ h0) (eh8 ▸ h8)
  let mem := (s.mem.write64 (frameSlot e off) (value s r0)).write64 (frameSlot e (off+8)) (value s r1)
  let t := (s.setMem mem).advancePC
  have ht : e.prog.evalInst i s = t := by
    rw [hsem]
    unfold t mem
    rw [eh0, eh8]
  have hsave := savedPair e ha.2.stackRoom (k := n) (by dsimp [n]; omega) s.mem (value s r0) (value s r1)
  have hfm : FrameMemory e t.mem := (f.memory.save ha.2.stackBytes ha.2.stackRoom (off := off)
    (by dsimp [off,n]; omega) _).save ha.2.stackBytes ha.2.stackRoom (off := off+8)
    (by dsimp [off,n]; omega) _
  let d : Cursor e a.preset (k.val+3) :=
    ⟨t, f.cursor.running, hfm.code ha, by change s.pc + 4 = _; rw [f.cursor.pc, addPC]⟩
  let ev := [e.mkEvent i s]
  have hrun : Chunk e s ev t := Chunk.one f.cursor.running hf (by rfl) (by rfl) ht
  refine ⟨⟨d, f.events++ev, f.run.append hrun, ?_, f.sp, hfm, f.registers, f.floating, ?_⟩⟩
  · have he : dataAccesses i s = pairAccesses e true off := by
      change [DataAccess.mk true (s.sp+addr off) 8, DataAccess.mk true (s.sp+addr off+8) 8] = _
      unfold pairAccesses
      rw [eh0, eh8]
      rfl
    rw [f.observed, show ev = [instructionEvent e (k.val+2) (stackBase e) (pairAccesses e true off)] by
      unfold ev
      rw [eventOfCursor ha.1 f.cursor f.sp he rfl]]
    simp only [saveEvents, show k.val+3 = (k.val+2)+1 by omega, List.range_succ, List.map_append,
      List.map_singleton, saveEvent, ite_eq_right (show k.val+2 ≠ 0 by omega),
      ite_eq_right (show k.val+2 ≠ 1 by omega)]
    rfl
  · intro j hj
    by_cases hlt : j < 2*n
    · exact (hsave.2.2 j hlt).trans (f.saved j hlt)
    by_cases h0 : j = 2*n
    · subst j
      have ho : 8*(2*n) = off := by unfold off; omega
      have hr : slotReg (2*n) = r0 := by
        unfold slotReg n r0
        have hn0 : 2*(k.val+1) ≠ 0 := by omega
        have hn1 : 2*(k.val+1) ≠ 1 := by omega
        rw [ite_eq_right hn0, ite_eq_right hn1, show 17+2*(k.val+1) = 19+2*k.val by omega]
      change mem.read64 (frameSlot e (8*(2*n))) = _
      rw [ho, hr, hsave.1]
      exact f.registers r0 hr0
    · have h8 : j = 2*n+1 := by unfold n at *; omega
      subst j
      have ho : 8*(2*n+1) = off+8 := by unfold off; omega
      have hr : slotReg (2*n+1) = r1 := by
        unfold slotReg n r1
        have hn0 : 2*(k.val+1)+1 ≠ 0 := by omega
        have hn1 : 2*(k.val+1)+1 ≠ 1 := by omega
        rw [ite_eq_right hn0, ite_eq_right hn1, show 17+(2*(k.val+1)+1) = 20+2*k.val by omega]
      change mem.read64 (frameSlot e (8*(2*n+1))) = _
      rw [ho, hr, hsave.2.1]
      exact f.registers r1 hr1

theorem allocateFrame {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) : Nonempty (FramePrefix e a.preset 7 6) := by
  obtain ⟨e0⟩ := enterFrame ha
  obtain ⟨e1⟩ := framePointer ha e0
  obtain ⟨e2⟩ := savePair ha ⟨0, by decide⟩ e1
  obtain ⟨e3⟩ := savePair ha ⟨1, by decide⟩ e2
  obtain ⟨e4⟩ := savePair ha ⟨2, by decide⟩ e3
  obtain ⟨e5⟩ := savePair ha ⟨3, by decide⟩ e4
  exact savePair ha ⟨4, by decide⟩ e5

end Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size
