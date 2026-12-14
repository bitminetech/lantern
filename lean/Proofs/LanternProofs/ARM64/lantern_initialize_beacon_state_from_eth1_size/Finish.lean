import LanternProofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.Count

namespace Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Reference Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def successIndex (p : Preset) : Nat := failIndex p-3

def failureEvents (e : Env) (p : Preset) : List Event :=
  [instructionEvent e (failIndex p) (stackBase e) []] ++ epilogueEvents e p

def successEvents (e : Env) (a : Args) : List Event :=
  [instructionEvent e (successIndex a.preset) (stackBase e) [⟨true, addr a.size, 8⟩],
    instructionEvent e (successIndex a.preset+1) (stackBase e) [],
    instructionEvent e (successIndex a.preset+2) (stackBase e) []] ++ epilogueEvents e a.preset

def finalMem (s : State) (a : Args) (result : Option Nat) : Arm64.Memory :=
  match result with
  | none => s.mem
  | some n => s.mem.write64 (addr a.size) (addr n)

private theorem advanceBy (b : BitVec 64) (k j : Nat) :
    b + addr (4*k) + addr (4*j) = b + addr (4*(k+j)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

theorem finishFailure {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    (c : BodyState e a.preset (failIndex a.preset)) :
    ∃ f ev, DWalk e.prog e.mkEvent 0 c.cursor.state f ev ∧ machine.returned e f ∧
      f.mem = c.cursor.state.mem ∧ value f 0 = 4 ∧ ev = failureEvents e a.preset := by
  let i := Instr.moveWide .W64 .MOVZ (g 0) 4 0
  have hdec (p : Preset) : failIndex p < (words p).size ∧ (instructions p)[failIndex p]! = i := by
    cases p <;> decide
  have hf := c.cursor.atInstr ha.1 (hdec a.preset).1 (hdec a.preset).2
  obtain ⟨d, hd, hstep⟩ := retireWrite c 0 4 hf rfl rfl (by decide) (evalMovZ _ _ _ _)
  obtain ⟨f, ev, hw, hret, hm, hval, hlen⟩ := replayRestore ha d.cursor d.ready
  refine ⟨f, _, hstep.close hw, hret, hm.trans ?_, hval.trans ?_, ?_⟩
  · rw [hd]
    rfl
  · rw [hd, value_advance]
    exact value_write_same _ _ (by decide) _
  · rw [hlen, eventOfCursor ha.1 c.cursor c.ready.sp (ac := []) rfl rfl]
    rfl

theorem outByte {m : Lantern.Reference.Memory} {a : Args} (he : entry m a) {j : Nat} (hj : j < 8) :
    writable m a (addr a.size+addr j) := by
  have hf := he.2.2.2.2.2.1
  change Within a.size 8 (addr a.size + BitVec.ofNat 64 j)
  simpa only [Nat.add_zero] using addr_within_sub hf (off := 0) (by omega) hj

theorem canStore {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    (he : entry m a) {mem : Arm64.Memory} (h : FrameMemory e mem) : mem.canWrite (addr a.size) 8 = true :=
  canWrite8_of_canWrite1 _ _ fun _ hj => h.canWrite1 _ (ha.2.writePerm _ (outByte he hj)).2

theorem outLoaded {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    (he : entry m a) {mem : Arm64.Memory} (hl : e.prog.CodeLoaded mem) (v : BitVec 64) :
    e.prog.CodeLoaded (mem.write64 (addr a.size) v) := by
  unfold Program.CodeLoaded at hl ⊢
  obtain ⟨hal, hfit, hbytes⟩ := hl
  refine ⟨hal, hfit, fun i hi => ?_⟩
  let q := e.prog.base + addr i
  obtain ⟨hr, hp, hl⟩ := hbytes i hi
  have hb : e.prog.base = e.base := by rw [ha.1.program]; rfl
  have hn : e.prog.code.length = e.textBytes := by
    rw [ha.1.program, ha.1.size, program, ofWords_code_length, Array.length_toList]
  have hi' : i < e.textBytes := hn ▸ hi
  have hq : image e q := by
    unfold image Within
    have hv : q.toNat = e.base.toNat + i := by
      unfold q
      rw [hb, BitVec.toNat_add, addr_exact (by have := ha.2.placed; omega)]
      exact Nat.mod_eq_of_lt (by have := ha.2.placed; omega)
    rw [hv]
    omega
  refine ⟨?_, (perm_write64 mem _ q v).trans hp, isLazyFree_write64_false _ _ _ _ hl⟩
  rw [read8_write64_outside mem _ he.2.2.2.2.2.1 v q (fun h => ha.2.dataApart q h hq)]
  exact hr

theorem canReadAfterWrite (m : Arm64.Memory) (a v x : BitVec 64) (n : Nat)
    (h : m.canRead x n = true) : (m.write64 a v).canRead x n = true := by
  let m' := m.write64 a v
  have hperm : ∀ f b k, m'.allPerm f b k = m.allPerm f b k := by
    intro f b k
    induction k generalizing b with
    | zero => rfl
    | succ k ih => simp only [Arm64.Memory.allPerm, m', perm_write64, ih]
  have hno : ∀ b k, m.allNoLazyFree b k = true → m'.allNoLazyFree b k = true := by
    intro b k
    induction k generalizing b with
    | zero => exact id
    | succ k ih =>
      simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true']
      exact fun hc => ⟨isLazyFree_write64_false _ _ _ _ hc.1, ih _ hc.2⟩
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h ⊢
  exact ⟨(hperm _ _ _).trans h.1, hno _ _ h.2⟩

theorem outReady {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    (ha : admitted e m a) (he : entry m a) (h : EpilogueReady e s) (v : BitVec 64) :
    EpilogueReady e (s.setMem (s.mem.write64 (addr a.size) v)) := by
  refine ⟨h.sp, ?_, ?_, h.platform, h.floating⟩
  · intro k hk
    change (s.mem.write64 _ _).read64 (frameSlot e (8*k)) = _
    rw [← h.saved k hk]
    apply read64Congr
    intro j hj
    have ha' : ¬Within a.size 8 (frameSlot e (8*k)+addr j) :=
      (ha.2.stackApart _ (slotStack e ha.2.stackBytes ha.2.stackRoom (by omega) hj)).2.2
    exact read8_write64_outside _ _ he.2.2.2.2.2.1 _ _ ha'
  · intro off hoff
    exact canReadAfterWrite _ _ _ _ _ (h.mapped off hoff)

theorem finishSuccess {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    (he : entry m a) (c : BodyState e a.preset (successIndex a.preset)) (n : Nat)
    (ho : value c.cursor.state 21 = addr a.size) (hv : value c.cursor.state 24 = addr n) :
    ∃ f ev, DWalk e.prog e.mkEvent 0 c.cursor.state f ev ∧ machine.returned e f ∧
      f.mem = finalMem c.cursor.state a (some n) ∧ value f 0 = 0 ∧ ev = successEvents e a := by
  let s := c.cursor.state
  let i := Instr.str .X64 (g 24) (.Offset (g 21) 0)
  let j := Instr.moveWide .W64 .MOVZ (g 0) 0 0
  let k := Instr.b 8
  have hdec0 (p : Preset) : successIndex p < (words p).size ∧ (instructions p)[successIndex p]! = i := by
    cases p <;> decide
  have hdec1 (p : Preset) : successIndex p+1 < (words p).size ∧ (instructions p)[successIndex p+1]! = j := by
    cases p <;> decide
  have hdec2 (p : Preset) : successIndex p+2 < (words p).size ∧ (instructions p)[successIndex p+2]! = k := by
    cases p <;> decide
  have hf0 := c.cursor.atInstr ha.1 (hdec0 a.preset).1 (hdec0 a.preset).2
  let stored := s.setMem (s.mem.write64 (addr a.size) (addr n))
  let done := stored.advancePC
  have he0 : e.prog.evalInst i s = done := by
    have ha0 : value s 21 + (0 : BitVec 64) = addr a.size := (BitVec.add_zero _).trans ho
    rw [evalStore e.prog s 24 21 0 (ha0.symm ▸ canStore ha he c.memory), ha0, hv]
  let t : Cursor e a.preset (successIndex a.preset+1) :=
    ⟨done, c.cursor.running, outLoaded ha he c.cursor.loaded _,
      by change s.pc + addr (4*1) = _; rw [c.cursor.pc, advanceBy]⟩
  let reset := (done.writeReg64 (g 0) 0).advancePC
  have hf1 := t.atInstr ha.1 (hdec1 a.preset).1 (hdec1 a.preset).2
  have he1 : e.prog.evalInst j done = reset := evalMovZ _ _ _ _
  let u : Cursor e a.preset (successIndex a.preset+2) :=
    ⟨reset, t.running, t.loaded, by change done.pc + addr (4*1) = _; rw [t.pc, advanceBy]⟩
  have hf2 := u.atInstr ha.1 (hdec2 a.preset).1 (hdec2 a.preset).2
  let dst := reset.setPC (reset.pc+8)
  have he2 : e.prog.evalInst k reset = dst := evalJump _ _ _
  let z : Cursor e a.preset (restoreStart a.preset) :=
    ⟨dst, u.running, u.loaded, by
      change reset.pc + addr (4*2) = _
      rw [u.pc, advanceBy]
      have hs (p : Preset) : successIndex p+2+2 = restoreStart p := by cases p <;> decide
      rw [hs]⟩
  have hf := outReady ha he c.ready (addr n)
  have h18 : value dst 18 = value stored 18 := by
    unfold dst reset
    rw [value_pc, value_advance, value_write_diff _ 0 18 (by decide)]
    rfl
  have ready : EpilogueReady e z.state :=
    ⟨hf.sp, hf.saved, hf.mapped, h18.trans hf.platform, hf.floating⟩
  obtain ⟨f, ev, hr, hf, hm, hstatus, hlen⟩ := replayRestore ha z ready
  have h0 := Chunk.one c.cursor.running hf0 rfl rfl he0
  have h1 := Chunk.one t.running hf1 rfl rfl he1
  have h2 := Chunk.one u.running hf2 rfl rfl he2
  refine ⟨f, _, (h0.append (h1.append h2)).close hr, hf, hm, hstatus.trans ?_, ?_⟩
  · change value (done.writeReg64 (g 0) 0) 0 = _
    exact value_write_same _ _ (by decide) _
  · have hwrite : dataAccesses i s = [⟨true, addr a.size, 8⟩] := by
      change [DataAccess.mk true (value s 21+0) 8] = _
      rw [show value s 21 + (0 : BitVec 64) = addr a.size from (BitVec.add_zero _).trans ho]
    rw [hlen, eventOfCursor ha.1 c.cursor c.ready.sp hwrite rfl,
      eventOfCursor ha.1 t (show done.sp = stackBase e from c.ready.sp) (ac := []) rfl rfl,
      eventOfCursor ha.1 u (show reset.sp = stackBase e from c.ready.sp) (ac := []) rfl rfl]
    rfl

end Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size
