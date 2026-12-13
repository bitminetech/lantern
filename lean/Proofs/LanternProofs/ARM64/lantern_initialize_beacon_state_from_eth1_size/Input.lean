import LanternProofs.ARM64.lantern_initialize_beacon_state_from_eth1_size.Restore

import LanternReference.SaturatingSub

namespace Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Reference Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem nextPC (b : BitVec 64) (k : Nat) :
    b + addr (4*k) + 4 = b + addr (4*(k+1)) := by
  rw [show 4*(k+1) = 4*k+4 by omega, BitVec.add_assoc]
  exact congrArg (b+·) (BitVec.ofNat_add _ _).symm

def countIndex (p : Preset) : Nat := Term.validators.start p - 4

theorem eqRead64 {m : Lantern.Reference.Memory} {a off : Nat} (mem : Arm64.Memory)
    (hs : ∀ j < 8, mem.read8 (addr (a+off+j)) = m (addr (a+off+j))) :
    mem.read64 (addr (a+off)) = addr (u64At m (a+off)) := by
  let m' : Lantern.Reference.Memory := mem.read8
  have hx := read64_toNat_eq_u64At mem m' (fun _ => rfl) (a+off)
  have hy : u64At m' (a+off) = u64At m (a+off) := by
    apply SaturatingSub.u64At_of_sameBytes
    exact hs
  apply BitVec.eq_of_toNat_eq
  rw [hx, hy, addr_exact (GenesisSize.u64At_lt _ _)]

theorem inputRead {e : Env} {m : Lantern.Reference.Memory} {a : Args} {mem : Arm64.Memory}
    (ha : admitted e m a) (h : FrameMemory e mem) {base off len : Nat}
    (hf : Fits base len) (ho : off+8 ≤ len)
    (hr : ∀ q, Within base len q → readable m a q) :
    mem.canRead (addr (base+off)) 8 = true ∧
      mem.read64 (addr (base+off)) = addr (u64At m (base+off)) := by
  have hv (j : Nat) (hj : j < 8) : readable m a (addr (base+off+j)) := by
    apply hr
    have hk : base+off+j < 2^64 := by unfold Fits at hf; omega
    unfold Within
    rw [addr_exact hk]
    omega
  refine ⟨canRead8_of_canRead1 _ _ ?_, eqRead64 _ (fun j hj => ?_)⟩
  · intro j hj
    rw [← BitVec.ofNat_add]
    exact h.canRead1 _ (ha.2.readPerm _ (hv j hj))
  · exact (h.outside _ (fun hp => (ha.2.stackApart _ hp).2.1 (hv j hj))).trans (ha.2.memory _)

structure BodyState (e : Env) (p : Preset) (idx : Nat) where
  cursor : Cursor e p idx
  ready : EpilogueReady e cursor.state
  memory : FrameMemory e cursor.state.mem

def BodyState.reindex {e : Env} {p : Preset} {idx next : Nat}
    (h : BodyState e p idx) (he : idx = next) : BodyState e p next :=
  ⟨⟨h.cursor.state, h.cursor.running, h.cursor.loaded, he ▸ h.cursor.pc⟩, h.ready, h.memory⟩

def BodyState.fromFrame {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    (s : FramePrefix e a.preset 7 6) : BodyState e a.preset 7 :=
  ⟨s.cursor, ⟨s.sp, s.saved, fun off h => s.memory.slotRead ha h,
    s.registers 18 (by decide), s.floating⟩, s.memory⟩

theorem BodyState.retire {e : Env} {p : Preset} {idx next : Nat}
    (h : BodyState e p idx) {i : Instr} {t : State}
    (hf : e.prog.fetchMem h.cursor.state.mem h.cursor.state.pc = some i)
    (hr : isReturn i = false) (hc : isCall i = false)
    (hsem : e.prog.evalInst i h.cursor.state = t) (hpc : t.pc = e.base + addr (4*next))
    (hstatus : t.status = h.cursor.state.status) (hmem : t.mem = h.cursor.state.mem)
    (hsp : t.sp = h.cursor.state.sp) (h18 : value t 18 = value h.cursor.state 18)
    (hfp : floatingState t = floatingState h.cursor.state) :
    ∃ v : BodyState e p next, v.cursor.state = t ∧ Chunk e h.cursor.state [e.mkEvent i h.cursor.state] v.cursor.state := by
  let c : Cursor e p next := ⟨t, hstatus.trans h.cursor.running, hmem.symm ▸ h.cursor.loaded, hpc⟩
  let u : BodyState e p next := ⟨c, ⟨hsp.trans h.ready.sp, fun k hk => hmem.symm ▸ h.ready.saved k hk,
    fun o ho => hmem.symm ▸ h.ready.mapped o ho, h18.trans h.ready.platform, hfp.trans h.ready.floating⟩,
    hmem.symm ▸ h.memory⟩
  exact ⟨u, rfl, Chunk.one h.cursor.running hf hr hc hsem⟩

theorem retireWrite {e : Env} {p : Preset} {idx : Nat}
    (s : BodyState e p idx) {i : Instr} (dst : BitVec 5) (x : BitVec 64)
    (hf : e.prog.fetchMem s.cursor.state.mem s.cursor.state.pc = some i)
    (hr : isReturn i = false) (hc : isCall i = false)
    (hp : dst ≠ 18)
    (he : e.prog.evalInst i s.cursor.state = (s.cursor.state.writeReg64 (g dst) x).advancePC) :
    ∃ v : BodyState e p (idx+1), v.cursor.state = (s.cursor.state.writeReg64 (g dst) x).advancePC ∧
      Chunk e s.cursor.state [e.mkEvent i s.cursor.state] v.cursor.state := by
  have hpc : (s.cursor.state.writeReg64 (g dst) x).advancePC.pc = e.base + addr (4*(idx+1)) := by
    change s.cursor.state.pc+4 = _
    rw [s.cursor.pc, nextPC]
  exact s.retire hf hr hc he hpc rfl rfl rfl (value_write_diff _ _ _ hp.symm _) rfl

def fixedEvents (e : Env) (p : Preset) : List Event :=
  if p = .mainnet then [instructionEvent e 9 (stackBase e) [], instructionEvent e 10 (stackBase e) []]
  else [instructionEvent e 9 (stackBase e) []]

def setupEvents (e : Env) (p : Preset) : List Event :=
  [instructionEvent e 7 (stackBase e) []] ++ [instructionEvent e 8 (stackBase e) []] ++ fixedEvents e p

theorem afterFixed {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (s : BodyState e a.preset 9) :
    ∃ t : BodyState e a.preset (countIndex a.preset), ∃ ev,
      Chunk e s.cursor.state ev t.cursor.state ∧ ev = fixedEvents e a.preset ∧ value t.cursor.state 24 = addr (fixedBytes a.preset) ∧
      (∀ k, k ≠ 24 → value t.cursor.state k = value s.cursor.state k) := by
  by_cases h : a.preset = .mainnet
  ·
    let i := Instr.moveWide .W64 .MOVZ (g 24) 0x01e8 0
    let j := Instr.moveWide .W64 .MOVK (g 24) 0x0029 16
    have hf0 : e.prog.fetchMem s.cursor.state.mem s.cursor.state.pc = some i :=
      s.cursor.atInstr ha.1 (by rw [h]; decide) (by rw [h]; decide)
    obtain ⟨v, hv, hr0⟩ := retireWrite s 24 0x01e8 hf0 rfl rfl (by decide) (evalMovZ _ _ _ _)
    have hval : value v.cursor.state 24 = 0x01e8 := by
      rw [hv]
      exact value_write_same _ _ (by decide) _
    have hf1 : e.prog.fetchMem v.cursor.state.mem v.cursor.state.pc = some j :=
      v.cursor.atInstr ha.1 (by rw [h]; decide) (by rw [h]; decide)
    have he1 : e.prog.evalInst j v.cursor.state =
        (v.cursor.state.writeReg64 (g 24) (addr (fixedBytes a.preset))).advancePC := by
      have hv' : fixedBytes a.preset = fixedBytes .mainnet := congrArg fixedBytes h
      rw [evalMovK, hval, hv']
      rfl
    obtain ⟨w, hw, hr1⟩ := retireWrite v 24 _ hf1 rfl rfl (by decide) he1
    have hn : countIndex a.preset = 11 := by rw [h]; decide
    let w' := w.reindex hn.symm
    have hh : w'.cursor.state = w.cursor.state := rfl
    refine ⟨w', [e.mkEvent i s.cursor.state] ++ [e.mkEvent j v.cursor.state], ?_, ?_, ?_, ?_⟩
    · rw [hh]
      exact hr0.append hr1
    · rw [eventOfCursor ha.1 s.cursor s.ready.sp (ac := []) rfl rfl,
        eventOfCursor ha.1 v.cursor v.ready.sp (ac := []) rfl rfl, fixedEvents, ite_eq_left h]
      rfl
    · rw [hh, hw]
      exact value_write_same _ _ (by decide) _
    · intro k hk
      rw [hh, hw, value_advance, value_write_diff _ _ _ hk, hv, value_advance, value_write_diff _ _ _ hk]
  · have hmin : a.preset = .minimal := by cases e : a.preset <;> simp_all
    replace h := hmin
    let i := Instr.moveWide .W64 .MOVZ (g 24) 0x1be8 0
    have hf0 : e.prog.fetchMem s.cursor.state.mem s.cursor.state.pc = some i :=
      s.cursor.atInstr ha.1 (by rw [h]; decide) (by rw [h]; decide)
    have he0 : e.prog.evalInst i s.cursor.state =
        (s.cursor.state.writeReg64 (g 24) (addr (fixedBytes a.preset))).advancePC := by
      have hv' : fixedBytes a.preset = fixedBytes .minimal := congrArg fixedBytes h
      rw [evalMovZ, hv']
      rfl
    obtain ⟨v, hv, hr0⟩ := retireWrite s 24 _ hf0 rfl rfl (by decide) he0
    have hn : countIndex a.preset = 10 := by rw [h]; decide
    let v' := v.reindex hn.symm
    have hh : v'.cursor.state = v.cursor.state := rfl
    refine ⟨v', [e.mkEvent i s.cursor.state], ?_, ?_, ?_, ?_⟩
    · rw [hh]
      exact hr0
    · rw [eventOfCursor ha.1 s.cursor s.ready.sp (ac := []) rfl rfl, fixedEvents,
        ite_eq_right (show a.preset ≠ .mainnet by rw [h]; decide)]
    · rw [hh, hv]
      exact value_write_same _ _ (by decide) _
    · intro k hk
      rw [hh, hv, value_advance, value_write_diff _ _ _ hk]

theorem setupBody {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (f : FramePrefix e a.preset 7 6) :
    ∃ t : BodyState e a.preset (countIndex a.preset), ∃ ev,
      Chunk e f.cursor.state ev t.cursor.state ∧ ev = setupEvents e a.preset ∧ value t.cursor.state 0 = addr a.depositCount ∧
      value t.cursor.state 20 = addr a.room ∧ value t.cursor.state 21 = addr a.size ∧
      value t.cursor.state 24 = addr (fixedBytes a.preset) := by
  let s := BodyState.fromFrame ha f
  have harg0 : value s.cursor.state 0 = addr a.depositCount :=
    (f.registers 0 (by decide)).trans (ha.2.argRegs 0 (by simp [argsList]))
  have harg1 : value s.cursor.state 1 = addr a.room :=
    (f.registers 1 (by decide)).trans (ha.2.argRegs 1 (by simp [argsList]))
  have harg2 : value s.cursor.state 2 = addr a.size :=
    (f.registers 2 (by decide)).trans (ha.2.argRegs 2 (by simp [argsList]))
  let i := Instr.logicalShift .W64 .ORR (g 20) .xzr (g 1) .LSL 0
  let j := Instr.logicalShift .W64 .ORR (g 21) .xzr (g 2) .LSL 0
  have hf0 : e.prog.fetchMem s.cursor.state.mem s.cursor.state.pc = some i :=
    s.cursor.atInstr ha.1 (by cases a.preset <;> decide) (by cases a.preset <;> decide)
  have hi : e.prog.evalInst i s.cursor.state = (s.cursor.state.writeReg64 (g 20) (addr a.room)).advancePC := by
    rw [evalMove, harg1]
  obtain ⟨v, hv, hr0⟩ := retireWrite s 20 _ hf0 rfl rfl (by decide) hi
  have hf1 : e.prog.fetchMem v.cursor.state.mem v.cursor.state.pc = some j :=
    v.cursor.atInstr ha.1 (by cases a.preset <;> decide) (by cases a.preset <;> decide)
  have hval : value v.cursor.state 2 = addr a.size := by
    rw [hv, value_advance, value_write_diff _ _ _ (by decide), harg2]
  have hj : e.prog.evalInst j v.cursor.state = (v.cursor.state.writeReg64 (g 21) (addr a.size)).advancePC := by
    rw [evalMove, hval]
  obtain ⟨w, hw, hr1⟩ := retireWrite v 21 _ hf1 rfl rfl (by decide) hj
  obtain ⟨t, ev, hr2, hev, hfix, hrest⟩ := afterFixed ha w
  refine ⟨t, _, hr0.append (hr1.append hr2), ?_, ?_, ?_, ?_, hfix⟩
  · rw [eventOfCursor ha.1 s.cursor s.ready.sp (ac := []) rfl rfl,
      eventOfCursor ha.1 v.cursor v.ready.sp (ac := []) rfl rfl, hev, setupEvents, List.append_assoc]
  · rw [hrest 0 (by decide), hw, value_advance, value_write_diff _ _ _ (by decide), hv, value_advance,
      value_write_diff _ _ _ (by decide), harg0]
  · rw [hrest 20 (by decide), hw, value_advance, value_write_diff _ _ _ (by decide), hv, value_advance]
    exact value_write_same _ _ (by decide) _
  · rw [hrest 21 (by decide), hw, value_advance]
    exact value_write_same _ _ (by decide) _

end Lantern.Proofs.ARM64.lantern_initialize_beacon_state_from_eth1_size
