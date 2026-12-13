import LanternProofs.ARM64.lantern_merkle_add.Linked
import LanternReference.MerkleAdd

/-! The ARM64 prologue saves AAPCS64 registers and constructs the local hash frame. -/
noncomputable section

namespace Lantern.Proofs.ARM64.lantern_merkle_add

open Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.MerkleAdd
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

private def i0  : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffff30#64)

private def i1  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false

private def i2  : Arm64.Instr := .stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)

private def i3  : Arm64.Instr := .stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 32#64)

private def i4  : Arm64.Instr := .stp .W64 (.gpr 23#5) (.gpr 24#5) (.Offset .sp 48#64)

private def i5  : Arm64.Instr := .stp .W64 (.gpr 25#5) (.gpr 26#5) (.Offset .sp 64#64)

private def i6  : Arm64.Instr := .stp .W64 (.gpr 27#5) (.gpr 28#5) (.Offset .sp 80#64)

private def i7  : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0

private def i8  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 9#5) .sp 0x80#12 false

theorem bv_sub_toNat {a : BitVec 64} {k : Nat} (hk : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have ha := a.isLt
  have hk64 : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  have h1 : 2 ^ 64 - k + a.toNat = 2 ^ 64 + (a.toNat - k) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem bv_add_toNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

theorem stack_of_sub_range (e : Contract.Env) (hbound : e.stackBytes = 768)
    (p : BitVec 64)
    (hlo : e.state.sp.toNat - 768 ≤ p.toNat) (hhi : p.toNat < e.state.sp.toNat) :
    stack e p := by
  refine ⟨?_, hhi⟩; rw [hbound]; exact hlo

private theorem cells_write8_ne (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) (h : p ≠ a) :
    (m.write8 a v).cells p = m.cells p := by
  simp [Arm64.Memory.write8, h]

private theorem cells_write64_outside (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64)
    (h : ∀ j < 8, p ≠ a + BitVec.ofNat 64 j) :
    (m.write64 a v).cells p = m.cells p := by
  simp only [Arm64.Memory.write64]
  rw [cells_write8_ne _ _ _ _ (h 7 (by omega)), cells_write8_ne _ _ _ _ (h 6 (by omega)),
    cells_write8_ne _ _ _ _ (h 5 (by omega)), cells_write8_ne _ _ _ _ (h 4 (by omega)),
    cells_write8_ne _ _ _ _ (h 3 (by omega)), cells_write8_ne _ _ _ _ (h 2 (by omega)),
    cells_write8_ne _ _ _ _ (h 1 (by omega)), cells_write8_ne _ _ _ _ (by simpa using h 0 (by omega))]

theorem read64_of_cells_eq (m1 m2 : Arm64.Memory) (a : BitVec 64)
    (h : ∀ j < 8, m1.cells (a + BitVec.ofNat 64 j) = m2.cells (a + BitVec.ofNat 64 j)) :
    m1.read64 a = m2.read64 a := by
  have h8 : ∀ j < 8, m1.read8 (a + BitVec.ofNat 64 j) = m2.read8 (a + BitVec.ofNat 64 j) := by
    intro j hj; simp [Arm64.Memory.read8, h j hj]
  simp only [Arm64.Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 from rfl, h8 0 (by omega)]
  rw [show a + 1#64 = a + BitVec.ofNat 64 1 from rfl, h8 1 (by omega)]
  rw [show a + 2#64 = a + BitVec.ofNat 64 2 from rfl, h8 2 (by omega)]
  rw [show a + 3#64 = a + BitVec.ofNat 64 3 from rfl, h8 3 (by omega)]
  rw [show a + 4#64 = a + BitVec.ofNat 64 4 from rfl, h8 4 (by omega)]
  rw [show a + 5#64 = a + BitVec.ofNat 64 5 from rfl, h8 5 (by omega)]
  rw [show a + 6#64 = a + BitVec.ofNat 64 6 from rfl, h8 6 (by omega)]
  rw [show a + 7#64 = a + BitVec.ofNat 64 7 from rfl, h8 7 (by omega)]

private theorem read64_write64_eq (m : Arm64.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8) :
    (m.write64 (addr a) v).read64 (addr a) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At (m.write64 (addr a) v) _ (fun _ => rfl) a, readLE_write64 m a v hfit]

private theorem write8_perm (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm p = m.perm p := by
  by_cases h : p = a
  · subst h
    unfold Arm64.Memory.write8 Arm64.Memory.perm Arm64.Memory.rawPerm
    simp only [↓reduceIte]
    cases m.cells p with
    | none => rfl
    | some cell => rcases cell with ⟨op, _⟩; cases op <;> rfl
  · simp [Arm64.Memory.write8, Arm64.Memory.perm, Arm64.Memory.rawPerm, h]

private theorem write8_isLazyFree (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8)
    (hlf : m.isLazyFree p = false) :
    (m.write8 a v).isLazyFree p = false := by
  by_cases h : p = a
  · subst h
    unfold Arm64.Memory.isLazyFree at hlf
    unfold Arm64.Memory.write8 Arm64.Memory.isLazyFree Arm64.Memory.rawPerm
    simp only [↓reduceIte]
    cases hcell : m.cells p with
    | none => simp
    | some cell => rcases cell with ⟨op, _⟩; cases op <;> simp_all
  · simpa [Arm64.Memory.write8, Arm64.Memory.isLazyFree, h] using hlf

private theorem write64_perm (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64) :
    (m.write64 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write64]; repeat rw [write8_perm]

private theorem write64_isLazyFree (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64)
    (hlf : m.isLazyFree p = false) :
    (m.write64 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write64]
  repeat (first | apply write8_isLazyFree | exact hlf)

private theorem exec_stp_sp_pre_x64 (rt1 rt2 : BitVec 5) (imm : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcw1 : s.mem.canWrite (s.sp + imm) 8 = true)
    (hcw2 : s.mem.canWrite (s.sp + imm + 8#64) 8 = true) :
    Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.stp .W64 (.gpr rt1) (.gpr rt2) (.PreIndex .sp imm)) s =
      (((s.setMem ((s.mem.write64 (s.sp + imm) (s.readReg64 (.gpr rt1))).write64
        (s.sp + imm + 8#64) (s.readReg64 (.gpr rt2)))).writeReg64 .sp (s.sp + imm)).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PreIndex .sp imm) = true := hsp
  have hev : Arm64.evalAddrMode s (.PreIndex .sp imm) = (s.sp + imm, some (.sp, s.sp + imm)) := rfl
  have hcw : (s.mem.canWrite (s.sp + imm) 8 && s.mem.canWrite (s.sp + imm + 8#64) 8) = true := by
    rw [hcw1, hcw2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem exec_stp_sp_off_x64 (rt1 rt2 : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcw1 : s.mem.canWrite (s.sp + off) 8 = true)
    (hcw2 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset .sp off)) s =
      (s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt1))).write64
        (s.sp + off + 8#64) (s.readReg64 (.gpr rt2)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  have hcw : (s.mem.canWrite (s.sp + off) 8 && s.mem.canWrite (s.sp + off + 8#64) 8) = true := by
    rw [hcw1, hcw2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

theorem exec_addSub_add_noflags (rd rn : Arm64.Reg) (imm12 : BitVec 12) (s : Arm64.State) :
    Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.addSubImm .W64 .ADD rd rn imm12 false) s =
      (s.writeReg64 rd (s.readReg64 rn + imm12.zeroExtend 64)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_false_res,
    Arm64.State.writeReg, Arm64.State.readReg]

private theorem exec_orr_mov_64 (rd rm : Arm64.Reg) (s : Arm64.State) :
    Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) s =
      (s.writeReg64 rd (s.readReg64 rm)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.writeReg, Arm64.State.readReg]

theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

theorem evalInst_ofWords (base : BitVec 64) (words : List (BitVec 32))
    (inst : Arm64.Instr) (s : Arm64.State) :
    (Arm64.Program.ofWords base words [] Arm64.noSyscalls).evalInst inst s =
      Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) inst s := by
  simp only [Arm64.Program.evalInst, Arm64.Program.ofWords]

theorem depthAfter_not_call_ret (inst : Arm64.Instr) (d : Nat)
    (hc : Lantern.Models.ARM64.isCall inst = false)
    (hr : Lantern.Models.ARM64.isReturn inst = false) :
    depthAfter inst d = d := by
  simp [depthAfter, hc, hr]

inductive DWalkSeg (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event) :
    Nat → Nat → Arm64.State → Arm64.State → List Event → Prop
  | refl (d : Nat) (s : Arm64.State) : DWalkSeg prog mkEv d d s s []
  | step {d d_end : Nat} {s t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
      (running : s.status = .Running)
      (fetched : prog.fetchMem s.mem s.pc = some i)
      (inner : ¬(Lantern.Models.ARM64.isReturn i = true ∧ d = 0))
      (rest : DWalkSeg prog mkEv (depthAfter i d) d_end (prog.evalInst i s) t evs) :
      DWalkSeg prog mkEv d d_end s t (mkEv i s :: evs)

theorem DWalkSeg.trans {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {d1 d2 d3 : Nat} {s m t : Arm64.State} {evs1 evs2 : List Event}
    (w1 : DWalkSeg prog mkEv d1 d2 s m evs1) (w2 : DWalkSeg prog mkEv d2 d3 m t evs2) :
    DWalkSeg prog mkEv d1 d3 s t (evs1 ++ evs2) := by
  induction w1 with
  | refl => exact w2
  | step r f h _ ih => exact .step r f h (ih w2)

theorem DWalkSeg.toDWalk {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {d1 d2 : Nat} {s m t : Arm64.State} {evs1 evs2 : List Event}
    (w1 : DWalkSeg prog mkEv d1 d2 s m evs1) (w2 : DWalk prog mkEv d2 m t evs2) :
    DWalk prog mkEv d1 s t (evs1 ++ evs2) := by
  induction w1 with
  | refl => exact w2
  | step r f h _ ih => exact .step r f h (ih w2)

private theorem allPerm_of_eq (m1 m2 : Arm64.Memory) (pred : Option Arm64.Perm → Bool)
    (p : BitVec 64) (n : Nat)
    (hp : ∀ j < n, m2.perm (p + BitVec.ofNat 64 j) = m1.perm (p + BitVec.ofNat 64 j))
    (h : m1.allPerm pred p n = true) : m2.allPerm pred p n = true := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    unfold Arm64.Memory.allPerm at h ⊢
    rw [Bool.and_eq_true] at h ⊢
    have h0 : m2.perm p = m1.perm p := by simpa using hp 0 (Nat.zero_lt_succ n)
    refine ⟨by rw [h0]; exact h.1, ih (p + 1#64) (fun j hj => ?_) h.2⟩
    rw [BitVec.add_assoc]; rw [show (1#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (j + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact hp (j + 1) (Nat.succ_lt_succ hj)

theorem canWrite8_of_perm_eq {m1 m2 : Arm64.Memory} (a : BitVec 64)
    (hp : ∀ j < 8, m2.perm (a + BitVec.ofNat 64 j) = m1.perm (a + BitVec.ofNat 64 j))
    (h : m1.canWrite a 8 = true) : m2.canWrite a 8 = true := by
  unfold Arm64.Memory.canWrite at h ⊢
  exact allPerm_of_eq m1 m2 _ a 8 hp h

private theorem spAligned_of_mod16 (s : Arm64.State) (h : s.sp.toNat % 16 = 0) :
    s.spAligned = true := by
  unfold Arm64.State.spAligned
  apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
  change (s.sp.toNat &&& 15) = 0
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem bv_caller_pc_step (base : BitVec 64) (k : Nat) :
    (base + BitVec.ofNat 64 (4 * k)) + 4#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
  bv_omega

theorem bv_sub_add_lt (sp0 : BitVec 64) (a b : Nat) (hb : b ≤ a) (ha : a ≤ sp0.toNat) :
    (sp0 - BitVec.ofNat 64 a) + BitVec.ofNat 64 b = sp0 - BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_add_toNat (by rw [bv_sub_toNat ha]; omega), bv_sub_toNat ha, bv_sub_toNat (by omega)]; omega

def evNoMem (base : BitVec 64) (idx : Nat) (low : BitVec 64)
    (tgt : Option (BitVec 64) := none) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * idx), low, [], tgt⟩

def evPairOff (write : Bool) (base : BitVec 64) (idx : Nat)
    (low addrBase off : BitVec 64) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * idx), low,
    [{ write := write, address := addrBase + off, bytes := 8 },
     { write := write, address := addrBase + off + 8#64, bytes := 8 }], none⟩

private def proSaveEvents (base sp0 : BitVec 64) : List Event :=
  let sp1 := sp0 - 208#64
  [ ⟨base + BitVec.ofNat 64 (4 * 0), sp0,
      [{ write := true, address := sp1, bytes := 8 },
       { write := true, address := sp1 + 8#64, bytes := 8 }], none⟩,
    evNoMem base 1 sp1,
    evPairOff true base 2 sp1 sp1 16#64,
    evPairOff true base 3 sp1 sp1 32#64,
    evPairOff true base 4 sp1 sp1 48#64,
    evPairOff true base 5 sp1 sp1 64#64,
    evPairOff true base 6 sp1 sp1 80#64,
    evNoMem base 7 sp1,
    evNoMem base 8 sp1 ]

private theorem bv_sub208_neg (sp0 : BitVec 64) : sp0 + 0xffffffffffffff30#64 = sp0 - 208#64 := by bv_omega

def callerEvAllowed (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (sp0 : BitVec 64) (ev : Event) : Prop :=
  (ev.target = none ∨ ev.target = some e.base ∨ ev.target = some (lantern_sha256_short.shaAddress e)) ∧
  (∀ acc ∈ ev.accesses, ∀ i < acc.bytes,
    stack e (acc.address + BitVec.ofNat 64 i) ∨
    image e (acc.address + BitVec.ofNat 64 i) ∨
    (acc.write = false ∧ spec.readable m a (acc.address + BitVec.ofNat 64 i)) ∨
    spec.writable m a (acc.address + BitVec.ofNat 64 i)) ∧
  (sp0 - ev.low).toNat ≤ 768

set_option maxHeartbeats 650000 in
theorem runSave
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (layout : HasLinkedCode e)
    (hadm : Admissible (argsList a) 768 (spec.readable m a) (spec.writable m a) e m) :
    ∃ s9 evs,
      DWalkSeg e.prog e.mkEvent 0 0 e.state s9 evs ∧
      evs = proSaveEvents (caller e) e.state.sp ∧
      evs.length = 9 ∧
      (∀ ev ∈ evs, callerEvAllowed e m a e.state.sp ev) ∧
      s9.status = .Running ∧
      s9.pc = (caller e) + BitVec.ofNat 64 (4 * 9) ∧
      s9.sp = e.state.sp - 208#64 ∧
      s9.readReg64 (.gpr 1#5) = addr a.leaf ∧
      s9.readReg64 (.gpr 9#5) = e.state.sp - 80#64 ∧
      s9.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s9.readReg64 (.gpr 19#5) = addr a.tree ∧
      s9.readReg64 (.gpr 29#5) = e.state.sp - 208#64 ∧
      s9.mem.read64 (e.state.sp - 208#64) = e.state.readReg64 (.gpr 29#5) ∧
      s9.mem.read64 (e.state.sp - 200#64) = e.state.readReg64 (.gpr 30#5) ∧
      (∀ k : Nat, 19 ≤ k → k ≤ 28 →
        s9.mem.read64 (e.state.sp - BitVec.ofNat 64 (208 - 8 * (k - 17))) = e.state.readReg64 (argReg k)) ∧
      (∀ p, s9.mem.perm p = e.state.mem.perm p ∧ (e.state.mem.isLazyFree p = false → s9.mem.isLazyFree p = false)) ∧
      (∀ p, ¬Within (e.state.sp.toNat - 208) 96 p → s9.mem.cells p = e.state.mem.cells p) ∧
      e.prog.CodeLoaded s9.mem ∧
      (shortProg e).CodeLoaded s9.mem ∧
      (Crypto.ARM64.Imported.program (lantern_sha256_short.shaAddress e)).CodeLoaded s9.mem := by
  let sp0 := e.state.sp
  have hspEq : e.state.sp = sp0 := rfl
  have hsb := hadm.stackBytes
  have hroom : 768 ≤ sp0.toNat := hadm.stackRoom
  have hspAlign : sp0.toNat % 16 = 0 := hadm.spAligned
  have hsub208 : (sp0 - 208#64).toNat = sp0.toNat - 208 := bv_sub_toNat (by omega)
  have hplaced := hadm.placed
  have hpc : e.state.pc = (caller e) + BitVec.ofNat 64 (4 * 0) := by simpa [caller] using hadm.pc
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.tree := by
    have h := hadm.argRegs 0 (by simp [argsList]); simpa [argsList, argReg] using h
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.leaf := by
    have h := hadm.argRegs 1 (by simp [argsList]); simpa [argsList, argReg] using h
  have hcw : ∀ k : Nat, 120 ≤ k → k ≤ 208 → e.state.mem.canWrite (sp0 - BitVec.ofNat 64 k) 8 = true := fun k hk1 hk2 =>
    Mem.canWrite8_of_canWrite1 _ _ (fun j hj => (hadm.stackPerm _ (stack_of_sub_range e hsb _
      (by rw [hspEq, bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega)
      (by rw [hspEq, bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega))).2)
  have hstkNotImg : ∀ p, stack e p → ¬image e p := fun p hp => (hadm.stackApart p hp).1
  have hspAl0 : e.state.spAligned = true := spAligned_of_mod16 e.state hspAlign
  -- i0: stp x29, x30, [sp, #-208]!
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hpc]; exact ((fetchCaller layout e.state hadm.loaded ⟨0, by decide⟩).trans (by change Arm64.decode 0xa9b37bfd#32 = _; rfl))
  obtain ⟨m1, hm1_def⟩ : ∃ m1, m1 = (e.state.mem.write64 (sp0 - 208#64) (e.state.readReg64 (.gpr 29#5))).write64
      (sp0 - 200#64) (e.state.readReg64 (.gpr 30#5)) := ⟨_, rfl⟩
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hs1_eq : s1 = ((e.state.writeReg64 .sp (sp0 - 208#64)).setMem m1).advancePC := by
    rw [hs1_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffff30#64)) e.state = _
    rw [exec_stp_sp_pre_x64 29#5 30#5 0xffffffffffffff30#64 e.state hspAl0
      (by change e.state.mem.canWrite (sp0 + 0xffffffffffffff30#64) 8 = true
          rw [bv_sub208_neg]; exact hcw 208 (by omega) (by omega))
      (by change e.state.mem.canWrite ((sp0 + 0xffffffffffffff30#64) + 8#64) 8 = true
          rw [bv_sub208_neg, bv_sub_add_lt sp0 208 8 (by omega) (by omega)]; exact hcw 200 (by omega) (by omega))]
    change ((e.state.writeReg64 .sp (sp0 + 0xffffffffffffff30#64)).setMem _).advancePC = _
    rw [bv_sub208_neg, bv_sub_add_lt sp0 208 8 (by omega) (by omega), ← hm1_def]; rfl
  have h1_run : s1.status = .Running := by rw [hs1_eq]; exact hadm.running
  have h1_pc : s1.pc = (caller e) + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_eq]; change e.state.pc + 4#64 = _; rw [hpc]; exact bv_caller_pc_step (caller e) 0
  have h1_sp : s1.sp = sp0 - 208#64 := by rw [hs1_eq]; rfl
  have h1_mem : s1.mem = m1 := by rw [hs1_eq]; rfl
  have h1_r : ∀ r : BitVec 5, s1.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := fun r => by
    rw [hs1_eq, readReg64_advancePC]; rfl
  have h1_out : ∀ p, ¬Within (sp0.toNat - 208) 96 p → s1.mem.cells p = e.state.mem.cells p := by
    intro p hp; rw [h1_mem, hm1_def]
    rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega))]
    exact cells_write64_outside e.state.mem _ _ _ (fun j hj heq => hp (by
      rw [heq]; unfold Within; rw [bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega))
  have h1_perm : ∀ p, s1.mem.perm p = e.state.mem.perm p ∧ (e.state.mem.isLazyFree p = false → s1.mem.isLazyFree p = false) := fun p => by
    rw [h1_mem, hm1_def]
    exact ⟨by rw [write64_perm, write64_perm], fun hlf => write64_isLazyFree _ _ _ _ (write64_isLazyFree _ _ _ _ hlf)⟩
  have hcl1 := preserveLoaded layout hplaced
    (fun p hp => h1_out p (fun hw => hstkNotImg p (stack_of_sub_range e hsb p (by rw [hspEq]; have := hw.1; omega) (by rw [hspEq]; have := hw.2; omega)) hp))
    hadm.loaded layout.shortLoaded layout.cryptoLoaded
  -- i1: mov x29, sp
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [h1_pc]; exact ((fetchCaller layout s1 hcl1.1 ⟨1, by decide⟩).trans (by change Arm64.decode 0x910003fd#32 = _; rfl))
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) (sp0 - 208#64)).advancePC := by
    rw [hs2_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) s1 = _
    rw [exec_addSub_add_noflags (.gpr 29#5) .sp 0#12 s1]; simp [show s1.readReg64 .sp = s1.sp from rfl, h1_sp]
  have h2_run : s2.status = .Running := by rw [hs2_eq]; exact h1_run
  have h2_pc : s2.pc = (caller e) + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_eq]; change s1.pc + 4#64 = _; rw [h1_pc]; exact bv_caller_pc_step (caller e) 1
  have h2_sp : s2.sp = sp0 - 208#64 := by rw [hs2_eq]; exact h1_sp
  have h2_mem : s2.mem = m1 := by rw [hs2_eq]; exact h1_mem
  have h2_r : ∀ r : BitVec 5, r ≠ 29#5 → s2.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := fun r hr => by
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr]; exact h1_r r
  have h2_al : s2.spAligned = true := spAligned_of_mod16 s2 (by rw [h2_sp, hsub208]; omega)
  have hcw_s2 : ∀ k : Nat, 120 ≤ k → k ≤ 192 → s2.mem.canWrite (sp0 - BitVec.ofNat 64 k) 8 = true := fun k hk1 hk2 =>
    canWrite8_of_perm_eq _ (fun j hj => by rw [h2_mem, ← h1_mem]; exact (h1_perm _).1) (hcw k hk1 (by omega))
  -- i2..i6: stp x19..x28
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [h2_mem, ← h1_mem, h2_pc]; exact ((fetchCaller layout s1 hcl1.1 ⟨2, by decide⟩).trans (by change Arm64.decode 0xa90153f3#32 = _; rfl))
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hs3_eq : s3 = (s2.setMem ((s2.mem.write64 (sp0 - 192#64) (e.state.readReg64 (argReg 19))).write64
      (sp0 - 184#64) (e.state.readReg64 (argReg 20)))).advancePC := by
    rw [hs3_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)) s2 = _
    rw [exec_stp_sp_off_x64 19#5 20#5 16#64 s2 h2_al
      (by rw [h2_sp, bv_sub_add_lt sp0 208 16 (by omega) (by omega)]; exact hcw_s2 192 (by omega) (by omega))
      (by rw [h2_sp, bv_sub_add_lt sp0 208 16 (by omega) (by omega), bv_sub_add_lt sp0 192 8 (by omega) (by omega)]; exact hcw_s2 184 (by omega) (by omega)),
      h2_sp, bv_sub_add_lt sp0 208 16 (by omega) (by omega), bv_sub_add_lt sp0 192 8 (by omega) (by omega),
      h2_r 19#5 (by decide), h2_r 20#5 (by decide)]; rfl
  have h3_r : ∀ r : BitVec 5, r ≠ 29#5 → s3.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := fun r hr => by rw [hs3_eq]; exact h2_r r hr
  have h3_run : s3.status = .Running := by rw [hs3_eq]; exact h2_run
  have h3_pc : s3.pc = (caller e) + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_eq]; change s2.pc + 4#64 = _; rw [h2_pc]; exact bv_caller_pc_step (caller e) 2
  have h3_sp : s3.sp = sp0 - 208#64 := by rw [hs3_eq]; exact h2_sp
  have h3_al : s3.spAligned = true := spAligned_of_mod16 s3 (by rw [h3_sp, hsub208]; omega)
  have h3_out : ∀ p, ¬Within (sp0.toNat - 208) 96 p → s3.mem.cells p = e.state.mem.cells p := by
    intro p hp; rw [hs3_eq]; change ((s2.mem.write64 _ _).write64 _ _).cells p = _
    rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega))]
    rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega))]
    rw [h2_mem, ← h1_mem]; exact h1_out p hp
  have h3_perm : ∀ p, s3.mem.perm p = e.state.mem.perm p ∧ (e.state.mem.isLazyFree p = false → s3.mem.isLazyFree p = false) := fun p => by
    rw [hs3_eq]; change ((s2.mem.write64 _ _).write64 _ _).perm p = _ ∧ _
    have h2p : s2.mem.perm p = e.state.mem.perm p ∧ (e.state.mem.isLazyFree p = false → s2.mem.isLazyFree p = false) := by
      rw [h2_mem, ← h1_mem]; exact h1_perm p
    exact ⟨by rw [write64_perm, write64_perm, h2p.1], fun hlf => write64_isLazyFree _ _ _ _ (write64_isLazyFree _ _ _ _ (h2p.2 hlf))⟩
  have hcl3 := preserveLoaded layout hplaced
    (fun p hp => h3_out p (fun hw => hstkNotImg p (stack_of_sub_range e hsb p (by rw [hspEq]; have := hw.1; omega) (by rw [hspEq]; have := hw.2; omega)) hp))
    hadm.loaded layout.shortLoaded layout.cryptoLoaded
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by rw [h3_pc]; exact ((fetchCaller layout s3 hcl3.1 ⟨3, by decide⟩).trans (by change Arm64.decode 0xa9025bf5#32 = _; rfl))
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hs4_eq : s4 = (s3.setMem ((s3.mem.write64 (sp0 - 176#64) (e.state.readReg64 (argReg 21))).write64
      (sp0 - 168#64) (e.state.readReg64 (argReg 22)))).advancePC := by
    rw [hs4_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 32#64)) s3 = _
    have h3_21 : s3.readReg64 (.gpr 21#5) = e.state.readReg64 (argReg 21) := h3_r 21#5 (by decide)
    have h3_22 : s3.readReg64 (.gpr 22#5) = e.state.readReg64 (argReg 22) := h3_r 22#5 (by decide)
    rw [exec_stp_sp_off_x64 21#5 22#5 32#64 s3 h3_al
      (by rw [h3_sp, bv_sub_add_lt sp0 208 32 (by omega) (by omega)]; exact canWrite8_of_perm_eq _ (fun _ _ => (h3_perm _).1) (hcw 176 (by omega) (by omega)))
      (by rw [h3_sp, bv_sub_add_lt sp0 208 32 (by omega) (by omega), bv_sub_add_lt sp0 176 8 (by omega) (by omega)]; exact canWrite8_of_perm_eq _ (fun _ _ => (h3_perm _).1) (hcw 168 (by omega) (by omega))),
      h3_sp, bv_sub_add_lt sp0 208 32 (by omega) (by omega), bv_sub_add_lt sp0 176 8 (by omega) (by omega), h3_21, h3_22]
  have h4_r : ∀ r : BitVec 5, r ≠ 29#5 → s4.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := fun r hr => by rw [hs4_eq]; exact h3_r r hr
  have h4_run : s4.status = .Running := by rw [hs4_eq]; exact h3_run
  have h4_pc : s4.pc = (caller e) + BitVec.ofNat 64 (4 * 4) := by
    rw [hs4_eq]; change s3.pc + 4#64 = _; rw [h3_pc]; exact bv_caller_pc_step (caller e) 3
  have h4_sp : s4.sp = sp0 - 208#64 := by rw [hs4_eq]; exact h3_sp
  have h4_al : s4.spAligned = true := spAligned_of_mod16 s4 (by rw [h4_sp, hsub208]; omega)
  have h4_out : ∀ p, ¬Within (sp0.toNat - 208) 96 p → s4.mem.cells p = e.state.mem.cells p := by
    intro p hp; rw [hs4_eq]; change ((s3.mem.write64 _ _).write64 _ _).cells p = _
    rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega))]
    rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega))]
    exact h3_out p hp
  have h4_perm : ∀ p, s4.mem.perm p = e.state.mem.perm p ∧ (e.state.mem.isLazyFree p = false → s4.mem.isLazyFree p = false) := fun p => by
    rw [hs4_eq]; change ((s3.mem.write64 _ _).write64 _ _).perm p = _ ∧ _
    exact ⟨by rw [write64_perm, write64_perm, (h3_perm p).1], fun hlf => write64_isLazyFree _ _ _ _ (write64_isLazyFree _ _ _ _ ((h3_perm p).2 hlf))⟩
  have hcl4 := preserveLoaded layout hplaced
    (fun p hp => h4_out p (fun hw => hstkNotImg p (stack_of_sub_range e hsb p (by rw [hspEq]; have := hw.1; omega) (by rw [hspEq]; have := hw.2; omega)) hp))
    hadm.loaded layout.shortLoaded layout.cryptoLoaded
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by rw [h4_pc]; exact ((fetchCaller layout s4 hcl4.1 ⟨4, by decide⟩).trans (by change Arm64.decode 0xa90363f7#32 = _; rfl))
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hs5_eq : s5 = (s4.setMem ((s4.mem.write64 (sp0 - 160#64) (e.state.readReg64 (argReg 23))).write64
      (sp0 - 152#64) (e.state.readReg64 (argReg 24)))).advancePC := by
    rw [hs5_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.stp .W64 (.gpr 23#5) (.gpr 24#5) (.Offset .sp 48#64)) s4 = _
    have h4_23 : s4.readReg64 (.gpr 23#5) = e.state.readReg64 (argReg 23) := h4_r 23#5 (by decide)
    have h4_24 : s4.readReg64 (.gpr 24#5) = e.state.readReg64 (argReg 24) := h4_r 24#5 (by decide)
    rw [exec_stp_sp_off_x64 23#5 24#5 48#64 s4 h4_al
      (by rw [h4_sp, bv_sub_add_lt sp0 208 48 (by omega) (by omega)]; exact canWrite8_of_perm_eq _ (fun _ _ => (h4_perm _).1) (hcw 160 (by omega) (by omega)))
      (by rw [h4_sp, bv_sub_add_lt sp0 208 48 (by omega) (by omega), bv_sub_add_lt sp0 160 8 (by omega) (by omega)]; exact canWrite8_of_perm_eq _ (fun _ _ => (h4_perm _).1) (hcw 152 (by omega) (by omega))),
      h4_sp, bv_sub_add_lt sp0 208 48 (by omega) (by omega), bv_sub_add_lt sp0 160 8 (by omega) (by omega), h4_23, h4_24]
  have h5_r : ∀ r : BitVec 5, r ≠ 29#5 → s5.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := fun r hr => by rw [hs5_eq]; exact h4_r r hr
  have h5_run : s5.status = .Running := by rw [hs5_eq]; exact h4_run
  have h5_pc : s5.pc = (caller e) + BitVec.ofNat 64 (4 * 5) := by
    rw [hs5_eq]; change s4.pc + 4#64 = _; rw [h4_pc]; exact bv_caller_pc_step (caller e) 4
  have h5_sp : s5.sp = sp0 - 208#64 := by rw [hs5_eq]; exact h4_sp
  have h5_al : s5.spAligned = true := spAligned_of_mod16 s5 (by rw [h5_sp, hsub208]; omega)
  have h5_out : ∀ p, ¬Within (sp0.toNat - 208) 96 p → s5.mem.cells p = e.state.mem.cells p := by
    intro p hp; rw [hs5_eq]; change ((s4.mem.write64 _ _).write64 _ _).cells p = _
    rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega))]
    rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega))]
    exact h4_out p hp
  have h5_perm : ∀ p, s5.mem.perm p = e.state.mem.perm p ∧ (e.state.mem.isLazyFree p = false → s5.mem.isLazyFree p = false) := fun p => by
    rw [hs5_eq]; change ((s4.mem.write64 _ _).write64 _ _).perm p = _ ∧ _
    exact ⟨by rw [write64_perm, write64_perm, (h4_perm p).1], fun hlf => write64_isLazyFree _ _ _ _ (write64_isLazyFree _ _ _ _ ((h4_perm p).2 hlf))⟩
  have hcl5 := preserveLoaded layout hplaced
    (fun p hp => h5_out p (fun hw => hstkNotImg p (stack_of_sub_range e hsb p (by rw [hspEq]; have := hw.1; omega) (by rw [hspEq]; have := hw.2; omega)) hp))
    hadm.loaded layout.shortLoaded layout.cryptoLoaded
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by rw [h5_pc]; exact ((fetchCaller layout s5 hcl5.1 ⟨5, by decide⟩).trans (by change Arm64.decode 0xa9046bf9#32 = _; rfl))
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have hs6_eq : s6 = (s5.setMem ((s5.mem.write64 (sp0 - 144#64) (e.state.readReg64 (argReg 25))).write64
      (sp0 - 136#64) (e.state.readReg64 (argReg 26)))).advancePC := by
    rw [hs6_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.stp .W64 (.gpr 25#5) (.gpr 26#5) (.Offset .sp 64#64)) s5 = _
    have h5_25 : s5.readReg64 (.gpr 25#5) = e.state.readReg64 (argReg 25) := h5_r 25#5 (by decide)
    have h5_26 : s5.readReg64 (.gpr 26#5) = e.state.readReg64 (argReg 26) := h5_r 26#5 (by decide)
    rw [exec_stp_sp_off_x64 25#5 26#5 64#64 s5 h5_al
      (by rw [h5_sp, bv_sub_add_lt sp0 208 64 (by omega) (by omega)]; exact canWrite8_of_perm_eq _ (fun _ _ => (h5_perm _).1) (hcw 144 (by omega) (by omega)))
      (by rw [h5_sp, bv_sub_add_lt sp0 208 64 (by omega) (by omega), bv_sub_add_lt sp0 144 8 (by omega) (by omega)]; exact canWrite8_of_perm_eq _ (fun _ _ => (h5_perm _).1) (hcw 136 (by omega) (by omega))),
      h5_sp, bv_sub_add_lt sp0 208 64 (by omega) (by omega), bv_sub_add_lt sp0 144 8 (by omega) (by omega), h5_25, h5_26]
  have h6_r : ∀ r : BitVec 5, r ≠ 29#5 → s6.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := fun r hr => by rw [hs6_eq]; exact h5_r r hr
  have h6_run : s6.status = .Running := by rw [hs6_eq]; exact h5_run
  have h6_pc : s6.pc = (caller e) + BitVec.ofNat 64 (4 * 6) := by
    rw [hs6_eq]; change s5.pc + 4#64 = _; rw [h5_pc]; exact bv_caller_pc_step (caller e) 5
  have h6_sp : s6.sp = sp0 - 208#64 := by rw [hs6_eq]; exact h5_sp
  have h6_al : s6.spAligned = true := spAligned_of_mod16 s6 (by rw [h6_sp, hsub208]; omega)
  have h6_out : ∀ p, ¬Within (sp0.toNat - 208) 96 p → s6.mem.cells p = e.state.mem.cells p := by
    intro p hp; rw [hs6_eq]; change ((s5.mem.write64 _ _).write64 _ _).cells p = _
    rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega))]
    rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega))]
    exact h5_out p hp
  have h6_perm : ∀ p, s6.mem.perm p = e.state.mem.perm p ∧ (e.state.mem.isLazyFree p = false → s6.mem.isLazyFree p = false) := fun p => by
    rw [hs6_eq]; change ((s5.mem.write64 _ _).write64 _ _).perm p = _ ∧ _
    exact ⟨by rw [write64_perm, write64_perm, (h5_perm p).1], fun hlf => write64_isLazyFree _ _ _ _ (write64_isLazyFree _ _ _ _ ((h5_perm p).2 hlf))⟩
  have hcl6 := preserveLoaded layout hplaced
    (fun p hp => h6_out p (fun hw => hstkNotImg p (stack_of_sub_range e hsb p (by rw [hspEq]; have := hw.1; omega) (by rw [hspEq]; have := hw.2; omega)) hp))
    hadm.loaded layout.shortLoaded layout.cryptoLoaded
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by rw [h6_pc]; exact ((fetchCaller layout s6 hcl6.1 ⟨6, by decide⟩).trans (by change Arm64.decode 0xa90573fb#32 = _; rfl))
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  have hs7_eq : s7 = (s6.setMem ((s6.mem.write64 (sp0 - 128#64) (e.state.readReg64 (argReg 27))).write64
      (sp0 - 120#64) (e.state.readReg64 (argReg 28)))).advancePC := by
    rw [hs7_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.stp .W64 (.gpr 27#5) (.gpr 28#5) (.Offset .sp 80#64)) s6 = _
    have h6_27 : s6.readReg64 (.gpr 27#5) = e.state.readReg64 (argReg 27) := h6_r 27#5 (by decide)
    have h6_28 : s6.readReg64 (.gpr 28#5) = e.state.readReg64 (argReg 28) := h6_r 28#5 (by decide)
    rw [exec_stp_sp_off_x64 27#5 28#5 80#64 s6 h6_al
      (by rw [h6_sp, bv_sub_add_lt sp0 208 80 (by omega) (by omega)]; exact canWrite8_of_perm_eq _ (fun _ _ => (h6_perm _).1) (hcw 128 (by omega) (by omega)))
      (by rw [h6_sp, bv_sub_add_lt sp0 208 80 (by omega) (by omega), bv_sub_add_lt sp0 128 8 (by omega) (by omega)]; exact canWrite8_of_perm_eq _ (fun _ _ => (h6_perm _).1) (hcw 120 (by omega) (by omega))),
      h6_sp, bv_sub_add_lt sp0 208 80 (by omega) (by omega), bv_sub_add_lt sp0 128 8 (by omega) (by omega), h6_27, h6_28]
  have h7_run : s7.status = .Running := by rw [hs7_eq]; exact h6_run
  have h7_pc : s7.pc = (caller e) + BitVec.ofNat 64 (4 * 7) := by
    rw [hs7_eq]; change s6.pc + 4#64 = _; rw [h6_pc]; exact bv_caller_pc_step (caller e) 6
  have h7_sp : s7.sp = sp0 - 208#64 := by rw [hs7_eq]; exact h6_sp
  have h7_out : ∀ p, ¬Within (sp0.toNat - 208) 96 p → s7.mem.cells p = e.state.mem.cells p := by
    intro p hp; rw [hs7_eq]; change ((s6.mem.write64 _ _).write64 _ _).cells p = _
    rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega))]
    rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega))]
    exact h6_out p hp
  have h7_perm : ∀ p, s7.mem.perm p = e.state.mem.perm p ∧ (e.state.mem.isLazyFree p = false → s7.mem.isLazyFree p = false) := fun p => by
    rw [hs7_eq]; change ((s6.mem.write64 _ _).write64 _ _).perm p = _ ∧ _
    exact ⟨by rw [write64_perm, write64_perm, (h6_perm p).1], fun hlf => write64_isLazyFree _ _ _ _ (write64_isLazyFree _ _ _ _ ((h6_perm p).2 hlf))⟩
  have hcl7 := preserveLoaded layout hplaced
    (fun p hp => h7_out p (fun hw => hstkNotImg p (stack_of_sub_range e hsb p (by rw [hspEq]; have := hw.1; omega) (by rw [hspEq]; have := hw.2; omega)) hp))
    hadm.loaded layout.shortLoaded layout.cryptoLoaded
  have h7_r : ∀ r : BitVec 5, r ≠ 29#5 → s7.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := fun r hr => by
    rw [hs7_eq]; exact h6_r r hr
  have h7_29 : s7.readReg64 (.gpr 29#5) = sp0 - 208#64 := by
    have h6_29 : s6.readReg64 (.gpr 29#5) = sp0 - 208#64 := by
      rw [hs6_eq]; change s5.readReg64 (.gpr 29#5) = _; rw [hs5_eq]; change s4.readReg64 (.gpr 29#5) = _
      rw [hs4_eq]; change s3.readReg64 (.gpr 29#5) = _; rw [hs3_eq]; change s2.readReg64 (.gpr 29#5) = _
      rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
    rw [hs7_eq]; exact h6_29
  -- i7: mov x19, x0
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by rw [h7_pc]; exact ((fetchCaller layout s7 hcl7.1 ⟨7, by decide⟩).trans (by change Arm64.decode 0xaa0003f3#32 = _; rfl))
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
  have hs8_eq : s8 = (s7.writeReg64 (.gpr 19#5) (addr a.tree)).advancePC := by
    rw [hs8_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) s7 = _
    rw [exec_orr_mov_64 (.gpr 19#5) (.gpr 0#5) s7, h7_r 0#5 (by decide), hx0]
  have h8_run : s8.status = .Running := by rw [hs8_eq]; exact h7_run
  have h8_pc : s8.pc = (caller e) + BitVec.ofNat 64 (4 * 8) := by
    rw [hs8_eq]; change s7.pc + 4#64 = _; rw [h7_pc]; exact bv_caller_pc_step (caller e) 7
  have h8_sp : s8.sp = sp0 - 208#64 := by rw [hs8_eq]; exact h7_sp
  have h8_mem : s8.mem = s7.mem := by rw [hs8_eq]; rfl
  -- i8: add x9, sp, #0x80
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by rw [h8_mem, h8_pc]; exact ((fetchCaller layout s7 hcl7.1 ⟨8, by decide⟩).trans (by change Arm64.decode 0x910203e9#32 = _; rfl))
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have hs9_eq : s9 = (s8.writeReg64 (.gpr 9#5) (sp0 - 80#64)).advancePC := by
    rw [hs9_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.addSubImm .W64 .ADD (.gpr 9#5) .sp 0x80#12 false) s8 = _
    rw [exec_addSub_add_noflags (.gpr 9#5) .sp 0x80#12 s8, show s8.readReg64 .sp = s8.sp from rfl, h8_sp,
      show (0x80#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 128 from rfl, bv_sub_add_lt sp0 208 128 (by omega) (by omega)]
  have hw8 : DWalkSeg e.prog e.mkEvent 0 0 s8 s9 [e.mkEvent i8 s8] :=
    .step h8_run hf8 (by simp [i8, Lantern.Models.ARM64.isReturn])
      (by rw [← hs9_def, depthAfter_not_call_ret i8 0 rfl rfl]; exact .refl 0 s9)
  have hw7 : DWalkSeg e.prog e.mkEvent 0 0 s7 s9 (e.mkEvent i7 s7 :: _) :=
    .step h7_run hf7 (by simp [i7, Lantern.Models.ARM64.isReturn])
      (by rw [← hs8_def, depthAfter_not_call_ret i7 0 rfl rfl]; exact hw8)
  have hw6 : DWalkSeg e.prog e.mkEvent 0 0 s6 s9 (e.mkEvent i6 s6 :: _) :=
    .step h6_run hf6 (by simp [i6, Lantern.Models.ARM64.isReturn])
      (by rw [← hs7_def, depthAfter_not_call_ret i6 0 rfl rfl]; exact hw7)
  have hw5 : DWalkSeg e.prog e.mkEvent 0 0 s5 s9 (e.mkEvent i5 s5 :: _) :=
    .step h5_run hf5 (by simp [i5, Lantern.Models.ARM64.isReturn])
      (by rw [← hs6_def, depthAfter_not_call_ret i5 0 rfl rfl]; exact hw6)
  have hw4 : DWalkSeg e.prog e.mkEvent 0 0 s4 s9 (e.mkEvent i4 s4 :: _) :=
    .step h4_run hf4 (by simp [i4, Lantern.Models.ARM64.isReturn])
      (by rw [← hs5_def, depthAfter_not_call_ret i4 0 rfl rfl]; exact hw5)
  have hw3 : DWalkSeg e.prog e.mkEvent 0 0 s3 s9 (e.mkEvent i3 s3 :: _) :=
    .step h3_run hf3 (by simp [i3, Lantern.Models.ARM64.isReturn])
      (by rw [← hs4_def, depthAfter_not_call_ret i3 0 rfl rfl]; exact hw4)
  have hw2 : DWalkSeg e.prog e.mkEvent 0 0 s2 s9 (e.mkEvent i2 s2 :: _) :=
    .step h2_run hf2 (by simp [i2, Lantern.Models.ARM64.isReturn])
      (by rw [← hs3_def, depthAfter_not_call_ret i2 0 rfl rfl]; exact hw3)
  have hw1 : DWalkSeg e.prog e.mkEvent 0 0 s1 s9 (e.mkEvent i1 s1 :: _) :=
    .step h1_run hf1 (by simp [i1, Lantern.Models.ARM64.isReturn])
      (by rw [← hs2_def, depthAfter_not_call_ret i1 0 rfl rfl]; exact hw2)
  have hw0 : DWalkSeg e.prog e.mkEvent 0 0 e.state s9
      [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4,
       e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7, e.mkEvent i8 s8] :=
    .step hadm.running hf0 (by simp [i0, Lantern.Models.ARM64.isReturn])
      (by rw [← hs1_def, depthAfter_not_call_ret i0 0 rfl rfl]; exact hw1)
  have h9_mem : s9.mem = s7.mem := by rw [hs9_eq]; exact h8_mem
  have hevs_eq9 : [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4,
      e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7, e.mkEvent i8 s8] = proSaveEvents (caller e) sp0 := by
    rw [layout.event]
    simp only [proSaveEvents, evPairOff, evNoMem, lantern_sha256_short.mkEvent, i0, i1, i2, i3, i4, i5, i6, i7, i8, dataAccesses,
      Arm64.evalAddrMode, hpc, h1_pc, h2_pc, h3_pc, h4_pc, h5_pc, h6_pc, h7_pc, h8_pc,
      h1_sp, h2_sp, h3_sp, h4_sp, h5_sp, h6_sp, h7_sp, h8_sp,
      show e.state.readReg64 .sp = sp0 from rfl, show s2.readReg64 .sp = s2.sp from rfl,
      show s3.readReg64 .sp = s3.sp from rfl, show s4.readReg64 .sp = s4.sp from rfl,
      show s5.readReg64 .sp = s5.sp from rfl, show s6.readReg64 .sp = s6.sp from rfl,
      bv_sub208_neg, Arm64.MemWidth.bytes]
    simp only [hspEq]
  refine ⟨s9, _, hw0, hevs_eq9, rfl, ?_, by rw [hs9_eq]; exact h8_run,
    by rw [hs9_eq]; change s8.pc + 4#64 = _; rw [h8_pc]; exact bv_caller_pc_step (caller e) 8,
    by rw [hs9_eq]; exact h8_sp,
    by rw [hs9_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs8_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), h7_r 1#5 (by decide), hx1],
    by rw [hs9_eq, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)],
    by rw [show argReg 18 = .gpr 18#5 from rfl, hs9_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs8_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact h7_r 18#5 (by decide),
    by rw [hs9_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs8_eq, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)],
    by rw [hs9_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs8_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), h7_29],
    ?_, ?_, ?_,
    by rw [h9_mem]; exact h7_perm, by rw [h9_mem]; exact h7_out,
    by rw [h9_mem]; exact hcl7.1, by rw [h9_mem]; exact hcl7.2.1, by rw [h9_mem]; exact hcl7.2.2⟩
  · intro ev hev
    have hlow0 : (sp0 - sp0).toNat ≤ 768 := by simp
    have hlow208 : (sp0 - (sp0 - 208#64)).toNat ≤ 768 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hsub208]; omega)), hsub208]; omega
    have hstk_off : ∀ a0 : BitVec 64, sp0.toNat - 208 ≤ a0.toNat → a0.toNat + 8 ≤ sp0.toNat - 112 →
        ∀ i < 8, stack e (a0 + BitVec.ofNat 64 i) := fun a0 ha1 ha2 i hi =>
      stack_of_sub_range e hsb _
        (by rw [hspEq, bv_add_toNat (by omega)]; omega)
        (by rw [hspEq, bv_add_toNat (by omega)]; omega)
    have hstk_acc0 : ∀ off i : Nat, off ≤ 200 → i < 8 →
        stack e (sp0 - 208#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := fun off i hoff hi =>
      stack_of_sub_range e hsb _
        (by rw [hspEq, bv_add_toNat (by rw [bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega),
          bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega)
        (by rw [hspEq, bv_add_toNat (by rw [bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega),
          bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega)
    have hstk_acc2 : ∀ off i : Nat, off ≤ 192 → i < 8 →
        stack e (sp0 - 208#64 + BitVec.ofNat 64 off + 8#64 + BitVec.ofNat 64 i) := fun off i hoff hi =>
      stack_of_sub_range e hsb _
        (by rw [hspEq, bv_add_toNat (by rw [bv_add_toNat (by rw [bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega),
            bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega),
          bv_add_toNat (by rw [bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega),
          bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega)
        (by rw [hspEq, bv_add_toNat (by rw [bv_add_toNat (by rw [bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega),
            bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega),
          bv_add_toNat (by rw [bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega),
          bv_add_toNat (by rw [hsub208]; omega), hsub208]; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [layout.event]; simp only [lantern_sha256_short.mkEvent, i0, dataAccesses, Arm64.evalAddrMode,
        show e.state.readReg64 .sp = sp0 from rfl, bv_sub208_neg, Arm64.MemWidth.bytes]
      refine ⟨Or.inl rfl, ?_, hlow0⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi
      · exact Or.inl (hstk_off _ (by rw [hsub208]) (by rw [hsub208]; omega) i hi)
      · exact Or.inl (hstk_acc0 8 i (by omega) hi)
    · rw [layout.event]; simp only [lantern_sha256_short.mkEvent, i1, dataAccesses, h1_sp]
      exact ⟨Or.inl rfl, by simp, hlow208⟩
    · rw [layout.event]; simp only [lantern_sha256_short.mkEvent, i2, dataAccesses, Arm64.evalAddrMode, h2_sp,
        show s2.readReg64 .sp = s2.sp from rfl, Arm64.MemWidth.bytes]
      refine ⟨Or.inl rfl, ?_, hlow208⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi
      · exact Or.inl (hstk_acc0 16 i (by omega) hi)
      · exact Or.inl (hstk_acc2 16 i (by omega) hi)
    · rw [layout.event]; simp only [lantern_sha256_short.mkEvent, i3, dataAccesses, Arm64.evalAddrMode, h3_sp,
        show s3.readReg64 .sp = s3.sp from rfl, Arm64.MemWidth.bytes]
      refine ⟨Or.inl rfl, ?_, hlow208⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi
      · exact Or.inl (hstk_acc0 32 i (by omega) hi)
      · exact Or.inl (hstk_acc2 32 i (by omega) hi)
    · rw [layout.event]; simp only [lantern_sha256_short.mkEvent, i4, dataAccesses, Arm64.evalAddrMode, h4_sp,
        show s4.readReg64 .sp = s4.sp from rfl, Arm64.MemWidth.bytes]
      refine ⟨Or.inl rfl, ?_, hlow208⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi
      · exact Or.inl (hstk_acc0 48 i (by omega) hi)
      · exact Or.inl (hstk_acc2 48 i (by omega) hi)
    · rw [layout.event]; simp only [lantern_sha256_short.mkEvent, i5, dataAccesses, Arm64.evalAddrMode, h5_sp,
        show s5.readReg64 .sp = s5.sp from rfl, Arm64.MemWidth.bytes]
      refine ⟨Or.inl rfl, ?_, hlow208⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi
      · exact Or.inl (hstk_acc0 64 i (by omega) hi)
      · exact Or.inl (hstk_acc2 64 i (by omega) hi)
    · rw [layout.event]; simp only [lantern_sha256_short.mkEvent, i6, dataAccesses, Arm64.evalAddrMode, h6_sp,
        show s6.readReg64 .sp = s6.sp from rfl, Arm64.MemWidth.bytes]
      refine ⟨Or.inl rfl, ?_, hlow208⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi
      · exact Or.inl (hstk_acc0 80 i (by omega) hi)
      · exact Or.inl (hstk_acc2 80 i (by omega) hi)
    · rw [layout.event]; simp only [lantern_sha256_short.mkEvent, i7, dataAccesses, h7_sp]
      exact ⟨Or.inl rfl, by simp, hlow208⟩
    · rw [layout.event]; simp only [lantern_sha256_short.mkEvent, i8, dataAccesses, h8_sp]
      exact ⟨Or.inl rfl, by simp, hlow208⟩
  · -- saved29
    rw [h9_mem]
    have hcell29 : ∀ j < 8, s7.mem.cells ((sp0 - 208#64) + BitVec.ofNat 64 j) = m1.cells ((sp0 - 208#64) + BitVec.ofNat 64 j) := by
      intro j hj
      have hnot : ∀ (aa : BitVec 64) (k : Nat), 120 ≤ k → k ≤ 192 → aa = sp0 - BitVec.ofNat 64 k →
          ∀ (mm : Arm64.Memory) (vv : BitVec 64), (mm.write64 aa vv).cells ((sp0 - 208#64) + BitVec.ofNat 64 j) = mm.cells ((sp0 - 208#64) + BitVec.ofNat 64 j) := by
        intro aa k hk1 hk2 haa mm vv; subst haa
        exact cells_write64_outside _ _ _ _ (fun i hi heq => by
          have ht := congrArg BitVec.toNat heq
          rw [bv_add_toNat (by rw [hsub208]; omega), hsub208, bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)] at ht; omega)
      rw [hs7_eq]; change ((s6.mem.write64 _ _).write64 _ _).cells _ = _
      rw [hnot _ 120 (by omega) (by omega) rfl, hnot _ 128 (by omega) (by omega) rfl,
        hs6_eq]; change ((s5.mem.write64 _ _).write64 _ _).cells _ = _
      rw [hnot _ 136 (by omega) (by omega) rfl, hnot _ 144 (by omega) (by omega) rfl,
        hs5_eq]; change ((s4.mem.write64 _ _).write64 _ _).cells _ = _
      rw [hnot _ 152 (by omega) (by omega) rfl, hnot _ 160 (by omega) (by omega) rfl,
        hs4_eq]; change ((s3.mem.write64 _ _).write64 _ _).cells _ = _
      rw [hnot _ 168 (by omega) (by omega) rfl, hnot _ 176 (by omega) (by omega) rfl,
        hs3_eq]; change ((s2.mem.write64 _ _).write64 _ _).cells _ = _
      rw [hnot _ 184 (by omega) (by omega) rfl, hnot _ 192 (by omega) (by omega) rfl, h2_mem]
    have hm1_29 : m1.read64 (sp0 - 208#64) = e.state.readReg64 (.gpr 29#5) := by
      rw [hm1_def]
      have hc2 : ∀ j < 8, (((e.state.mem.write64 (sp0 - 208#64) (e.state.readReg64 (.gpr 29#5))).write64
          (sp0 - 200#64) (e.state.readReg64 (.gpr 30#5))).cells ((sp0 - 208#64) + BitVec.ofNat 64 j)) =
          ((e.state.mem.write64 (sp0 - 208#64) (e.state.readReg64 (.gpr 29#5))).cells ((sp0 - 208#64) + BitVec.ofNat 64 j)) := by
        intro j hj; exact cells_write64_outside _ _ _ _ (fun i hi heq => by
          have ht := congrArg BitVec.toNat heq
          rw [bv_add_toNat (by rw [hsub208]; omega), hsub208, bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)] at ht; omega)
      rw [read64_of_cells_eq _ _ _ hc2, show sp0 - 208#64 = addr (sp0.toNat - 208) from by
        apply BitVec.eq_of_toNat_eq; rw [hsub208, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
        read64_write64_eq _ _ _ (by unfold Fits; omega)]
    rw [← hm1_29]; exact read64_of_cells_eq _ _ _ hcell29
  · -- saved30
    rw [h9_mem]
    have hcell30 : ∀ j < 8, s7.mem.cells ((sp0 - 200#64) + BitVec.ofNat 64 j) = m1.cells ((sp0 - 200#64) + BitVec.ofNat 64 j) := by
      intro j hj
      have h152 : (sp0 - 200#64).toNat = sp0.toNat - 200 := bv_sub_toNat (by omega)
      have hnot : ∀ (aa : BitVec 64) (k : Nat), 120 ≤ k → k ≤ 192 → aa = sp0 - BitVec.ofNat 64 k →
          ∀ (mm : Arm64.Memory) (vv : BitVec 64), (mm.write64 aa vv).cells ((sp0 - 200#64) + BitVec.ofNat 64 j) = mm.cells ((sp0 - 200#64) + BitVec.ofNat 64 j) := by
        intro aa k hk1 hk2 haa mm vv; subst haa
        exact cells_write64_outside _ _ _ _ (fun i hi heq => by
          have ht := congrArg BitVec.toNat heq
          rw [bv_add_toNat (by rw [h152]; omega), h152, bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)] at ht; omega)
      rw [hs7_eq]; change ((s6.mem.write64 _ _).write64 _ _).cells _ = _
      rw [hnot _ 120 (by omega) (by omega) rfl, hnot _ 128 (by omega) (by omega) rfl,
        hs6_eq]; change ((s5.mem.write64 _ _).write64 _ _).cells _ = _
      rw [hnot _ 136 (by omega) (by omega) rfl, hnot _ 144 (by omega) (by omega) rfl,
        hs5_eq]; change ((s4.mem.write64 _ _).write64 _ _).cells _ = _
      rw [hnot _ 152 (by omega) (by omega) rfl, hnot _ 160 (by omega) (by omega) rfl,
        hs4_eq]; change ((s3.mem.write64 _ _).write64 _ _).cells _ = _
      rw [hnot _ 168 (by omega) (by omega) rfl, hnot _ 176 (by omega) (by omega) rfl,
        hs3_eq]; change ((s2.mem.write64 _ _).write64 _ _).cells _ = _
      rw [hnot _ 184 (by omega) (by omega) rfl, hnot _ 192 (by omega) (by omega) rfl, h2_mem]
    have hm1_30 : m1.read64 (sp0 - 200#64) = e.state.readReg64 (.gpr 30#5) := by
      rw [hm1_def, show sp0 - 200#64 = addr (sp0.toNat - 200) from by
        apply BitVec.eq_of_toNat_eq; rw [bv_sub_toNat (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
        read64_write64_eq _ _ _ (by unfold Fits; omega)]
    rw [← hm1_30]; exact read64_of_cells_eq _ _ _ hcell30
  · -- saved 19..28
    intro k hk1 hk2
    rw [h9_mem]
    have hnot : ∀ (mA : Arm64.Memory) (aa bb : BitVec 64) (ka kb : Nat) (vv : BitVec 64),
        120 ≤ ka → ka ≤ 192 → 120 ≤ kb → kb ≤ 192 → ka ≠ kb → ka + 8 ≤ kb ∨ kb + 8 ≤ ka →
        aa = sp0 - BitVec.ofNat 64 ka → bb = sp0 - BitVec.ofNat 64 kb →
        (∀ j < 8, (mA.write64 aa vv).cells (bb + BitVec.ofNat 64 j) = mA.cells (bb + BitVec.ofNat 64 j)) := by
      intro mA aa bb ka kb vv hka1 hka2 hkb1 hkb2 _ hdisj haa hbb j hj; subst haa; subst hbb
      exact cells_write64_outside _ _ _ _ (fun i hi heq => by
        have ht := congrArg BitVec.toNat heq
        rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega),
          bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)] at ht; omega)
    have hrw64 : ∀ (mA : Arm64.Memory) (kk : Nat) (vv : BitVec 64), 120 ≤ kk → kk ≤ 192 →
        (mA.write64 (sp0 - BitVec.ofNat 64 kk) vv).read64 (sp0 - BitVec.ofNat 64 kk) = vv := by
      intro mA kk vv h1 h2
      rw [show sp0 - BitVec.ofNat 64 kk = addr (sp0.toNat - kk) from by
        apply BitVec.eq_of_toNat_eq; rw [bv_sub_toNat (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
        read64_write64_eq _ _ _ (by unfold Fits; omega)]
    have hm_after : ∀ (mA mB : Arm64.Memory) (k1 k2 kb : Nat) (v1 v2 : BitVec 64),
        120 ≤ k1 → k1 ≤ 192 → 120 ≤ k2 → k2 ≤ 192 → 120 ≤ kb → kb ≤ 192 →
        (k1 + 8 ≤ kb ∨ kb + 8 ≤ k1) → (k2 + 8 ≤ kb ∨ kb + 8 ≤ k2) →
        ((mA.write64 (sp0 - BitVec.ofNat 64 k1) v1).write64 (sp0 - BitVec.ofNat 64 k2) v2).read64 (sp0 - BitVec.ofNat 64 kb) =
          mA.read64 (sp0 - BitVec.ofNat 64 kb) := by
      intro mA _ k1 k2 kb v1 v2 a1 a2 b1 b2 c1 c2 d1 d2
      rw [read64_of_cells_eq _ _ _ (hnot _ _ _ k2 kb v2 b1 b2 c1 c2 (by omega) d2 rfl rfl)]
      exact read64_of_cells_eq _ _ _ (hnot _ _ _ k1 kb v1 a1 a2 c1 c2 (by omega) d1 rfl rfl)
    interval_cases k
    · -- 19 -> off 192
      rw [hs7_eq]; change ((s6.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s6.mem 128 120 192 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs6_eq]; change ((s5.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s5.mem 144 136 192 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs5_eq]; change ((s4.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s4.mem 160 152 192 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs4_eq]; change ((s3.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s3.mem 176 168 192 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs3_eq]; change ((s2.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [read64_of_cells_eq _ _ _ (hnot _ _ _ 184 192 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl),
        hrw64 _ 192 _ (by omega) (by omega)]
    · -- 20 -> off 184
      rw [hs7_eq]; change ((s6.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s6.mem 128 120 184 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs6_eq]; change ((s5.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s5.mem 144 136 184 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs5_eq]; change ((s4.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s4.mem 160 152 184 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs4_eq]; change ((s3.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s3.mem 176 168 184 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs3_eq]; change ((s2.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hrw64 _ 184 _ (by omega) (by omega)]
    · -- 21 -> off 176
      rw [hs7_eq]; change ((s6.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s6.mem 128 120 176 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs6_eq]; change ((s5.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s5.mem 144 136 176 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs5_eq]; change ((s4.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s4.mem 160 152 176 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs4_eq]; change ((s3.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [read64_of_cells_eq _ _ _ (hnot _ _ _ 168 176 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl),
        hrw64 _ 176 _ (by omega) (by omega)]
    · -- 22 -> off 168
      rw [hs7_eq]; change ((s6.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s6.mem 128 120 168 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs6_eq]; change ((s5.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s5.mem 144 136 168 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs5_eq]; change ((s4.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s4.mem 160 152 168 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs4_eq]; change ((s3.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hrw64 _ 168 _ (by omega) (by omega)]
    · -- 23 -> off 160
      rw [hs7_eq]; change ((s6.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s6.mem 128 120 160 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs6_eq]; change ((s5.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s5.mem 144 136 160 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs5_eq]; change ((s4.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [read64_of_cells_eq _ _ _ (hnot _ _ _ 152 160 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl),
        hrw64 _ 160 _ (by omega) (by omega)]
    · -- 24 -> off 152
      rw [hs7_eq]; change ((s6.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s6.mem 128 120 152 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs6_eq]; change ((s5.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s5.mem 144 136 152 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs5_eq]; change ((s4.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hrw64 _ 152 _ (by omega) (by omega)]
    · -- 25 -> off 144
      rw [hs7_eq]; change ((s6.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s6.mem 128 120 144 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs6_eq]; change ((s5.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [read64_of_cells_eq _ _ _ (hnot _ _ _ 136 144 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl),
        hrw64 _ 144 _ (by omega) (by omega)]
    · -- 26 -> off 136
      rw [hs7_eq]; change ((s6.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hm_after _ s6.mem 128 120 136 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hs6_eq]; change ((s5.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hrw64 _ 136 _ (by omega) (by omega)]
    · -- 27 -> off 128
      rw [hs7_eq]; change ((s6.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [read64_of_cells_eq _ _ _ (hnot _ _ _ 120 128 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) rfl rfl),
        hrw64 _ 128 _ (by omega) (by omega)]
    · -- 28 -> off 120
      rw [hs7_eq]; change ((s6.mem.write64 _ _).write64 _ _).read64 _ = _
      rw [hrw64 _ 120 _ (by omega) (by omega)]

private theorem addr_add_nat_eq (a k : Nat) :
    addr a + BitVec.ofNat 64 k = addr (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem cells_write64_outside_nat (m : Arm64.Memory) (dst p : Nat) (v : BitVec 64)
    (hDst : Fits dst 8) (hp : p < 2 ^ 64) (hdisj : p + 1 ≤ dst ∨ dst + 8 ≤ p) :
    (m.write64 (addr dst) v).cells (addr p) = m.cells (addr p) := by
  apply cells_write64_outside
  intro j hj heq
  rw [addr_add_nat_eq] at heq
  have ht := congrArg BitVec.toNat heq
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp,
    Nat.mod_eq_of_lt (by unfold Fits at hDst; omega : dst + j < 2 ^ 64)] at ht
  omega

private theorem bv64_pack_extract (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 0 8 = b0 ∧
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 8 8 = b1 ∧
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 16 8 = b2 ∧
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 24 8 = b3 ∧
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 32 8 = b4 ∧
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 40 8 = b5 ∧
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 48 8 = b6 ∧
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 56 8 = b7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
    split_ifs <;> first | omega | (rw [← BitVec.getLsbD_eq_getElem]; congr 1; omega)

private theorem read8_read64_lane (m : Arm64.Memory) (a k0 : Nat) (hk0 : k0 < 8) :
    (m.read64 (addr a)).extractLsb' (8 * k0) 8 = m.read8 (addr (a + k0)) := by
  have hread : m.read64 (addr a) =
      (m.read8 (addr a + 7#64) ++ m.read8 (addr a + 6#64) ++
       m.read8 (addr a + 5#64) ++ m.read8 (addr a + 4#64) ++
       m.read8 (addr a + 3#64) ++ m.read8 (addr a + 2#64) ++
       m.read8 (addr a + 1#64) ++ m.read8 (addr a + 0#64)) := rfl
  have hp := bv64_pack_extract (m.read8 (addr a + 0#64)) (m.read8 (addr a + 1#64))
    (m.read8 (addr a + 2#64)) (m.read8 (addr a + 3#64))
    (m.read8 (addr a + 4#64)) (m.read8 (addr a + 5#64))
    (m.read8 (addr a + 6#64)) (m.read8 (addr a + 7#64))
  rw [hread, ← addr_add_nat_eq a k0]
  rcases (by omega : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 4 ∨ k0 = 5 ∨ k0 = 6 ∨ k0 = 7) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2.1
  · exact hp.2.2.2.1
  · exact hp.2.2.2.2.1
  · exact hp.2.2.2.2.2.1
  · exact hp.2.2.2.2.2.2.1
  · exact hp.2.2.2.2.2.2.2

private theorem read8_write64_disj_nat (m : Arm64.Memory) (dst p : Nat) (v : BitVec 64)
    (hDst : Fits dst 8) (hp : p < 2 ^ 64) (hdisj : p + 1 ≤ dst ∨ dst + 8 ≤ p) :
    (m.write64 (addr dst) v).read8 (addr p) = m.read8 (addr p) := by
  simp only [Arm64.Memory.read8]
  rw [cells_write64_outside_nat m dst p v hDst hp hdisj]

private theorem exec_stp_gpr_x64 (rt1 rt2 rn : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hcw1 : s.mem.canWrite (s.readReg64 (.gpr rn) + off) 8 = true)
    (hcw2 : s.mem.canWrite (s.readReg64 (.gpr rn) + off + 8#64) 8 = true) :
    Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) off)) s =
      (s.setMem ((s.mem.write64 (s.readReg64 (.gpr rn) + off) (s.readReg64 (.gpr rt1))).write64
        (s.readReg64 (.gpr rn) + off + 8#64) (s.readReg64 (.gpr rt2)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr rn) off) = true := rfl
  have hev : Arm64.evalAddrMode s (.Offset (.gpr rn) off) = (s.readReg64 (.gpr rn) + off, none) := rfl
  have hcw : (s.mem.canWrite (s.readReg64 (.gpr rn) + off) 8 &&
      s.mem.canWrite (s.readReg64 (.gpr rn) + off + 8#64) 8) = true := by
    rw [hcw1, hcw2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem exec_ldp_gpr_x64 (rt1 rt2 rn : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hcr1 : s.mem.canRead (s.readReg64 (.gpr rn) + off) 8 = true)
    (hcr2 : s.mem.canRead (s.readReg64 (.gpr rn) + off + 8#64) 8 = true) :
    Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) off)) s =
      ((s.writeReg64 (.gpr rt1) (s.mem.read64 (s.readReg64 (.gpr rn) + off))).writeReg64
        (.gpr rt2) (s.mem.read64 (s.readReg64 (.gpr rn) + off + 8#64))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr rn) off) = true := rfl
  have hev : Arm64.evalAddrMode s (.Offset (.gpr rn) off) = (s.readReg64 (.gpr rn) + off, none) := rfl
  have hcr : (s.mem.canRead (s.readReg64 (.gpr rn) + off) 8 &&
      s.mem.canRead (s.readReg64 (.gpr rn) + off + 8#64) 8) = true := by
    rw [hcr1, hcr2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized]
  rfl

private theorem allNoLazyFree_of_eq (m1 m2 : Arm64.Memory) (p : BitVec 64) (n : Nat)
    (hl : ∀ j < n, m1.isLazyFree (p + BitVec.ofNat 64 j) = false → m2.isLazyFree (p + BitVec.ofNat 64 j) = false)
    (h : m1.allNoLazyFree p n = true) : m2.allNoLazyFree p n = true := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    unfold Arm64.Memory.allNoLazyFree at h ⊢
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    have h0 := hl 0 (Nat.zero_lt_succ n) (by simpa using h.1)
    refine ⟨by simpa using h0, ih (p + 1#64) (fun j hj => ?_) h.2⟩
    rw [BitVec.add_assoc]; rw [show (1#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (j + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact hl (j + 1) (Nat.succ_lt_succ hj)

theorem canRead8_of_perm_eq {m1 m2 : Arm64.Memory} (a : BitVec 64)
    (hp : ∀ j < 8, m2.perm (a + BitVec.ofNat 64 j) = m1.perm (a + BitVec.ofNat 64 j))
    (hl : ∀ j < 8, m1.isLazyFree (a + BitVec.ofNat 64 j) = false → m2.isLazyFree (a + BitVec.ofNat 64 j) = false)
    (h : m1.canRead a 8 = true) : m2.canRead a 8 = true := by
  unfold Arm64.Memory.canRead at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  exact ⟨allPerm_of_eq m1 m2 _ a 8 hp h.1, allNoLazyFree_of_eq m1 m2 a 8 hl h.2⟩

private theorem exec_ldp_stp16
    (e : Contract.Env) (layout : HasLinkedCode e) (s : Arm64.State)
    (hcl : e.prog.CodeLoaded s.mem)
    (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hshortCl : (shortProg e).CodeLoaded s.mem)
    (hcryptoCl : (Crypto.ARM64.Imported.program (lantern_sha256_short.shaAddress e)).CodeLoaded s.mem)
    (dstAddr srcAddr : Nat) (off : Nat)
    (hdstNotImg : ∀ p, Within (dstAddr + off) 16 p → ¬image e p)
    (k : Fin 57) (hk : k.val + 1 < 57)
    (dstR srcR : BitVec 5)
    (hdst_ne_16 : dstR ≠ 16#5) (hdst_ne_17 : dstR ≠ 17#5)
    (hsrc_ne_16 : srcR ≠ 16#5) (hsrc_ne_17 : srcR ≠ 17#5)
    (hdst_val : s.readReg64 (.gpr dstR) = addr dstAddr)
    (hsrc_val : s.readReg64 (.gpr srcR) = addr srcAddr)
    (h_c0 : Arm64.decode (linkedArr (shortImm e))[k.val]! = some (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr srcR) (BitVec.ofNat 64 off)) : Arm64.Instr))
    (h_c1 : Arm64.decode (linkedArr (shortImm e))[k.val + 1]! = some (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr dstR) (BitVec.ofNat 64 off)) : Arm64.Instr))
    (hrun : s.status = .Running)
    (hpc : s.pc = (caller e) + BitVec.ofNat 64 (4 * k.val))
    (hcr0 : s.mem.canRead (addr (srcAddr + off)) 8 = true)
    (hcr8 : s.mem.canRead (addr (srcAddr + off + 8)) 8 = true)
    (hcw0 : s.mem.canWrite (addr (dstAddr + off)) 8 = true)
    (hcw8 : s.mem.canWrite (addr (dstAddr + off + 8)) 8 = true)
    (hdst_fit : Fits (dstAddr + off) 16) :
    ∃ s1 s2,
      DWalkSeg e.prog e.mkEvent 0 0 s s2
        [e.mkEvent (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr srcR) (BitVec.ofNat 64 off)) : Arm64.Instr) s, e.mkEvent (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr dstR) (BitVec.ofNat 64 off)) : Arm64.Instr) s1] ∧
      s1.sp = s.sp ∧
      s2.status = .Running ∧
      s2.pc = (caller e) + BitVec.ofNat 64 (4 * (k.val + 2)) ∧
      s2.sp = s.sp ∧
      s2.pstate = s.pstate ∧
      (∀ r : BitVec 5, r ≠ 16#5 → r ≠ 17#5 → s2.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      (∀ p, s2.mem.perm p = s.mem.perm p ∧ (s.mem.isLazyFree p = false → s2.mem.isLazyFree p = false)) ∧
      (∀ p, ¬Within (dstAddr + off) 16 p → s2.mem.cells p = s.mem.cells p) ∧
      (∀ j, j < 16 → s2.mem.read8 (addr (dstAddr + off + j)) = s.mem.read8 (addr (srcAddr + off + j))) ∧
      e.prog.CodeLoaded s2.mem ∧
      (shortProg e).CodeLoaded s2.mem ∧
      (Crypto.ARM64.Imported.program (lantern_sha256_short.shaAddress e)).CodeLoaded s2.mem ∧
      s1.readReg64 (.gpr srcR) = addr srcAddr ∧ s1.readReg64 (.gpr dstR) = addr dstAddr ∧
      s1.pc = (caller e) + BitVec.ofNat 64 (4 * (k.val + 1)) := by
  have hcodePres (mem : Arm64.Memory)
      (changed : ∀ p, ¬Within (dstAddr + off) 16 p → mem.cells p = s.mem.cells p) :=
    preserveLoaded layout hplaced
      (fun p hp => changed p (fun dst => hdstNotImg p dst hp)) hcl hshortCl hcryptoCl
  have hpc_step (j : Nat) :
      (caller e) + BitVec.ofNat 64 (4 * j) + 4#64 = (caller e) + BitVec.ofNat 64 (4 * (j + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  -- Step 0: ldp x16, x17, [srcR, #off]
  have hs_off0 : s.readReg64 (.gpr srcR) + BitVec.ofNat 64 off = addr (srcAddr + off) := by
    rw [hsrc_val, addr_add_nat_eq]
  have hs_off8 : s.readReg64 (.gpr srcR) + BitVec.ofNat 64 off + 8#64 = addr (srcAddr + off + 8) := by
    rw [hs_off0, addr_add_nat_eq (srcAddr + off) 8]
  have hf0 : e.prog.fetchMem s.mem s.pc = some (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr srcR) (BitVec.ofNat 64 off)) : Arm64.Instr) := by
    rw [hpc]; exact (fetchCaller layout s hcl k).trans h_c0
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = e.prog.evalInst (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr srcR) (BitVec.ofNat 64 off)) : Arm64.Instr) s := ⟨_, rfl⟩
  have hs1_eq : s1 = ((s.writeReg64 (.gpr 16#5) (s.mem.read64 (addr (srcAddr + off)))).writeReg64
      (.gpr 17#5) (s.mem.read64 (addr (srcAddr + off + 8)))).advancePC := by
    rw [hs1_def, layout.program, linkedProg, evalInst_ofWords]
    rw [exec_ldp_gpr_x64 _ _ _ _ s (by rw [hs_off0]; exact hcr0) (by rw [hs_off8]; exact hcr8),
      hs_off8, hs_off0]
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hrun
  have hs1_pc : s1.pc = (caller e) + BitVec.ofNat 64 (4 * (k.val + 1)) := by
    rw [hs1_eq]; change s.pc + 4#64 = _; rw [hpc, hpc_step]
  have hs1_sp : s1.sp = s.sp := by rw [hs1_eq]; rfl
  have hs1_mem : s1.mem = s.mem := by rw [hs1_eq]; rfl
  have hs1_ps : s1.pstate = s.pstate := by rw [hs1_eq]; rfl
  have hs1_r : ∀ r : BitVec 5, r ≠ 16#5 → r ≠ 17#5 → s1.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    intro r h16 h17; rw [hs1_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ _ _ _ h17, writeReg64_readReg64_diff _ _ _ _ h16]
  have hs1_r16 : s1.readReg64 (.gpr 16#5) = s.mem.read64 (addr (srcAddr + off)) := by
    rw [hs1_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]
  have hs1_r17 : s1.readReg64 (.gpr 17#5) = s.mem.read64 (addr (srcAddr + off + 8)) := by
    rw [hs1_eq, readReg64_advancePC]
    rw [writeReg64_readReg64_same _ _ (by decide)]
  have hs1_srcR : s1.readReg64 (.gpr srcR) = addr srcAddr :=
    (hs1_r srcR hsrc_ne_16 hsrc_ne_17).trans hsrc_val
  have hs1_dstR : s1.readReg64 (.gpr dstR) = addr dstAddr :=
    (hs1_r dstR hdst_ne_16 hdst_ne_17).trans hdst_val
  -- Step 1: stp x16, x17, [dstR, #off]
  have hd_off0 : s1.readReg64 (.gpr dstR) + BitVec.ofNat 64 off = addr (dstAddr + off) := by
    rw [hs1_dstR, addr_add_nat_eq]
  have hd_off8 : s1.readReg64 (.gpr dstR) + BitVec.ofNat 64 off + 8#64 = addr (dstAddr + off + 8) := by
    rw [hd_off0, addr_add_nat_eq (dstAddr + off) 8]
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr dstR) (BitVec.ofNat 64 off)) : Arm64.Instr) := by
    rw [hs1_mem, hs1_pc]; exact (fetchCaller layout s hcl ⟨k.val + 1, hk⟩).trans h_c1
  obtain ⟨m2, hm2_def⟩ : ∃ m2, m2 = (s.mem.write64 (addr (dstAddr + off)) (s.mem.read64 (addr (srcAddr + off)))).write64
    (addr (dstAddr + off + 8)) (s.mem.read64 (addr (srcAddr + off + 8))) := ⟨_, rfl⟩
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = e.prog.evalInst (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr dstR) (BitVec.ofNat 64 off)) : Arm64.Instr) s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.setMem m2).advancePC := by
    rw [hs2_def, layout.program, linkedProg, evalInst_ofWords]
    rw [exec_stp_gpr_x64 _ _ _ _ s1 (by rw [hs1_mem, hd_off0]; exact hcw0) (by rw [hs1_mem, hd_off8]; exact hcw8),
      hs1_mem, hd_off8, hd_off0, hs1_r16, hs1_r17, ← hm2_def]
  have hs2_mem : s2.mem = m2 := by rw [hs2_eq]; rfl
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = (caller e) + BitVec.ofNat 64 (4 * (k.val + 2)) := by
    rw [hs2_eq]; change s1.pc + 4#64 = _; rw [hs1_pc, hpc_step]
  have hs2_sp : s2.sp = s.sp := by rw [hs2_eq]; exact hs1_sp
  have hs2_ps : s2.pstate = s.pstate := by rw [hs2_eq]; exact hs1_ps
  have hs2_r : ∀ r : BitVec 5, r ≠ 16#5 → r ≠ 17#5 → s2.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    intro r h16 h17; rw [hs2_eq]; exact hs1_r r h16 h17
  have hs2_outside : ∀ p, ¬Within (dstAddr + off) 16 p → s2.mem.cells p = s.mem.cells p := by
    intro p hp; rw [hs2_mem, hm2_def]
    have hp_lt : p.toNat < 2 ^ 64 := p.isLt
    have hp_eq : p = addr p.toNat := by apply BitVec.eq_of_toNat_eq; simp [addr]
    rw [hp_eq]
    rw [cells_write64_outside_nat _ (dstAddr + off + 8) p.toNat _ (by unfold Fits at hdst_fit ⊢; omega) hp_lt
          (by unfold Within at hp; omega),
        cells_write64_outside_nat _ (dstAddr + off) p.toNat _ (by unfold Fits at hdst_fit ⊢; omega) hp_lt
          (by unfold Within at hp; omega)]
  have hs2_perm : ∀ p, s2.mem.perm p = s.mem.perm p ∧ (s.mem.isLazyFree p = false → s2.mem.isLazyFree p = false) := by
    intro p; rw [hs2_mem, hm2_def]
    exact ⟨by rw [write64_perm, write64_perm],
           fun hlf => write64_isLazyFree _ _ _ _ (write64_isLazyFree _ _ _ _ hlf)⟩
  have hs2_copied : ∀ j, j < 16 → s2.mem.read8 (addr (dstAddr + off + j)) = s.mem.read8 (addr (srcAddr + off + j)) := by
    intro j hj; rw [hs2_mem, hm2_def]
    by_cases h8 : j < 8
    · rw [read8_write64_disj_nat _ (dstAddr + off + 8) (dstAddr + off + j) _
            (by unfold Fits at hdst_fit ⊢; omega) (by unfold Fits at hdst_fit; omega) (by omega),
          read8_write64_byte _ (dstAddr + off) (by unfold Fits at hdst_fit ⊢; omega) _ j h8,
          read8_read64_lane s.mem (srcAddr + off) j h8]
    · rw [show dstAddr + off + j = (dstAddr + off + 8) + (j - 8) by omega,
          show srcAddr + off + j = (srcAddr + off + 8) + (j - 8) by omega,
          read8_write64_byte _ (dstAddr + off + 8) (by unfold Fits at hdst_fit ⊢; omega) _ (j - 8) (by omega),
          read8_read64_lane s.mem (srcAddr + off + 8) (j - 8) (by omega)]
  have hcl2 := hcodePres s2.mem hs2_outside
  have hnr0 : ¬(Lantern.Models.ARM64.isReturn (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr srcR) (BitVec.ofNat 64 off)) : Arm64.Instr) = true ∧ (0 : Nat) = 0) := by
    simp [Lantern.Models.ARM64.isReturn]
  have hnr1 : ¬(Lantern.Models.ARM64.isReturn (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr dstR) (BitVec.ofNat 64 off)) : Arm64.Instr) = true ∧ (0 : Nat) = 0) := by
    simp [Lantern.Models.ARM64.isReturn]
  have hd0 : depthAfter (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr srcR) (BitVec.ofNat 64 off)) : Arm64.Instr) 0 = 0 := by
    exact depthAfter_not_call_ret _ 0 (by simp [Lantern.Models.ARM64.isCall]) (by simp [Lantern.Models.ARM64.isReturn])
  have hd1 : depthAfter (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr dstR) (BitVec.ofNat 64 off)) : Arm64.Instr) 0 = 0 := by
    exact depthAfter_not_call_ret _ 0 (by simp [Lantern.Models.ARM64.isCall]) (by simp [Lantern.Models.ARM64.isReturn])
  have hw1 : DWalkSeg e.prog e.mkEvent 0 0 s1 s2 [e.mkEvent (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr dstR) (BitVec.ofNat 64 off)) : Arm64.Instr) s1] :=
    .step hs1_run hf1 hnr1 (by rw [← hs2_def, hd1]; exact .refl 0 s2)
  have hwalk : DWalkSeg e.prog e.mkEvent 0 0 s s2
      [e.mkEvent (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr srcR) (BitVec.ofNat 64 off)) : Arm64.Instr) s, e.mkEvent (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr dstR) (BitVec.ofNat 64 off)) : Arm64.Instr) s1] :=
    .step hrun hf0 hnr0 (by rw [← hs1_def, hd0]; exact hw1)
  exact ⟨s1, s2, hwalk, hs1_sp, hs2_run, hs2_pc, hs2_sp, hs2_ps, hs2_r, hs2_perm, hs2_outside,
    hs2_copied, hcl2.1, hcl2.2.1, hcl2.2.2, hs1_srcR, hs1_dstR, hs1_pc⟩


theorem exec_copy32
    (e : Contract.Env) (layout : HasLinkedCode e) (s : Arm64.State)
    (hcl : e.prog.CodeLoaded s.mem)
    (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hshortCl : (shortProg e).CodeLoaded s.mem)
    (hcryptoCl : (Crypto.ARM64.Imported.program (lantern_sha256_short.shaAddress e)).CodeLoaded s.mem)
    (dstAddr srcAddr : Nat)
    (hdstNotImg : ∀ p, Within dstAddr 32 p → ¬image e p)
    (k : Fin 57) (hk : k.val + 3 < 57)
    (dstR srcR : BitVec 5)
    (hdst_ne_16 : dstR ≠ 16#5) (hdst_ne_17 : dstR ≠ 17#5)
    (hsrc_ne_16 : srcR ≠ 16#5) (hsrc_ne_17 : srcR ≠ 17#5)
    (hdst_val : s.readReg64 (.gpr dstR) = addr dstAddr)
    (hsrc_val : s.readReg64 (.gpr srcR) = addr srcAddr)
    (h_c0 : Arm64.decode (linkedArr (shortImm e))[k.val]! = some (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr srcR) 0#64) : Arm64.Instr))
    (h_c1 : Arm64.decode (linkedArr (shortImm e))[k.val + 1]! = some (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr dstR) 0#64) : Arm64.Instr))
    (h_c2 : Arm64.decode (linkedArr (shortImm e))[k.val + 2]! = some (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr srcR) 16#64) : Arm64.Instr))
    (h_c3 : Arm64.decode (linkedArr (shortImm e))[k.val + 3]! = some (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr dstR) 16#64) : Arm64.Instr))
    (hrun : s.status = .Running)
    (hpc : s.pc = (caller e) + BitVec.ofNat 64 (4 * k.val))
    (hcr0 : s.mem.canRead (addr srcAddr) 8 = true)
    (hcr8 : s.mem.canRead (addr (srcAddr + 8)) 8 = true)
    (hcr16 : s.mem.canRead (addr (srcAddr + 16)) 8 = true)
    (hcr24 : s.mem.canRead (addr (srcAddr + 24)) 8 = true)
    (hcw0 : s.mem.canWrite (addr dstAddr) 8 = true)
    (hcw8 : s.mem.canWrite (addr (dstAddr + 8)) 8 = true)
    (hcw16 : s.mem.canWrite (addr (dstAddr + 16)) 8 = true)
    (hcw24 : s.mem.canWrite (addr (dstAddr + 24)) 8 = true)
    (hsrc_fit : Fits srcAddr 32) (hdst_fit : Fits dstAddr 32)
    (hdisj : dstAddr + 32 ≤ srcAddr ∨ srcAddr + 32 ≤ dstAddr) :
    ∃ s1 s2 s3 s4,
      DWalkSeg e.prog e.mkEvent 0 0 s s4
        [e.mkEvent (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr srcR) 0#64) : Arm64.Instr) s, e.mkEvent (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr dstR) 0#64) : Arm64.Instr) s1,
         e.mkEvent (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr srcR) 16#64) : Arm64.Instr) s2, e.mkEvent (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr dstR) 16#64) : Arm64.Instr) s3] ∧
      s1.sp = s.sp ∧ s2.sp = s.sp ∧ s3.sp = s.sp ∧
      s4.status = .Running ∧
      s4.pc = (caller e) + BitVec.ofNat 64 (4 * (k.val + 4)) ∧
      s4.sp = s.sp ∧
      s4.pstate = s.pstate ∧
      (∀ r : BitVec 5, r ≠ 16#5 → r ≠ 17#5 → s4.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      (∀ p, s4.mem.perm p = s.mem.perm p ∧ (s.mem.isLazyFree p = false → s4.mem.isLazyFree p = false)) ∧
      (∀ p, ¬Within dstAddr 32 p → s4.mem.cells p = s.mem.cells p) ∧
      (∀ j, j < 32 → s4.mem.read8 (addr (dstAddr + j)) = s.mem.read8 (addr (srcAddr + j))) ∧
      e.prog.CodeLoaded s4.mem ∧
      (shortProg e).CodeLoaded s4.mem ∧
      (Crypto.ARM64.Imported.program (lantern_sha256_short.shaAddress e)).CodeLoaded s4.mem ∧
      s1.readReg64 (.gpr srcR) = addr srcAddr ∧ s1.readReg64 (.gpr dstR) = addr dstAddr ∧
      s2.readReg64 (.gpr srcR) = addr srcAddr ∧ s2.readReg64 (.gpr dstR) = addr dstAddr ∧
      s3.readReg64 (.gpr srcR) = addr srcAddr ∧ s3.readReg64 (.gpr dstR) = addr dstAddr ∧
      s1.pc = (caller e) + BitVec.ofNat 64 (4 * (k.val + 1)) ∧
      s2.pc = (caller e) + BitVec.ofNat 64 (4 * (k.val + 2)) ∧
      s3.pc = (caller e) + BitVec.ofNat 64 (4 * (k.val + 3)) := by
  obtain ⟨s1, s2, hw01, hs1_sp, hs2_run, hs2_pc, hs2_sp, hs2_ps, hs2_r, hs2_perm, hs2_out,
      hs2_copied, hcl2, hshort2, hcrypto2, hs1_src, hs1_dst, hs1_pc⟩ :=
    exec_ldp_stp16 e layout s hcl hplaced hshortCl hcryptoCl dstAddr srcAddr 0
      (fun p hp => hdstNotImg p (by unfold Within at hp ⊢; omega))
      k (by omega) dstR srcR hdst_ne_16 hdst_ne_17 hsrc_ne_16 hsrc_ne_17 hdst_val hsrc_val
      h_c0 h_c1 hrun hpc (by simpa using hcr0) (by simpa using hcr8)
      (by simpa using hcw0) (by simpa using hcw8) (by unfold Fits at hdst_fit ⊢; omega)
  have hs2_src : s2.readReg64 (.gpr srcR) = addr srcAddr := (hs2_r srcR hsrc_ne_16 hsrc_ne_17).trans hsrc_val
  have hs2_dst : s2.readReg64 (.gpr dstR) = addr dstAddr := (hs2_r dstR hdst_ne_16 hdst_ne_17).trans hdst_val
  have hcr16_2 : s2.mem.canRead (addr (srcAddr + 16)) 8 = true :=
    canRead8_of_perm_eq _ (fun j hj => (hs2_perm _).1) (fun j hj => (hs2_perm _).2) hcr16
  have hcr24_2 : s2.mem.canRead (addr (srcAddr + 24)) 8 = true :=
    canRead8_of_perm_eq _ (fun j hj => (hs2_perm _).1) (fun j hj => (hs2_perm _).2) hcr24
  have hcw16_2 : s2.mem.canWrite (addr (dstAddr + 16)) 8 = true :=
    canWrite8_of_perm_eq _ (fun j hj => (hs2_perm _).1) hcw16
  have hcw24_2 : s2.mem.canWrite (addr (dstAddr + 24)) 8 = true :=
    canWrite8_of_perm_eq _ (fun j hj => (hs2_perm _).1) hcw24
  obtain ⟨s3, s4, hw23, hs3_sp, hs4_run, hs4_pc, hs4_sp, hs4_ps, hs4_r, hs4_perm, hs4_out,
      hs4_copied, hcl4, hshort4, hcrypto4, hs3_src, hs3_dst, hs3_pc⟩ :=
    exec_ldp_stp16 e layout s2 hcl2 hplaced hshort2 hcrypto2 dstAddr srcAddr 16
      (fun p hp => hdstNotImg p (by unfold Within at hp ⊢; omega))
      ⟨k.val + 2, by omega⟩ (by omega) dstR srcR hdst_ne_16 hdst_ne_17 hsrc_ne_16 hsrc_ne_17 hs2_dst hs2_src
      h_c2 h_c3 hs2_run hs2_pc hcr16_2 (by simpa [Nat.add_assoc] using hcr24_2)
      hcw16_2 (by simpa [Nat.add_assoc] using hcw24_2) (by unfold Fits at hdst_fit ⊢; omega)
  refine ⟨s1, s2, s3, s4, hw01.trans hw23, hs1_sp, hs2_sp, hs3_sp.trans hs2_sp, hs4_run, hs4_pc,
    hs4_sp.trans hs2_sp, hs4_ps.trans hs2_ps,
    fun r h16 h17 => (hs4_r r h16 h17).trans (hs2_r r h16 h17),
    fun p => ⟨(hs4_perm p).1.trans (hs2_perm p).1, fun hlf => (hs4_perm p).2 ((hs2_perm p).2 hlf)⟩,
    fun p hp => (hs4_out p (by unfold Within at hp ⊢; omega)).trans
      (hs2_out p (by unfold Within at hp ⊢; omega)),
    ?_, hcl4, hshort4, hcrypto4, hs1_src, hs1_dst, hs2_src, hs2_dst, hs3_src, hs3_dst, hs1_pc, hs2_pc, hs3_pc⟩
  intro j hj
  by_cases h16 : j < 16
  · have hno : ¬Within (dstAddr + 16) 16 (addr (dstAddr + j)) := by
      unfold Within addr; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by unfold Fits at hdst_fit; omega)]; omega
    have hc4 := hs4_out _ hno
    have h8 : s4.mem.read8 (addr (dstAddr + j)) = s2.mem.read8 (addr (dstAddr + j)) := by
      simp [Arm64.Memory.read8, hc4]
    simpa [Nat.add_zero] using h8.trans (hs2_copied j h16)
  · have hno : ¬Within (dstAddr + 0) 16 (addr (srcAddr + j)) := by
      unfold Within addr; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by unfold Fits at hsrc_fit; omega)]; omega
    have hc2 := hs2_out _ hno
    have h8 : s2.mem.read8 (addr (srcAddr + j)) = s.mem.read8 (addr (srcAddr + j)) := by
      simp [Arm64.Memory.read8, hc2]
    rw [show dstAddr + j = dstAddr + 16 + (j - 16) by omega,
        show srcAddr + j = srcAddr + 16 + (j - 16) by omega]
    exact (hs4_copied (j - 16) (by omega)).trans (by simpa [show srcAddr + 16 + (j - 16) = srcAddr + j by omega] using h8)


private theorem exec_movz_64 (rd : Arm64.Reg) (imm16 : BitVec 16) (s : Arm64.State) :
    Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.moveWide .W64 .MOVZ rd imm16 0) s =
      (s.writeReg64 rd (imm16.zeroExtend 64)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg]

private def lengthValue : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 9#5) 64#16 0

private def lengthStore : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset .sp 192#64)

/-- Initialize the distinct aligned pointer passed as short SHA's second argument. -/
theorem runLength (e : Contract.Env) (layout : HasLinkedCode e) (s : Arm64.State)
    (cl : e.prog.CodeLoaded s.mem)
    (running : s.status = .Running) (pc : s.pc = caller e + 52#64)
    (align : s.spAligned = true) (writable : s.mem.canWrite (s.sp + 192#64) 8 = true) :
    let first := (s.writeReg64 (.gpr 9#5) 64#64).advancePC
    let final := (first.setMem (s.mem.write64 (s.sp + 192#64) 64#64)).advancePC
    DWalkSeg e.prog e.mkEvent 0 0 s final
      [evNoMem (caller e) 13 s.sp,
       ⟨caller e + 56#64, s.sp, [⟨true, s.sp + 192#64, 8⟩], none⟩] ∧
      final.pc = caller e + 60#64 ∧ final.sp = s.sp ∧ final.status = .Running ∧
      (∀ r : BitVec 5, r ≠ 9#5 → final.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro first final
  have f1 : e.prog.fetchMem s.mem s.pc = some lengthValue := by
    rw [pc]
    exact (fetchCaller layout s cl ⟨13, by decide⟩).trans
      (by change Arm64.decode 0xd2800809#32 = _; rfl)
  have p1 : first.pc = caller e + 56#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have f2 : e.prog.fetchMem first.mem first.pc = some lengthStore := by
    rw [p1]
    exact (fetchCaller layout s cl ⟨14, by decide⟩).trans
      (by change Arm64.decode 0xf90063e9#32 = _; rfl)
  have step1 : e.prog.evalInst lengthValue s = first := by
    rw [layout.program, linkedProg, evalInst_ofWords]
    exact exec_movz_64 (.gpr 9#5) 64#16 s
  have step2 : e.prog.evalInst lengthStore first = final := by
    rw [layout.program, linkedProg, evalInst_ofWords]
    have read : first.readReg64 (.gpr 9#5) = 64#64 := by
      change ((s.writeReg64 (.gpr 9#5) 64#64).advancePC).readReg64 (.gpr 9#5) = _
      rw [readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
    have isAligned : Arm64.checkAddrSPAligned first (.Offset .sp 192#64) = true := align
    have address : Arm64.evalAddrMode first (.Offset .sp 192#64) = (s.sp + 192#64, none) := rfl
    simp only [lengthStore, Arm64.execInstWithSvc, Arm64.execStr, isAligned, address,
      Arm64.MemWidth.bytes, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show first.mem = s.mem from rfl, writable, Arm64.Memory.writeSized,
      read]
    rfl
  have ev1 : e.mkEvent lengthValue s = evNoMem (caller e) 13 s.sp := by
    rw [layout.event]
    simp [lantern_sha256_short.mkEvent, lengthValue, evNoMem, dataAccesses, pc]
  have ev2 : e.mkEvent lengthStore first =
      ⟨caller e + 56#64, s.sp, [⟨true, s.sp + 192#64, 8⟩], none⟩ := by
    rw [layout.event]
    simp only [lantern_sha256_short.mkEvent, lengthStore, dataAccesses, p1, Arm64.evalAddrMode,
      show first.sp = s.sp from rfl, show first.readReg64 .sp = s.sp from rfl, Arm64.MemWidth.bytes]
  refine ⟨?_, ?_, rfl, running, ?_⟩
  · rw [← ev1, ← ev2]
    exact .step running f1 (by decide) (by
      rw [step1]
      exact .step running f2 (by decide) (by rw [step2]; exact .refl 0 final))
  · change first.pc + 4#64 = _
    rw [p1, BitVec.add_assoc]; rfl
  · intro r h
    change ((first.setMem _).advancePC).readReg64 (.gpr r) = _
    rw [readReg64_advancePC]
    change ((s.writeReg64 (.gpr 9#5) 64#64).advancePC).readReg64 (.gpr r) = _
    rw [readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ h]

private theorem exec_ldr_gpr_x64 (rt rn : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hcr : s.mem.canRead (s.readReg64 (.gpr rn) + off) 8 = true) :
    Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 (s.readReg64 (.gpr rn) + off))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr rn) off) = true := rfl
  have hev : Arm64.evalAddrMode s (.Offset (.gpr rn) off) = (s.readReg64 (.gpr rn) + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized]
  rfl

private theorem exec_str_gpr_x64 (rt rn : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hcw : s.mem.canWrite (s.readReg64 (.gpr rn) + off) 8 = true) :
    Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr rn) + off) (s.readReg64 (.gpr rt)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr rn) off) = true := rfl
  have hev : Arm64.evalAddrMode s (.Offset (.gpr rn) off) = (s.readReg64 (.gpr rn) + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem holdsU64_write64 (m : Arm64.Memory) (a : Nat) (v : Nat) (hfit : Fits a 8) (hv : v < 2 ^ 64) :
    HoldsU64 (fun p => (m.write64 (addr a) (BitVec.ofNat 64 v)).read8 p) a v := by
  refine ⟨hv, ?_⟩
  rw [← read64_toNat_eq_u64At (m.write64 (addr a) (BitVec.ofNat 64 v)) _ (fun _ => rfl) a,
    read64_write64_eq m a (BitVec.ofNat 64 v) hfit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

private def evSingleOff (write : Bool) (base : BitVec 64) (idx : Nat)
    (low addrBase off : BitVec 64) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * idx), low,
    [{ write := write, address := addrBase + off, bytes := 8 }], none⟩

def copy32Events (base sp0 dst src : BitVec 64) (k : Nat) : List Event :=
  let sp1 := sp0 - 208#64
  [ evPairOff false base k sp1 src 0#64,
    evPairOff true base (k + 1) sp1 dst 0#64,
    evPairOff false base (k + 2) sp1 src 16#64,
    evPairOff true base (k + 3) sp1 dst 16#64 ]

def proEvents (base sp0 : BitVec 64) (a : Args) : List Event :=
  let sp1 := sp0 - 208#64
  proSaveEvents base sp0 ++
  copy32Events base sp0 (addr (sp0.toNat - 80)) (addr a.leaf) 9 ++
  [ evNoMem base 13 sp1,
    evSingleOff true base 14 sp1 sp1 192#64,
    evSingleOff false base 15 sp1 (addr a.tree) 0#64,
    evNoMem base 16 sp1,
    evSingleOff true base 17 sp1 (addr a.tree) 0#64,
    evNoMem base 18 sp1 ]

theorem bv_sub_sub_208 (sp0 : BitVec 64) : sp0 - (sp0 - 208#64) = 208#64 := by bv_omega
theorem read8_of_cells_eq (m1 m2 : Arm64.Memory) (p : BitVec 64)
    (h : m1.cells p = m2.cells p) : m1.read8 p = m2.read8 p := by
  simp only [Arm64.Memory.read8, h]

theorem addr_add_nat_toNat (x i : Nat) (h : x + i < 2 ^ 64) :
    (addr x + BitVec.ofNat 64 i).toNat = x + i := by
  rw [bv_add_toNat (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
    addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem addr_add2_nat_toNat (x k i : Nat) (h : x + k + i < 2 ^ 64) :
    (addr x + BitVec.ofNat 64 k + BitVec.ofNat 64 i).toNat = x + k + i := by
  rw [bv_add_toNat (by rw [addr_add_nat_toNat x k (by omega)]; omega),
    addr_add_nat_toNat x k (by omega)]

theorem addr_add3_nat_toNat (x k j i : Nat) (h : x + k + j + i < 2 ^ 64) :
    (addr x + BitVec.ofNat 64 k + BitVec.ofNat 64 j + BitVec.ofNat 64 i).toNat = x + k + j + i := by
  rw [bv_add_toNat (by rw [addr_add2_nat_toNat x k j (by omega)]; omega),
    addr_add2_nat_toNat x k j (by omega)]

private def i9  : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 1#5) 0#64)

private def i10 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 9#5) 0#64)

private def i11 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 1#5) 16#64)

private def i12 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 9#5) 16#64)

private def i13 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 20#5) (.Offset (.gpr 19#5) 0#64)

private def i14 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 20#5) (.gpr 20#5) 1#12 false

private def i15 : Arm64.Instr := .str .X64 (.gpr 20#5) (.Offset (.gpr 19#5) 0#64)

private def i16 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 21#5) 0#16 0

theorem readLE_congr (m1 m2 : Lantern.Reference.Memory) (a n : Nat)
    (hm : ∀ j < n, m1 (addr (a + j)) = m2 (addr (a + j))) :
    readLE m1 a n = readLE m2 a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold readLE byteAt
    rw [show m1 (addr a) = m2 (addr a) from by simpa using hm 0 (by omega), ih (a + 1) (fun j hj => by simpa [Nat.add_assoc] using hm (1 + j) (by omega))]

structure LoopInv (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (branch : Vector Root MERKLE_DEPTH) (size level rem : Nat) (node : Root) (s : Arm64.State)
    (atIndex : Nat := 19) : Prop where
  sizeLt : size < 2 ^ 64
  run : s.status = .Running
  pc : s.pc = (caller e) + BitVec.ofNat 64 (4 * atIndex)
  sp : s.sp = e.state.sp - 208#64
  x18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)
  x19 : s.readReg64 (.gpr 19#5) = addr a.tree
  x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 size
  x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 level
  x29 : s.readReg64 (.gpr 29#5) = e.state.sp - 208#64
  saved29 : s.mem.read64 (e.state.sp - 208#64) = e.state.readReg64 (.gpr 29#5)
  saved30 : s.mem.read64 (e.state.sp - 200#64) = e.state.readReg64 (.gpr 30#5)
  saved : ∀ k : Nat, 19 ≤ k → k ≤ 28 →
    s.mem.read64 (e.state.sp - BitVec.ofNat 64 (208 - 8 * (k - 17))) = e.state.readReg64 (argReg k)
  nodeHolds : HoldsRoot (fun p => s.mem.read8 p) (e.state.sp.toNat - 80) node
  lengthHolds : HoldsU64 (fun p => s.mem.read8 p) (e.state.sp.toNat - 16) 64
  sizeHolds : HoldsU64 (fun p => s.mem.read8 p) a.tree (expectedSize m a.tree)
  branchHolds : ∀ i : Fin MERKLE_DEPTH, HoldsRoot (fun p => s.mem.read8 p) (a.tree + 8 + 32 * i.val) branch[i]
  perm : ∀ p, s.mem.perm p = e.state.mem.perm p ∧ (e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false)
  out : ∀ p, ¬stack e p → ¬Within a.tree TREE_BYTES p → s.mem.cells p = e.state.mem.cells p
  cl : e.prog.CodeLoaded s.mem
  short : (shortProg e).CodeLoaded s.mem
  cr : (Crypto.ARM64.Imported.program (lantern_sha256_short.shaAddress e)).CodeLoaded s.mem

set_option maxHeartbeats 1000000 in
theorem runPrologue
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (layout : HasLinkedCode e) (hent : entry m a)
    (hadm : Admissible (argsList a) 768 (spec.readable m a) (spec.writable m a) e m) :
    ∃ s17 evs,
      DWalkSeg e.prog e.mkEvent 0 0 e.state s17 evs ∧
      evs = proEvents (caller e) e.state.sp a ∧
      evs.length = 19 ∧
      (∀ ev ∈ evs, callerEvAllowed e m a e.state.sp ev) ∧
      LoopInv e m a (readBranch m a.tree) (expectedSize m a.tree) 0 40 (rootAt m a.leaf) s17 := by
  let sp0 := e.state.sp
  have hspEq : e.state.sp = sp0 := rfl
  have hsb := hadm.stackBytes
  have hroom : 768 ≤ sp0.toNat := hadm.stackRoom
  have hplaced := hadm.placed
  have hstkNotImg : ∀ p, stack e p → ¬image e p := fun p hp => (hadm.stackApart p hp).1
  have htree_fit : Fits a.tree TREE_BYTES := hent.2.1
  have hleaf_fit : Fits a.leaf 32 := hent.2.2.2.1
  have htree_nat : a.tree + 1288 ≤ 2 ^ 64 := by unfold Fits TREE_BYTES MERKLE_DEPTH at htree_fit; exact htree_fit
  have hleaf_bound : a.leaf + 32 ≤ 2 ^ 64 := hleaf_fit
  have hapart_tl : Apart a.tree TREE_BYTES a.leaf 32 := hent.2.2.2.2
  have hsub80 : (sp0 - 80#64).toNat = sp0.toNat - 80 := bv_sub_toNat (by omega)
  have hdst_eq : sp0 - 80#64 = addr (sp0.toNat - 80) := by
    apply BitVec.eq_of_toNat_eq; rw [hsub80, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hstk_disj_leaf : sp0.toNat - 80 + 32 ≤ a.leaf ∨ a.leaf + 32 ≤ sp0.toNat - 80 := by
    by_contra hcon
    have hlt1 : a.leaf < sp0.toNat := by omega
    have hlt2 : sp0.toNat - 80 < a.leaf + 32 := by omega
    let qNat := max (sp0.toNat - 80) a.leaf
    have hq_stk : stack e (addr qNat) := stack_of_sub_range e hsb (addr qNat)
      (by rw [hspEq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [qNat]; omega)]; omega)
      (by rw [hspEq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [qNat]; omega)]; omega)
    have hq_rd : spec.readable m a (addr qNat) := Or.inr (by
      unfold Within addr; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by dsimp [qNat]; omega)]; omega)
    exact (hadm.stackApart (addr qNat) hq_stk).2.1 hq_rd
  have hstk_disj_tree : ∀ p, Within (sp0.toNat - 80) 32 p → ¬Within a.tree TREE_BYTES p := fun p hp ht =>
    (hadm.stackApart p (stack_of_sub_range e hsb p (by rw [hspEq]; exact Nat.le_trans (by omega) hp.1) (by rw [hspEq]; have := hp.2; omega))).2.2 ht
  obtain ⟨s9, evs9, hw09, hevs9_eq, hlen9, hall9, h9_run, h9_pc, h9_sp, h9_x1, h9_x9, h9_x18, h9_x19, h9_x29,
      h9_s29, h9_s30, h9_sav, h9_perm, h9_out, h9_cl, h9_short, h9_cr⟩ :=
    runSave e m a layout hadm
  have hcr_leaf : ∀ off : Nat, off ≤ 24 → s9.mem.canRead (addr (a.leaf + off)) 8 = true := fun off hoff =>
    canRead8_of_perm_eq _ (fun j hj => (h9_perm _).1) (fun j hj => (h9_perm _).2)
      (Mem.canRead8_of_canRead1 _ _ (fun j hj => hadm.readPerm _ (Or.inr (by
        unfold Within; rw [bv_add_toNat (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
          addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))))
  have hcw_dst : ∀ off : Nat, off ≤ 24 → s9.mem.canWrite (addr (sp0.toNat - 80 + off)) 8 = true := fun off hoff =>
    canWrite8_of_perm_eq _ (fun j hj => (h9_perm _).1)
      (Mem.canWrite8_of_canWrite1 _ _ (fun j hj => (hadm.stackPerm _ (stack_of_sub_range e hsb _
        (by rw [hspEq, bv_add_toNat (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
            addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [hspEq, bv_add_toNat (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
            addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))).2))
  obtain ⟨s10, s11, s12, copyEnd, hw9_13, hs10_sp, hs11_sp, hs12_sp, copyRun, copyPC, copySP, _, copyRegs,
      copyPerm, copyOut, copyBytes, copyCL, copyShort, copyCR, hs10_1, hs10_9, hs11_1, hs11_9, hs12_1, hs12_9,
      hs10_pc, hs11_pc, hs12_pc⟩ :=
    exec_copy32 e layout s9 h9_cl hplaced h9_short h9_cr (sp0.toNat - 80) a.leaf
      (fun p hp => hstkNotImg p (stack_of_sub_range e hsb p (by rw [hspEq]; exact Nat.le_trans (by omega) hp.1) (by rw [hspEq]; have := hp.2; omega)))
      ⟨9, by decide⟩ (by decide) 9#5 1#5 (by decide) (by decide) (by decide) (by decide)
      (by rw [h9_x9, hdst_eq]) h9_x1
      (by change Arm64.decode 0xa9404430#32 = _; rfl)
      (by change Arm64.decode 0xa9004530#32 = _; rfl)
      (by change Arm64.decode 0xa9414430#32 = _; rfl)
      (by change Arm64.decode 0xa9014530#32 = _; rfl)
      h9_run h9_pc
      (by simpa using hcr_leaf 0 (by omega)) (hcr_leaf 8 (by omega)) (hcr_leaf 16 (by omega)) (hcr_leaf 24 (by omega))
      (by simpa using hcw_dst 0 (by omega)) (hcw_dst 8 (by omega)) (hcw_dst 16 (by omega)) (hcw_dst 24 (by omega))
      hleaf_fit (by unfold Fits; omega) hstk_disj_leaf
  have copyFrame : copyEnd.sp = sp0 - 208#64 := copySP.trans h9_sp
  have lengthAddr : copyEnd.sp + 192#64 = addr (sp0.toNat - 16) := by
    have sub : (sp0 - 208#64).toNat = sp0.toNat - 208 := bv_sub_toNat (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [copyFrame, bv_add_toNat (by rw [sub]; omega), sub, addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have canStore : copyEnd.mem.canWrite (copyEnd.sp + 192#64) 8 = true := by
    rw [lengthAddr]
    apply canWrite8_of_perm_eq _
      (fun j hj => (copyPerm _).1.trans (h9_perm _).1)
    apply Mem.canWrite8_of_canWrite1
    intro j hj
    apply (hadm.stackPerm _ ?_).2
    apply stack_of_sub_range e hsb <;> rw [hspEq, addr_add_nat_toNat _ _ (by omega)] <;> omega
  have copyAlign : copyEnd.spAligned = true := by
    apply spAligned_of_mod16
    have aligned := hadm.spAligned
    rw [copyFrame, bv_sub_toNat (by omega)]
    change sp0.toNat % 16 = 0 at aligned
    omega
  let first := (copyEnd.writeReg64 (.gpr 9#5) 64#64).advancePC
  let s13 := (first.setMem (copyEnd.mem.write64 (copyEnd.sp + 192#64) 64#64)).advancePC
  obtain ⟨hwLength, h13_pc, hspSame, h13_run, lengthRegs⟩ :=
    runLength e layout copyEnd copyCL copyRun copyPC copyAlign canStore
  have hmLength : s13.mem = copyEnd.mem.write64 (addr (sp0.toNat - 16)) 64#64 := by
    change copyEnd.mem.write64 (copyEnd.sp + 192#64) 64#64 = _
    rw [lengthAddr]
  have h13_sp : s13.sp = s9.sp := hspSame.trans copySP
  have h13_r (r : BitVec 5) (h16 : r ≠ 16#5) (h17 : r ≠ 17#5) (h9 : r ≠ 9#5) :
      s13.readReg64 (.gpr r) = s9.readReg64 (.gpr r) :=
    (lengthRegs r h9).trans (copyRegs r h16 h17)
  have hlengthOut (p : Lantern.Reference.Address) (apart : ¬Within (sp0.toNat - 16) 8 p) :
      s13.mem.cells p = copyEnd.mem.cells p := by
    have identify : addr p.toNat = p := BitVec.eq_of_toNat_eq (by simp [addr])
    rw [hmLength]; conv_lhs => rw [← identify]
    rw [cells_write64_outside_nat _ _ _ _ (by unfold Fits; omega) p.isLt
      (by unfold Within at apart; omega), identify]
  have h13_out (p : Lantern.Reference.Address) (notNode : ¬Within (sp0.toNat - 80) 32 p)
      (notLength : ¬Within (sp0.toNat - 16) 8 p) :
      s13.mem.cells p = s9.mem.cells p :=
    (hlengthOut p notLength).trans (copyOut p notNode)
  have h13_perm (p : Lantern.Reference.Address) : s13.mem.perm p = s9.mem.perm p ∧
      (s9.mem.isLazyFree p = false → s13.mem.isLazyFree p = false) := by
    rw [hmLength]
    exact ⟨(write64_perm _ _ _ _).trans (copyPerm p).1,
      fun h => write64_isLazyFree _ _ _ _ ((copyPerm p).2 h)⟩
  obtain ⟨h13_cl, _, _⟩ := preserveLoaded layout hplaced
    (fun p hp => hlengthOut p (fun hl =>
      hstkNotImg p (stack_of_sub_range e hsb p (by rw [hspEq]; have := hl.1; omega)
        (by rw [hspEq]; have := hl.2; omega)) hp))
    copyCL copyShort copyCR
  have h13_cop (j : Nat) (hj : j < 32) :
      s13.mem.read8 (addr (sp0.toNat - 80 + j)) = s9.mem.read8 (addr (a.leaf + j)) := by
    rw [hmLength, read8_write64_disj_nat _ _ _ _ (by unfold Fits; omega) (by omega) (by omega)]
    exact copyBytes j hj
  have h13_out_full : ∀ p, ¬Within (sp0.toNat - 208) 208 p → s13.mem.cells p = e.state.mem.cells p := by
    intro p hp; unfold Within at hp; rw [hspEq] at h9_out
    exact (h13_out p (fun hw => hp (by unfold Within at hw; exact ⟨by omega, by omega⟩))
      (fun hw => hp (by unfold Within at hw; exact ⟨by omega, by omega⟩))).trans
      (h9_out p (fun hw => hp (by unfold Within at hw; exact ⟨by omega, by omega⟩)))
  have h13_perm_full : ∀ p, s13.mem.perm p = e.state.mem.perm p ∧
      (e.state.mem.isLazyFree p = false → s13.mem.isLazyFree p = false) := fun p =>
    ⟨(h13_perm p).1.trans (h9_perm p).1, fun hlf => (h13_perm p).2 ((h9_perm p).2 hlf)⟩
  -- i13: ldr x20, [x19, #0]
  have h13_x19 : s13.readReg64 (.gpr 19#5) = addr a.tree := (h13_r 19#5 (by decide) (by decide) (by decide)).trans h9_x19
  have h13_sp_eq : s13.sp = sp0 - 208#64 := h13_sp.trans h9_sp
  have h13_tree_cells : ∀ j < 8, s13.mem.cells (addr a.tree + BitVec.ofNat 64 j) = e.state.mem.cells (addr a.tree + BitVec.ofNat 64 j) := by
    intro j hj; apply h13_out_full
    intro hw; exact (hadm.stackApart _ (stack_of_sub_range e hsb _ (by rw [hspEq]; exact Nat.le_trans (by omega) hw.1) (by rw [hspEq]; have := hw.2; omega))).2.2
      (by change Within a.tree TREE_BYTES _; unfold Within; rw [addr_add_nat_eq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold TREE_BYTES MERKLE_DEPTH; omega)
  have hcr_tree : s13.mem.canRead (s13.readReg64 (.gpr 19#5) + 0#64) 8 = true := by
    rw [h13_x19, BitVec.add_zero]
    exact canRead8_of_perm_eq _ (fun j hj => (h13_perm_full _).1) (fun j hj => (h13_perm_full _).2)
      (Mem.canRead8_of_canRead1 _ _ (fun j hj => (hadm.writePerm _ (by
        change Within a.tree TREE_BYTES _; unfold Within
        rw [addr_add_nat_eq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold TREE_BYTES MERKLE_DEPTH; omega)).1))
  have hf13 : e.prog.fetchMem s13.mem s13.pc = some i13 := by rw [h13_pc]; exact ((fetchCaller layout s13 h13_cl ⟨15, by decide⟩).trans (by change Arm64.decode 0xf9400274#32 = _; rfl))
  obtain ⟨s14, hs14_def⟩ : ∃ s14, s14 = e.prog.evalInst i13 s13 := ⟨_, rfl⟩
  have h13_read_tree : s13.mem.read64 (addr a.tree) = BitVec.ofNat 64 (u64At m a.tree) := by
    rw [read64_of_cells_eq _ e.state.mem _ h13_tree_cells]
    apply BitVec.eq_of_toNat_eq
    have hlt := read64_toNat_eq_u64At e.state.mem m hadm.memory a.tree; rw [hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt ▸ BitVec.isLt _)]
  have hs14_eq : s14 = (s13.writeReg64 (.gpr 20#5) (BitVec.ofNat 64 (u64At m a.tree))).advancePC := by
    rw [hs14_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.ldr .W64 .X64 false (.gpr 20#5) (.Offset (.gpr 19#5) 0#64)) s13 = _
    rw [exec_ldr_gpr_x64 20#5 19#5 0#64 s13 hcr_tree, h13_x19, BitVec.add_zero, h13_read_tree]
  have h14_run : s14.status = .Running := by rw [hs14_eq]; exact h13_run
  have h14_pc : s14.pc = (caller e) + BitVec.ofNat 64 (4 * 16) := by
    rw [hs14_eq]; change s13.pc + 4#64 = _; rw [h13_pc]; exact bv_caller_pc_step (caller e) 15
  have h14_sp : s14.sp = sp0 - 208#64 := by rw [hs14_eq]; exact h13_sp_eq
  have h14_mem : s14.mem = s13.mem := by rw [hs14_eq]; rfl
  -- i14: add x20, x20, #1
  have hf14 : e.prog.fetchMem s14.mem s14.pc = some i14 := by rw [h14_mem, h14_pc]; exact ((fetchCaller layout s13 h13_cl ⟨16, by decide⟩).trans (by change Arm64.decode 0x91000694#32 = _; rfl))
  obtain ⟨s15, hs15_def⟩ : ∃ s15, s15 = e.prog.evalInst i14 s14 := ⟨_, rfl⟩
  have hs15_eq : s15 = (s14.writeReg64 (.gpr 20#5) (BitVec.ofNat 64 (expectedSize m a.tree))).advancePC := by
    rw [hs15_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 20#5) 1#12 false) s14 = _
    rw [exec_addSub_add_noflags (.gpr 20#5) (.gpr 20#5) 1#12 s14, hs14_eq, readReg64_advancePC,
      writeReg64_readReg64_same _ _ (by decide), show (1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl]
    unfold expectedSize
    rw [show BitVec.ofNat 64 (u64At m a.tree) + 1#64 = BitVec.ofNat 64 ((u64At m a.tree + 1) % 2 ^ 64) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.mod_add_mod]]
  have h15_run : s15.status = .Running := by rw [hs15_eq]; exact h14_run
  have h15_pc : s15.pc = (caller e) + BitVec.ofNat 64 (4 * 17) := by
    rw [hs15_eq]; change s14.pc + 4#64 = _; rw [h14_pc]; exact bv_caller_pc_step (caller e) 16
  have h15_sp : s15.sp = sp0 - 208#64 := by rw [hs15_eq]; exact h14_sp
  have h15_mem : s15.mem = s13.mem := by rw [hs15_eq]; exact h14_mem
  have h15_x19 : s15.readReg64 (.gpr 19#5) = addr a.tree := by
    rw [hs15_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs14_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), h13_x19]
  have h15_x20 : s15.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (expectedSize m a.tree) := by
    rw [hs15_eq, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  -- i15: str x20, [x19, #0]
  have hcw_tree : s15.mem.canWrite (s15.readReg64 (.gpr 19#5) + 0#64) 8 = true := by
    rw [h15_mem, h15_x19, BitVec.add_zero]
    exact canWrite8_of_perm_eq _ (fun j hj => (h13_perm_full _).1)
      (Mem.canWrite8_of_canWrite1 _ _ (fun j hj => (hadm.writePerm _ (by
        change Within a.tree TREE_BYTES _; unfold Within
        rw [addr_add_nat_eq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold TREE_BYTES MERKLE_DEPTH; omega)).2))
  have hf15 : e.prog.fetchMem s15.mem s15.pc = some i15 := by rw [h15_mem, h15_pc]; exact ((fetchCaller layout s13 h13_cl ⟨17, by decide⟩).trans (by change Arm64.decode 0xf9000274#32 = _; rfl))
  obtain ⟨m16, hm16_def⟩ : ∃ m16, m16 = s13.mem.write64 (addr a.tree) (BitVec.ofNat 64 (expectedSize m a.tree)) := ⟨_, rfl⟩
  obtain ⟨s16, hs16_def⟩ : ∃ s16, s16 = e.prog.evalInst i15 s15 := ⟨_, rfl⟩
  have hs16_eq : s16 = (s15.setMem m16).advancePC := by
    rw [hs16_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.str .X64 (.gpr 20#5) (.Offset (.gpr 19#5) 0#64)) s15 = _
    rw [exec_str_gpr_x64 20#5 19#5 0#64 s15 hcw_tree, h15_mem, h15_x19, BitVec.add_zero, h15_x20, ← hm16_def]
  have h16_run : s16.status = .Running := by rw [hs16_eq]; exact h15_run
  have h16_pc : s16.pc = (caller e) + BitVec.ofNat 64 (4 * 18) := by
    rw [hs16_eq]; change s15.pc + 4#64 = _; rw [h15_pc]; exact bv_caller_pc_step (caller e) 17
  have h16_sp : s16.sp = sp0 - 208#64 := by rw [hs16_eq]; exact h15_sp
  have h16_mem : s16.mem = m16 := by rw [hs16_eq]; rfl
  have h16_out : ∀ p, ¬stack e p → ¬Within a.tree TREE_BYTES p → s16.mem.cells p = e.state.mem.cells p := by
    intro p hns hnt
    have hp_eq : addr p.toNat = p := BitVec.eq_of_toNat_eq (by simp [addr])
    rw [h16_mem, hm16_def]; conv_lhs => rw [← hp_eq]
    rw [cells_write64_outside_nat s13.mem a.tree p.toNat _ (by unfold Fits; omega) p.isLt
      (by by_contra hcon; exact hnt (by unfold Within TREE_BYTES MERKLE_DEPTH; omega)), hp_eq]
    exact h13_out_full p (fun hw => hns (stack_of_sub_range e hsb p (by rw [hspEq]; have := hw.1; omega) (by rw [hspEq]; have := hw.2; omega)))
  have h16_perm : ∀ p, s16.mem.perm p = e.state.mem.perm p ∧ (e.state.mem.isLazyFree p = false → s16.mem.isLazyFree p = false) := fun p => by
    rw [h16_mem, hm16_def]; exact ⟨by rw [write64_perm, (h13_perm_full p).1], fun hlf => write64_isLazyFree _ _ _ _ ((h13_perm_full p).2 hlf)⟩
  have hcl16 := preserveLoaded layout hplaced
    (fun p hp => h16_out p (hstkNotImg p · hp) (fun ht => hadm.dataApart p ht hp))
    hadm.loaded layout.shortLoaded layout.cryptoLoaded
  -- i16: movz x21, #0
  have hf16 : e.prog.fetchMem s16.mem s16.pc = some i16 := by rw [h16_pc]; exact ((fetchCaller layout s16 hcl16.1 ⟨18, by decide⟩).trans (by change Arm64.decode 0xd2800015#32 = _; rfl))
  obtain ⟨s17, hs17_def⟩ : ∃ s17, s17 = e.prog.evalInst i16 s16 := ⟨_, rfl⟩
  have hs17_eq : s17 = (s16.writeReg64 (.gpr 21#5) 0#64).advancePC := by
    rw [hs17_def, layout.program, linkedProg, evalInst_ofWords]
    change Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) (.moveWide .W64 .MOVZ (.gpr 21#5) 0#16 0) s16 = _
    rw [exec_movz_64 (.gpr 21#5) 0#16 s16]; rfl
  have h17_mem : s17.mem = m16 := by rw [hs17_eq]; exact h16_mem
  have hw16 : DWalkSeg e.prog e.mkEvent 0 0 s16 s17 [e.mkEvent i16 s16] :=
    .step h16_run hf16 (by simp [i16, Lantern.Models.ARM64.isReturn]) (by rw [← hs17_def, depthAfter_not_call_ret i16 0 rfl rfl]; exact .refl 0 s17)
  have hw15 : DWalkSeg e.prog e.mkEvent 0 0 s15 s17 (e.mkEvent i15 s15 :: _) :=
    .step h15_run hf15 (by simp [i15, Lantern.Models.ARM64.isReturn]) (by rw [← hs16_def, depthAfter_not_call_ret i15 0 rfl rfl]; exact hw16)
  have hw14 : DWalkSeg e.prog e.mkEvent 0 0 s14 s17 (e.mkEvent i14 s14 :: _) :=
    .step h14_run hf14 (by simp [i14, Lantern.Models.ARM64.isReturn]) (by rw [← hs15_def, depthAfter_not_call_ret i14 0 rfl rfl]; exact hw15)
  have hw13 : DWalkSeg e.prog e.mkEvent 0 0 s13 s17
      [e.mkEvent i13 s13, e.mkEvent i14 s14, e.mkEvent i15 s15, e.mkEvent i16 s16] :=
    .step h13_run hf13 (by simp [i13, Lantern.Models.ARM64.isReturn]) (by rw [← hs14_def, depthAfter_not_call_ret i13 0 rfl rfl]; exact hw14)
  have h13_pc' : s13.pc = (caller e) + BitVec.ofNat 64 (4 * 15) := h13_pc
  have hevs_copy9 : [e.mkEvent i9 s9, e.mkEvent i10 s10, e.mkEvent i11 s11, e.mkEvent i12 s12] =
      copy32Events (caller e) sp0 (addr (sp0.toNat - 80)) (addr a.leaf) 9 := by
    rw [layout.event]
    simp only [copy32Events, evPairOff, lantern_sha256_short.mkEvent, i9, i10, i11, i12,
      dataAccesses, Arm64.evalAddrMode, h9_pc, h9_sp, h9_x1, hs10_pc, hs10_sp, hs10_9,
      hs11_pc, hs11_sp, hs11_1, hs12_pc, hs12_sp, hs12_9, Arm64.MemWidth.bytes,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  change DWalkSeg e.prog e.mkEvent 0 0 s9 copyEnd
    [e.mkEvent i9 s9, e.mkEvent i10 s10, e.mkEvent i11 s11, e.mkEvent i12 s12] at hw9_13
  rw [hevs_copy9] at hw9_13
  have hevs_tail9 : [e.mkEvent i13 s13, e.mkEvent i14 s14, e.mkEvent i15 s15, e.mkEvent i16 s16] =
      [ evSingleOff false (caller e) 15 (sp0 - 208#64) (addr a.tree) 0#64,
        evNoMem (caller e) 16 (sp0 - 208#64),
        evSingleOff true (caller e) 17 (sp0 - 208#64) (addr a.tree) 0#64,
        evNoMem (caller e) 18 (sp0 - 208#64) ] := by
    rw [layout.event]
    simp only [evSingleOff, evNoMem, lantern_sha256_short.mkEvent, i13, i14, i15, i16, dataAccesses, Arm64.evalAddrMode,
      h13_pc', h13_sp_eq, h13_x19, h14_pc, h14_sp, h15_pc, h15_sp, h15_x19, h16_pc, h16_sp,
      Arm64.MemWidth.bytes]
  rw [hevs_tail9] at hw13
  rw [hevs9_eq] at hw09
  have hwLength' : DWalkSeg e.prog e.mkEvent 0 0 copyEnd s13
      [evNoMem (caller e) 13 (sp0 - 208#64),
       evSingleOff true (caller e) 14 (sp0 - 208#64) (sp0 - 208#64) 192#64] := by
    rw [← copyFrame]
    exact hwLength
  have hwAll := ((hw09.trans hw9_13).trans hwLength').trans hw13
  have hall := hwAll
  simp only [List.append_assoc] at hall
  refine ⟨s17, proEvents (caller e) e.state.sp a, hall, rfl, by simp [proEvents, proSaveEvents, copy32Events], ?_, ?_⟩
  · intro ev hev
    simp only [proEvents, copy32Events, evPairOff, evSingleOff, evNoMem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rw [← hevs9_eq] at hev
    have hlow_val : (sp0 - (sp0 - 208#64)).toNat ≤ 768 := by rw [bv_sub_sub_208 sp0]; decide
    rcases hev with (hev9 | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hall9 ev hev9
    · refine ⟨Or.inl rfl, ?_, hlow_val⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi ⊢
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by unfold Within; rw [BitVec.add_zero, addr_add_nat_toNat a.leaf i (by omega)]; omega)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by unfold Within; rw [BitVec.add_zero, addr_add2_nat_toNat a.leaf 8 i (by omega)]; omega)⟩))
    · refine ⟨Or.inl rfl, ?_, hlow_val⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi ⊢
      · exact Or.inl (stack_of_sub_range e hsb _ (by rw [hspEq, BitVec.add_zero, addr_add_nat_toNat (sp0.toNat - 80) i (by omega)]; omega) (by rw [hspEq, BitVec.add_zero, addr_add_nat_toNat (sp0.toNat - 80) i (by omega)]; omega))
      · exact Or.inl (stack_of_sub_range e hsb _ (by rw [hspEq, BitVec.add_zero, addr_add2_nat_toNat (sp0.toNat - 80) 8 i (by omega)]; omega) (by rw [hspEq, BitVec.add_zero, addr_add2_nat_toNat (sp0.toNat - 80) 8 i (by omega)]; omega))
    · refine ⟨Or.inl rfl, ?_, hlow_val⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi ⊢
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by unfold Within; rw [addr_add2_nat_toNat a.leaf 16 i (by omega)]; omega)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by unfold Within; rw [addr_add3_nat_toNat a.leaf 16 8 i (by omega)]; omega)⟩))
    · refine ⟨Or.inl rfl, ?_, hlow_val⟩
      intro acc hacc i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> dsimp only at hi ⊢
      · exact Or.inl (stack_of_sub_range e hsb _ (by rw [hspEq, addr_add2_nat_toNat (sp0.toNat - 80) 16 i (by omega)]; omega) (by rw [hspEq, addr_add2_nat_toNat (sp0.toNat - 80) 16 i (by omega)]; omega))
      · exact Or.inl (stack_of_sub_range e hsb _ (by rw [hspEq, addr_add3_nat_toNat (sp0.toNat - 80) 16 8 i (by omega)]; omega) (by rw [hspEq, addr_add3_nat_toNat (sp0.toNat - 80) 16 8 i (by omega)]; omega))
    · exact ⟨Or.inl rfl, by simp, hlow_val⟩
    · refine ⟨Or.inl rfl, ?_, hlow_val⟩
      intro acc member i hi
      simp only [List.mem_singleton] at member
      subst acc
      left
      have hoff : (sp0 - 208#64 + 192#64).toNat = sp0.toNat - 16 := by
        rw [← copyFrame, lengthAddr, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      apply stack_of_sub_range e hsb
      all_goals dsimp only at hi ⊢; rw [hspEq, bv_add_toNat (by rw [hoff]; omega), hoff]; omega
    · refine ⟨Or.inl rfl, ?_, hlow_val⟩
      intro acc hacc i hi; simp only [List.mem_singleton] at hacc; subst hacc; dsimp only at hi ⊢
      exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by unfold Within TREE_BYTES MERKLE_DEPTH; rw [BitVec.add_zero, addr_add_nat_toNat a.tree i (by omega)]; omega)⟩))
    · exact ⟨Or.inl rfl, by simp, hlow_val⟩
    · refine ⟨Or.inl rfl, ?_, hlow_val⟩
      intro acc hacc i hi; simp only [List.mem_singleton] at hacc; subst hacc; dsimp only at hi ⊢
      exact Or.inr (Or.inr (Or.inr (by unfold spec writable Within TREE_BYTES MERKLE_DEPTH; simp only; rw [BitVec.add_zero, addr_add_nat_toNat a.tree i (by omega)]; omega)))
    · exact ⟨Or.inl rfl, by simp, hlow_val⟩
  · -- LoopInv
    have h17_r : ∀ r : BitVec 5, r ≠ 21#5 → r ≠ 20#5 → r ≠ 16#5 → r ≠ 17#5 → r ≠ 9#5 →
        s17.readReg64 (.gpr r) = s9.readReg64 (.gpr r) := fun r h21 h20 h16 h17 h9 => by
      rw [hs17_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ h21,
        hs16_eq, readReg64_advancePC, show (s15.setMem m16).readReg64 (.gpr r) = s15.readReg64 (.gpr r) from rfl,
        hs15_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ h20,
        hs14_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ h20]
      exact h13_r r h16 h17 h9
    have h17_sav_eq : ∀ p : BitVec 64, Within (sp0.toNat - 208) 96 p → s17.mem.cells p = s9.mem.cells p := by
      intro p hp; unfold Within at hp
      have hp_eq : addr p.toNat = p := BitVec.eq_of_toNat_eq (by simp [addr])
      rw [h17_mem, hm16_def]; conv_lhs => rw [← hp_eq]
      rw [cells_write64_outside_nat s13.mem a.tree p.toNat _ (by unfold Fits; omega) p.isLt
        (by by_contra hcon
            exact (hadm.stackApart p (stack_of_sub_range e hsb p (by rw [hspEq]; omega) (by rw [hspEq]; omega))).2.2
              (by unfold spec writable Within TREE_BYTES MERKLE_DEPTH; simp only; omega)), hp_eq]
      exact h13_out p (fun hw => by unfold Within at hw; omega) (fun hw => by unfold Within at hw; omega)
    refine ⟨by unfold expectedSize; omega, by rw [hs17_eq]; exact h16_run,
      by rw [hs17_eq]; change s16.pc + 4#64 = _; rw [h16_pc]; exact bv_caller_pc_step (caller e) 18,
      by rw [hs17_eq]; exact h16_sp,
      by exact (h17_r 18#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_x18,
      by rw [hs17_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs16_eq, readReg64_advancePC]; exact h15_x19,
      by rw [hs17_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs16_eq, readReg64_advancePC]; exact h15_x20,
      by rw [hs17_eq, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)],
      by exact (h17_r 29#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_x29,
      by rw [← h9_s29, hspEq]; apply read64_of_cells_eq; intro j hj; apply h17_sav_eq
         unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega,
      by rw [← h9_s30, hspEq]; apply read64_of_cells_eq; intro j hj; apply h17_sav_eq
         unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega,
      fun k hk1 hk2 => by
        rw [← h9_sav k hk1 hk2, hspEq]; apply read64_of_cells_eq; intro j hj; apply h17_sav_eq
        unfold Within; rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega,
      ?_, ?_, ?_, ?_,
      by rw [h17_mem, ← h16_mem]; exact h16_perm,
      by rw [h17_mem, ← h16_mem]; exact h16_out,
      by rw [h17_mem, ← h16_mem]; exact hcl16.1,
      by rw [h17_mem, ← h16_mem]; exact hcl16.2.1,
      by rw [h17_mem, ← h16_mem]; exact hcl16.2.2⟩
    · intro k
      have hk32 : k.val < 32 := by have := k.isLt; simpa [ByteArray.size] using this
      have hc_leaf : s9.mem.cells (addr (a.leaf + k.val)) = e.state.mem.cells (addr (a.leaf + k.val)) := by
        refine h9_out _ (fun hw => ?_)
        have hstk : stack e (addr (a.leaf + k.val)) := by
          unfold Within at hw; unfold stack; rw [hsb]
          have hrm : 768 ≤ e.state.sp.toNat := hroom
          omega
        exact (hadm.stackApart _ hstk).2.1
          (Or.inr (by unfold Within addr; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega))
      have hread_k : s17.mem.read8 (addr (sp0.toNat - 80 + k.val)) = m (addr (a.leaf + k.val)) := by
        rw [h17_mem, hm16_def, read8_write64_disj_nat s13.mem a.tree (sp0.toNat - 80 + k.val) _
          (by unfold Fits; omega) (by omega)
          (by by_contra hcon
              have hp_stk := stack_of_sub_range e hsb (addr (sp0.toNat - 80 + k.val))
                (by rw [hspEq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
                (by rw [hspEq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
              exact (hadm.stackApart _ hp_stk).2.2 (by unfold spec writable Within TREE_BYTES MERKLE_DEPTH addr; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega))]
        exact (h13_cop k.val hk32).trans ((read8_of_cells_eq _ _ _ hc_leaf).trans (hadm.memory _))
      have hbyte : byteAt s17.mem.read8 (e.state.sp.toNat - 80 + k.val) = byteAt m (a.leaf + k.val) := by
        unfold byteAt; rw [hspEq]; exact congrArg UInt8.ofBitVec hread_k
      exact hbyte.trans (rootAt_holdsRoot m a.leaf k)
    · have len : HoldsU64 (fun p => s13.mem.read8 p) (sp0.toNat - 16) 64 := by
        rw [hmLength]
        exact holdsU64_write64 copyEnd.mem _ 64 (by unfold Fits; omega) (by decide)
      refine ⟨len.1, ?_⟩
      change u64At (fun p => s17.mem.read8 p) (sp0.toNat - 16) = 64
      refine Eq.trans (show u64At (fun p => s17.mem.read8 p) (sp0.toNat - 16) =
        u64At (fun p => s13.mem.read8 p) (sp0.toNat - 16) from ?_) len.2
      apply readLE_congr
      intro j hj
      rw [h17_mem, hm16_def]
      apply read8_write64_disj_nat _ _ _ _ (by unfold Fits; omega) (by omega)
      by_contra hc
      have stk : stack e (addr (sp0.toNat - 16 + j)) := by
        apply stack_of_sub_range e hsb <;> rw [hspEq, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] <;> omega
      exact (hadm.stackApart _ stk).2.2 (by unfold spec writable Within TREE_BYTES MERKLE_DEPTH addr; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · rw [h17_mem, hm16_def]; exact holdsU64_write64 s13.mem a.tree (expectedSize m a.tree) (by unfold Fits; omega) (by unfold expectedSize; omega)
    · intro i
      rw [readBranch_get]
      apply holdsRoot_congr (m₁ := m) _ (rootAt_holdsRoot m _)
      intro j hj
      have hi40 : i.val < 40 := by have := i.isLt; unfold MERKLE_DEPTH at this; exact this
      have hc := h13_out_full (addr (a.tree + 8 + 32 * i.val + j)) (fun hw =>
        (hadm.stackApart _ (stack_of_sub_range e hsb _ (by rw [hspEq]; exact Nat.le_trans (by omega) hw.1) (by rw [hspEq]; have := hw.2; omega))).2.2
          (by unfold spec writable Within TREE_BYTES MERKLE_DEPTH addr; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega))
      symm
      rw [h17_mem, hm16_def, read8_write64_disj_nat s13.mem a.tree (a.tree + 8 + 32 * i.val + j) _
        (by unfold Fits; omega) (by omega) (Or.inr (by omega))]
      exact (read8_of_cells_eq _ _ _ hc).trans (hadm.memory _)

end Lantern.Proofs.ARM64.lantern_merkle_add
