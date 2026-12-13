import LanternProofs.RISCV64.lantern_zero_deltas.Publish

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

noncomputable section

set_option maxHeartbeats 420000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

private theorem getLsbD_bvAppend {n m : Nat} (x : BitVec n) (y : BitVec m) (k : Nat) :
    (x.append y).getLsbD k = if k < m then y.getLsbD k else x.getLsbD (k - m) := by
  simpa using BitVec.getLsbD_append (x := x) (y := y) (i := k)

private theorem signExtend_auipc_shift (hi20 : BitVec 20) :
    (hi20.append 0#12).signExtend 64 = hi20.signExtend 64 <<< 12 := by
  have hmsb : (hi20 +++ 0#12).msb = hi20.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    change (hi20.append 0#12).getLsbD 31 = hi20.getLsbD 19
    rw [getLsbD_bvAppend]
    simp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change (BitVec.signExtend 64 (hi20.append 0#12)).getLsbD k =
    (BitVec.signExtend 64 hi20 <<< 12).getLsbD k
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft, getLsbD_bvAppend]
  by_cases h12 : k < 12
  · have hlt32 : k < 32 := by omega
    simp [hk, h12, hlt32]
  · by_cases h32 : k < 32
    · have hsub : k - 12 < 20 := by omega
      have hk64 : k - 12 < 64 := by omega
      simp [hk, h12, h32, hsub, hk64]
    · have hge20 : ¬(k - 12 < 20) := by omega
      have hk64 : k - 12 < 64 := by omega
      have hnot32 : ¬(k < 20 + 12) := by omega
      simp [hk, h12, hnot32, hge20, hk64, hmsb]

theorem jumpLink (s : CPU) (lo : BitVec 12) :
    (cpuStep s (jalrInst lo)).reg 1#5 = s.pc + 4#64 := by
  have h := regSame (cpuAdvance s 4) 1#5 (s.pc + 4#64) (by decide)
  simp only [CPU.reg, cpuStep] at h ⊢
  exact h

theorem returnSlot (e : Env) (hi : BitVec 20) (lo : BitVec 12) (hp : (sAuipc e hi).pc = pcAt e 44) :
    (sCallee e hi lo).reg 1#5 = pcAt e 48 := by
  rw [sCallee, jumpLink, hp, pcAdd]

theorem branchTarget {e m a c hi lo} (h : Ctx e m a c hi lo) (hp : (sArg1 e).pc = pcAt e 40) :
    (sAuipc e hi).reg 1#5 + lo.signExtend 64 = c := by
  change (prepWide (sArg1 e) 1#5 ((sArg1 e).pc + (hi.append 0#12).signExtend 64)).reg 1#5 +
    lo.signExtend 64 = _
  rw [regSame _ 1#5 _ (by decide), hp, signExtend_auipc_shift]
  exact h.linked.placement.1

theorem calleePC {e m a c hi lo} (h : Ctx e m a c hi lo) (hp : (sArg1 e).pc = pcAt e 40) :
    (sCallee e hi lo).pc = c := by
  have he : c.toNat % 2 = 0 := by have ha := h.linked.placement.2.2.1; omega
  change Sail.BitVec.update ((sAuipc e hi).reg 1#5 + lo.signExtend 64) 0 0#1 = _
  rw [branchTarget h hp, sail_update_even c he]

theorem jumpReg (s : CPU) (lo : BitVec 12) (r : Reg) (hr : r ≠ 1#5) :
    (cpuStep s (jalrInst lo)).reg r = s.reg r := by
  have h := reg_writeRegCpu_other (cpuAdvance s 4) hr (s.pc + 4#64)
  rw [cpuAdvance_reg] at h
  simp only [CPU.reg, cpuStep] at h ⊢
  exact h

theorem calleeReg (e : Env) (hi : BitVec 20) (lo : BitVec 12) (r : Reg) (hr : r ≠ 1#5) :
    (sCallee e hi lo).reg r = (sAuipc e hi).reg r := by
  rw [sCallee, jumpReg _ _ _ hr]

theorem jumpMem (s : CPU) (lo : BitVec 12) : (cpuStep s (jalrInst lo)).mem = s.mem := by
  simp only [cpuStep]
  change (prepWide s 1#5 (s.pc + 4#64)).mem = _
  rw [cpuPut_mem, cpuAdvance_mem]

theorem calleeMem {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sCallee e hi lo).mem = stagedMem e m a := by
  rw [sCallee, jumpMem, callMem h]

abbrev leafArgs (e : Env) (a : Args) : Zero.Args := ⟨(frame e).toNat, (addr (a.list + 24)).toNat⟩
abbrev leafData (e : Env) (m : Lantern.Reference.Memory) (a : Args) := stagedMem e m a

def leafEnv (e : Env) (c : Addr) (hi : BitVec 20) (lo : BitVec 12) (mS : SailMachine) : Env where
  sail := mS
  cpu := sCallee e hi lo
  base := c
  textBytes := 32
  entryOffset := 0
  bound := 0
  calleeName := e.calleeName
  view := StateAgrees e.canRead mS (sCallee e hi lo)
  board := ScalarBoard mS
  placed := Lantern.RISCV64.lantern_zero.Loaded c (sCallee e hi lo)
  imageRead := ∀ p, Within c.toNat 32 p → e.canRead p 1 = true
  canRead := e.canRead
  canWrite := e.canWrite
  execRun := Lantern.RISCV64.lantern_zero.SailWalk e.canRead

theorem leafFix (e : Env) (c : Addr) (hi : BitVec 20) (lo : BitVec 12) (mS : SailMachine)
    (hread : ∀ p, e.canRead p 1 = true → RAMWindow p 1) :
    Lantern.RISCV64.lantern_zero.fixEnv (leafEnv e c hi lo mS) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, hread, rfl⟩

theorem leafLenFit {e m a c hi lo} (h : Ctx e m a c hi lo) : Fits (leafArgs e a).length 8 := by
  have hx := (frameWindow h).noWrap
  unfold Fits
  change (frame e).toNat + 8 ≤ _
  omega

theorem leafCount {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : count m a ≤ validatorLimit) :
    Zero.count (leafData e m a) (leafArgs e a) = 8 * count m a := by
  change u64At (stagedMem e m a) (frame e).toNat = _
  have he : addr (frame e).toNat = frame e := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hu := u64At_store64Mem (publishCount e m a) (frame e).toNat (addr (8 * count m a)) (leafLenFit h)
  rw [he] at hu
  rw [hu]
  exact Nat.mod_eq_of_lt (by have hf := required_fits hn; unfold required at hf; omega)

theorem exactLeafDst {e m a c hi lo} (h : Ctx e m a c hi lo) (hc : sufficient m a) :
    (leafArgs e a).dst = a.list + 24 := by
  have hw := (outputWordReady h hc 16 (by decide) (by decide)).1
  have hf := fitsWord h.entry hc (off := 16) (by decide)
  have he : (addr (a.list + 16)).toNat = a.list + 16 := Nat.mod_eq_of_lt (by unfold Fits at hf; omega)
  have hr := hw.2
  rw [he] at hr
  exact Nat.mod_eq_of_lt (by omega)

theorem withinLeafWritable {e m a c hi lo} (h : Ctx e m a c hi lo)
    (hn : count m a ≤ validatorLimit) (hc : sufficient m a) {p : Address}
    (hp : Zero.writable (leafData e m a) (leafArgs e a) p) : writable m a p := by
  unfold Zero.writable at hp
  rw [leafCount h hn, exactLeafDst h hc] at hp
  unfold writable
  unfold Within at hp ⊢
  unfold sufficient required at hc
  omega

theorem leafLengthStack {e m a c hi lo} (h : Ctx e m a c hi lo) {p : Address}
    (hp : Zero.readable (leafData e m a) (leafArgs e a) p) : stack e p := by
  apply frameSpan h
  change (frame e).toNat ≤ p.toNat ∧ p.toNat < (frame e).toNat + 8 at hp
  unfold Within
  omega

theorem leafEntry {e m a c hi lo} (h : Ctx e m a c hi lo)
    (hn : count m a ≤ validatorLimit) (hc : sufficient m a) :
    Zero.Entry (leafData e m a) (leafArgs e a) := by
  have hs : (e.cpu.reg 2#5).toNat % 16 = 0 := h.admissible.spAligned
  have hsroom : 0x80000000 + 16 ≤ (e.cpu.reg 2#5).toNat := h.admissible.stackRAM.1
  have hlen := leafLenFit h
  have hdst := exactLeafDst h hc
  have hdAlign := h.entry.listAligned
  have hlist := h.entry.listFits
  have hcap := hc
  unfold sufficient required at hcap
  refine ⟨?_, hlen, (addr (a.list + 24)).isLt, ?_, ?_, ?_⟩
  · change (frame e).toNat % 8 = 0
    rw [frameNat h]
    omega
  · rw [hdst]
    omega
  · rw [leafCount h hn, hdst]
    unfold Fits at *
    omega
  · rw [leafCount h hn, hdst]
    by_cases hN : count m a = 0
    · exact Or.inl (by simp [hN])
    · right
      change a.list + 24 + 8 * count m a ≤ (frame e).toNat ∨ (frame e).toNat + 8 ≤ a.list + 24
      apply Classical.byContradiction
      intro hh
      have hleft : ¬(a.list + 24 + 8 * count m a ≤ (frame e).toNat) := fun h' => hh (Or.inl h')
      have hright : ¬((frame e).toNat + 8 ≤ a.list + 24) := fun h' => hh (Or.inr h')
      have hbound := (frameWindow h).noWrap
      let q := max (a.list + 24) (frame e).toNat
      have hq : q < 2 ^ 64 := by dsimp only [q]; unfold Fits at hlist; omega
      have hp : (addr q).toNat = q := Nat.mod_eq_of_lt hq
      have hst : stack e (addr q) := frameSpan h (by unfold Within; rw [hp]; dsimp only [q]; omega)
      have hw : writable m a (addr q) := by unfold writable Within; rw [hp]; dsimp only [q]; omega
      exact (h.admissible.stackApart _ hst).2.2 hw

theorem leafAdmitted {e m a c hi lo} (h : Ctx e m a c hi lo) {mS : SailMachine}
    (hn : count m a ≤ validatorLimit) (hc : sufficient m a)
    (hb : ScalarBoard mS) (ha : StateAgrees e.canRead mS (sCallee e hi lo))
    (hl : Lantern.RISCV64.lantern_zero.Loaded c (sCallee e hi lo))
    (hj : (sAuipc e hi).pc = pcAt e 44) (hp : (sArg1 e).pc = pcAt e 40) :
    Admissible (Zero.argsList (leafArgs e a)) 0
      (Zero.readable (leafData e m a) (leafArgs e a)) (Zero.writable (leafData e m a) (leafArgs e a))
      (leafEnv e c hi lo mS) (leafData e m a) := by
  have hs : (sCallee e hi lo).reg 2#5 = frame e := (calleeReg e hi lo 2#5 (by decide)).trans (callSP e hi)
  have hpc : (leafEnv e c hi lo mS).cpu.pc = c + 0#64 := by rw [BitVec.add_zero]; exact calleePC h hp
  refine
    { board := hb
      view := ha
      placed := hl
      imageRead := fun p hp => (h.linked.calleePerm p hp).1
      memory := congrFun (calleeMem h)
      pc := hpc
      argCount := by change 2 ≤ 8; decide
      argRegs := ?_
      argFit := ?_
      spAligned := ?_
      stackBound := rfl
      stackRAM := ?_
      raEven := ?_
      stackApart := ?_
      dataApart := ?_
      stackPerm := ?_
      readPerm := ?_
      writePerm := ?_ }
  · intro i hi'
    change i < 2 at hi'
    have hd : i = 0 ∨ i = 1 := by omega
    rcases hd with rfl | rfl
    · change (sCallee e hi lo).reg 10#5 = addr (frame e).toNat
      rw [calleeReg e hi lo _ (by decide), callLen h]
      simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · change (sCallee e hi lo).reg 11#5 = addr (addr (a.list + 24)).toNat
      rw [calleeReg e hi lo _ (by decide), callDst h]
      simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · intro x hx
    simp only [Zero.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (frame e).isLt
    · exact (addr (a.list + 24)).isLt
  · change ((sCallee e hi lo).reg 2#5).toNat % 16 = 0
    rw [hs, frameNat h]
    have ha : (e.cpu.reg 2#5).toNat % 16 = 0 := h.admissible.spAligned
    omega
  · change 0x80000000 + 0 ≤ ((sCallee e hi lo).reg 2#5).toNat ∧ ((sCallee e hi lo).reg 2#5).toNat ≤ 0x100000000
    rw [hs]
    have hf := frameWindow h
    unfold RAMWindow at hf
    omega
  · change ((sCallee e hi lo).reg 1#5).toNat % 2 = 0
    rw [returnSlot e hi lo hj]
    exact pcEven h.linked (by decide) (by decide)
  · intro p hp
    change p.toNat ≥ ((sCallee e hi lo).reg 2#5).toNat - 0 ∧ p.toNat < ((sCallee e hi lo).reg 2#5).toNat at hp
    omega
  · intro p hp himg
    have hperm := (h.linked.calleePerm p himg).2
    have hw := (h.admissible.writePerm p (withinLeafWritable h hn hc hp)).2
    rw [hperm] at hw
    contradiction
  · intro p hp
    change p.toNat ≥ ((sCallee e hi lo).reg 2#5).toNat - 0 ∧ p.toNat < ((sCallee e hi lo).reg 2#5).toNat at hp
    omega
  · intro p hp
    exact (h.admissible.stackPerm _ (leafLengthStack h hp)).1
  · intro p hp
    exact h.admissible.writePerm _ (withinLeafWritable h hn hc hp)

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas
