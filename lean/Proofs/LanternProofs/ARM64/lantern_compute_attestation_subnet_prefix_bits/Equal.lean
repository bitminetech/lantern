import LanternReference.ComputeAttestationSubnetPrefixBits
import LanternModels.ARM64.lantern_compute_attestation_subnet_prefix_bitsImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64 2026Q3) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_compute_attestation_subnet_prefix_bits` (`fork` object,
8 words / 32 bytes, 16 variants across `mainnet`/`minimal` and `phase0`..`gloas`).
-/
namespace Lantern.ARM64.lantern_compute_attestation_subnet_prefix_bits

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_compute_attestation_subnet_prefix_bits
open Lantern.Reference
open Lantern.Reference.ComputeAttestationSubnetPrefixBits
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.ComputeAttestationSubnetPrefixBits.spec

def argsList (a : Args) : List Nat := [a.config, a.out]

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

private def i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 368#64)
private def i1 : Arm64.Instr := .addSubImm .W64 .ADDS (.gpr 2#5) (.gpr 2#5) 6#12 false
private def i2 : Arm64.Instr := .bCond .CS 16#64
private def i3 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)
private def i4 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i5 : Arm64.Instr := .ret (.gpr 30#5)
private def i6 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
private def i7 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : Arm64.decode words0[0] = some i0 := by decide
private theorem dec1 : Arm64.decode words0[1] = some i1 := by decide
private theorem dec2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec3 : Arm64.decode words0[3] = some i3 := by decide
private theorem dec4 : Arm64.decode words0[4] = some i4 := by decide
private theorem dec5 : Arm64.decode words0[5] = some i5 := by decide
private theorem dec6 : Arm64.decode words0[6] = some i6 := by decide
private theorem dec7 : Arm64.decode words0[7] = some i7 := by decide

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 4 * words0.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 6

private theorem step_i0 (prog : Arm64.Program) (s : Arm64.State) (cfg : BitVec 64)
    (hx0 : s.readReg64 (.gpr 0#5) = cfg)
    (hcan : s.mem.canRead (cfg + 368#64) 8 = true) :
    let s' := prog.evalInst i0 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 2#5) = s.mem.read64 (cfg + 368#64) ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i0, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, hx0, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i1 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i1 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) + 6#64 ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr 2#5)).toNat + 6) ∧
    (∀ k : BitVec 5, k ≠ 2#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change (s.writeReg64 (.gpr 2#5) (AddWithCarry64 (s.readReg64 (.gpr 2#5)) 6#64 false).1).readReg64 (.gpr 2#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), addWithCarry64_false_res]
  · change (AddWithCarry64 (s.readReg64 (.gpr 2#5)) 6#64 false).2.c = _
    rw [addWithCarry64_false_c]; rfl
  · intro k hk
    change (s.writeReg64 (.gpr 2#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i2 s
    s'.pc = (if s.pstate.c then s.pc + 16#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : s.pstate.c = true
  · have heq : prog.evalInst i2 s = { s with pc := s.pc + 16#64 } := by
      change (if s.pstate.c then { s with pc := s.pc + 16#64 } else s.advancePC) = _
      simp [hc]
    rw [heq]; simp only [hc, ↓reduceIte]
    exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩
  · have heq : prog.evalInst i2 s = s.advancePC := by
      change (if s.pstate.c then { s with pc := s.pc + 16#64 } else s.advancePC) = _
      simp [hc]
    rw [heq]; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) (dst v : BitVec 64)
    (hx1 : s.readReg64 (.gpr 1#5) = dst) (hx2 : s.readReg64 (.gpr 2#5) = v)
    (hcan : s.mem.canWrite dst 8 = true) :
    let s' := prog.evalInst i3 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 dst v ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.MemWidth.bytes,
    Arm64.Memory.writeSized, hx1, BitVec.add_zero, hcan, hx2,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC, Arm64.State.setMem]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 0#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i4, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i6 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i6 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 4#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i6, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_ret (i : Arm64.Instr) (hi : i = i5 ∨ i = i7)
    (prog : Arm64.Program) (s : Arm64.State) (target : BitVec 64)
    (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst i s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  rcases hi with rfl | rfl <;>
  · simp only [Arm64.Program.evalInst, i5, i7, Arm64.execInstWithSvc, hx30, Arm64.State.setPC]
    exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private def expectedReads (e : Env) (a : Args) : List Lantern.Reference.Address :=
  (DataAccess.addresses ⟨false, addr (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS), 8⟩).filter
    fun p => !decide (stack e p) && !decide (image e p)

private def expectedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  if 2 ^ 64 ≤ u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT
  then []
  else (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
    fun p => !decide (stack e p) && !decide (image e p)

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads = expectedReads e a ∧
      (project e f evs).writes = expectedWrites e m a ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps =
        (if 2 ^ 64 ≤ u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT
         then 5 else 6) := by
  rcases hent with ⟨hcfg_al, hcfg_fit, hcnt, hout_al, hout_fit, hapart⟩
  rcases hfix with ⟨hprog, htb, hmk, heoff⟩
  obtain ⟨s0, hs0_eq⟩ : ∃ s0 : Arm64.State, s0 = e.state := ⟨_, rfl⟩
  have hload : e.prog.CodeLoaded s0.mem := by rw [hs0_eq]; exact hadm.loaded
  have hrun0 : s0.status = .Running := by rw [hs0_eq]; exact hadm.running
  have hpc0 : s0.pc = e.base := by rw [hs0_eq]; simpa [heoff] using hadm.pc
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.config := by rw [hs0_eq]; exact hadm.argRegs 0 (by simp [argsList])
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.out := by rw [hs0_eq]; exact hadm.argRegs 1 (by simp [argsList])
  have hcfg_extra_fit : Fits (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) 8 := by
    unfold Fits CONFIG_SIZE CONFIG_ATTESTATION_SUBNET_EXTRA_BITS at *; omega
  have haddr_extra : addr a.config + 368#64 = addr (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) := by
    have h1 : a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS < 2 ^ 64 := by
      unfold Fits at hcfg_extra_fit; omega
    simpa [CONFIG_ATTESTATION_SUBNET_EXTRA_BITS] using
      addr_add_nat a.config CONFIG_ATTESTATION_SUBNET_EXTRA_BITS h1
  have hcanR_extra : s0.mem.canRead (addr a.config + 368#64) 8 = true := by
    rw [haddr_extra]
    apply canRead8_of_canRead1
    intro j hj
    have hwin : spec.readable m a
        (addr (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + BitVec.ofNat 64 j) := by
      have hsum : a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS + j < 2 ^ 64 := by
        unfold Fits at hcfg_extra_fit; omega
      rw [addr_add_nat _ j hsum]
      change a.config ≤ (BitVec.ofNat 64 (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS + j)).toNat ∧
        (BitVec.ofNat 64 (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS + j)).toNat < a.config + CONFIG_SIZE
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      unfold CONFIG_SIZE CONFIG_ATTESTATION_SUBNET_EXTRA_BITS; omega
    rw [hs0_eq]; exact hadm.readPerm _ hwin
  have hcanW_out : s0.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    have hwin : spec.writable m a (addr a.out + BitVec.ofNat 64 j) := by
      have hsum : a.out + j < 2 ^ 64 := by unfold Fits at hout_fit; omega
      rw [addr_add_nat a.out j hsum]
      change a.out ≤ (BitVec.ofNat 64 (a.out + j)).toNat ∧
        (BitVec.ofNat 64 (a.out + j)).toNat < a.out + 8
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      omega
    rw [hs0_eq]; exact (hadm.writePerm _ hwin).2

  -- Step 0: ldr x2, [x0, #368]
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hprog, hpc0]
    simpa using (fetch_word_at e.base words0 s0.mem (hprog ▸ hload) ⟨0, by decide⟩).trans (by simp [dec0])
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Arm64.State, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  obtain ⟨hpc1, hmem1, hst1, hsp1, hx2_1, hreg1⟩ := step_i0 e.prog s0 (addr a.config) hx0 hcanR_extra
  rw [← hs1_eq] at hpc1 hmem1 hst1 hsp1 hx2_1 hreg1
  change s1.pc = s0.pc + 4#64 at hpc1; change s1.mem = s0.mem at hmem1
  change s1.status = s0.status at hst1; change s1.sp = s0.sp at hsp1
  change s1.readReg64 (.gpr 2#5) = s0.mem.read64 (addr a.config + 368#64) at hx2_1
  change ∀ k : BitVec 5, k ≠ 2#5 → s1.readReg64 (.gpr k) = s0.readReg64 (.gpr k) at hreg1
  have hload1 : e.prog.CodeLoaded s1.mem := hmem1 ▸ hload
  have hrun1 : s1.status = .Running := hst1.trans hrun0
  have hpc1' : s1.pc = e.base + 4#64 := by rw [hpc1, hpc0]
  have hx2_1_toNat : (s1.readReg64 (.gpr 2#5)).toNat =
      u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) := by
    rw [hx2_1, haddr_extra]
    rw [hs0_eq]; exact read64_toNat_eq_u64At e.state.mem m hadm.memory _

  -- Step 1: adds x2, x2, #6
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hprog, hpc1']
    simpa [show (4 : Nat) * 1 = 4 from rfl] using
      (fetch_word_at e.base words0 s1.mem (hprog ▸ hload1) ⟨1, by decide⟩).trans (by simp [dec1])
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Arm64.State, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  obtain ⟨hpc2, hmem2, hst2, hsp2, hx2_2, hc2, hreg2⟩ := step_i1 e.prog s1
  rw [← hs2_eq] at hpc2 hmem2 hst2 hsp2 hx2_2 hc2 hreg2
  change s2.pc = s1.pc + 4#64 at hpc2; change s2.mem = s1.mem at hmem2
  change s2.status = s1.status at hst2; change s2.sp = s1.sp at hsp2
  change s2.readReg64 (.gpr 2#5) = s1.readReg64 (.gpr 2#5) + 6#64 at hx2_2
  change s2.pstate.c = decide (2 ^ 64 ≤ (s1.readReg64 (.gpr 2#5)).toNat + 6) at hc2
  change ∀ k : BitVec 5, k ≠ 2#5 → s2.readReg64 (.gpr k) = s1.readReg64 (.gpr k) at hreg2
  have hload2 : e.prog.CodeLoaded s2.mem := hmem2 ▸ hload1
  have hrun2 : s2.status = .Running := hst2.trans hrun1
  have hpc2' : s2.pc = e.base + 8#64 := by rw [hpc2, hpc1', BitVec.add_assoc]; rfl
  have hc2' : s2.pstate.c =
      decide (2 ^ 64 ≤ u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT) := by
    rw [hc2, hx2_1_toNat]; rfl

  -- Step 2: b.cs +16
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hprog, hpc2']
    simpa [show (4 : Nat) * 2 = 8 from rfl] using
      (fetch_word_at e.base words0 s2.mem (hprog ▸ hload2) ⟨2, by decide⟩).trans (by simp [dec2])
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Arm64.State, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  obtain ⟨hpc3, hmem3, hst3, hsp3, hreg3⟩ := step_i2 e.prog s2
  rw [← hs3_eq] at hpc3 hmem3 hst3 hsp3 hreg3
  change s3.pc = (if s2.pstate.c then s2.pc + 16#64 else s2.pc + 4#64) at hpc3
  change s3.mem = s2.mem at hmem3; change s3.status = s2.status at hst3; change s3.sp = s2.sp at hsp3
  change ∀ k : BitVec 5, s3.readReg64 (.gpr k) = s2.readReg64 (.gpr k) at hreg3
  have hload3 : e.prog.CodeLoaded s3.mem := hmem3 ▸ hload2
  have hrun3 : s3.status = .Running := hst3.trans hrun2

  by_cases hov : 2 ^ 64 ≤ u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT
  · -- Overflow branch: b.cs taken -> word 6 (mov x0, #4) -> word 7 (ret)
    have hc_true : s2.pstate.c = true := by rw [hc2']; exact decide_eq_true hov
    have hpc3' : s3.pc = e.base + 24#64 := by
      simp only [hpc3, hc_true, ↓reduceIte, hpc2', BitVec.add_assoc]; rfl
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some i6 := by
      rw [hprog, hpc3']
      simpa [show (4 : Nat) * 6 = 24 from rfl] using
        (fetch_word_at e.base words0 s3.mem (hprog ▸ hload3) ⟨6, by decide⟩).trans (by simp [dec6])
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Arm64.State, s4 = e.prog.evalInst i6 s3 := ⟨_, rfl⟩
    obtain ⟨hpc4, hmem4, hst4, hsp4, hx0_4, hreg4⟩ := step_i6 e.prog s3
    rw [← hs4_eq] at hpc4 hmem4 hst4 hsp4 hx0_4 hreg4
    change s4.pc = s3.pc + 4#64 at hpc4; change s4.mem = s3.mem at hmem4
    change s4.status = s3.status at hst4; change s4.sp = s3.sp at hsp4
    change s4.readReg64 (.gpr 0#5) = 4#64 at hx0_4
    change ∀ k : BitVec 5, k ≠ 0#5 → s4.readReg64 (.gpr k) = s3.readReg64 (.gpr k) at hreg4
    have hload4 : e.prog.CodeLoaded s4.mem := hmem4 ▸ hload3
    have hrun4 : s4.status = .Running := hst4.trans hrun3
    have hpc4' : s4.pc = e.base + 28#64 := by rw [hpc4, hpc3', BitVec.add_assoc]; rfl
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some i7 := by
      rw [hprog, hpc4']
      simpa [show (4 : Nat) * 7 = 28 from rfl] using
        (fetch_word_at e.base words0 s4.mem (hprog ▸ hload4) ⟨7, by decide⟩).trans (by simp [dec7])
    have hret_addr : s4.readReg64 (.gpr 30#5) = ret e := by
      rw [hreg4 30#5 (by decide), hreg3 30#5, hreg2 30#5 (by decide), hreg1 30#5 (by decide), hs0_eq]
      rfl
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Arm64.State, s5 = e.prog.evalInst i7 s4 := ⟨_, rfl⟩
    obtain ⟨hpc5, hmem5, hst5, hsp5, hreg5⟩ := step_ret i7 (Or.inr rfl) e.prog s4 (ret e) hret_addr
    rw [← hs5_eq] at hpc5 hmem5 hst5 hsp5 hreg5
    change s5.pc = ret e at hpc5; change s5.mem = s4.mem at hmem5
    change s5.status = s4.status at hst5; change s5.sp = s4.sp at hsp5
    change ∀ k : BitVec 5, s5.readReg64 (.gpr k) = s4.readReg64 (.gpr k) at hreg5
    have hrun5 : s5.status = .Running := hst5.trans hrun4
    let evs : List Event :=
      [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i6 s3, e.mkEvent i7 s4]
    have hwalk : DWalk e.prog e.mkEvent 0 e.state s5 evs := by
      rw [← hs0_eq]
      refine dwalk_flat_step hrun0 hf0 rfl rfl ?_
      rw [← hs1_eq]
      refine dwalk_flat_step hrun1 hf1 rfl rfl ?_
      rw [← hs2_eq]
      refine dwalk_flat_step hrun2 hf2 rfl rfl ?_
      rw [← hs3_eq]
      refine dwalk_flat_step hrun3 hf3 rfl rfl ?_
      rw [← hs4_eq, hs5_eq]
      exact DWalk.last hrun4 hf4 rfl (hs5_eq ▸ hrun5)
    have hmem5_eq : s5.mem = s0.mem := by rw [hmem5, hmem4, hmem3, hmem2, hmem1]
    have hafter : ∀ p, s5.mem.read8 p = m p := fun p => by rw [hmem5_eq, hs0_eq, hadm.memory p]
    have hsp_all : ∀ ev ∈ evs, ev.low = e.state.sp := by
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;> rw [hmk]
      · exact congrArg Arm64.State.sp hs0_eq
      · exact hsp1.trans (congrArg Arm64.State.sp hs0_eq)
      · exact (hsp2.trans hsp1).trans (congrArg Arm64.State.sp hs0_eq)
      · exact (hsp3.trans (hsp2.trans hsp1)).trans (congrArg Arm64.State.sp hs0_eq)
      · exact (hsp4.trans (hsp3.trans (hsp2.trans hsp1))).trans (congrArg Arm64.State.sp hs0_eq)
    have hstack0 : stackUse e evs = 0 := stackUse_eq_zero_of_sp e evs hsp_all
    have hcalls0 : calls e evs = [] := calls_eq_nil_of_all e evs fun ev hev => by
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> rfl
    have hwrites0 : dataBytes e true evs = [] := by
      dsimp only [dataBytes]
      simp [evs, hmk, mkEv, i0, i1, i2, i6, i7, dataAccesses, evalAddrMode, MemWidth.bytes]
    have hreads_eq : (project e s5 evs).reads = expectedReads e a := by
      dsimp only [project, expectedReads, dataBytes]
      simp [evs, hmk, mkEv, i0, i1, i2, i6, i7, dataAccesses, evalAddrMode, MemWidth.bytes,
        hx0, haddr_extra]
    have hwrites_eq : (project e s5 evs).writes = expectedWrites e m a := by
      dsimp only [project, expectedWrites]
      rw [hwrites0, ite_eq_left hov]
    have hreads_sub : ∀ p ∈ dataBytes e false evs, spec.readable m a p := by
      intro p hp
      change p ∈ (project e s5 evs).reads at hp
      rw [hreads_eq] at hp
      simp only [expectedReads, DataAccess.addresses, List.mem_filter, List.mem_map,
        List.mem_range, Bool.and_eq_true] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      exact addr_within_sub hcfg_fit (by unfold CONFIG_SIZE CONFIG_ATTESTATION_SUBNET_EXTRA_BITS; omega) hj
    refine ⟨s5, evs, hwalk, ?_, ?_, hreads_eq, hwrites_eq, hcalls0, rfl, by
      dsimp only [project]; rw [ite_eq_left hov]; rfl⟩
    · refine
        { result := by
            have hst : (project e s5 evs).status = Status.INVALID_OVERFLOW := by
              dsimp only [project, argReg]; rw [hreg5 0#5, hx0_4]; rfl
            rw [Lantern.Reference.ComputeAttestationSubnetPrefixBits.spec_result_eq m a _ _,
              result_overflow hcnt hov]
            exact hst
          writes := fun p hp => by dsimp only [project] at hp; rw [hwrites0] at hp; cases hp
          reads := fun p hp => Or.inl (hreads_sub p hp)
          unchanged := fun p _ _ _ => hafter p
          rollback := fun _ p hst => False.elim hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by dsimp only [project] at hc; rw [hcalls0] at hc; cases hc
          stack := by dsimp only [project]; rw [hstack0]; exact Nat.zero_le _
          steps := by dsimp only [project]; change 5 ≤ 6; omega
          effects := rfl }
    · refine ⟨hpc5, (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1)))).trans (congrArg Arm64.State.sp hs0_eq), ?_, ?_⟩
      · intro k hk1 hk2
        have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have hk2' : BitVec.ofNat 5 k ≠ 2#5 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        unfold argReg
        rw [hreg5 _, hreg4 _ hk0, hreg3 _, hreg2 _ hk2', hreg1 _ hk2', hs0_eq]
      · unfold argReg
        rw [hreg5 _, hreg4 _ (by decide), hreg3 _, hreg2 _ (by decide), hreg1 _ (by decide), hs0_eq]

  · -- Success branch: b.cs not taken -> word 3 (str) -> word 4 (mov x0, #0) -> word 5 (ret)
    have hlt : u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT < 2 ^ 64 := by
      omega
    have hc_false : s2.pstate.c = false := by
      rw [hc2']; exact decide_eq_false (by intro h; exact hov h)
    have hpc3' : s3.pc = e.base + 12#64 := by
      simp only [hpc3, hc_false, Bool.false_eq_true, ↓reduceIte, hpc2', BitVec.add_assoc]; rfl
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
      rw [hprog, hpc3']
      simpa [show (4 : Nat) * 3 = 12 from rfl] using
        (fetch_word_at e.base words0 s3.mem (hprog ▸ hload3) ⟨3, by decide⟩).trans (by simp [dec3])
    have hx1_3 : s3.readReg64 (.gpr 1#5) = addr a.out := by
      rw [hreg3 1#5, hreg2 1#5 (by decide), hreg1 1#5 (by decide), hx1]
    have hx2_3 : s3.readReg64 (.gpr 2#5) =
        BitVec.ofNat 64 (u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT) := by
      rw [hreg3 2#5, hx2_2]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hx2_1_toNat, BitVec.toNat_ofNat]
      unfold CEILLOG2_ATTESTATION_SUBNET_COUNT at hlt ⊢
      rw [Nat.mod_eq_of_lt (by decide : 6 < 2 ^ 64), Nat.mod_eq_of_lt hlt]
    have hmem3_eq : s3.mem = s0.mem := by rw [hmem3, hmem2, hmem1]
    have hcanW_3 : s3.mem.canWrite (addr a.out) 8 = true := by rw [hmem3_eq]; exact hcanW_out
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Arm64.State, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
    obtain ⟨hpc4, hmem4, hst4, hsp4, hreg4⟩ :=
      step_i3 e.prog s3 (addr a.out) (s3.readReg64 (.gpr 2#5)) hx1_3 rfl hcanW_3
    rw [← hs4_eq] at hpc4 hmem4 hst4 hsp4 hreg4
    change s4.pc = s3.pc + 4#64 at hpc4
    change s4.mem = s3.mem.write64 (addr a.out) (s3.readReg64 (.gpr 2#5)) at hmem4
    change s4.status = s3.status at hst4; change s4.sp = s3.sp at hsp4
    change ∀ k : BitVec 5, s4.readReg64 (.gpr k) = s3.readReg64 (.gpr k) at hreg4
    have hload4 : e.prog.CodeLoaded s4.mem := by
      have hcode : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded s3.mem := hprog ▸ hload3
      have hcode4 : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded s4.mem := by
        unfold Arm64.Program.CodeLoaded at hcode ⊢
        rcases hcode with ⟨hb4, hwrap, hbytes⟩
        refine ⟨hb4, hwrap, fun idx hidx => ?_⟩
        have hidx32 : idx < 32 := by
          have hlen : (Arm64.Program.ofWords e.base words0.toList).code.length = 32 := by
            rw [ofWords_code_length]; decide
          rwa [hlen] at hidx
        have hnot_out : ¬Within a.out 8 (e.base + BitVec.ofNat 64 idx) := by
          intro hw
          apply hadm.dataApart _ hw
          change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 idx)
          rw [htb, show words0.size = 8 by decide]
          have hsum : e.base.toNat + idx < 2 ^ 64 := by
            have := hadm.placed; rw [htb, show words0.size = 8 by decide] at this; omega
          unfold Within
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
            Nat.mod_eq_of_lt hsum]
          omega
        have hpt := hbytes idx hidx
        rw [hmem4]
        refine ⟨?_, ?_, ?_⟩
        · have hwb : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
          rw [hwb] at hpt ⊢
          rw [read8_write64_outside s3.mem a.out hout_fit _ _ hnot_out]; exact hpt.1
        · rw [perm_write64]; exact hpt.2.1
        · exact isLazyFree_write64_false s3.mem _ _ _ hpt.2.2
      rwa [hprog]
    have hrun4 : s4.status = .Running := hst4.trans hrun3
    have hpc4' : s4.pc = e.base + 16#64 := by rw [hpc4, hpc3', BitVec.add_assoc]; rfl

    -- Step 4: mov x0, #0
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
      rw [hprog, hpc4']
      simpa [show (4 : Nat) * 4 = 16 from rfl] using
        (fetch_word_at e.base words0 s4.mem (hprog ▸ hload4) ⟨4, by decide⟩).trans (by simp [dec4])
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Arm64.State, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
    obtain ⟨hpc5, hmem5, hst5, hsp5, hx0_5, hreg5⟩ := step_i4 e.prog s4
    rw [← hs5_eq] at hpc5 hmem5 hst5 hsp5 hx0_5 hreg5
    change s5.pc = s4.pc + 4#64 at hpc5; change s5.mem = s4.mem at hmem5
    change s5.status = s4.status at hst5; change s5.sp = s4.sp at hsp5
    change s5.readReg64 (.gpr 0#5) = 0#64 at hx0_5
    change ∀ k : BitVec 5, k ≠ 0#5 → s5.readReg64 (.gpr k) = s4.readReg64 (.gpr k) at hreg5
    have hload5 : e.prog.CodeLoaded s5.mem := hmem5 ▸ hload4
    have hrun5 : s5.status = .Running := hst5.trans hrun4
    have hpc5' : s5.pc = e.base + 20#64 := by rw [hpc5, hpc4', BitVec.add_assoc]; rfl

    -- Step 5: ret
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
      rw [hprog, hpc5']
      simpa [show (4 : Nat) * 5 = 20 from rfl] using
        (fetch_word_at e.base words0 s5.mem (hprog ▸ hload5) ⟨5, by decide⟩).trans (by simp [dec5])
    have hret_addr : s5.readReg64 (.gpr 30#5) = ret e := by
      rw [hreg5 30#5 (by decide), hreg4 30#5, hreg3 30#5, hreg2 30#5 (by decide), hreg1 30#5 (by decide), hs0_eq]
      rfl
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Arm64.State, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
    obtain ⟨hpc6, hmem6, hst6, hsp6, hreg6⟩ := step_ret i5 (Or.inl rfl) e.prog s5 (ret e) hret_addr
    rw [← hs6_eq] at hpc6 hmem6 hst6 hsp6 hreg6
    change s6.pc = ret e at hpc6; change s6.mem = s5.mem at hmem6
    change s6.status = s5.status at hst6; change s6.sp = s5.sp at hsp6
    change ∀ k : BitVec 5, s6.readReg64 (.gpr k) = s5.readReg64 (.gpr k) at hreg6
    have hrun6 : s6.status = .Running := hst6.trans hrun5
    let evs : List Event :=
      [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2,
       e.mkEvent i3 s3, e.mkEvent i4 s4, e.mkEvent i5 s5]
    have hwalk : DWalk e.prog e.mkEvent 0 e.state s6 evs := by
      rw [← hs0_eq]
      refine dwalk_flat_step hrun0 hf0 rfl rfl ?_
      rw [← hs1_eq]
      refine dwalk_flat_step hrun1 hf1 rfl rfl ?_
      rw [← hs2_eq]
      refine dwalk_flat_step hrun2 hf2 rfl rfl ?_
      rw [← hs3_eq]
      refine dwalk_flat_step hrun3 hf3 rfl rfl ?_
      rw [← hs4_eq]
      refine dwalk_flat_step hrun4 hf4 rfl rfl ?_
      rw [← hs5_eq, hs6_eq]
      exact DWalk.last hrun5 hf5 rfl (hs6_eq ▸ hrun6)
    have hmem6_eq : s6.mem = s0.mem.write64 (addr a.out) (s3.readReg64 (.gpr 2#5)) := by
      rw [hmem6, hmem5, hmem4, hmem3_eq]
    have hsp_all : ∀ ev ∈ evs, ev.low = e.state.sp := by
      intro ev hev
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk]
      · exact congrArg Arm64.State.sp hs0_eq
      · exact hsp1.trans (congrArg Arm64.State.sp hs0_eq)
      · exact (hsp2.trans hsp1).trans (congrArg Arm64.State.sp hs0_eq)
      · exact (hsp3.trans (hsp2.trans hsp1)).trans (congrArg Arm64.State.sp hs0_eq)
      · exact (hsp4.trans (hsp3.trans (hsp2.trans hsp1))).trans (congrArg Arm64.State.sp hs0_eq)
      · exact (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1)))).trans (congrArg Arm64.State.sp hs0_eq)
    have hstack0 : stackUse e evs = 0 := stackUse_eq_zero_of_sp e evs hsp_all
    have hcalls0 : calls e evs = [] := calls_eq_nil_of_all e evs fun ev hev => by
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hmk] <;> rfl
    have hreads_eq : (project e s6 evs).reads = expectedReads e a := by
      dsimp only [project, expectedReads, dataBytes]
      simp [evs, hmk, mkEv, i0, i1, i2, i3, i4, i5, dataAccesses, evalAddrMode,
        MemWidth.bytes, hx0, haddr_extra]
    have hwrites_eq : (project e s6 evs).writes = expectedWrites e m a := by
      dsimp only [project, expectedWrites, dataBytes]
      rw [ite_eq_right (by intro h; exact hov h)]
      simp [evs, hmk, mkEv, i0, i1, i2, i3, i4, i5, dataAccesses, evalAddrMode,
        MemWidth.bytes, hx1_3]
    have hreads_sub : ∀ p ∈ dataBytes e false evs, spec.readable m a p := by
      intro p hp
      change p ∈ (project e s6 evs).reads at hp
      rw [hreads_eq] at hp
      simp only [expectedReads, DataAccess.addresses, List.mem_filter, List.mem_map,
        List.mem_range, Bool.and_eq_true] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      exact addr_within_sub hcfg_fit (by unfold CONFIG_SIZE CONFIG_ATTESTATION_SUBNET_EXTRA_BITS; omega) hj
    have hwrites_sub : ∀ p ∈ dataBytes e true evs, spec.writable m a p := by
      intro p hp
      change p ∈ (project e s6 evs).writes at hp
      rw [hwrites_eq] at hp
      dsimp only [expectedWrites] at hp
      simp only [hov, ↓reduceIte, DataAccess.addresses, List.mem_filter, List.mem_map,
        List.mem_range, Bool.and_eq_true] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      exact addr_within_sub (off := 0) hout_fit (by omega) hj
    refine ⟨s6, evs, hwalk, ?_, ?_, hreads_eq, hwrites_eq, hcalls0, rfl, by
      dsimp only [project]; simp only [hov, ↓reduceIte]; rfl⟩
    · refine
        { result := by
            rw [Lantern.Reference.ComputeAttestationSubnetPrefixBits.spec_result_eq m a _ _,
              result_no_overflow hcnt hlt]
            refine ⟨?_, ?_⟩
            · dsimp only [project, argReg]; rw [hreg6 0#5, hx0_5]; rfl
            · refine ⟨hlt, ?_⟩
              dsimp only [project]; rw [hmem6_eq]
              change u64At (fun p => (s0.mem.write64 (addr a.out) (s3.readReg64 (.gpr 2#5))).read8 p) a.out = _
              rw [readLE_write64 s0.mem a.out _ hout_fit, hx2_3, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by unfold CEILLOG2_ATTESTATION_SUBNET_COUNT at hlt; omega)]
          writes := fun p hp => Or.inl (hwrites_sub p hp)
          reads := fun p hp => Or.inl (hreads_sub p hp)
          unchanged := fun p hnw _ _ => by
            dsimp only [project]
            rw [hmem6_eq]
            exact (read8_write64_outside s0.mem a.out hout_fit _ p hnw).trans (hs0_eq ▸ hadm.memory p)
          rollback := fun hnz p hst => False.elim hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by dsimp only [project] at hc; rw [hcalls0] at hc; cases hc
          stack := by dsimp only [project]; rw [hstack0]; exact Nat.zero_le _
          steps := by dsimp only [project]; change 6 ≤ 6; omega
          effects := rfl }
    · refine ⟨hpc6, (hsp6.trans (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1))))).trans (congrArg Arm64.State.sp hs0_eq), ?_, ?_⟩
      · intro k hk1 hk2
        have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have hk2' : BitVec.ofNat 5 k ≠ 2#5 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        unfold argReg
        rw [hreg6 _, hreg5 _ hk0, hreg4 _, hreg3 _, hreg2 _ hk2', hreg1 _ hk2', hs0_eq]
      · unfold argReg
        rw [hreg6 _, hreg5 _ (by decide), hreg4 _, hreg3 _, hreg2 _ (by decide), hreg1 _ (by decide), hs0_eq]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem publicTrace_core (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : Arm64.State) (r₁ r₂ : Run)
    (hent1 : spec.entry m₁ a) (hent2 : spec.entry m₂ a)
    (hfix1 : fixEnv e₁) (hadm1 : Admissible (argsList a) (spec.stackBound .arm64 m₁ a) (spec.readable m₁ a) (spec.writable m₁ a) e₁ m₁)
    (hfix2 : fixEnv e₂) (hadm2 : Admissible (argsList a) (spec.stackBound .arm64 m₂ a) (spec.readable m₂ a) (spec.writable m₂ a) e₂ m₂)
    (hpub : SamePublic e₁ e₂)
    (hnonsec : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (hex1 : Exec e₁ f₁ r₁) (hex2 : Exec e₂ f₂ r₂) :
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps := by
  rcases hex1 with ⟨evs₁, hw₁, hp₁⟩
  rcases hex2 with ⟨evs₂, hw₂, hp₂⟩
  obtain ⟨f₁', evs₁', hw₁', _, _, hrds₁, hwr₁, hcl₁, heff₁, hst₁⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨f₂', evs₂', hw₂', _, _, hrds₂, hwr₂, hcl₂, heff₂, hst₂⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₁ hw₁'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₂ hw₂'
  rw [hp₁, hp₂]
  have hcfg_extra_fit : Fits (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) 8 := by
    obtain ⟨_, hcfg_fit, _⟩ := hent1
    unfold Fits CONFIG_SIZE CONFIG_ATTESTATION_SUBNET_EXTRA_BITS at *; omega
  have hu64_eq : u64At m₁ (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) =
      u64At m₂ (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) := by
    have hcongr : ∀ (n b : Nat),
        (∀ j < n, m₁ (addr (b + j)) = m₂ (addr (b + j))) →
        readLE m₁ b n = readLE m₂ b n := by
      intro n
      induction n with
      | zero => intro b _; rfl
      | succ n ih =>
        intro b hb
        unfold readLE byteAt
        have h0 : m₁ (addr b) = m₂ (addr b) := by simpa using hb 0 (by omega)
        have hrest : readLE m₁ (b + 1) n = readLE m₂ (b + 1) n := by
          apply ih
          intro j hj
          have h1 := hb (j + 1) (by omega)
          rwa [show b + (j + 1) = (b + 1) + j by omega] at h1
        rw [h0, hrest]
    apply hcongr 8 (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS)
    intro j hj
    apply hnonsec
    · have h1 : a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS + j < 2 ^ 64 := by
        unfold Fits at hcfg_extra_fit; omega
      change a.config ≤ (BitVec.ofNat 64 (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS + j)).toNat ∧
        (BitVec.ofNat 64 (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS + j)).toNat < a.config + CONFIG_SIZE
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
      unfold CONFIG_SIZE CONFIG_ATTESTATION_SUBNET_EXTRA_BITS at *; omega
    · exact id
  rcases hpub with ⟨hbase, hts, _, hsb, _, hsp, _⟩
  have hstk_eq : ∀ p, stack e₁ p ↔ stack e₂ p := by
    intro p; simp only [stack, hsp, hsb]
  have himg_eq : ∀ p, image e₁ p ↔ image e₂ p := by
    intro p; simp only [image, Within, hbase, hts]
  have hfilt_eq : ∀ p,
      (!decide (stack e₁ p) && !decide (image e₁ p)) =
      (!decide (stack e₂ p) && !decide (image e₂ p)) := by
    intro p
    have hs : decide (stack e₁ p) = decide (stack e₂ p) := by
      by_cases h1 : stack e₁ p
      · simp [h1, (hstk_eq p).mp h1]
      · simp [h1, mt (hstk_eq p).mpr h1]
    have hi : decide (image e₁ p) = decide (image e₂ p) := by
      by_cases h1 : image e₁ p
      · simp [h1, (himg_eq p).mp h1]
      · simp [h1, mt (himg_eq p).mpr h1]
    rw [hs, hi]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrds₁, hrds₂]; exact List.filter_congr fun p _ => hfilt_eq p
  · rw [hwr₁, hwr₂]; dsimp only [expectedWrites]; rw [hu64_eq]
    split
    · rfl
    · exact List.filter_congr fun p _ => hfilt_eq p
  · rw [hcl₁, hcl₂]
  · rw [heff₁, heff₂]
  · rw [hst₁, hst₂, hu64_eq]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub hnonsec hex1 hex2
  exact publicTrace_core e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 hfix1 hadm1 hfix2 hadm2 hpub hnonsec hex1 hex2

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let wBase : BitVec 64 := 0x1000#64
  let wArgs : Args := ⟨0x20000, 0x21000⟩
  let wProg := Arm64.Program.ofWords wBase words0.toList
  let baseMem := mkCodeMem wBase wProg
  let wMem : Arm64.Memory :=
    { cells := fun p =>
        if p = addr (wArgs.config + CONFIG_ATTESTATION_SUBNET_COUNT) then some (Perm.rw, 64#8)
        else if Within wArgs.config CONFIG_SIZE p ∨ Within wArgs.out 8 p then some (Perm.rw, 0#8)
        else baseMem.cells p }
  let wState : Arm64.State :=
    { (default : Arm64.State) with
      pc := wBase
      sp := 0x30000#64
      status := .Running
      mem := wMem }.writeReg64 (.gpr 0#5) (addr wArgs.config) |>.writeReg64 (.gpr 1#5) (addr wArgs.out)
  let e : Env :=
    { state := wState
      prog := wProg
      base := wBase
      textBytes := 4 * words0.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hbaseLoad : wProg.CodeLoaded baseMem :=
    mkCodeMem_codeLoaded wBase words0 (by decide) (by decide)
  have hload : wProg.CodeLoaded wMem := by
    unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
    rcases hbaseLoad with ⟨hb4, hwrap, hbytes⟩
    refine ⟨hb4, hwrap, fun idx hidx => ?_⟩
    have hidx32 : idx < 32 := by
      have hlen : wProg.code.length = 32 := by
        dsimp only [wProg]; rw [ofWords_code_length]; decide
      rwa [hlen] at hidx
    have hpt := hbytes idx hidx
    have hwb : wProg.base = wBase := rfl
    have hidx64 : (BitVec.ofNat 64 idx).toNat = idx := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
    have hwb64 : wBase.toNat = 0x1000 := rfl
    have hp_nat : (wBase + BitVec.ofNat 64 idx).toNat = 0x1000 + idx := by
      rw [BitVec.toNat_add, hidx64, hwb64, Nat.mod_eq_of_lt (by omega : 0x1000 + idx < 2 ^ 64)]
    have hne_cnt : wBase + BitVec.ofNat 64 idx ≠ addr (wArgs.config + CONFIG_ATTESTATION_SUBNET_COUNT) := by
      intro h; have h1 := congrArg BitVec.toNat h; rw [hp_nat] at h1
      change 0x1000 + idx = (BitVec.ofNat 64 (0x20000 + 1128)).toNat at h1
      have hval : (BitVec.ofNat 64 (0x20000 + 1128)).toNat = 0x20468 := rfl
      omega
    have hnot_cfg : ¬Within wArgs.config CONFIG_SIZE (wBase + BitVec.ofNat 64 idx) := by
      intro hw; unfold Within at hw; rw [hp_nat] at hw
      dsimp only [wArgs, CONFIG_SIZE] at hw; omega
    have hnot_out : ¬Within wArgs.out 8 (wBase + BitVec.ofNat 64 idx) := by
      intro hw; unfold Within at hw; rw [hp_nat] at hw
      dsimp only [wArgs] at hw; omega
    have hcell : wMem.cells (wBase + BitVec.ofNat 64 idx) = baseMem.cells (wBase + BitVec.ofNat 64 idx) := by
      dsimp only [wMem]
      rw [ite_eq_right hne_cnt, ite_eq_right (by rintro (h | h); exact hnot_cfg h; exact hnot_out h)]
    rw [hwb] at hpt ⊢
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Arm64.Memory.read8]; rw [hcell]; exact hpt.1
    · dsimp only [Arm64.Memory.perm, Arm64.Memory.rawPerm]; rw [hcell]; exact hpt.2.1
    · dsimp only [Arm64.Memory.isLazyFree]; rw [hcell]; exact hpt.2.2
  have hcnt : u64At wMem.read8 (wArgs.config + CONFIG_ATTESTATION_SUBNET_COUNT) = ATTESTATION_SUBNET_COUNT := by
    have hb : ∀ j < 8,
        (byteAt wMem.read8 (wArgs.config + CONFIG_ATTESTATION_SUBNET_COUNT + j)).toNat =
          if j = 0 then 64 else 0 := by
      intro j hj
      unfold byteAt Arm64.Memory.read8
      have had : addr (wArgs.config + CONFIG_ATTESTATION_SUBNET_COUNT + j) =
          BitVec.ofNat 64 (0x20000 + 1128 + j) := rfl
      rw [had]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · dsimp only [wMem, wArgs, CONFIG_ATTESTATION_SUBNET_COUNT]
          decide
    have hread8 : ∀ b : Nat,
        readLE wMem.read8 b 8 =
          (byteAt wMem.read8 b).toNat + 256 * ((byteAt wMem.read8 (b + 1)).toNat +
          256 * ((byteAt wMem.read8 (b + 2)).toNat + 256 * ((byteAt wMem.read8 (b + 3)).toNat +
          256 * ((byteAt wMem.read8 (b + 4)).toNat + 256 * ((byteAt wMem.read8 (b + 5)).toNat +
          256 * ((byteAt wMem.read8 (b + 6)).toNat + 256 * ((byteAt wMem.read8 (b + 7)).toNat + 256 * 0))))))) :=
      fun _ => rfl
    unfold u64At
    rw [hread8]
    have b0 : (byteAt wMem.read8 (wArgs.config + CONFIG_ATTESTATION_SUBNET_COUNT)).toNat = 64 := by
      simpa using hb 0 (by omega)
    rw [b0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
      hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
    decide
  refine ⟨e, wMem.read8, wArgs,
    ⟨by decide, by unfold Fits CONFIG_SIZE; decide, hcnt,
     by decide, by unfold Fits; decide, by unfold Apart CONFIG_SIZE; decide⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  refine
    { loaded := hload
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 =>
          change (({ (default : Arm64.State) with
            pc := wBase, sp := 0x30000#64, status := .Running, mem := wMem }.writeReg64
              (.gpr 0#5) (addr wArgs.config)).writeReg64 (.gpr 1#5) (addr wArgs.out)).readReg64 (.gpr 0#5) = _
          rw [writeReg64_readReg64_diff _ _ _ _ (by decide),
              writeReg64_readReg64_same _ _ (by decide)]
          rfl
        | 1 =>
          change (({ (default : Arm64.State) with
            pc := wBase, sp := 0x30000#64, status := .Running, mem := wMem }.writeReg64
              (.gpr 0#5) (addr wArgs.config)).writeReg64 (.gpr 1#5) (addr wArgs.out)).readReg64 (.gpr 1#5) = _
          rw [writeReg64_readReg64_same _ _ (by decide)]
          rfl
        | n + 2 => simp [argsList] at hi; omega
      argFit := fun x hx => by
        simp only [argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by simp only [stack, e, wState] at hp; omega
      dataApart := fun p hw hc => by
        have hw' : 0x21000 ≤ p.toNat ∧ p.toNat < 0x21000 + 8 := hw
        have hc' : 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 4 * words0.size := hc
        have hws : words0.size = 8 := by decide
        omega
      stackPerm := fun p hp => by simp only [stack, e, wState] at hp; omega
      readPerm := fun p hp => by
        change Within wArgs.config CONFIG_SIZE p at hp
        have hcell : wMem.cells p =
            some (some Perm.rw, if p = addr (wArgs.config + CONFIG_ATTESTATION_SUBNET_COUNT) then 64#8 else 0#8) := by
          dsimp only [wMem]
          by_cases h1 : p = addr (wArgs.config + CONFIG_ATTESTATION_SUBNET_COUNT)
          · simp [h1]
          · simp [h1, hp]
        have hp1 : wMem.perm p = some Perm.rw := by
          simp only [Arm64.Memory.perm, hcell]; rfl
        have hp2 : wMem.isLazyFree p = false := by
          simp only [Arm64.Memory.isLazyFree, hcell]; rfl
        have hm : e.state.mem = wMem := rfl
        simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, hm]
        rw [hp1, hp2]; rfl
      writePerm := fun p hp => by
        change Within wArgs.out 8 p at hp
        have hcell : wMem.cells p =
            some (some Perm.rw, if p = addr (wArgs.config + CONFIG_ATTESTATION_SUBNET_COUNT) then 64#8 else 0#8) := by
          dsimp only [wMem]
          by_cases h1 : p = addr (wArgs.config + CONFIG_ATTESTATION_SUBNET_COUNT)
          · simp [h1]
          · simp [h1, hp]
        have hp1 : wMem.perm p = some Perm.rw := by
          simp only [Arm64.Memory.perm, hcell]; rfl
        have hp2 : wMem.isLazyFree p = false := by
          simp only [Arm64.Memory.isLazyFree, hcell]; rfl
        have hm : e.state.mem = wMem := rfl
        simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, hm]
        rw [hp1, hp2]; exact ⟨rfl, rfl⟩ }

end Lantern.ARM64.lantern_compute_attestation_subnet_prefix_bits
