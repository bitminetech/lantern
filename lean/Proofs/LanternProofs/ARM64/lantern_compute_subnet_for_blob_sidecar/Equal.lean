import LanternReference.ComputeSubnetForBlobSidecar
import LanternModels.ARM64.lantern_compute_subnet_for_blob_sidecarImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_compute_subnet_for_blob_sidecar` on ARM64
(`Armv8.0-A`, AAPCS64), covering both `deneb` and `electra` variants across
`mainnet` and `minimal` presets.
-/
namespace Lantern.Proofs.ARM64.lantern_compute_subnet_for_blob_sidecar

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_compute_subnet_for_blob_sidecar
open Lantern.Reference
open Lantern.Reference.ComputeSubnetForBlobSidecar
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.ComputeSubnetForBlobSidecar.spec
abbrev argsList := Lantern.Reference.ComputeSubnetForBlobSidecar.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 10

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

private def i0 (isElectra : Bool) : Arm64.Instr :=
  .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) (if isElectra then 0x410#64 else 0x408#64))
private def i1 : Arm64.Instr := .cbz .W64 false (.gpr 4#5) 0x1c#64
private def i2 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0#64)
private def i3 : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 5#5) (.gpr 3#5) (.gpr 4#5)
private def i4 : Arm64.Instr := .dataProc3 .W64 .MSUB (.gpr 5#5) (.gpr 5#5) (.gpr 4#5) (.gpr 3#5)
private def i5 : Arm64.Instr := .str .X64 (.gpr 5#5) (.Offset (.gpr 2#5) 0#64)
private def i6 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i7 : Arm64.Instr := .ret (.gpr 30#5)
private def i8 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 4#16 0
private def i9 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0_false : Arm64.decode words0[0] = some (i0 false) := by decide
private theorem dec0_true : Arm64.decode words1[0] = some (i0 true) := by decide
private theorem dec1 : Arm64.decode words0[1] = some i1 := by decide
private theorem dec2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec3 : Arm64.decode words0[3] = some i3 := by decide
private theorem dec4 : Arm64.decode words0[4] = some i4 := by decide
private theorem dec5 : Arm64.decode words0[5] = some i5 := by decide
private theorem dec6 : Arm64.decode words0[6] = some i6 := by decide
private theorem dec7 : Arm64.decode words0[7] = some i7 := by decide
private theorem dec8 : Arm64.decode words0[8] = some i8 := by decide
private theorem dec9 : Arm64.decode words0[9] = some i9 := by decide

def variantWords : Variant → Array (BitVec 32)
  | ⟨none, .mainnet, some .deneb, _⟩ => words0
  | ⟨none, .mainnet, some .electra, _⟩ => words1
  | ⟨none, .minimal, some .deneb, _⟩ => words0
  | ⟨none, .minimal, some .electra, _⟩ => words1
  | _ => words0

def forkWords : Lantern.Models.Fork → Array (BitVec 32)
  | .electra => words1
  | _ => words0

def HasImage (e : Env) (v : Variant) : Prop :=
  let ws := variantWords v
  e.prog = Arm64.Program.ofWords e.base ws.toList ∧
  e.textBytes = 4 * ws.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Lantern.Models.Preset) (fk : Lantern.Models.Fork) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset a.fork }

private theorem variantWords_eq_forkWords {v : Variant} (hv : v ∈ variants)
    (fk : Lantern.Models.Fork) (hfk : v.fork = some fk) : variantWords v = forkWords fk := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;>
    cases hfk <;> rfl

private theorem forkWords_size (fk : Lantern.Models.Fork) : (forkWords fk).size = 10 := by
  cases fk <;> decide

private theorem dec_forkWords_0 (fk : Lantern.Models.Fork) :
    Arm64.decode ((forkWords fk)[0]'(by rw [forkWords_size]; decide)) =
      some (i0 (decide (fk = Lantern.Models.Fork.electra))) := by
  cases fk <;> decide

private theorem forkWords_tail_eq (fk : Lantern.Models.Fork) (k : Nat)
    (hk : 1 ≤ k) (hk2 : k < 10) :
    (forkWords fk)[k]'(by rw [forkWords_size]; exact hk2) = words0[k]'(by rw [show words0.size = 10 from by decide]; exact hk2) := by
  cases fk <;> (
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)

private theorem bv64_msub_udiv_eq_umod (x y : BitVec 64) (hy : y ≠ 0#64) :
    x - (x / y) * y = BitVec.ofNat 64 (x.toNat % y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hx_lt : x.toNat < 2 ^ 64 := x.isLt
  have hy_lt : y.toNat < 2 ^ 64 := y.isLt
  have hy_pos : 0 < y.toNat := by
    rcases Nat.eq_zero_or_pos y.toNat with h0 | hp
    · exfalso; apply hy; exact BitVec.eq_of_toNat_eq h0
    · exact hp
  have hdm : x.toNat / y.toNat * y.toNat + x.toNat % y.toNat = x.toNat := by
    have := Nat.div_add_mod x.toNat y.toNat
    rw [Nat.mul_comm] at this
    exact this
  have hmul_le : x.toNat / y.toNat * y.toNat ≤ x.toNat := by omega
  have hmul_lt : x.toNat / y.toNat * y.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hmul_le hx_lt
  have hprod : ((x / y) * y).toNat = x.toNat / y.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv, Nat.mod_eq_of_lt hmul_lt]
  have hmod_lt : x.toNat % y.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ hy_pos) (Nat.le_of_lt hy_lt)
  rw [BitVec.toNat_sub, hprod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod_lt]
  omega

private theorem step_i0 (prog : Arm64.Program) (isElectra : Bool) (s : Arm64.State)
    (src : BitVec 64)
    (hx1 : s.readReg64 (.gpr 1#5) = src)
    (hcan : s.mem.canRead (src + (if isElectra then 0x410#64 else 0x408#64)) 8 = true) :
    let s' := prog.evalInst (i0 isElectra) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 4#5) = s.mem.read64 (src + (if isElectra then 0x410#64 else 0x408#64)) ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i0, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, hx1, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i1 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i1 s
    s'.pc = (if s.readReg64 (.gpr 4#5) == 0#64 then s.pc + 0x1c#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : (s.readReg64 (.gpr 4#5) == 0#64) = true
  · have heq : prog.evalInst i1 s = s.setPC (s.pc + 0x1c#64) := by
      simp [Arm64.Program.evalInst, i1, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst i1 s = s.advancePC := by
      simp [Arm64.Program.evalInst, i1, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) (src : BitVec 64)
    (hx0 : s.readReg64 (.gpr 0#5) = src) (hcan : s.mem.canRead src 8 = true) :
    let s' := prog.evalInst i2 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = s.mem.read64 src ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i2, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, hx0, BitVec.add_zero, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State)
    (hx4 : s.readReg64 (.gpr 4#5) ≠ 0#64) :
    let s' := prog.evalInst i3 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 3#5) / s.readReg64 (.gpr 4#5) ∧
    (∀ k : BitVec 5, k ≠ 5#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hne : (s.readReg64 (.gpr 4#5) == 0#64) = false := beq_false_of_ne hx4
  simp only [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc, execDataProc2,
    Arm64.State.readReg, Arm64.State.writeReg, hne, Bool.false_eq_true, ↓reduceIte,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 5#5) =
      s.readReg64 (.gpr 3#5) - s.readReg64 (.gpr 5#5) * s.readReg64 (.gpr 4#5) ∧
    (∀ k : BitVec 5, k ≠ 5#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i4, Arm64.execInstWithSvc, execDataProc3,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i5 (prog : Arm64.Program) (s : Arm64.State) (dst v : BitVec 64)
    (hx2 : s.readReg64 (.gpr 2#5) = dst) (hx5 : s.readReg64 (.gpr 5#5) = v)
    (hcan : s.mem.canWrite dst 8 = true) :
    let s' := prog.evalInst i5 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 dst v ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i5, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, Arm64.MemWidth.bytes,
    Arm64.Memory.writeSized, hx2, BitVec.add_zero, hcan, hx5,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC, Arm64.State.setMem]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_i6 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i6 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 0#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i6, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i8 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i8 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 4#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i8, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_ret (prog : Arm64.Program) (i : Arm64.Instr)
    (hi : i = .ret (.gpr 30#5)) (s : Arm64.State) (target : BitVec 64)
    (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst i s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  subst hi
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, hx30, Arm64.State.setPC]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem dwalk_flat_step_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false) (hcall : isCall i = false)
    (hs1 : s1 = prog.evalInst i s)
    (hrest : DWalk prog mkEv 0 s1 t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) := by
  subst hs1
  exact dwalk_flat_step hrun hfetch hret hcall hrest

private theorem write64_CodeLoaded (base : BitVec 64) (words : Array (BitVec 32))
    (mem : Arm64.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8)
    (hload : (Arm64.Program.ofWords base words.toList).CodeLoaded mem)
    (hapart : ∀ p, Within a 8 p → ¬Within base.toNat (4 * words.size) p) :
    (Arm64.Program.ofWords base words.toList).CodeLoaded (mem.write64 (addr a) v) := by
  rw [Arm64.Program.CodeLoaded] at hload ⊢
  obtain ⟨halign, hbfit, hbytes⟩ := hload
  have hbase : (Arm64.Program.ofWords base words.toList).base = base := rfl
  have hlen : (Arm64.Program.ofWords base words.toList).code.length = 4 * words.size := by
    simpa [Array.length_toList] using ofWords_code_length base words.toList
  rw [hbase] at hbfit hbytes ⊢
  refine ⟨halign, hbfit, fun i hi => ?_⟩
  have hbi := hbytes i hi
  have hp_nw : ¬Within a 8 (base + BitVec.ofNat 64 i) := by
    intro hw
    apply hapart _ hw
    have hi64 : i < 2 ^ 64 := by rw [hlen] at hi; omega
    have hsum : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
        Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
    change base.toNat ≤ (base + BitVec.ofNat 64 i).toNat ∧
      (base + BitVec.ofNat 64 i).toNat < base.toNat + 4 * words.size
    rw [hsum]
    exact ⟨Nat.le_add_right _ _, by rw [← hlen]; exact Nat.add_lt_add_left hi _⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [read8_write64_outside mem a hfit v _ hp_nw]; exact hbi.1
  · rw [perm_write64]; exact hbi.2.1
  · exact isLazyFree_write64_false mem (addr a) _ v hbi.2.2

private theorem mem_dataBytes_iff (e : Contract.Env) (write : Bool) (evs : List Contract.Event)
    (p : BitVec 64) :
    p ∈ Contract.dataBytes e write evs →
      ∃ acc ∈ evs.flatMap Contract.Event.accesses,
        acc.write = write ∧ p ∈ DataAccess.addresses acc := by
  intro hp
  unfold Contract.dataBytes at hp
  rw [List.mem_filter, List.mem_flatMap] at hp
  rcases hp with ⟨⟨acc, hmem, hp_acc⟩, _⟩
  rw [List.mem_filter] at hmem
  exact ⟨acc, hmem.1, beq_iff_eq.mp hmem.2, hp_acc⟩

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (isZero : Bool) (hisZ : isZero = decide (subnetCount m a = 0))
    (hent : spec.entry m a) (hvm : VariantMatch e a.preset a.fork)
    (hadm : Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses =
        (if isZero = false then
          [⟨false, addr (a.config + subnetCountOffset a.fork), 8⟩,
           ⟨false, addr a.blobIndex, 8⟩,
           ⟨true, addr a.out, 8⟩]
         else
          [⟨false, addr (a.config + subnetCountOffset a.fork), 8⟩]) ∧
      Contract.project e f evs =
        { status := if isZero = true then Status.INVALID_OVERFLOW else Status.OK
          after := fun p => f.mem.read8 p
          reads := Contract.dataBytes e false evs
          writes := Contract.dataBytes e true evs
          calls := []
          effects := []
          stack := 0
          steps := if isZero = true then 4 else 8 } ∧
      evs.length = (if isZero = true then 4 else 8) ∧
      (isZero = false → ∀ p, f.mem.read8 p =
        (e.state.mem.write64 (addr a.out)
          (BitVec.ofNat 64 (u64At m a.blobIndex % subnetCount m a))).read8 p) ∧
      (isZero = true → ∀ p, f.mem.read8 p = m p) ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      (∀ p ∈ Contract.dataBytes e false evs, spec.readable m a p) ∧
      (∀ p ∈ Contract.dataBytes e true evs, spec.writable m a p) ∧
      Contract.Returned e f := by
  rcases hent with ⟨hfk_valid, _ha_b, hfit_b, _ha_c, hfit_c, _ha_o, hfit_o, hap_ob, hap_oc⟩
  obtain ⟨v, hv, _, hfk_v, him⟩ := hvm
  have hvarWords := variantWords_eq_forkWords hv a.fork hfk_v
  have hprog : e.prog = Arm64.Program.ofWords e.base (forkWords a.fork).toList := by
    rw [him.1, hvarWords]
  have htb : e.textBytes = 4 * (forkWords a.fork).size := by
    rw [him.2.1, hvarWords]
  have hmk : e.mkEvent = mkEv := him.2.2.1
  have heoff : e.entryOffset = 0 := him.2.2.2
  have hload : (Arm64.Program.ofWords e.base (forkWords a.fork).toList).CodeLoaded e.state.mem := by
    rw [← hprog]; exact hadm.loaded

  let s0 := e.state
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = e.base := by simpa [heoff] using hadm.pc
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.blobIndex := hadm.argRegs 0 (by simp [argsList, ComputeSubnetForBlobSidecar.argsList])
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.config := hadm.argRegs 1 (by simp [argsList, ComputeSubnetForBlobSidecar.argsList])
  have hx2 : s0.readReg64 (.gpr 2#5) = addr a.out := hadm.argRegs 2 (by simp [argsList, ComputeSubnetForBlobSidecar.argsList])

  have hoff : subnetCountOffset a.fork + 8 ≤ configSize := by
    rcases hfk_valid with h | h <;> rw [h] <;> decide
  have hcnt_fit : Fits (a.config + subnetCountOffset a.fork) 8 := by
    unfold Fits at hfit_c ⊢; omega
  have hdisp_addr : addr a.config + (if decide (a.fork = .electra) then 0x410#64 else 0x408#64) =
      addr (a.config + subnetCountOffset a.fork) := by
    rcases hfk_valid with h | h
    · simp only [h, decide_eq_true_eq, show (Lantern.Models.Fork.deneb = Lantern.Models.Fork.electra) ↔ False by decide,
        ↓reduceIte, subnetCountOffset, blobSidecarSubnetCountOffset]
      exact addr_add_nat a.config 0x408 (by unfold Fits at hcnt_fit; simp [h, subnetCountOffset, blobSidecarSubnetCountOffset] at hcnt_fit; omega)
    · simp only [h, decide_eq_true_eq, ↓reduceIte, subnetCountOffset, blobSidecarSubnetCountElectraOffset]
      exact addr_add_nat a.config 0x410 (by unfold Fits at hcnt_fit; simp [h, subnetCountOffset, blobSidecarSubnetCountElectraOffset] at hcnt_fit; omega)

  have hcanR_c : s0.mem.canRead (addr (a.config + subnetCountOffset a.fork)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    apply hadm.readPerm
    rw [addr_add_nat (a.config + subnetCountOffset a.fork) j (by unfold Fits at hcnt_fit; omega)]
    dsimp only [spec, ComputeSubnetForBlobSidecar.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hcnt_fit; omega)]
    right; omega

  have hcanR_b : s0.mem.canRead (addr a.blobIndex) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    apply hadm.readPerm
    rw [addr_add_nat a.blobIndex j (by unfold Fits at hfit_b; omega)]
    dsimp only [spec, ComputeSubnetForBlobSidecar.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_b; omega)]
    left; omega

  have hcanW_o : s0.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    refine (hadm.writePerm _ ?_).2
    rw [addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
    dsimp only [spec, ComputeSubnetForBlobSidecar.spec, writable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)]
    omega

  -- Step 0: ldr x4, [x1, #disp]
  have hfetch0 : e.prog.fetchMem s0.mem s0.pc = some (i0 (decide (a.fork = .electra))) := by
    rw [← dec_forkWords_0 a.fork, hpc0, hprog]
    simpa [BitVec.mul_zero, BitVec.add_zero] using
      fetch_word_at e.base (forkWords a.fork) s0.mem hload ⟨0, by rw [forkWords_size]; decide⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Arm64.State, s1 = e.prog.evalInst (i0 (decide (a.fork = .electra))) s0 := ⟨_, rfl⟩
  have hst0 := step_i0 e.prog (decide (a.fork = .electra)) s0 (addr a.config) hx1
    (by rw [hdisp_addr]; exact hcanR_c)
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp, hs1_x4_0, hs1_regs⟩ := hst0
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc0, hpc0]
  have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (subnetCount m a) := by
    rw [hs1_x4_0, hdisp_addr]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s0.mem m hadm.memory _, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (subnetCount_lt m a)]
    rfl
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.blobIndex := by rw [hs1_regs 0#5 (by decide), hx0]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_regs 2#5 (by decide), hx2]

  -- Step 1: cbz x4, +0x1c
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    have hdec : Arm64.decode ((forkWords a.fork)[1]'(by rw [forkWords_size]; decide)) = some i1 := by
      rw [forkWords_tail_eq a.fork 1 (by decide) (by decide)]; exact dec1
    rw [← hdec, hs1_pc, hs1_mem, hprog]
    exact fetch_word_at e.base (forkWords a.fork) s0.mem hload ⟨1, by rw [forkWords_size]; decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Arm64.State, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hst1 := step_i1 e.prog s1
  rw [← hs2_eq] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_regs⟩ := hst1
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_sp : s2.sp = s0.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (subnetCount m a) := by
    rw [hs2_regs, hs1_x4]
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.blobIndex := by rw [hs2_regs, hs1_x0]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.out := by rw [hs2_regs, hs1_x2]

  have hcond_eq : (s1.readReg64 (.gpr 4#5) == 0#64) = isZero := by
    rw [hisZ, hs1_x4]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (subnetCount_lt m a)] using this
    · intro hz; rw [hz]

  cases hiz : isZero
  · -- `isZero = false` (`subnetCount m a ≠ 0`)
    have hnz : subnetCount m a ≠ 0 := by
      have := hisZ; rw [hiz] at this
      exact of_decide_eq_false this.symm
    have hs1_cond_f : (s1.readReg64 (.gpr 4#5) == 0#64) = false := by rw [hcond_eq, hiz]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
      rw [hs2_pc0, hs1_cond_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

    -- Step 2: ldr x3, [x0]
    have hfetch2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
      have hdec : Arm64.decode ((forkWords a.fork)[2]'(by rw [forkWords_size]; decide)) = some i2 := by
        rw [forkWords_tail_eq a.fork 2 (by decide) (by decide)]; exact dec2
      rw [← hdec, hs2_pc, hs2_mem, hprog]
      exact fetch_word_at e.base (forkWords a.fork) s0.mem hload ⟨2, by rw [forkWords_size]; decide⟩
    obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Arm64.State, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
    have hst2 := step_i2 e.prog s2 (addr a.blobIndex) hs2_x0 (by rw [hs2_mem]; exact hcanR_b)
    rw [← hs3_eq] at hst2
    obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x3_0, hs3_regs⟩ := hst2
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
      rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_mem0, hs2_mem]
    have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
    have hs3_sp : s3.sp = s0.sp := by rw [hs3_sp0, hs2_sp]
    have hs3_x3 : s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.blobIndex) := by
      rw [hs3_x3_0, hs2_mem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At s0.mem m hadm.memory _, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (ComputeSubnetForBlobSidecar.u64At_lt m a.blobIndex)]
    have hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (subnetCount m a) := by
      rw [hs3_regs 4#5 (by decide), hs2_x4]
    have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.out := by
      rw [hs3_regs 2#5 (by decide), hs2_x2]

    -- Step 3: udiv x5, x3, x4
    have hfetch3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
      have hdec : Arm64.decode ((forkWords a.fork)[3]'(by rw [forkWords_size]; decide)) = some i3 := by
        rw [forkWords_tail_eq a.fork 3 (by decide) (by decide)]; exact dec3
      rw [← hdec, hs3_pc, hs3_mem, hprog]
      exact fetch_word_at e.base (forkWords a.fork) s0.mem hload ⟨3, by rw [forkWords_size]; decide⟩
    have hx4_nz : s3.readReg64 (.gpr 4#5) ≠ 0#64 := by
      rw [hs3_x4]
      intro h0
      apply hnz
      have := congrArg BitVec.toNat h0
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (subnetCount_lt m a)] using this
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Arm64.State, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
    have hst3 := step_i3 e.prog s3 hx4_nz
    rw [← hs4_eq] at hst3
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_x5_0, hs4_regs⟩ := hst3
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = s0.mem := by rw [hs4_mem0, hs3_mem]
    have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
    have hs4_sp : s4.sp = s0.sp := by rw [hs4_sp0, hs3_sp]
    have hs4_x3 : s4.readReg64 (.gpr 3#5) = s3.readReg64 (.gpr 3#5) := hs4_regs 3#5 (by decide)
    have hs4_x4 : s4.readReg64 (.gpr 4#5) = s3.readReg64 (.gpr 4#5) := hs4_regs 4#5 (by decide)
    have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.out := by
      rw [hs4_regs 2#5 (by decide), hs3_x2]

    -- Step 4: msub x5, x5, x4, x3
    have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
      have hdec : Arm64.decode ((forkWords a.fork)[4]'(by rw [forkWords_size]; decide)) = some i4 := by
        rw [forkWords_tail_eq a.fork 4 (by decide) (by decide)]; exact dec4
      rw [← hdec, hs4_pc, hs4_mem, hprog]
      exact fetch_word_at e.base (forkWords a.fork) s0.mem hload ⟨4, by rw [forkWords_size]; decide⟩
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Arm64.State, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
    have hst4 := step_i4 e.prog s4
    rw [← hs5_eq] at hst4
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x5_0, hs5_regs⟩ := hst4
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_sp : s5.sp = s0.sp := by rw [hs5_sp0, hs4_sp]
    have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.out := by
      rw [hs5_regs 2#5 (by decide), hs4_x2]
    have hs5_x5 : s5.readReg64 (.gpr 5#5) =
        BitVec.ofNat 64 (u64At m a.blobIndex % subnetCount m a) := by
      rw [hs5_x5_0, hs4_x3, hs4_x5_0, hs4_x4, bv64_msub_udiv_eq_umod _ _ hx4_nz,
        hs3_x3, hs3_x4, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (ComputeSubnetForBlobSidecar.u64At_lt m a.blobIndex),
        Nat.mod_eq_of_lt (subnetCount_lt m a)]

    -- Step 5: str x5, [x2]
    have hfetch5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
      have hdec : Arm64.decode ((forkWords a.fork)[5]'(by rw [forkWords_size]; decide)) = some i5 := by
        rw [forkWords_tail_eq a.fork 5 (by decide) (by decide)]; exact dec5
      rw [← hdec, hs5_pc, hs5_mem, hprog]
      exact fetch_word_at e.base (forkWords a.fork) s0.mem hload ⟨5, by rw [forkWords_size]; decide⟩
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Arm64.State, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
    have hst5 := step_i5 e.prog s5 (addr a.out)
      (BitVec.ofNat 64 (u64At m a.blobIndex % subnetCount m a))
      hs5_x2 hs5_x5 (by rw [hs5_mem]; exact hcanW_o)
    rw [← hs6_eq] at hst5
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_regs⟩ := hst5
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs6_mem : s6.mem = s0.mem.write64 (addr a.out)
        (BitVec.ofNat 64 (u64At m a.blobIndex % subnetCount m a)) := by
      rw [hs6_mem0, hs5_mem]
    have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
    have hs6_sp : s6.sp = s0.sp := by rw [hs6_sp0, hs5_sp]
    have hs6_load : (Arm64.Program.ofWords e.base (forkWords a.fork).toList).CodeLoaded s6.mem := by
      rw [hs6_mem]
      apply write64_CodeLoaded e.base (forkWords a.fork) s0.mem a.out _ hfit_o hload
      intro p hp hc
      exact hadm.dataApart p hp (by change Within e.base.toNat e.textBytes p; rw [htb]; exact hc)

    -- Step 6: mov w0, #0
    have hfetch6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
      have hdec : Arm64.decode ((forkWords a.fork)[6]'(by rw [forkWords_size]; decide)) = some i6 := by
        rw [forkWords_tail_eq a.fork 6 (by decide) (by decide)]; exact dec6
      rw [← hdec, hs6_pc, hprog]
      exact fetch_word_at e.base (forkWords a.fork) s6.mem hs6_load ⟨6, by rw [forkWords_size]; decide⟩
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Arm64.State, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
    have hst6 := step_i6 e.prog s6
    rw [← hs7_eq] at hst6
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_x0, hs7_regs⟩ := hst6
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs7_mem : s7.mem = s6.mem := hs7_mem0
    have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
    have hs7_sp : s7.sp = s0.sp := by rw [hs7_sp0, hs6_sp]
    have hs7_load : (Arm64.Program.ofWords e.base (forkWords a.fork).toList).CodeLoaded s7.mem := by
      rw [hs7_mem]; exact hs6_load

    -- Step 7: ret
    have hfetch7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
      have hdec : Arm64.decode ((forkWords a.fork)[7]'(by rw [forkWords_size]; decide)) = some i7 := by
        rw [forkWords_tail_eq a.fork 7 (by decide) (by decide)]; exact dec7
      rw [← hdec, hs7_pc, hprog]
      exact fetch_word_at e.base (forkWords a.fork) s7.mem hs7_load ⟨7, by rw [forkWords_size]; decide⟩
    obtain ⟨f, hf_eq⟩ : ∃ f : Arm64.State, f = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
    have hst7 := step_ret e.prog i7 rfl s7 (s7.readReg64 (.gpr 30#5)) rfl
    rw [← hf_eq] at hst7
    obtain ⟨hf_pc, hf_mem, hf_run, hf_sp, hf_regs⟩ := hst7

    let evs := [mkEv (i0 (decide (a.fork = .electra))) s0, mkEv i1 s1, mkEv i2 s2,
      mkEv i3 s3, mkEv i4 s4, mkEv i5 s5, mkEv i6 s6, mkEv i7 s7]
    have hwalk : DWalk e.prog e.mkEvent 0 s0 f evs := by
      rw [hmk]
      refine dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq ?_
      refine dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq ?_
      refine dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq ?_
      refine dwalk_flat_step_eq hs3_run hfetch3 rfl rfl hs4_eq ?_
      refine dwalk_flat_step_eq hs4_run hfetch4 rfl rfl hs5_eq ?_
      refine dwalk_flat_step_eq hs5_run hfetch5 rfl rfl hs6_eq ?_
      refine dwalk_flat_step_eq hs6_run hfetch6 rfl rfl hs7_eq ?_
      rw [hf_eq]
      exact DWalk.last hs7_run hfetch7 rfl (by rw [← hf_eq, hf_run, hs7_run])

    have hacc : evs.flatMap Event.accesses =
        [⟨false, addr (a.config + subnetCountOffset a.fork), 8⟩,
         ⟨false, addr a.blobIndex, 8⟩,
         ⟨true, addr a.out, 8⟩] := by
      have hi0_acc : dataAccesses (i0 (decide (a.fork = Lantern.Models.Fork.electra))) s0 =
          [⟨false, addr (a.config + subnetCountOffset a.fork), 8⟩] := by
        rcases hfk_valid with h | h <;> rw [h]
        · simp [i0, dataAccesses, evalAddrMode, hx1, subnetCountOffset, blobSidecarSubnetCountOffset]
          exact addr_add_nat a.config 0x408 (by unfold Fits at hcnt_fit; simp [h, subnetCountOffset, blobSidecarSubnetCountOffset] at hcnt_fit; omega)
        · simp [i0, dataAccesses, evalAddrMode, hx1, subnetCountOffset, blobSidecarSubnetCountElectraOffset]
          exact addr_add_nat a.config 0x410 (by unfold Fits at hcnt_fit; simp [h, subnetCountOffset, blobSidecarSubnetCountElectraOffset] at hcnt_fit; omega)
      dsimp only [evs, mkEv]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hi0_acc]
      simp only [i1, i2, i3, i4, i5, i6, i7, dataAccesses, evalAddrMode, hs2_x0, hs5_x2,
        BitVec.add_zero, List.cons_append, List.nil_append]

    have hcalls : Contract.calls e evs = [] :=
      calls_eq_nil_of_all e evs fun ev hev => by
        simp [evs, mkEv, callTarget] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hstk : Contract.stackUse e evs = 0 :=
      stackUse_eq_zero_of_sp e evs fun ev hev => by
        simp [evs, mkEv] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [s0, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp]
    have hstatus : (f.readReg64 (argReg 0)).toNat = Status.OK := by
      change (f.readReg64 (.gpr 0#5)).toNat = 0
      rw [hf_regs 0#5, hs7_x0]; rfl
    have hmem_f : ∀ p, f.mem.read8 p =
        (s0.mem.write64 (addr a.out)
          (BitVec.ofNat 64 (u64At m a.blobIndex % subnetCount m a))).read8 p := by
      intro p; rw [hf_mem, hs7_mem, hs6_mem]
    have hk_kept : ∀ k : Nat, 18 ≤ k → k ≤ 30 →
        f.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hf_regs, hs7_regs _ hne0, hs6_regs, hs5_regs _ hne5, hs4_regs _ hne5,
        hs3_regs _ hne3, hs2_regs, hs1_regs _ hne4]
    refine ⟨f, evs, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [↓reduceIte]; exact hacc
    · simp only [Bool.false_eq_true, ↓reduceIte, Contract.project, hstatus, hcalls, hstk]; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · intro _; exact hmem_f
    · intro habs; cases habs
    · intro p hnw
      rw [hmem_f p, read8_write64_outside s0.mem a.out hfit_o _ p hnw]
      exact hadm.memory p
    · intro p hp
      obtain ⟨acc, hmem, hwr, hp_acc⟩ := mem_dataBytes_iff e false evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · right
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        obtain ⟨j, hj, rfl⟩ := hp_acc
        rw [addr_add_nat (a.config + subnetCountOffset a.fork) j (by unfold Fits at hcnt_fit; omega)]
        dsimp only [spec, ComputeSubnetForBlobSidecar.spec, readable, Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hcnt_fit; omega)]
        omega
      · left
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        obtain ⟨j, hj, rfl⟩ := hp_acc
        rw [addr_add_nat a.blobIndex j (by unfold Fits at hfit_b; omega)]
        dsimp only [spec, ComputeSubnetForBlobSidecar.spec, readable, Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_b; omega)]
        omega
      · simp at hwr
    · intro p hp
      obtain ⟨acc, hmem, hwr, hp_acc⟩ := mem_dataBytes_iff e true evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · simp at hwr
      · simp at hwr
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        obtain ⟨j, hj, rfl⟩ := hp_acc
        rw [addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
        dsimp only [spec, ComputeSubnetForBlobSidecar.spec, writable, Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_o; omega)]
        omega
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_pc, ← hf_regs 30#5]
        exact hk_kept 30 (by omega) (by omega)
      · rw [hf_sp, hs7_sp]
      · intro k hk1 hk2
        exact hk_kept k (by omega) (by omega)
      · exact hk_kept 18 (by omega) (by omega)

  · --  ()
    have hs1_cond_t : (s1.readReg64 (.gpr 4#5) == 0#64) = true := by rw [hcond_eq, hiz]
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [hs2_pc0, hs1_cond_t]; simp only [↓reduceIte]
      rw [hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

    -- Step 2: mov w0, #4
    have hfetch2 : e.prog.fetchMem s2.mem s2.pc = some i8 := by
      have hdec : Arm64.decode ((forkWords a.fork)[8]'(by rw [forkWords_size]; decide)) = some i8 := by
        rw [forkWords_tail_eq a.fork 8 (by decide) (by decide)]; exact dec8
      rw [← hdec, hs2_pc, hs2_mem, hprog]
      exact fetch_word_at e.base (forkWords a.fork) s0.mem hload ⟨8, by rw [forkWords_size]; decide⟩
    obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Arm64.State, s3 = e.prog.evalInst i8 s2 := ⟨_, rfl⟩
    have hst2 := step_i8 e.prog s2
    rw [← hs3_eq] at hst2
    obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x0, hs3_regs⟩ := hst2
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
      rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs3_mem : s3.mem = s0.mem := by rw [hs3_mem0, hs2_mem]
    have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
    have hs3_sp : s3.sp = s0.sp := by rw [hs3_sp0, hs2_sp]

    -- Step 3: ret
    have hfetch3 : e.prog.fetchMem s3.mem s3.pc = some i9 := by
      have hdec : Arm64.decode ((forkWords a.fork)[9]'(by rw [forkWords_size]; decide)) = some i9 := by
        rw [forkWords_tail_eq a.fork 9 (by decide) (by decide)]; exact dec9
      rw [← hdec, hs3_pc, hs3_mem, hprog]
      exact fetch_word_at e.base (forkWords a.fork) s0.mem hload ⟨9, by rw [forkWords_size]; decide⟩
    obtain ⟨f, hf_eq⟩ : ∃ f : Arm64.State, f = e.prog.evalInst i9 s3 := ⟨_, rfl⟩
    have hst3 := step_ret e.prog i9 rfl s3 (s3.readReg64 (.gpr 30#5)) rfl
    rw [← hf_eq] at hst3
    obtain ⟨hf_pc, hf_mem, hf_run, hf_sp, hf_regs⟩ := hst3

    let evs := [mkEv (i0 (decide (a.fork = .electra))) s0, mkEv i1 s1, mkEv i8 s2, mkEv i9 s3]
    have hwalk : DWalk e.prog e.mkEvent 0 s0 f evs := by
      rw [hmk]
      refine dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq ?_
      refine dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq ?_
      refine dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq ?_
      rw [hf_eq]
      exact DWalk.last hs3_run hfetch3 rfl (by rw [← hf_eq, hf_run, hs3_run])

    have hacc : evs.flatMap Event.accesses =
        [⟨false, addr (a.config + subnetCountOffset a.fork), 8⟩] := by
      have hi0_acc : dataAccesses (i0 (decide (a.fork = Lantern.Models.Fork.electra))) s0 =
          [⟨false, addr (a.config + subnetCountOffset a.fork), 8⟩] := by
        rcases hfk_valid with h | h <;> rw [h]
        · simp [i0, dataAccesses, evalAddrMode, hx1, subnetCountOffset, blobSidecarSubnetCountOffset]
          exact addr_add_nat a.config 0x408 (by unfold Fits at hcnt_fit; simp [h, subnetCountOffset, blobSidecarSubnetCountOffset] at hcnt_fit; omega)
        · simp [i0, dataAccesses, evalAddrMode, hx1, subnetCountOffset, blobSidecarSubnetCountElectraOffset]
          exact addr_add_nat a.config 0x410 (by unfold Fits at hcnt_fit; simp [h, subnetCountOffset, blobSidecarSubnetCountElectraOffset] at hcnt_fit; omega)
      dsimp only [evs, mkEv]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hi0_acc]
      simp only [i1, i8, i9, dataAccesses, List.cons_append, List.nil_append]

    have hcalls : Contract.calls e evs = [] :=
      calls_eq_nil_of_all e evs fun ev hev => by
        simp [evs, mkEv, callTarget] at hev
        rcases hev with rfl | rfl | rfl | rfl <;> rfl
    have hstk : Contract.stackUse e evs = 0 :=
      stackUse_eq_zero_of_sp e evs fun ev hev => by
        simp [evs, mkEv] at hev
        rcases hev with rfl | rfl | rfl | rfl <;>
          simp [s0, hs1_sp, hs2_sp, hs3_sp]
    have hstatus : (f.readReg64 (argReg 0)).toNat = Status.INVALID_OVERFLOW := by
      change (f.readReg64 (.gpr 0#5)).toNat = 4
      rw [hf_regs 0#5, hs3_x0]; rfl
    have hmem_f : ∀ p, f.mem.read8 p = m p := by
      intro p; rw [hf_mem, hs3_mem]; exact hadm.memory p
    have hk_kept : ∀ k : Nat, 18 ≤ k → k ≤ 30 →
        f.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hf_regs, hs3_regs _ hne0, hs2_regs, hs1_regs _ hne4]
    refine ⟨f, evs, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Bool.true_eq_false, ↓reduceIte]; exact hacc
    · simp only [↓reduceIte, Contract.project, hstatus, hcalls, hstk]; rfl
    · simp only [↓reduceIte]; rfl
    · intro habs; cases habs
    · intro _; exact hmem_f
    · intro p _; exact hmem_f p
    · intro p hp
      obtain ⟨acc, hmem, _hwr, hp_acc⟩ := mem_dataBytes_iff e false evs p hp
      rw [hacc, List.mem_singleton] at hmem
      subst hmem
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      obtain ⟨j, hj, rfl⟩ := hp_acc
      right
      rw [addr_add_nat (a.config + subnetCountOffset a.fork) j (by unfold Fits at hcnt_fit; omega)]
      dsimp only [spec, ComputeSubnetForBlobSidecar.spec, readable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hcnt_fit; omega)]
      omega
    · intro p hp
      obtain ⟨acc, hmem, hwr, _hp_acc⟩ := mem_dataBytes_iff e true evs p hp
      rw [hacc, List.mem_singleton] at hmem
      subst hmem
      cases hwr
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_pc, ← hf_regs 30#5]
        exact hk_kept 30 (by omega) (by omega)
      · rw [hf_sp, hs3_sp]
      · intro k hk1 hk2
        exact hk_kept k (by omega) (by omega)
      · exact hk_kept 18 (by omega) (by omega)

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hvm⟩
  by_cases hzc : subnetCount m a = 0
  · obtain ⟨f, evs, hwalk, _hacc, hproj, hlen, _hf_nz, hf_z, hf_nw, hr_ok, hw_ok, hret⟩ :=
      eval_fn e m a true (by simp [hzc]) hent hvm hadm
    refine ⟨⟨f, Contract.project e f evs, evs, hwalk, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hw', hproj'⟩
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
    rw [hproj', hproj]
    refine ⟨{
      result := by
        dsimp only [spec, ComputeSubnetForBlobSidecar.spec]
        rw [result_zero hent.1 hzc]
        rfl
      writes := fun p hp => Or.inl (hw_ok p hp)
      reads := fun p hp => Or.inl (hr_ok p hp)
      unchanged := fun p hnw _ _ => hf_nw p hnw
      rollback := fun _ p hp => by dsimp only [spec, ComputeSubnetForBlobSidecar.spec] at hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by simp at hc
      stack := by dsimp only [spec, ComputeSubnetForBlobSidecar.spec, stackBytes]; exact Nat.le_refl 0
      steps := by dsimp only [stepBound]; decide
      effects := rfl
    }, hret⟩
  · obtain ⟨f, evs, hwalk, _hacc, hproj, hlen, hf_nz, _hf_z, hf_nw, hr_ok, hw_ok, hret⟩ :=
      eval_fn e m a false (by simp [hzc]) hent hvm hadm
    refine ⟨⟨f, Contract.project e f evs, evs, hwalk, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hw', hproj'⟩
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
    rw [hproj', hproj]
    refine ⟨{
      result := by
        dsimp only [spec, ComputeSubnetForBlobSidecar.spec]
        rw [result_nonzero hent.1 hzc]
        refine ⟨rfl, Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hzc)) (subnetCount_lt m a), ?_⟩
        have hm_eq : (fun p => f.mem.read8 p) =
            (fun p => (e.state.mem.write64 (addr a.out)
              (BitVec.ofNat 64 (u64At m a.blobIndex % subnetCount m a))).read8 p) :=
          funext (hf_nz rfl)
        rw [hm_eq, readLE_write64 e.state.mem a.out _ hent.2.2.2.2.2.2.1, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hzc)) (subnetCount_lt m a))]
      writes := fun p hp => Or.inl (hw_ok p hp)
      reads := fun p hp => Or.inl (hr_ok p hp)
      unchanged := fun p hnw _ _ => hf_nw p hnw
      rollback := fun _ p hp => by dsimp only [spec, ComputeSubnetForBlobSidecar.spec] at hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by simp at hc
      stack := by dsimp only [spec, ComputeSubnetForBlobSidecar.spec, stackBytes]; exact Nat.le_refl 0
      steps := by dsimp only [stepBound]; decide
      effects := rfl
    }, hret⟩

private theorem dataBytes_eq_of_accesses (e₁ e₂ : Contract.Env) (write : Bool)
    (evs1 evs2 : List Contract.Event)
    (hacc : evs1.flatMap Contract.Event.accesses = evs2.flatMap Contract.Event.accesses)
    (hbase : e₁.base = e₂.base) (htb : e₁.textBytes = e₂.textBytes)
    (hsb : e₁.stackBytes = e₂.stackBytes) (hsp : e₁.state.sp = e₂.state.sp) :
    Contract.dataBytes e₁ write evs1 = Contract.dataBytes e₂ write evs2 := by
  have himg : ∀ p, Contract.image e₁ p ↔ Contract.image e₂ p := fun p => by
    simp only [Contract.image, hbase, htb]
  have hstk : ∀ p, Contract.stack e₁ p ↔ Contract.stack e₂ p := fun p => by
    simp only [Contract.stack, hsp, hsb]
  unfold Contract.dataBytes
  rw [hacc]
  refine congrArg (List.filter · _) (funext fun p => ?_)
  have hs : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) :=
    decide_eq_decide.mpr (hstk p)
  have hi : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) :=
    decide_eq_decide.mpr (himg p)
  rw [hs, hi]

private theorem readLE_agree (m₁ m₂ : Lantern.Reference.Memory) (p : Nat) :
    ∀ w, (∀ i, i < w → byteAt m₁ (p + i) = byteAt m₂ (p + i)) →
      readLE m₁ p w = readLE m₂ p w
  | 0, _ => rfl
  | w + 1, h => by
    unfold readLE
    have h0 : byteAt m₁ p = byteAt m₂ p := by simpa using h 0 (by omega)
    have htail : readLE m₁ (p + 1) w = readLE m₂ (p + 1) w :=
      readLE_agree m₁ m₂ (p + 1) w fun i hi => by
        have := h (i + 1) (by omega)
        rwa [show p + (i + 1) = p + 1 + i by omega] at this
    rw [h0, htail]

private theorem subnetCount_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    subnetCount m₁ a = subnetCount m₂ a := by
  have hfc : a.config + configSize ≤ 2 ^ 64 := hent.2.2.2.2.1
  have hoff : subnetCountOffset a.fork + 8 ≤ configSize := by
    rcases hent.1 with h | h <;> rw [h] <;> decide
  have hcnt_fit : a.config + subnetCountOffset a.fork + 8 ≤ 2 ^ 64 := by omega
  have hbyteAt : ∀ i, i < 8 → byteAt m₁ (a.config + subnetCountOffset a.fork + i) =
      byteAt m₂ (a.config + subnetCountOffset a.fork + i) := by
    intro i hi
    unfold byteAt
    congr 1
    apply hagree
    · right
      dsimp only [Within, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · dsimp only [spec, Spec.secret]; intro h; exact False.elim h
  exact readLE_agree m₁ m₂ (a.config + subnetCountOffset a.fork) 8 hbyteAt

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨_hfix1, hadm1⟩, hvm1⟩ ⟨⟨_hfix2, hadm2⟩, hvm2⟩
    hpub hnonsec hex1 hex2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨hbase, htb, _heoff, hsb, _hpc, hsp, _hreg⟩ := hpub
  have heq_cnt : subnetCount m₁ a = subnetCount m₂ a :=
    subnetCount_eq_of_agree hent1 hnonsec
  by_cases hzc : subnetCount m₁ a = 0
  · have hzc2 : subnetCount m₂ a = 0 := by rw [← heq_cnt]; exact hzc
    obtain ⟨_f1', evs1, hwalk1, hev1, hproj1, _⟩ :=
      eval_fn e₁ m₁ a true (by simp [hzc]) hent1 hvm1 hadm1
    obtain ⟨_f2', evs2, hwalk2, hev2, hproj2, _⟩ :=
      eval_fn e₂ m₂ a true (by simp [hzc2]) hent2 hvm2 hadm2
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1'
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2'
    have hdb : ∀ b, Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := fun b =>
      dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hev1.trans hev2.symm) hbase htb hsb hsp
    rw [hproj1, hproj2, hdb false, hdb true]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have hzc2 : subnetCount m₂ a ≠ 0 := by rw [← heq_cnt]; exact hzc
    obtain ⟨_f1', evs1, hwalk1, hev1, hproj1, _⟩ :=
      eval_fn e₁ m₁ a false (by simp [hzc]) hent1 hvm1 hadm1
    obtain ⟨_f2', evs2, hwalk2, hev2, hproj2, _⟩ :=
      eval_fn e₂ m₂ a false (by simp [hzc2]) hent2 hvm2 hadm2
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1'
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2'
    have hdb : ∀ b, Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := fun b =>
      dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hev1.trans hev2.symm) hbase htb hsb hsp
    rw [hproj1, hproj2, hdb false, hdb true]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, .deneb, 0x20000, 0x30000, 0x40000⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if h : base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          some (some Perm.rx, prog.code[p.toNat - base.toNat]'(by omega))
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8 then
          some (some Perm.ro, 0#8)
        else if 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + configSize then
          some (some Perm.ro, 0#8)
        else if 0x40000 ≤ p.toNat ∧ p.toNat < 0x40000 + 8 then
          some (some Perm.rw, 0#8)
        else none }
  let regs0 : Arm64.RegFile :=
    (((Arm64.RegFile.empty.write 0#5 0x20000#64).write 1#5 0x30000#64).write 2#5 0x40000#64)
  let s : Arm64.State :=
    { regs := regs0
      sp := 0x10000#64
      pc := base
      mem := mem
      status := .Running }
  let e : Contract.Env :=
    { state := s
      prog := prog
      base := base
      textBytes := 4 * words0.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hlen : prog.code.length = 40 := by decide
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded]
    refine ⟨by decide, by rw [hlen]; decide, fun i hi => ?_⟩
    have hi40 : i < 40 := by rw [← hlen]; exact hi
    have hsub : (prog.base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
      change (base + BitVec.ofNat 64 i).toNat = 0x1000 + i
      have hb : base.toNat = 0x1000 := rfl
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hsub]; change 0x1000 ≤ 0x1000 + i ∧ 0x1000 + i < 0x1000 + prog.code.length; omega
    have hidx : (prog.base + BitVec.ofNat 64 i).toNat - base.toNat = i := by
      rw [hsub]; change 0x1000 + i - 0x1000 = i; omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) = some (some Perm.rx, prog.code[i]) := by
      dsimp only [mem]
      simp only [hcond, and_self, ↓reduceDIte, hidx]
      rfl
    change mem.read8 (prog.base + BitVec.ofNat 64 i) = prog.code[i] ∧
      mem.perm (prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
      mem.isLazyFree (prog.base + BitVec.ofNat 64 i) = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact ⟨trivial, rfl, rfl⟩
  have him : HasImage e ⟨none, .mainnet, some .deneb, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => mem.read8 p, a,
    ⟨Or.inl rfl, by decide, by unfold Fits; decide, by decide, by unfold Fits configSize; decide,
     by decide, by unfold Fits; decide, by unfold Apart; dsimp [a]; omega,
     by unfold Apart configSize; dsimp [a]; omega⟩,
    ⟨⟨⟨none, .mainnet, some .deneb, 0⟩, by simp [variants], him⟩, ?_⟩,
    ⟨⟨none, .mainnet, some .deneb, 0⟩, by simp [variants], rfl, rfl, him⟩⟩
  refine
    { loaded := hloaded
      placed := by rw [show e.textBytes = 40 from by decide]; decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi3 : i < 3 := by simpa [argsList, ComputeSubnetForBlobSidecar.argsList] using hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp [e, s, regs0, argReg, argsList, ComputeSubnetForBlobSidecar.argsList, a,
            Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read] <;> decide
      argFit := fun x hx => by
        simp only [argsList, ComputeSubnetForBlobSidecar.argsList, a,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by simp [Contract.stack, e, s] at hp; omega
      dataApart := fun p hw hc => by
        change 0x40000 ≤ p.toNat ∧ p.toNat < 0x40000 + 8 at hw
        unfold Contract.image Within at hc
        dsimp only [e, base] at hc
        change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 40 at hc
        omega
      stackPerm := fun p hp => by simp [Contract.stack, e, s] at hp; omega
      readPerm := fun p hp => by
        rcases hp with hb | hc
        · change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8 at hb
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 40); omega
          have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]; simp [hnot_code, hb]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        · change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + configSize at hc
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 40); omega
          have hnot_b : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8) := by omega
          have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]; simp [hnot_code, hnot_b, hc]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
      writePerm := fun p hp => by
        change 0x40000 ≤ p.toNat ∧ p.toNat < 0x40000 + 8 at hp
        have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 40); omega
        have hnot_b : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8) := by omega
        have hnot_c : ¬(0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + configSize) := by
          dsimp only [configSize]; omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]; simp [hnot_code, hnot_b, hnot_c, hp]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]; decide }

end Lantern.Proofs.ARM64.lantern_compute_subnet_for_blob_sidecar

namespace Lantern.ARM64.lantern_compute_subnet_for_blob_sidecar

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeSubnetForBlobSidecar.Args :=
  Lantern.Proofs.ARM64.lantern_compute_subnet_for_blob_sidecar.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ComputeSubnetForBlobSidecar.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_compute_subnet_for_blob_sidecar.stepBound

theorem equal :
    Lantern.Reference.ComputeSubnetForBlobSidecar.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_compute_subnet_for_blob_sidecar.equal

theorem publicTrace :
    Lantern.Reference.ComputeSubnetForBlobSidecar.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_compute_subnet_for_blob_sidecar.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ComputeSubnetForBlobSidecar.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_compute_subnet_for_blob_sidecar.nonVacuity

end Lantern.ARM64.lantern_compute_subnet_for_blob_sidecar
