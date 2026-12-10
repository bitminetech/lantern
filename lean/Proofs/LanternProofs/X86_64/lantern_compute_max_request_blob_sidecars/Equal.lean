import LanternReference.ComputeMaxRequestBlobSidecars
import LanternModels.X86_64.lantern_compute_max_request_blob_sidecarsImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_compute_max_request_blob_sidecars` on x86-64
(`x86-64-v1`, System V AMD64 psABI 1.0) across `deneb` (`bytes0`) and `electra` (`bytes1`)
and both presets (`mainnet`, `minimal`), covering all 7 guarantee groups of
`ARCHITECTURE.md` section 8.
-/
namespace Lantern.X86_64.lantern_compute_max_request_blob_sidecars

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_compute_max_request_blob_sidecars
open Lantern.Reference
open Lantern.Reference.ComputeMaxRequestBlobSidecars
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.ComputeMaxRequestBlobSidecars.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 6

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, some .deneb, _⟩ => bytes0
  | ⟨none, .mainnet, some .electra, _⟩ => bytes1
  | ⟨none, .minimal, some .deneb, _⟩ => bytes0
  | ⟨none, .minimal, some .electra, _⟩ => bytes1
  | _ => bytes0

def forkBytes : Fork → ByteArray
  | .electra => bytes1
  | _ => bytes0

private theorem variantBytes_eq_forkBytes {v : Variant} (hv : v ∈ variants) :
    ∀ fk, v.fork = some fk → variantBytes v = forkBytes fk := by
  intro fk hfk
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> cases hfk <;> rfl

private theorem variant_imageIdx_eq {v : Variant} (hv : v ∈ variants) {fk : Fork}
    (hfk : v.fork = some fk) : decide (v.imageIdx ≠ 0) = decide (fk = .electra) := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> cases hfk <;> decide

private theorem forkBytes_size (fk : Fork) : (forkBytes fk).size = 28 := by
  cases fk <;> decide

private def i0 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 0x140#64 }), 7⟩
private def i7 (isElectra : Bool) : Instr :=
  ⟨.muldiv .mul .q (.mem { base := some .rdi, disp := if isElectra then 0xd0#64 else 0x398#64 }), 7⟩
private def i14 : Instr := ⟨.jcc .b 6#64, 2⟩
private def i16 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def i19 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i21 : Instr := ⟨.ret, 1⟩
private def i22 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private def i27 : Instr := ⟨.ret, 1⟩

def instrAt (isElectra : Bool) : Nat → Option Instr
  | 0  => some i0
  | 7  => some (i7 isElectra)
  | 14 => some i14
  | 16 => some i16
  | 19 => some i19
  | 21 => some i21
  | 22 => some i22
  | 27 => some i27
  | _  => none

def HasImage (e : Env) (v : Variant) : Prop :=
  let bs := variantBytes v
  let isElectra := decide (v.imageIdx ≠ 0)
  e.textSize = bs.size ∧
  e.fetch = fetchAt bs (instrAt isElectra) e.base ∧
  e.loaded = bytesLoaded bs e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def ForkMatch (e : Env) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ ForkMatch e a.fork }

private def runTrace (e : Env) (isElectra noOv : Bool) : List (Val × Instr) :=
  if noOv then
    [(e.base, i0), (e.base + 7#64, i7 isElectra), (e.base + 14#64, i14),
     (e.base + 16#64, i16), (e.base + 19#64, i19), (e.base + 21#64, i21)]
  else
    [(e.base, i0), (e.base + 7#64, i7 isElectra), (e.base + 14#64, i14),
     (e.base + 22#64, i22), (e.base + 27#64, i27)]

/-! ## Step Lemmas -/

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi + 0x140#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + 0x140#64))).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i7 (isElectra : Bool) (s : Cpu) (hlive : s.ms = none) :
    let disp : Val := if isElectra then 0xd0#64 else 0x398#64
    let a := s.mem.readSize .q (s.regs.get .rdi + disp)
    let lo := s.regs.get .rax
    let s' := X86.step (i7 isElectra) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = Value.mulOverflow .q lo a ∧
    s'.regs.get .rax = (Value.mulPair .q lo a).1 ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  dsimp only
  have heq : X86.step (i7 isElectra) s =
      let a := s.mem.readSize .q (s.regs.get .rdi + if isElectra then 0xd0#64 else 0x398#64)
      let lo := s.regs.get .rax
      let pair := Value.mulPair .q lo a
      let ovf := Value.mulOverflow .q lo a
      let s1 := s.undefBit.2.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.mulFlags ovf s.undefBit.1 s.undefBit.2.undefBit.1
          s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s1.flags)).setMdPair .q pair.1 pair.2).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, i7, Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setMdPair, Cpu.setFlags, Cpu.undefBit, Flags.mulFlags]
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx .rax (by decide)]
  · intro g hrax hrdx
    simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx g hrdx.symm, regs_set_ne _ .rax g hrax.symm]

private theorem step_i14 (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 6#64) = true) :
    let s' := X86.step i14 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf then s.rip + 2#64 + 6#64 else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = true
  · have heq : X86.step i14 s = s.setRip (s.rip + 2#64 + 6#64) := by
      simp [X86.step, hstop, i14, Op.lockIllegal, Cc.eval, hcf, Cpu.setRipChecked, hcan hcf, Cpu.setRip]
    rw [heq, hcf]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have heq : X86.step i14 s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, i14, Op.lockIllegal, Cc.eval, hcf, Cpu.setRip]
    rw [heq, ite_eq_right hcf]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i16 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i16 s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i16 s =
      (s.writeMem .q (s.regs.get .rsi) (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i16, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i19 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i19 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i19 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i19, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i22 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i22 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 4#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i22 s =
      (s.setReg .d .rax (Value.trunc .d 4#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i22, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc]; decide
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step ⟨.ret, 1⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.ret, 1⟩ s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem mem_writeSize_preserves_loaded (bs : ByteArray) (hbs : bs.size = 28)
    (base : Val) (mem : Mem) (a : Nat) (v : Val)
    (ha : Fits a 8) (hloaded : bytesLoaded bs base mem)
    (hapart : ∀ q, Within a 8 q → ¬((q - base).toNat < bs.size)) :
    bytesLoaded bs base (mem.writeSize .q (addr a) v) := by
  refine ⟨hloaded.1, fun k => ⟨(hloaded.2 k).1, ?_⟩⟩
  rw [writeSize_q_unchanged mem a v ha]
  · exact (hloaded.2 k).2
  · intro hw
    apply hapart _ hw
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    exact k.isLt

/-! ## Product & Overflow Helpers -/

private theorem mulOverflow_iff (x y : BitVec 64) :
    Value.mulOverflow .q x y = decide (2 ^ 64 ≤ x.toNat * y.toNat) := by
  unfold Value.mulOverflow Value.mulPair
  rw [uval_q, uval_q]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hle : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hprod : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := by omega
  have hq : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  have hbv : BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) = 0#64 ↔
      (x.toNat * y.toNat) / 2 ^ 64 = 0 := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] using this
    · intro h; simp [h]
  by_cases hge : 2 ^ 64 ≤ x.toNat * y.toNat
  · have hpos : 0 < (x.toNat * y.toNat) / 2 ^ 64 := Nat.div_pos hge (by decide)
    have hne : BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) ≠ 0#64 := fun h => by
      have := hbv.mp h; omega
    simp [hge, hne]
  · have hlt : x.toNat * y.toNat < 2 ^ 64 := by omega
    have hz : (x.toNat * y.toNat) / 2 ^ 64 = 0 := Nat.div_eq_of_lt hlt
    have heq : BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) = 0#64 := hbv.mpr hz
    simp [hge, heq]

private theorem mulPair_fst_toNat (x y : BitVec 64) (hlt : x.toNat * y.toNat < 2 ^ 64) :
    (Value.mulPair .q x y).1 = BitVec.ofNat 64 (x.toNat * y.toNat) := by
  unfold Value.mulPair
  rw [uval_q, uval_q]
  change BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) = _
  rw [Nat.mod_eq_of_lt hlt]

private theorem disp_eq_limitOffset {fk : Fork} (hfk : fk = .deneb ∨ fk = .electra) :
    (if decide (fk = .electra) then (0xd0#64 : Val) else 0x398#64) =
      BitVec.ofNat 64 (limitOffset fk) := by
  rcases hfk with rfl | rfl <;> rfl

/-! ## Execution Simulation & Trace Projection -/

private theorem exec_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args) (noOv : Bool)
    (hno_spec : if noOv = true then prodNat m a < 2 ^ 64 else 2 ^ 64 ≤ prodNat m a)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hfmatch : ForkMatch e a.fork) :
    let isEl := decide (a.fork = .electra)
    ∃ f, Run e.fetch e.cpu (runTrace e isEl noOv) f ∧ closes 0 (runTrace e isEl noOv) = true ∧
      (project e f (runTrace e isEl noOv)).status =
        (if noOv = true then Status.OK else Status.INVALID_OVERFLOW) ∧
      Returned e f ∧
      (noOv = true → HoldsU64 f.mem.read a.out (prodNat m a) ∧
        ∀ p, ¬Within a.out 8 p → f.mem.read p = m p) ∧
      (noOv = false → ∀ p, f.mem.read p = m p) := by
  intro isEl
  obtain ⟨hfk_or, _, hcfg_fit, _, hout_fit, _⟩ := hent
  obtain ⟨v, hv_mem, hv_fk, htext, hfetch, hload_eq, hentry, _⟩ := hfmatch
  have hbs_eq : variantBytes v = forkBytes a.fork := variantBytes_eq_forkBytes hv_mem a.fork hv_fk
  have hbs_size : (variantBytes v).size = 28 := by rw [hbs_eq]; exact forkBytes_size a.fork
  have helec_eq : decide (v.imageIdx ≠ 0) = isEl := variant_imageIdx_eq hv_mem hv_fk
  have htext28 : e.textSize = 28 := by rw [htext, hbs_size]
  have hload : bytesLoaded (variantBytes v) e.base e.cpu.mem := by
    rw [← hload_eq]; exact hadm.loaded
  have hlive := hadm.live
  have hmem0 := hadm.memory
  have hdf := hadm.direction
  have hretcan := hadm.returnCanonical
  have hrdi : e.cpu.regs.get .rdi = addr a.config := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  have hrip0 : e.cpu.rip = e.base := by simpa [hentry] using hadm.pc
  have hreq_fit : Fits (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) 8 := by
    unfold Fits CONFIG_SIZE at hcfg_fit; unfold Fits CONFIG_MAX_REQUEST_BLOCKS_DENEB; omega
  have hlim_fit : Fits (a.config + limitOffset a.fork) 8 := by
    unfold Fits CONFIG_SIZE at hcfg_fit
    unfold Fits limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK
    rcases hfk_or with h | h <;> simp [h] <;> omega
  have hadd_req : addr a.config + 0x140#64 = addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) := by
    simpa [CONFIG_MAX_REQUEST_BLOCKS_DENEB] using
      addr_add_nat a.config 320 (by unfold Fits CONFIG_MAX_REQUEST_BLOCKS_DENEB at hreq_fit; omega)
  have hadd_lim : addr a.config + (if isEl then (0xd0#64 : Val) else 0x398#64) =
      addr (a.config + limitOffset a.fork) := by
    dsimp only [isEl]; rw [disp_eq_limitOffset hfk_or]
    exact addr_add_nat a.config (limitOffset a.fork) (by unfold Fits at hlim_fit; omega)
  -- Step 0: i0
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 0 i0 hload (by simpa using hrip0) (by simp [instrAt])
      (by rw [hbs_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hst1 := step_i0 e.cpu hlive
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rax0, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 7#64 := by rw [hs1_rip0, hrip0]
  have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 (maxRequestBlocksDeneb m a) := by
    rw [hs1_rax0, hrdi, hadd_req]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hreq_fit
  have hs1_rdi : s1.regs.get .rdi = addr a.config := by rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rsi : s1.regs.get .rsi = addr a.out := by rw [hs1_regs .rsi (by decide), hrsi]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := hs1_regs .rsp (by decide)
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg =>
    hs1_regs g (by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  -- Step 1: i7
  have hf7 : e.fetch s1 = some (i7 isEl) := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 7 (i7 isEl) (by rw [hs1_mem]; exact hload) hs1_rip
      (by simp [instrAt, helec_eq]) (by rw [hbs_size]; cases isEl <;> decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step (i7 isEl) s1 := ⟨_, rfl⟩
  have hst2 := step_i7 isEl s1 hs1_live
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_cf0, hs2_rax0, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 14#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hlim_read : s1.mem.readSize .q (s1.regs.get .rdi + if isEl then 0xd0#64 else 0x398#64) =
      BitVec.ofNat 64 (maxBlobsPerBlock m a) := by
    rw [hs1_rdi, hadd_lim, hs1_mem]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hlim_fit
  have hreq_nat : (BitVec.ofNat 64 (maxRequestBlocksDeneb m a)).toNat = maxRequestBlocksDeneb m a := by
    dsimp only [maxRequestBlocksDeneb]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ComputeMaxRequestBlobSidecars.u64At_lt m _)]
  have hlim_nat : (BitVec.ofNat 64 (maxBlobsPerBlock m a)).toNat = maxBlobsPerBlock m a := by
    dsimp only [maxBlobsPerBlock]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ComputeMaxRequestBlobSidecars.u64At_lt m _)]
  have hs2_cf : s2.flags.cf = decide (2 ^ 64 ≤ prodNat m a) := by
    rw [hs2_cf0, hs1_rax, hlim_read, mulOverflow_iff, hreq_nat, hlim_nat]; rfl
  have hs2_rsi : s2.regs.get .rsi = addr a.out := by
    rw [hs2_regs .rsi (by decide) (by decide), hs1_rsi]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs2_regs .rsp (by decide) (by decide), hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    have h1 : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h2 : g ≠ .rdx := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs2_regs g h1 h2, hs1_cs g hg]
  -- Step 2: i14
  have hf14 : e.fetch s2 = some i14 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 14 i14 (by rw [hs2_mem, hs1_mem]; exact hload) hs2_rip
      (by simp [instrAt]) (by rw [hbs_size]; decide)
  have hcan22 : canonical (s2.rip + 2#64 + 6#64) = true := by
    have h22 : s2.rip + 2#64 + 6#64 = e.base + BitVec.ofNat 64 22 := by
      rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [h22]
    exact bytesLoaded_canonical_at hload 22 (by rw [hbs_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i14 s2 := ⟨_, rfl⟩
  have hst3 := step_i14 s2 hs2_live (fun _ => hcan22)
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_regs⟩ := hst3
  have hs3_load : bytesLoaded (variantBytes v) e.base s3.mem := by
    rw [hs3_mem, hs2_mem, hs1_mem]; exact hload
  have hs3_rsi : s3.regs.get .rsi = addr a.out := by rw [hs3_regs, hs2_rsi]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs, hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs3_regs, hs2_cs g hg]
  cases noOv
  · -- Overflow path
    simp only [Bool.false_eq_true, ↓reduceIte] at hno_spec
    have hcf_true : s2.flags.cf = true := by rw [hs2_cf]; exact decide_eq_true hno_spec
    have hs3_rip : s3.rip = e.base + 22#64 := by
      rw [hs3_rip0, hcf_true, ite_eq_left rfl, hs2_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hf22 : e.fetch s3 = some i22 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 22 i22 hs3_load hs3_rip (by simp [instrAt])
        (by rw [hbs_size]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i22 s3 := ⟨_, rfl⟩
    have hst4 := step_i22 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_df, hs4_rax, hs4_regs⟩ := hst4
    have hs4_rip : s4.rip = e.base + 27#64 := by
      rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem0, hs3_mem, hs2_mem, hs1_mem]
    have hs4_load : bytesLoaded (variantBytes v) e.base s4.mem := hs4_mem ▸ hload
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]
    have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs4_regs g hg', hs3_cs g hg]
    have hf27 : e.fetch s4 = some i27 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 27 i27 hs4_load hs4_rip (by simp [instrAt])
        (by rw [hbs_size]; decide)
    have hs4_can : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
      rw [hs4_mem, hs4_rsp]; exact hretcan
    obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i27 s4 := ⟨_, rfl⟩
    have hstf := step_ret s4 hs4_live hs4_can
    change _ at hstf
    dsimp only [i27] at hf_eq
    rw [← hf_eq] at hstf
    obtain ⟨_, hf_mem, hf_rip, hf_df, hf_rsp_val, hf_regs⟩ := hstf
    have hrun_tr : Run e.fetch e.cpu
        [(e.cpu.rip, i0), (s1.rip, i7 isEl), (s2.rip, i14), (s3.rip, i22), (s4.rip, i27)] f :=
      .step hlive hf0
        (hs1_eq ▸ .step hs1_live hf7
          (hs2_eq ▸ .step hs2_live hf14
            (hs3_eq ▸ .step hs3_live hf22
              (hs4_eq ▸ .step hs4_live hf27 (hf_eq ▸ .nil f)))))
    have htr_eq : [(e.cpu.rip, i0), (s1.rip, i7 isEl), (s2.rip, i14), (s3.rip, i22), (s4.rip, i27)] =
        runTrace e isEl false := by
      unfold runTrace
      rw [ite_eq_right (by decide), hrip0, hs1_rip, hs2_rip, hs3_rip, hs4_rip]
    refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← htr_eq]; exact hrun_tr
    · simp [runTrace, closes, isReturn, isCall, i0, i7, i14, i22, i27]
    · simp only [project, Bool.false_eq_true, ↓reduceIte, Status.INVALID_OVERFLOW]
      rw [hf_regs .rax (by decide), hs4_rax]; rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hs4_mem, hs4_rsp]
      · rw [hf_rsp_val, hs4_rsp]
      · intro g hg
        have hg' : g ≠ .rsp := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf_regs g hg', hs4_cs g hg]
      · rw [hf_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
    · intro hneg; simp at hneg
    · intro _ p; rw [hf_mem, hs4_mem, hmem0]
  · -- Non-overflow path
    simp only [↓reduceIte] at hno_spec
    have hcf_false : s2.flags.cf = false := by rw [hs2_cf]; exact decide_eq_false (by omega)
    have hs3_rip : s3.rip = e.base + 16#64 := by
      rw [hs3_rip0, hcf_false, ite_eq_right (by decide), hs2_rip, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 (prodNat m a) := by
      rw [hs3_regs, hs2_rax0, hs1_rax, hlim_read,
        mulPair_fst_toNat _ _ (by rw [hreq_nat, hlim_nat]; exact hno_spec),
        hreq_nat, hlim_nat]; rfl
    have hf16 : e.fetch s3 = some i16 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 16 i16 hs3_load hs3_rip (by simp [instrAt])
        (by rw [hbs_size]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i16 s3 := ⟨_, rfl⟩
    have hst4 := step_i16 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_df, hs4_regs⟩ := hst4
    have hs4_rip : s4.rip = e.base + 19#64 := by
      rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (prodNat m a)) := by
      rw [hs4_mem0, hs3_mem, hs2_mem, hs1_mem, hs3_rsi, hs3_rax]
    have hapart_code : ∀ q, Within a.out 8 q → ¬((q - e.base).toNat < (variantBytes v).size) := by
      intro q hq hc
      exact hadm.dataApart q hq (by change (q - e.base).toNat < e.textSize; rw [htext]; exact hc)
    have hs4_load : bytesLoaded (variantBytes v) e.base s4.mem := by
      rw [hs4_mem]
      exact mem_writeSize_preserves_loaded _ hbs_size e.base e.cpu.mem a.out _ hout_fit hload hapart_code
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs, hs3_rsp]
    have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs4_regs, hs3_cs g hg]
    have hf19 : e.fetch s4 = some i19 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 19 i19 hs4_load hs4_rip (by simp [instrAt])
        (by rw [hbs_size]; decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i19 s4 := ⟨_, rfl⟩
    have hst5 := step_i19 s4 hs4_live
    rw [← hs5_eq] at hst5
    obtain ⟨hs5_live, hs5_mem0, hs5_rip0, hs5_df, hs5_rax, hs5_regs⟩ := hst5
    have hs5_rip : s5.rip = e.base + 21#64 := by
      rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = s4.mem := hs5_mem0
    have hs5_load : bytesLoaded (variantBytes v) e.base s5.mem := hs5_mem ▸ hs4_load
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs .rsp (by decide), hs4_rsp]
    have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs5_regs g hg', hs4_cs g hg]
    have hf21 : e.fetch s5 = some i21 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 21 i21 hs5_load hs5_rip (by simp [instrAt])
        (by rw [hbs_size]; decide)
    have hret_mem : s5.mem.readSize .q (s5.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hs5_rsp, hs5_mem, hs4_mem]
      have hnw : ∀ j, j < 8 → ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro j hj hw
        have hst : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          unfold stack stackLow
          rw [hbound]
          change ((e.cpu.regs.get .rsp + BitVec.ofNat 64 j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
          rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp),
            BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
          exact hj
        exact (hadm.stackApart _ hst).2.2 hw
      unfold Mem.readSize Size.bytes
      have hfn : ∀ (k : Nat) (p : Val), (∀ j, j < k → ¬Within a.out 8 (p + BitVec.ofNat 64 j)) →
          (e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (prodNat m a))).readN p k =
          e.cpu.mem.readN p k := by
        intro k
        induction k with
        | zero => intro p _; rfl
        | succ k ih =>
          intro p hp
          unfold Mem.readN
          have h0 : ¬Within a.out 8 p := by simpa using hp 0 (by omega)
          have hread0 := writeSize_q_unchanged e.cpu.mem a.out (BitVec.ofNat 64 (prodNat m a)) hout_fit p h0
          have hk : ∀ j, j < k → ¬Within a.out 8 ((p + 1) + BitVec.ofNat 64 j) := by
            intro j hj
            have := hp (j + 1) (by omega)
            have heq : p + BitVec.ofNat 64 (j + 1) = (p + 1) + BitVec.ofNat 64 j := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
            rwa [← heq]
          rw [hread0, ih (p + 1) hk]
      exact hfn 8 (e.cpu.regs.get .rsp) hnw
    have hs5_can : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
      rw [hret_mem]; exact hretcan
    obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i21 s5 := ⟨_, rfl⟩
    have hstf := step_ret s5 hs5_live hs5_can
    dsimp only [i21] at hf_eq
    rw [← hf_eq] at hstf
    obtain ⟨_, hf_mem, hf_rip, hf_df, hf_rsp_val, hf_regs⟩ := hstf
    have hrun_tr : Run e.fetch e.cpu
        [(e.cpu.rip, i0), (s1.rip, i7 isEl), (s2.rip, i14), (s3.rip, i16), (s4.rip, i19), (s5.rip, i21)] f :=
      .step hlive hf0
        (hs1_eq ▸ .step hs1_live hf7
          (hs2_eq ▸ .step hs2_live hf14
            (hs3_eq ▸ .step hs3_live hf16
              (hs4_eq ▸ .step hs4_live hf19
                (hs5_eq ▸ .step hs5_live hf21 (hf_eq ▸ .nil f))))))
    have htr_eq : [(e.cpu.rip, i0), (s1.rip, i7 isEl), (s2.rip, i14), (s3.rip, i16), (s4.rip, i19), (s5.rip, i21)] =
        runTrace e isEl true := by
      unfold runTrace
      rw [ite_eq_left rfl, hrip0, hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip]
    refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← htr_eq]; exact hrun_tr
    · simp [runTrace, closes, isReturn, isCall, i0, i7, i14, i16, i19, i21]
    · simp only [project, ↓reduceIte, Status.OK]
      rw [hf_regs .rax (by decide), hs5_rax]; rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hret_mem]
      · rw [hf_rsp_val, hs5_rsp]
      · intro g hg
        have hg' : g ≠ .rsp := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf_regs g hg', hs5_cs g hg]
      · rw [hf_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
    · intro _
      refine ⟨⟨hno_spec, ?_⟩, ?_⟩
      · rw [hf_mem, hs5_mem, hs4_mem]
        change readLE (e.cpu.mem.writeN (addr a.out) (BitVec.ofNat 64 (prodNat m a)) 8).read a.out 8 = prodNat m a
        rw [readLE_write8 e.cpu.mem a.out (BitVec.ofNat 64 (prodNat m a)) hout_fit,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hno_spec]
      · intro p hnw
        rw [hf_mem, hs5_mem, hs4_mem, writeSize_q_unchanged e.cpu.mem a.out _ hout_fit p hnw, hmem0]
    · intro hneg; simp at hneg

private theorem obs_properties (e : Env) (m : Lantern.Reference.Memory) (a : Args) (noOv : Bool)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hfmatch : ForkMatch e a.fork) :
    let isEl := decide (a.fork = .electra)
    let obs := observe e.cpu ((runTrace e isEl noOv).map Prod.snd)
    dataBytes e false obs =
      (((DataAccess.addresses ⟨false, addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB), 8⟩) ++
        (DataAccess.addresses ⟨false, addr (a.config + limitOffset a.fork), 8⟩)).filter
        fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
    dataBytes e true obs =
      (if noOv = true then
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !(decide (stack e p)) && !(decide (code e p)))
       else []) ∧
    (∀ p ∈ dataBytes e false obs, spec.readable m a p) ∧
    (∀ p ∈ dataBytes e true obs, spec.writable m a p) ∧
    calls e obs = [] ∧
    stackUse e obs = 8 ∧
    (runTrace e isEl noOv).length ≤ stepBound m a := by
  intro isEl
  obtain ⟨hfk_or, _, hcfg_fit, _, hout_fit, _⟩ := hent
  obtain ⟨v, hv_mem, hv_fk, htext, _, hload_eq, hentry, _⟩ := hfmatch
  have hbs_eq : variantBytes v = forkBytes a.fork := variantBytes_eq_forkBytes hv_mem a.fork hv_fk
  have hbs_size : (variantBytes v).size = 28 := by rw [hbs_eq]; exact forkBytes_size a.fork
  have hload : bytesLoaded (variantBytes v) e.base e.cpu.mem := by
    rw [← hload_eq]; exact hadm.loaded
  have hlive := hadm.live
  have hrdi : e.cpu.regs.get .rdi = addr a.config := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  have hrip0 : e.cpu.rip = e.base := by simpa [hentry] using hadm.pc
  have hreq_fit : Fits (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) 8 := by
    unfold Fits CONFIG_SIZE at hcfg_fit; unfold Fits CONFIG_MAX_REQUEST_BLOCKS_DENEB; omega
  have hlim_fit : Fits (a.config + limitOffset a.fork) 8 := by
    unfold Fits CONFIG_SIZE at hcfg_fit
    unfold Fits limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK
    rcases hfk_or with h | h <;> simp [h] <;> omega
  have hadd_req : addr a.config + 0x140#64 = addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) := by
    simpa [CONFIG_MAX_REQUEST_BLOCKS_DENEB] using
      addr_add_nat a.config 320 (by unfold Fits CONFIG_MAX_REQUEST_BLOCKS_DENEB at hreq_fit; omega)
  have hadd_lim : addr a.config + (if isEl then (0xd0#64 : Val) else 0x398#64) =
      addr (a.config + limitOffset a.fork) := by
    dsimp only [isEl]; rw [disp_eq_limitOffset hfk_or]
    exact addr_add_nat a.config (limitOffset a.fork) (by unfold Fits at hlim_fit; omega)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hst1 := step_i0 e.cpu hlive
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, _, hs1_rip0, _, _, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 7#64 := by rw [hs1_rip0, hrip0]
  have hs1_rdi : s1.regs.get .rdi = addr a.config := by rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rsi : s1.regs.get .rsi = addr a.out := by rw [hs1_regs .rsi (by decide), hrsi]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := hs1_regs .rsp (by decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step (i7 isEl) s1 := ⟨_, rfl⟩
  have hst2 := step_i7 isEl s1 hs1_live
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, _, hs2_rip0, _, _, _, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 14#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_rsi : s2.regs.get .rsi = addr a.out := by
    rw [hs2_regs .rsi (by decide) (by decide), hs1_rsi]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs2_regs .rsp (by decide) (by decide), hs1_rsp]
  have hcan22 : canonical (s2.rip + 2#64 + 6#64) = true := by
    have h22 : s2.rip + 2#64 + 6#64 = e.base + BitVec.ofNat 64 22 := by
      rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [h22]
    exact bytesLoaded_canonical_at hload 22 (by rw [hbs_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i14 s2 := ⟨_, rfl⟩
  have hst3 := step_i14 s2 hs2_live (fun _ => hcan22)
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, _, _, _, hs3_regs⟩ := hst3
  have hs3_rsi : s3.regs.get .rsi = addr a.out := by rw [hs3_regs, hs2_rsi]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs, hs2_rsp]
  have hacc0 : accessOf i0 e.cpu = [⟨false, addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB), 8⟩] := by
    simp [accessOf, dataAccesses, i0, operandAccess, Ea.addr, Ea.offset, hrdi, hadd_req]
  have hacc7 : accessOf (i7 isEl) s1 = [⟨false, addr (a.config + limitOffset a.fork), 8⟩] := by
    simp [accessOf, dataAccesses, i7, operandAccess, Ea.addr, Ea.offset, hs1_rdi, hadd_lim]
  have hacc14 : accessOf i14 s2 = [] := by simp [accessOf, dataAccesses, i14]
  have hin_cfg : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB), 8⟩ ++
      DataAccess.addresses ⟨false, addr (a.config + limitOffset a.fork), 8⟩, spec.readable m a p := by
    intro p hp
    simp only [List.mem_append, DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [addr_add_nat _ j (by unfold Fits at hreq_fit; omega)]
      dsimp only [spec, ComputeMaxRequestBlobSidecars.spec, readable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hreq_fit; omega)]
      unfold CONFIG_MAX_REQUEST_BLOCKS_DENEB CONFIG_SIZE; omega
    · rw [addr_add_nat _ j (by unfold Fits at hlim_fit; omega)]
      dsimp only [spec, ComputeMaxRequestBlobSidecars.spec, readable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hlim_fit; omega)]
      unfold limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK CONFIG_SIZE
      rcases hfk_or with h | h <;> simp [h] <;> omega
  have hin_o : ∀ p ∈ DataAccess.addresses ⟨true, addr a.out, 8⟩, spec.writable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩; exact within_of_add hout_fit hj
  have hsb : spec.stackBound .x86_64 m a = 8 := rfl
  have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
  cases noOv
  · obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i22 s3 := ⟨_, rfl⟩
    have hst4 := step_i22 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨_, _, _, _, _, hs4_regs⟩ := hst4
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs4_regs .rsp (by decide), hs3_rsp]
    have hacc22 : accessOf i22 s3 = [] := by simp [accessOf, dataAccesses, i22, operandAccess]
    have hacc27 : accessOf i27 s4 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i27, hs4_rsp]
    have hret_filt := ret_accesses_filtered e s4 i27 rfl (by rw [hbound, hsb]; decide)
      (by rw [hbound, hsb]; decide) hs4_rsp
    have hmap : (runTrace e isEl false).map Prod.snd = [i0, i7 isEl, i14, i22, i27] := rfl
    have hobs : observe e.cpu [i0, i7 isEl, i14, i22, i27] =
        [(e.cpu, i0), (s1, i7 isEl), (s2, i14), (s3, i22), (s4, i27)] := by
      simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq]
    rw [hmap, hobs]
    have hread_eq : dataBytes e false [(e.cpu, i0), (s1, i7 isEl), (s2, i14), (s3, i22), (s4, i27)] =
        (((DataAccess.addresses ⟨false, addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB), 8⟩) ++
          (DataAccess.addresses ⟨false, addr (a.config + limitOffset a.fork), 8⟩)).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      have hsp := hret_filt.1
      rw [hacc27] at hsp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc7, hacc14, hacc22, hacc27]
      simp [hsp, List.filter_append]
    have hwrite_eq : dataBytes e true [(e.cpu, i0), (s1, i7 isEl), (s2, i14), (s3, i22), (s4, i27)] = [] := by
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc7, hacc14, hacc22, hacc27]
      simp
    refine ⟨hread_eq, by simpa using hwrite_eq,
      fun p hp => by rw [hread_eq, List.mem_filter] at hp; exact hin_cfg p hp.1,
      fun p hp => by rw [hwrite_eq] at hp; simp at hp, ?_, ?_, ?_⟩
    · apply calls_eq_nil_of_no_call; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply stackUse_eq_of_const e _ 8
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact h8
        · dsimp only; rw [hs1_rsp]; exact h8
        · dsimp only; rw [hs2_rsp]; exact h8
        · dsimp only; rw [hs3_rsp]; exact h8
        · dsimp only; rw [hs4_rsp]; exact h8
      · simp
    · simp [runTrace, stepBound]
  · obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i16 s3 := ⟨_, rfl⟩
    have hst4 := step_i16 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, _, _, _, hs4_regs⟩ := hst4
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs, hs3_rsp]
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i19 s4 := ⟨_, rfl⟩
    have hst5 := step_i19 s4 hs4_live
    rw [← hs5_eq] at hst5
    obtain ⟨_, _, _, _, _, hs5_regs⟩ := hst5
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs5_regs .rsp (by decide), hs4_rsp]
    have hacc16 : accessOf i16 s3 = [⟨true, addr a.out, 8⟩] := by
      simp [accessOf, dataAccesses, i16, operandAccess, Ea.addr, Ea.offset, hs3_rsi]
    have hacc19 : accessOf i19 s4 = [] := by simp [accessOf, dataAccesses, i19, operandAccess]
    have hacc21 : accessOf i21 s5 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i21, hs5_rsp]
    have hret_filt := ret_accesses_filtered e s5 i21 rfl (by rw [hbound, hsb]; decide)
      (by rw [hbound, hsb]; decide) hs5_rsp
    have hmap : (runTrace e isEl true).map Prod.snd = [i0, i7 isEl, i14, i16, i19, i21] := rfl
    have hobs : observe e.cpu [i0, i7 isEl, i14, i16, i19, i21] =
        [(e.cpu, i0), (s1, i7 isEl), (s2, i14), (s3, i16), (s4, i19), (s5, i21)] := by
      simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq]
    rw [hmap, hobs]
    have hread_eq : dataBytes e false [(e.cpu, i0), (s1, i7 isEl), (s2, i14), (s3, i16), (s4, i19), (s5, i21)] =
        (((DataAccess.addresses ⟨false, addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB), 8⟩) ++
          (DataAccess.addresses ⟨false, addr (a.config + limitOffset a.fork), 8⟩)).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      have hsp := hret_filt.1
      rw [hacc21] at hsp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc7, hacc14, hacc16, hacc19, hacc21]
      simp [hsp, List.filter_append]
    have hwrite_eq : dataBytes e true [(e.cpu, i0), (s1, i7 isEl), (s2, i14), (s3, i16), (s4, i19), (s5, i21)] =
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc7, hacc14, hacc16, hacc19, hacc21]
      simp
    refine ⟨hread_eq, by simpa using hwrite_eq,
      fun p hp => by rw [hread_eq, List.mem_filter] at hp; exact hin_cfg p hp.1,
      fun p hp => by rw [hwrite_eq, List.mem_filter] at hp; exact hin_o p hp.1, ?_, ?_, ?_⟩
    · apply calls_eq_nil_of_no_call; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply stackUse_eq_of_const e _ 8
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact h8
        · dsimp only; rw [hs1_rsp]; exact h8
        · dsimp only; rw [hs2_rsp]; exact h8
        · dsimp only; rw [hs3_rsp]; exact h8
        · dsimp only; rw [hs4_rsp]; exact h8
        · dsimp only; rw [hs5_rsp]; exact h8
      · simp
    · simp [runTrace, stepBound]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hfmatch : ForkMatch e a.fork) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f := by
  let isEl := decide (a.fork = .electra)
  by_cases hlt : prodNat m a < 2 ^ 64
  · obtain ⟨f, hrun, hcl, hst, hret, hok, _⟩ :=
      exec_fn e m a true hlt hent hfix hadm hbound hfmatch
    obtain ⟨hholds, hunch⟩ := hok rfl
    have hobs := obs_properties e m a true hent hfix hadm hbound hfmatch
    refine ⟨f, runTrace e isEl true, hrun, hcl, ?_, hret⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [spec, ComputeMaxRequestBlobSidecars.spec]
      rw [hst, result_no_overflow hent.1 hlt]
      exact ⟨rfl, hholds⟩
    · intro p hp; exact Or.inl (hobs.2.2.2.1 p hp)
    · intro p hp; exact Or.inl (hobs.2.2.1 p hp)
    · intro p hnw _ _; exact hunch p hnw
    · intro hne; exfalso; apply hne; rw [hst]; rfl
    · intro _; rfl
    · intro c hc; rw [show (project e f (runTrace e isEl true)).calls = calls e (observe e.cpu ((runTrace e isEl true).map Prod.snd)) from rfl, hobs.2.2.2.2.1] at hc; cases hc
    · change stackUse e (observe e.cpu ((runTrace e isEl true).map Prod.snd)) ≤ spec.stackBound .x86_64 m a
      rw [hobs.2.2.2.2.2.1]; exact Nat.le_refl _
    · exact hobs.2.2.2.2.2.2
    · rfl
  · have hge : 2 ^ 64 ≤ prodNat m a := by omega
    obtain ⟨f, hrun, hcl, hst, hret, _, hov⟩ :=
      exec_fn e m a false hge hent hfix hadm hbound hfmatch
    have hobs := obs_properties e m a false hent hfix hadm hbound hfmatch
    refine ⟨f, runTrace e isEl false, hrun, hcl, ?_, hret⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [spec, ComputeMaxRequestBlobSidecars.spec]
      rw [hst, result_overflow hge]; rfl
    · intro p hp; exact Or.inl (hobs.2.2.2.1 p hp)
    · intro p hp; exact Or.inl (hobs.2.2.1 p hp)
    · intro p _ _ _; exact hov rfl p
    · intro _ p hst_mem; cases hst_mem
    · intro _; rfl
    · intro c hc; rw [show (project e f (runTrace e isEl false)).calls = calls e (observe e.cpu ((runTrace e isEl false).map Prod.snd)) from rfl, hobs.2.2.2.2.1] at hc; cases hc
    · change stackUse e (observe e.cpu ((runTrace e isEl false).map Prod.snd)) ≤ spec.stackBound .x86_64 m a
      rw [hobs.2.2.2.2.2.1]; exact Nat.le_refl _
    · exact hobs.2.2.2.2.2.2
    · rfl

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hfmatch⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret⟩ := eval_fn e m a hent hfix hadm hbound hfmatch
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂
    ⟨⟨hfix₁, hadm₁, hbound₁⟩, hfmatch₁⟩ ⟨⟨hfix₂, hadm₂, hbound₂⟩, hfmatch₂⟩
    hsame hpub ⟨tr₁, hrun₁, hcl₁, htr₁⟩ ⟨tr₂, hrun₂, hcl₂, htr₂⟩
  change Env at e₁ e₂
  obtain ⟨hbase_eq, htext_eq, _, hbound_eq, _, hrsp_eq, _, _⟩ := hsame
  have hfilt_eq : (fun p => !(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (fun p => !(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    funext p
    have hstk : decide (stack e₁ p) = decide (stack e₂ p) :=
      decide_eq_decide.mpr (by simp [stack, stackLow, hrsp_eq, hbound_eq])
    have hcd : decide (code e₁ p) = decide (code e₂ p) :=
      decide_eq_decide.mpr (by simp [code, hbase_eq, htext_eq])
    rw [hstk, hcd]
  have hreq_eq : u64At m₁ (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) =
      u64At m₂ (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) := by
    have hfit : Fits (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB) 8 := by
      have := hent₁.2.2.1; unfold Fits CONFIG_MAX_REQUEST_BLOCKS_DENEB CONFIG_SIZE at *; omega
    have hbyte : ∀ j < 8, m₁ (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + j)) =
        m₂ (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + j)) := by
      intro j hj
      apply hpub
      · change Within a.config CONFIG_SIZE (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + j))
        dsimp only [Within, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
        unfold CONFIG_MAX_REQUEST_BLOCKS_DENEB CONFIG_SIZE; omega
      · exact id
    simp only [u64At, readLE, byteAt]
    have hb (k : Nat) (hk : k < 8) :
        m₁ (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + k)) =
        m₂ (addr (a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + k)) := hbyte k hk
    have h0 := hb 0 (by omega); have h1 := hb 1 (by omega)
    have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
    have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
    have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 1 from rfl, h1]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 1 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 2 from rfl, h2]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 2 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 3 from rfl, h3]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 3 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 4 from rfl, h4]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 4 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 5 from rfl, h5]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 5 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 6 from rfl, h6]
    rw [show a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 6 + 1 = a.config + CONFIG_MAX_REQUEST_BLOCKS_DENEB + 7 from rfl, h7]
  have hlim_eq : u64At m₁ (a.config + limitOffset a.fork) =
      u64At m₂ (a.config + limitOffset a.fork) := by
    have hfit : Fits (a.config + limitOffset a.fork) 8 := by
      have := hent₁.2.2.1
      unfold Fits limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK CONFIG_SIZE at *
      rcases hent₁.1 with h | h <;> simp [h] <;> omega
    have hbyte : ∀ j < 8, m₁ (addr (a.config + limitOffset a.fork + j)) =
        m₂ (addr (a.config + limitOffset a.fork + j)) := by
      intro j hj
      apply hpub
      · change Within a.config CONFIG_SIZE (addr (a.config + limitOffset a.fork + j))
        dsimp only [Within, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
        unfold limitOffset CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA CONFIG_MAX_BLOBS_PER_BLOCK CONFIG_SIZE at *
        rcases hent₁.1 with h | h <;> simp [h] <;> omega
      · exact id
    simp only [u64At, readLE, byteAt]
    have hb (k : Nat) (hk : k < 8) :
        m₁ (addr (a.config + limitOffset a.fork + k)) =
        m₂ (addr (a.config + limitOffset a.fork + k)) := hbyte k hk
    have h0 := hb 0 (by omega); have h1 := hb 1 (by omega)
    have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
    have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
    have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, show a.config + limitOffset a.fork + 1 = a.config + limitOffset a.fork + 1 from rfl, h1]
    rw [show a.config + limitOffset a.fork + 1 + 1 = a.config + limitOffset a.fork + 2 from rfl, h2]
    rw [show a.config + limitOffset a.fork + 2 + 1 = a.config + limitOffset a.fork + 3 from rfl, h3]
    rw [show a.config + limitOffset a.fork + 3 + 1 = a.config + limitOffset a.fork + 4 from rfl, h4]
    rw [show a.config + limitOffset a.fork + 4 + 1 = a.config + limitOffset a.fork + 5 from rfl, h5]
    rw [show a.config + limitOffset a.fork + 5 + 1 = a.config + limitOffset a.fork + 6 from rfl, h6]
    rw [show a.config + limitOffset a.fork + 6 + 1 = a.config + limitOffset a.fork + 7 from rfl, h7]
  have hprod_eq : prodNat m₁ a = prodNat m₂ a := by
    unfold prodNat maxRequestBlocksDeneb maxBlobsPerBlock
    rw [hreq_eq, hlim_eq]
  by_cases hlt : prodNat m₁ a < 2 ^ 64
  · have hlt₂ : prodNat m₂ a < 2 ^ 64 := hprod_eq ▸ hlt
    obtain ⟨f₁', hrun₁', hcl₁', _⟩ := exec_fn e₁ m₁ a true hlt hent₁ hfix₁ hadm₁ hbound₁ hfmatch₁
    obtain ⟨f₂', hrun₂', hcl₂', _⟩ := exec_fn e₂ m₂ a true hlt₂ hent₂ hfix₂ hadm₂ hbound₂ hfmatch₂
    obtain ⟨htr₁_eq, hf₁_eq⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
    obtain ⟨htr₂_eq, hf₂_eq⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
    subst htr₁_eq; subst hf₁_eq; subst htr₂_eq; subst hf₂_eq
    rw [htr₁, htr₂]
    have hobs₁ := obs_properties e₁ m₁ a true hent₁ hfix₁ hadm₁ hbound₁ hfmatch₁
    have hobs₂ := obs_properties e₂ m₂ a true hent₂ hfix₂ hadm₂ hbound₂ hfmatch₂
    dsimp only [project]
    refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · rw [hobs₁.1, hobs₂.1]; simp only [hfilt_eq]
    · rw [hobs₁.2.1, hobs₂.2.1]; simp only [hfilt_eq]
    · rw [hobs₁.2.2.2.2.1, hobs₂.2.2.2.2.1]
  · have hge₁ : 2 ^ 64 ≤ prodNat m₁ a := by omega
    have hge₂ : 2 ^ 64 ≤ prodNat m₂ a := hprod_eq ▸ hge₁
    obtain ⟨f₁', hrun₁', hcl₁', _⟩ := exec_fn e₁ m₁ a false hge₁ hent₁ hfix₁ hadm₁ hbound₁ hfmatch₁
    obtain ⟨f₂', hrun₂', hcl₂', _⟩ := exec_fn e₂ m₂ a false hge₂ hent₂ hfix₂ hadm₂ hbound₂ hfmatch₂
    obtain ⟨htr₁_eq, hf₁_eq⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
    obtain ⟨htr₂_eq, hf₂_eq⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
    subst htr₁_eq; subst hf₁_eq; subst htr₂_eq; subst hf₂_eq
    rw [htr₁, htr₂]
    have hobs₁ := obs_properties e₁ m₁ a false hent₁ hfix₁ hadm₁ hbound₁ hfmatch₁
    have hobs₂ := obs_properties e₂ m₂ a false hent₂ hfix₂ hadm₂ hbound₂ hfmatch₂
    dsimp only [project]
    refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · rw [hobs₁.1, hobs₂.1]; simp only [hfilt_eq]
    · rw [hobs₁.2.1, hobs₂.2.1]
      rfl
    · rw [hobs₁.2.2.2.2.1, hobs₂.2.2.2.2.1]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.deneb, 0x20000, 0x30000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs :=
    (((({} : Regs).set .rsp rsp).set .rdi (addr a.config)).set .rsi (addr a.out))
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun p => (p - base).toNat < bytes0.size ∨
        (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.readable mem.read a p ∨ spec.writable mem.read a p
      writable := fun p => (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.writable mem.read a p
      executable := fun p => (p - base).toNat < bytes0.size }
  let e : Env :=
    { base := base
      textSize := bytes0.size
      fetch := fetchAt bytes0 (instrAt false) base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hv : ⟨none, .mainnet, some .deneb, 0⟩ ∈ variants := by simp [variants]
  have him : HasImage e ⟨none, .mainnet, some .deneb, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hload : bytesLoaded bytes0 base mem := mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  refine ⟨e, mem.read, a, ⟨Or.inl rfl, by decide,
    by unfold Fits CONFIG_SIZE; decide, by decide, by unfold Fits; decide,
    by unfold Apart CONFIG_SIZE; simp only [a]; omega⟩,
    ⟨⟨⟨_, hv, him⟩, ?_, rfl⟩, ⟨_, hv, rfl, him⟩⟩⟩
  refine
    { valid := trivial
      loaded := hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        simp only [argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 => simp [argsList] at hi; omega
      direction := rfl
      aligned := by decide
      stackFits := ⟨by decide, by decide⟩
      returnCanonical := by decide
      stackApart := fun p hp => by
        change (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hp
        have hsp : rsp + 8 - BitVec.ofNat 64 8 = 0x10008#64 := by decide
        rw [hsp, BitVec.toNat_sub, show (0x10008#64).toNat = 0x10008 from rfl] at hp
        have hp_nat : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by
          have plt := p.isLt; omega
        refine ⟨?_, ?_, ?_⟩
        · change ¬(p - 0x1000#64).toNat < 28; bv_omega
        · rintro ⟨h1, h2⟩; dsimp only [a, CONFIG_SIZE] at h1 h2; omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        change ¬(p - 0x1000#64).toNat < 28
        dsimp [a] at h1 h2; bv_omega
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.X86_64.lantern_compute_max_request_blob_sidecars
