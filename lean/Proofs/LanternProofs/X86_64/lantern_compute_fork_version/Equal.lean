import X86.Theorems
import LanternReference.ComputeForkVersion
import LanternModels.X86_64.lantern_compute_fork_versionImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_compute_fork_version` on x86-64
(`x86-64-v1`, System V AMD64 psABI 1.0), across all 8 consensus forks (`phase0`..`gloas`),
both presets (`mainnet`, `minimal`), and all 3 OSes (`linux`, `windows`, `macos`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.X86_64.lantern_compute_fork_version

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_compute_fork_version
open Lantern.Reference
open Lantern.Reference.ComputeForkVersion
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev Args := Lantern.Reference.ComputeForkVersion.Args
abbrev spec := Lantern.Reference.ComputeForkVersion.spec
abbrev argsList := Lantern.Reference.ComputeForkVersion.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 50

def variantBytes (v : Variant) : ByteArray :=
  match v.imageIdx with
  | 0 => bytes0
  | 1 => bytes1
  | 2 => bytes2
  | 3 => bytes3
  | 4 => bytes4
  | 5 => bytes5
  | 6 => bytes6
  | _ => bytes7

def forkBytes (fk : Fork) : ByteArray :=
  match fk with
  | .phase0 => bytes0
  | .altair => bytes1
  | .bellatrix => bytes2
  | .capella => bytes3
  | .deneb => bytes4
  | .electra => bytes5
  | .fulu => bytes6
  | .gloas => bytes7

theorem variantBytes_eq_forkBytes {v : Variant} (hv : v ∈ variants) :
    ∀ fk, v.fork = some fk → variantBytes v = forkBytes fk := by
  intro fk hfk
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hfk <;> rfl

private theorem variant_imageIdx_eq {v : Variant} (hv : v ∈ variants) {fk : Fork}
    (hfk : v.fork = some fk) :
    v.imageIdx = fk.number := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hfk <;> rfl

private def i0  : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
private def i3 (k : Nat) : Instr := ⟨.mov .d (.reg .rcx) (.imm (BitVec.ofNat 64 (16 * k))), 5⟩
private def i8  : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def i11 : Instr := ⟨.jcc .e 0x10#64, 2⟩
private def i13 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi, index := some .rcx }), 4⟩
private def i17 : Instr := ⟨.jcc .ae 0x06#64, 2⟩
private def i19 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 0x10#64), 4⟩
private def i23 : Instr := ⟨.jmp (.rel 0xffffffffffffffef#64), 2⟩
private def i25 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 0x08#64), 4⟩
private def i29 : Instr := ⟨.mov .d (.reg .rax) (.mem { base := some .rsi, index := some .rcx }), 3⟩
private def i32 : Instr := ⟨.mov .d (.mem { base := some .rdx }) (.reg .rax), 2⟩
private def i34 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i36 : Instr := ⟨.ret, 1⟩

def instrAt (k : Nat) : Nat → Option Instr
  | 0  => some i0
  | 3  => some (i3 k)
  | 8  => some i8
  | 11 => some i11
  | 13 => some i13
  | 17 => some i17
  | 19 => some i19
  | 23 => some i23
  | 25 => some i25
  | 29 => some i29
  | 32 => some i32
  | 34 => some i34
  | 36 => some i36
  | _  => none

def HasImage (e : Contract.Env) (v : Variant) : Prop :=
  let bs := variantBytes v
  e.textSize = bs.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bs (instrAt v.imageIdx) e.base ∧
  e.loaded = bytesLoaded bs e.base ∧
  e.valid = True

def fixEnv (e : Contract.Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Contract.Env) (p : Preset) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset a.fork }

private theorem forkBytes_size (fk : Fork) : (forkBytes fk).size = 37 := by
  cases fk <;> decide

private theorem observe_cons (s : Cpu) (i : Instr) (rest : List Instr) :
    observe s (i :: rest) = (s, i) :: observe (X86.step i s) rest := rfl

private theorem observe_nil (s : Cpu) : observe s [] = [] := rfl

/-! ### 4-Byte Version Read/Write Helpers -/

private theorem readSize_d_lt (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : Fits a 4) :
    (mem.readSize .d (addr a)).toNat < 2 ^ 32 := by
  have h1 := readN_toNat_eq_readLE mem m a 4 hm hfit (by decide)
  have h2 := Helpers.Mem.readLE_lt m a 4
  have hpow : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  change (mem.readN (addr a) 4).toNat = readLE m a 4 at h1
  change (mem.readN (addr a) 4).toNat < 2 ^ 32
  omega

private theorem trunc_d_of_lt (v : Val) (hlt : v.toNat < 2 ^ 32) : Value.trunc .d v = v := by
  apply BitVec.eq_of_toNat_eq
  unfold Value.trunc Size.mask
  rw [BitVec.toNat_and]
  change v.toNat &&& (2 ^ 32 - 1) = v.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

private theorem writeSize_d_unchanged (mem : Mem) (a : Nat) (v : Val)
    (hfit : Fits a 4) (p : Val) (hnw : ¬Within a 4 p) :
    (mem.writeSize .d (addr a) v).read p = mem.read p := by
  change (mem.writeN (addr a) v 4).read p = mem.read p
  exact writeN_read_outside_within mem v 4 a hfit p hnw

private theorem readN_writeSize_d_outside (mem : Mem) (a : Nat) (v : Val) (hfit : Fits a 4) :
    ∀ (k : Nat) (p : Val), (∀ j < k, ¬Within a 4 (p + BitVec.ofNat 64 j)) →
      (mem.writeSize .d (addr a) v).readN p k = mem.readN p k
  | 0, _, _ => rfl
  | k + 1, p, hp => by
    unfold Mem.readN
    have h0 : ¬Within a 4 p := by simpa using hp 0 (by omega)
    have hread0 := writeSize_d_unchanged mem a v hfit p h0
    have hk : ∀ j < k, ¬Within a 4 ((p + 1) + BitVec.ofNat 64 j) := by
      intro j hj
      have := hp (j + 1) (by omega)
      have heq : p + BitVec.ofNat 64 (j + 1) = (p + 1) + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rwa [← heq]
    rw [hread0, readN_writeSize_d_outside mem a v hfit k (p + 1) hk]

private theorem mem_writeSize_d_preserves_loaded {bs : ByteArray} {base : Val} {mem : Mem}
    {a : Nat} {v : Val} (hbs : bs.size = 37) (ha : Fits a 4)
    (hloaded : bytesLoaded bs base mem)
    (hapart : ∀ q, Within a 4 q → ¬((q - base).toNat < bs.size)) :
    bytesLoaded bs base (mem.writeSize .d (addr a) v) := by
  refine ⟨hloaded.1, fun k => ⟨(hloaded.2 k).1, ?_⟩⟩
  rw [writeSize_d_unchanged mem a v ha]
  · exact (hloaded.2 k).2
  · intro hw
    apply hapart _ hw
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans k.isLt (by rw [hbs]; decide))]
    exact k.isLt

private theorem readLE_4_expand (m : Lantern.Reference.Memory) (a : Nat) :
    readLE m a 4 =
      (byteAt m a).toNat +
      256 * ((byteAt m (a + 1)).toNat +
        256 * ((byteAt m (a + 2)).toNat + 256 * (byteAt m (a + 3)).toNat)) := by
  simp [readLE]

private theorem readSize_d_writeSize_d_holdsVersion (mem : Mem) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read p = m p) (src dst : Nat)
    (hsrc : Fits src 4) (hdst : Fits dst 4) :
    HoldsVersion (mem.writeSize .d (addr dst) (Value.trunc .d (mem.readSize .d (addr src)))).read
      dst (versionAt m src) := by
  intro i
  have hlt := readSize_d_lt mem m src hm hsrc
  rw [trunc_d_of_lt _ hlt]
  have hreadEq : (mem.readSize .d (addr src)).toNat = readLE m src 4 :=
    readN_toNat_eq_readLE mem m src 4 hm hsrc (by decide)
  have hbyte : (mem.writeSize .d (addr dst) (mem.readSize .d (addr src))).read (addr (dst + i.val)) =
      ((mem.readSize .d (addr src) >>> (8 * i.val)).setWidth 8) :=
    writeN_read_inside mem (mem.readSize .d (addr src)) 4 dst hdst i.val i.isLt
  simp only [byteAt, versionAt, Fin.getElem_fin, Vector.getElem_ofFn, hbyte]
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (((mem.readSize .d (addr src) >>> (8 * i.val)).setWidth 8).toNat) = (m (addr (src + i.val))).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (2 ^ 8 : Nat) = 256 from rfl, hreadEq, readLE_4_expand]
  have hb0 : (byteAt m src).toNat < 256 := (byteAt m src).toBitVec.isLt
  have hb1 : (byteAt m (src + 1)).toNat < 256 := (byteAt m (src + 1)).toBitVec.isLt
  have hb2 : (byteAt m (src + 2)).toNat < 256 := (byteAt m (src + 2)).toBitVec.isLt
  have hb3 : (byteAt m (src + 3)).toNat < 256 := (byteAt m (src + 3)).toBitVec.isLt
  have hb0' : (byteAt m src).toNat = (m (addr (src + 0))).toNat := rfl
  have hb1' : (byteAt m (src + 1)).toNat = (m (addr (src + 1))).toNat := rfl
  have hb2' : (byteAt m (src + 2)).toNat = (m (addr (src + 2))).toNat := rfl
  have hb3' : (byteAt m (src + 3)).toNat = (m (addr (src + 3))).toNat := rfl
  rcases i with ⟨ival, hi⟩
  rcases (by omega : ival = 0 ∨ ival = 1 ∨ ival = 2 ∨ ival = 3) with rfl | rfl | rfl | rfl <;>
    dsimp only <;> omega

/-! ### Per-Instruction Step Lemmas -/

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i3 (k : Nat) (hk : k ≤ 7) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step (i3 k) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = BitVec.ofNat 64 (16 * k) ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hlt : 16 * k < 2 ^ 32 := by omega
  have htr : Value.trunc .d (BitVec.ofNat 64 (16 * k)) = BitVec.ofNat 64 (16 * k) :=
    trunc_d_of_lt _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt)
  have heq : X86.step (i3 k) s =
      (s.setReg .d .rcx (BitVec.ofNat 64 (16 * k))).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i3, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, htr, Regs.get_set_same]
  · intro g hg
    simp [Cpu.setRip_regs, Cpu.setReg, Regs.get_set_ne _ .rcx g _ hg.symm]

private theorem step_i8 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i8 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.flags.zf = (s.regs.get .rcx == 0#64) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i8 s =
      let res := Value.trunc .q (s.getReg .q .rcx &&& s.getReg .q .rcx)
      (s.undefBit.2.setFlags (Flags.logic .q res s.undefBit.1 s.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i8, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.logic, Flags.fromResult,
    Value.isZero, getReg_q, trunc_q, BitVec.and_self]
  rfl

private theorem step_i11_taken (s : Cpu) (hlive : s.ms = none) (hzf : s.flags.zf = true)
    (hcan : canonical (s.rip + 2#64 + 0x10#64) = true) :
    let s' := X86.step i11 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 0x10#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hev : Cc.e.eval s.flags = true := by simp [Cc.eval, hzf]
  have h := step_jcc .e 0x10#64 (len := 2) hlive (fun _ => hcan)
  change X86.step i11 s = _ at h
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i11_fall (s : Cpu) (hlive : s.ms = none) (hzf : s.flags.zf = false) :
    let s' := X86.step i11 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hev : Cc.e.eval s.flags = false := by simp [Cc.eval, hzf]
  have h := step_jcc .e 0x10#64 (len := 2) hlive (fun h => by simp [hev] at h)
  change X86.step i11 s = _ at h
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i13 (s : Cpu) (hlive : s.ms = none) :
    let rhs := s.mem.readSize .q (s.regs.get .rsi + s.regs.get .rcx)
    let s' := X86.step i13 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get .rax).toNat < rhs.toNat) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hs1 : Scale.s1.toVal = 1#64 := rfl
  have heq : X86.step i13 s =
      (s.setFlags (Flags.sub .q (s.getReg .q .rax)
        (s.mem.readSize .q (s.regs.get .rsi + s.regs.get .rcx)) s.flags)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i13, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, hs1, BitVec.mul_one]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp [Flags.sub, Flags.subCF, uval_q, getReg_q]

private theorem step_i17_taken (s : Cpu) (hlive : s.ms = none) (hcf : s.flags.cf = false)
    (hcan : canonical (s.rip + 2#64 + 0x06#64) = true) :
    let s' := X86.step i17 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 0x06#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hev : Cc.ae.eval s.flags = true := by simp [Cc.eval, hcf]
  have h := step_jcc .ae 0x06#64 (len := 2) hlive (fun _ => hcan)
  change X86.step i17 s = _ at h
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i17_fall (s : Cpu) (hlive : s.ms = none) (hcf : s.flags.cf = true) :
    let s' := X86.step i17 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hev : Cc.ae.eval s.flags = false := by simp [Cc.eval, hcf]
  have h := step_jcc .ae 0x06#64 (len := 2) hlive (fun h => by simp [hev] at h)
  change X86.step i17 s = _ at h
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i19 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i19 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = s.regs.get .rcx - 0x10#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i19 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rcx) 0x10#64 s.flags)).setReg .q .rcx
        (Flags.subResult .q (s.getReg .q .rcx) 0x10#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i19, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, setReg_q_same, Flags.subResult, getReg_q]
  · intro g hg; simp [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i23 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.rip + 2#64 + 0xffffffffffffffef#64) = true) :
    let s' := X86.step i23 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 0xffffffffffffffef#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_jmp_rel 0xffffffffffffffef#64 (len := 2) hlive hcan
  change X86.step i23 s = _ at h
  rw [h]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i25 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i25 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = s.regs.get .rcx - 0x08#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i25 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rcx) 0x08#64 s.flags)).setReg .q .rcx
        (Flags.subResult .q (s.getReg .q .rcx) 0x08#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i25, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, setReg_q_same, Flags.subResult, getReg_q]
  · intro g hg; simp [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i29 (s : Cpu) (hlive : s.ms = none) :
    let v := Value.trunc .d (s.mem.readSize .d (s.regs.get .rsi + s.regs.get .rcx))
    let s' := X86.step i29 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = v ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hs1 : Scale.s1.toVal = 1#64 := rfl
  have heq : X86.step i29 s =
      (s.setReg .d .rax (s.mem.readSize .d (s.regs.get .rsi + s.regs.get .rcx))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i29, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset, hs1, BitVec.mul_one]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Regs.get_set_same]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, Regs.get_set_ne _ .rax g _ hg.symm]

private theorem step_i32 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i32 s
    s'.ms = none ∧
    s'.mem = s.mem.writeSize .d (s.regs.get .rdx) (Value.trunc .d (s.regs.get .rax)) ∧
    s'.rip = s.rip + 2#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i32 s =
      (s.writeMem .d (s.regs.get .rdx) (s.getReg .d .rax)).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i32, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, ?_, rfl, rfl, fun _ => rfl⟩
  rfl

private theorem step_i34 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i34 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i34 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i34, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i36 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i36 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i36 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, i36, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · exact setReg_q_same s .rsp _
  · intro g hg; exact setReg_q_ne s .rsp g _ hg

/-! ### Traces, Execution & Observation -/

private def epilogueTrace (e : Contract.Env) : List (Val × Instr) :=
  [(e.base + 29#64, i29), (e.base + 32#64, i32), (e.base + 34#64, i34), (e.base + 36#64, i36)]

private def loopTrace (m : Lantern.Reference.Memory) (a : Args) (e : Contract.Env) :
    Nat → List (Val × Instr)
  | 0 => [(e.base + 8#64, i8), (e.base + 11#64, i11)] ++ epilogueTrace e
  | k + 1 =>
    if u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch then
      [(e.base + 8#64, i8), (e.base + 11#64, i11), (e.base + 13#64, i13),
       (e.base + 17#64, i17), (e.base + 25#64, i25)] ++ epilogueTrace e
    else
      [(e.base + 8#64, i8), (e.base + 11#64, i11), (e.base + 13#64, i13),
       (e.base + 17#64, i17), (e.base + 19#64, i19), (e.base + 23#64, i23)] ++ loopTrace m a e k

private def runTrace (m : Lantern.Reference.Memory) (a : Args) (e : Contract.Env) :
    List (Val × Instr) :=
  [(e.base, i0), (e.base + 3#64, i3 a.fork.number)] ++ loopTrace m a e a.fork.number

private theorem loopTrace_length (m : Lantern.Reference.Memory) (a : Args) (e : Contract.Env) :
    ∀ k, (loopTrace m a e k).length ≤ 6 * k + 6
  | 0 => by simp [loopTrace, epilogueTrace]
  | k + 1 => by
    unfold loopTrace
    split
    · simp [epilogueTrace]; omega
    · have ih := loopTrace_length m a e k; simp; omega

private theorem runTrace_length (m : Lantern.Reference.Memory) (a : Args) (e : Contract.Env) :
    (runTrace m a e).length ≤ 50 := by
  have hk : a.fork.number ≤ 7 := by cases a.fork <;> decide
  have hl := loopTrace_length m a e a.fork.number
  unfold runTrace
  simp; omega

private noncomputable def filtAddr (e : Contract.Env) (acc : DataAccess) : List Val :=
  (DataAccess.addresses acc).filter fun p =>
    !(decide (Contract.stack e p)) && !(decide (Contract.code e p))

private noncomputable def loopReads (m : Lantern.Reference.Memory) (a : Args) (e : Contract.Env) :
    Nat → List Val
  | 0 => filtAddr e ⟨false, addr (a.config + 0), 4⟩
  | k + 1 =>
    if u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch then
      filtAddr e ⟨false, addr (a.config + 16 * (k + 1)), 8⟩ ++
      filtAddr e ⟨false, addr (a.config + (16 * (k + 1) - 8)), 4⟩
    else
      filtAddr e ⟨false, addr (a.config + 16 * (k + 1)), 8⟩ ++ loopReads m a e k

private theorem loopReads_readable (m : Lantern.Reference.Memory) (a : Args) (e : Contract.Env)
    (hfit_c : Fits a.config configSize) :
    ∀ k, k ≤ 7 → ∀ p ∈ loopReads m a e k, spec.readable m a p
  | 0, _, p, hp => by
    unfold loopReads filtAddr at hp
    simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp.1 with ⟨j, hj, rfl⟩
    right
    unfold Fits configSize at hfit_c
    rw [addr_add_nat (a.config + 0) j (by omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold configSize; omega
  | k + 1, hk, p, hp => by
    unfold loopReads at hp
    unfold Fits configSize at hfit_c
    split at hp
    · simp only [List.mem_append, filtAddr, List.mem_filter, DataAccess.addresses,
        List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩
      · right
        rw [addr_add_nat _ j (by omega)]
        dsimp only [Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        unfold configSize; omega
      · right
        rw [addr_add_nat _ j (by omega)]
        dsimp only [Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        unfold configSize; omega
    · simp only [List.mem_append] at hp
      rcases hp with h | h
      · unfold filtAddr at h
        simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at h
        rcases h.1 with ⟨j, hj, rfl⟩
        right
        rw [addr_add_nat _ j (by omega)]
        dsimp only [Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        unfold configSize; omega
      · exact loopReads_readable m a e hfit_c k (by omega) p h

private theorem dataBytes_cons_single (e : Contract.Env) (w : Bool) (s : Cpu) (i : Instr)
    (l : List (Cpu × Instr)) :
    dataBytes e w ((s, i) :: l) = dataBytes e w [(s, i)] ++ dataBytes e w l :=
  dataBytes_append e w [(s, i)] l

private theorem dataBytes_single_nil (e : Contract.Env) (w : Bool) (s : Cpu) (i : Instr)
    (h : accessOf i s = []) :
    dataBytes e w [(s, i)] = [] := by
  simp [dataBytes, accessList, h]

private theorem dataBytes_single_eq (e : Contract.Env) (w : Bool) (s : Cpu) (i : Instr)
    (acc : DataAccess) (h : accessOf i s = [acc]) (hw : acc.write = w) :
    dataBytes e w [(s, i)] = filtAddr e acc := by
  simp [dataBytes, accessList, h, hw, filtAddr]

private theorem dataBytes_single_ne (e : Contract.Env) (w : Bool) (s : Cpu) (i : Instr)
    (acc : DataAccess) (h : accessOf i s = [acc]) (hw : acc.write ≠ w) :
    dataBytes e w [(s, i)] = [] := by
  simp [dataBytes, accessList, h, hw]

private theorem eval_epilogue (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (s : Cpu) (off : Nat) (hoff : off ≤ 104)
    (hload : bytesLoaded (forkBytes a.fork) e.base s.mem)
    (hfetch : e.fetch = fetchAt (forkBytes a.fork) (instrAt a.fork.number) e.base)
    (hlive : s.ms = none) (hrip : s.rip = e.base + 29#64) (hdf : s.flags.df = false)
    (hrsi : s.regs.get .rsi = addr a.config) (hrcx : s.regs.get .rcx = BitVec.ofNat 64 off)
    (hrdx : s.regs.get .rdx = addr a.out) (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hsaved : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hmem_eq : s.mem = e.cpu.mem) (hm : ∀ p, e.cpu.mem.read p = m p)
    (hent : spec.entry m a)
    (hapart_out : ∀ q, Within a.out 4 q → ¬((q - e.base).toNat < e.textSize))
    (hts : e.textSize = 37) (hbound : e.bound = 8)
    (hretApart : ∀ j < 8, ¬Within a.out 4 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j))
    (hretCan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true) :
    ∃ f, Run e.fetch s (epilogueTrace e) f ∧ closes 0 (epilogueTrace e) = true ∧
      f.ms = none ∧ f.flags.df = false ∧ f.regs.get .rax = 0#64 ∧
      f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 ∧
      (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
      f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      f.mem = e.cpu.mem.writeSize .d (addr a.out)
        (Value.trunc .d (e.cpu.mem.readSize .d (addr (a.config + off)))) ∧
      dataBytes e false (observe s ((epilogueTrace e).map Prod.snd)) =
        filtAddr e ⟨false, addr (a.config + off), 4⟩ ∧
      dataBytes e true (observe s ((epilogueTrace e).map Prod.snd)) =
        filtAddr e ⟨true, addr a.out, 4⟩ ∧
      calls e (observe s ((epilogueTrace e).map Prod.snd)) = [] ∧
      (∀ p ∈ observe s ((epilogueTrace e).map Prod.snd), p.1.regs.get .rsp = e.cpu.regs.get .rsp) := by
  have hsz := forkBytes_size a.fork
  have hfit_c : Fits a.config configSize := hent.2.2.2.1
  have hfit_o : Fits a.out 4 := hent.2.2.2.2.2.1
  have hsrc_fit : Fits (a.config + off) 4 := by
    unfold Fits at hfit_c ⊢; unfold configSize at hfit_c; omega
  have hsrc_addr : s.regs.get .rsi + s.regs.get .rcx = addr (a.config + off) := by
    rw [hrsi, hrcx]; exact addr_add_nat a.config off (by unfold Fits at hsrc_fit; omega)

  -- +0x1d: mov (%rsi, %rcx), %eax
  have hf29 : e.fetch s = some i29 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ s 29 i29 hload hrip rfl (by rw [hsz]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i29 s := ⟨_, rfl⟩
  have hst1 := step_i29 s hlive
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rax0, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 32#64 := by
    rw [hs1_rip0, hrip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_rax : s1.regs.get .rax = Value.trunc .d (e.cpu.mem.readSize .d (addr (a.config + off))) := by
    rw [hs1_rax0, hsrc_addr, hmem_eq]
  have hs1_rdx : s1.regs.get .rdx = addr a.out := by rw [hs1_regs .rdx (by decide), hrdx]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs .rsp (by decide), hrsp]
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs1_regs g (by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    exact hsaved g hg

  -- +0x20: mov %eax, (%rdx)
  have hf32 : e.fetch s1 = some i32 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ s1 32 i32 (by rw [hs1_mem]; exact hload) hs1_rip rfl
      (by rw [hsz]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i32 s1 := ⟨_, rfl⟩
  have hst2 := step_i32 s1 hs1_live
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem0, hs2_rip0, hs2_df, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 34#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = e.cpu.mem.writeSize .d (addr a.out)
      (Value.trunc .d (e.cpu.mem.readSize .d (addr (a.config + off)))) := by
    rw [hs2_mem0, hs1_rdx, hs1_rax, hs1_mem, hmem_eq]
    have hlt := readSize_d_lt e.cpu.mem m (a.config + off) hm hsrc_fit
    rw [trunc_d_of_lt _ hlt, trunc_d_of_lt _ hlt]
  have hload2 : bytesLoaded (forkBytes a.fork) e.base s2.mem := by
    rw [hs2_mem]
    have hload0 : bytesLoaded (forkBytes a.fork) e.base e.cpu.mem := by rw [← hmem_eq]; exact hload
    exact mem_writeSize_d_preserves_loaded hsz hfit_o hload0 (fun q hq => by rw [hsz, ← hts]; exact hapart_out q hq)
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs, hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs2_regs, hs1_cs g hg]

  -- +0x22: xor %eax, %eax
  have hf34 : e.fetch s2 = some i34 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ s2 34 i34 hload2 hs2_rip rfl (by rw [hsz]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i34 s2 := ⟨_, rfl⟩
  have hst3 := step_i34 s2 hs2_live
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_rax, hs3_regs⟩ := hst3
  have hs3_rip : s3.rip = e.base + 36#64 := by
    rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs3_regs .rsp (by decide), hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs3_regs g (by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    exact hs2_cs g hg

  -- +0x24: ret
  have hret_slot_eq : s3.mem.readSize .q (s3.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs3_mem, hs2_mem, hs3_rsp]
    exact readN_writeSize_d_outside e.cpu.mem a.out _ hfit_o 8 (e.cpu.regs.get .rsp) hretApart
  have hs3_can : canonical (s3.mem.readSize .q (s3.regs.get .rsp)) = true := by
    rw [hret_slot_eq]; exact hretCan
  have hf36 : e.fetch s3 = some i36 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ s3 36 i36 (hs3_mem ▸ hload2) hs3_rip rfl (by rw [hsz]; decide)
  obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i36 s3 := ⟨_, rfl⟩
  have hstf := step_i36 s3 hs3_live hs3_can
  rw [← hf_eq] at hstf
  obtain ⟨hf_live, hf_mem, hf_rip, hf_df, hf_rsp, hf_regs⟩ := hstf

  have hrun : Run e.fetch s [(s.rip, i29), (s1.rip, i32), (s2.rip, i34), (s3.rip, i36)] f :=
    .step hlive hf29
      (hs1_eq ▸ .step hs1_live hf32
        (hs2_eq ▸ .step hs2_live hf34
          (hs3_eq ▸ .step hs3_live hf36 (hf_eq ▸ .nil f))))
  have htr_eq : [(s.rip, i29), (s1.rip, i32), (s2.rip, i34), (s3.rip, i36)] = epilogueTrace e := by
    simp only [epilogueTrace, hrip, hs1_rip, hs2_rip, hs3_rip]

  have hobs : observe s ((epilogueTrace e).map Prod.snd) =
      [(s, i29), (s1, i32), (s2, i34), (s3, i36)] := by
    unfold epilogueTrace
    simp only [List.map_cons, List.map_nil, observe_cons, observe_nil, ← hs1_eq, ← hs2_eq, ← hs3_eq]
  have hs1_sc : Scale.s1.toVal = 1#64 := rfl
  have hacc29 : accessOf i29 s = [⟨false, addr (a.config + off), 4⟩] := by
    simp [accessOf, dataAccesses, i29, operandAccess, Ea.addr, Ea.offset, hs1_sc,
      BitVec.mul_one, hsrc_addr, Size.bytes]
  have hacc32 : accessOf i32 s1 = [⟨true, addr a.out, 4⟩] := by
    simp [accessOf, dataAccesses, i32, operandAccess, Ea.addr, Ea.offset, hs1_rdx, Size.bytes]
  have hacc34 : accessOf i34 s2 = [] := by
    simp [accessOf, dataAccesses, i34, operandAccess]
  have hret_filt := ret_accesses_filtered e s3 i36 rfl (by rw [hbound]; decide)
    (by rw [hbound]; decide) hs3_rsp

  have hr29 := dataBytes_single_eq e false s i29 ⟨false, addr (a.config + off), 4⟩ hacc29 rfl
  have hr32 := dataBytes_single_ne e false s1 i32 ⟨true, addr a.out, 4⟩ hacc32 (by simp)
  have hr34 := dataBytes_single_nil e false s2 i34 hacc34
  have hw29 := dataBytes_single_ne e true s i29 ⟨false, addr (a.config + off), 4⟩ hacc29 (by simp)
  have hw32 := dataBytes_single_eq e true s1 i32 ⟨true, addr a.out, 4⟩ hacc32 rfl
  have hw34 := dataBytes_single_nil e true s2 i34 hacc34

  refine ⟨f, htr_eq ▸ hrun, ?_, hf_live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [epilogueTrace, closes, isReturn, isCall, i29, i32, i34, i36]
  · rw [hf_df, hs3_df, hs2_df, hs1_df, hdf]
  · rw [hf_regs .rax (by decide), hs3_rax]
  · rw [hf_rsp, hs3_rsp]
  · intro g hg
    have hg' : g ≠ .rsp := by
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hf_regs g hg', hs3_cs g hg]
  · rw [hf_rip, hret_slot_eq]
  · rw [hf_mem, hs3_mem, hs2_mem]
  · have hr36 : dataBytes e false [(s3, i36)] = [] := by
      unfold dataBytes accessList; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hret_filt.1
    rw [hobs, dataBytes_cons_single, hr29, dataBytes_cons_single, hr32, dataBytes_cons_single, hr34, hr36]
    simp
  · have hw36 : dataBytes e true [(s3, i36)] = [] := by
      unfold dataBytes accessList; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hret_filt.2
    rw [hobs, dataBytes_cons_single, hw29, dataBytes_cons_single, hw32, dataBytes_cons_single, hw34, hw36]
    simp
  · rw [hobs]
    exact calls_eq_nil_of_no_call e _ (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> rfl)
  · rw [hobs]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption

private theorem eval_loop (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hload : bytesLoaded (forkBytes a.fork) e.base e.cpu.mem)
    (hfetch : e.fetch = fetchAt (forkBytes a.fork) (instrAt a.fork.number) e.base)
    (hm : ∀ p, e.cpu.mem.read p = m p)
    (hent : spec.entry m a)
    (hapart_out : ∀ q, Within a.out 4 q → ¬((q - e.base).toNat < e.textSize))
    (hts : e.textSize = 37) (hbound : e.bound = 8)
    (hretApart : ∀ j < 8, ¬Within a.out 4 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j))
    (hretCan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true) :
    ∀ (k : Nat) (_hk : k ≤ 7) (s : Cpu),
      s.ms = none → s.rip = e.base + 8#64 → s.flags.df = false → s.mem = e.cpu.mem →
      s.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) →
      s.regs.get .rsi = addr a.config →
      s.regs.get .rcx = BitVec.ofNat 64 (16 * k) →
      s.regs.get .rdx = addr a.out →
      s.regs.get .rsp = e.cpu.regs.get .rsp →
      (∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) →
      ∃ f, Run e.fetch s (loopTrace m a e k) f ∧ closes 0 (loopTrace m a e k) = true ∧
        f.ms = none ∧ f.flags.df = false ∧ f.regs.get .rax = 0#64 ∧
        f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 ∧
        (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
        f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
        f.mem = e.cpu.mem.writeSize .d (addr a.out)
          (Value.trunc .d (e.cpu.mem.readSize .d
            (addr (a.config + selectedVersionOffset m a.config (u64At m a.epoch) k)))) ∧
        dataBytes e false (observe s ((loopTrace m a e k).map Prod.snd)) = loopReads m a e k ∧
        dataBytes e true (observe s ((loopTrace m a e k).map Prod.snd)) =
          filtAddr e ⟨true, addr a.out, 4⟩ ∧
        calls e (observe s ((loopTrace m a e k).map Prod.snd)) = [] ∧
        (∀ p ∈ observe s ((loopTrace m a e k).map Prod.snd), p.1.regs.get .rsp = e.cpu.regs.get .rsp)
  | 0, _, s, hlive, hrip, hdf, hmem, hrax, hrsi, hrcx, hrdx, hrsp, hsaved => by
    have hsz := forkBytes_size a.fork
    have hload_s : bytesLoaded (forkBytes a.fork) e.base s.mem := hmem ▸ hload
    -- +0x08: test rcx, rcx
    have hf8 : e.fetch s = some i8 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ s 8 i8 hload_s hrip rfl (by rw [hsz]; decide)
    obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i8 s := ⟨_, rfl⟩
    have hst1 := step_i8 s hlive
    rw [← hs1_eq] at hst1
    obtain ⟨hs1_live, hs1_mem0, hs1_rip0, hs1_df0, hs1_zf0, hs1_regs⟩ := hst1
    have hs1_rip : s1.rip = e.base + 11#64 := by
      rw [hs1_rip0, hrip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_mem0, hmem]
    have hs1_df : s1.flags.df = false := by rw [hs1_df0, hdf]
    have hs1_zf : s1.flags.zf = true := by rw [hs1_zf0, hrcx]; rfl
    have hs1_rcx : s1.regs.get .rcx = 0#64 := by rw [hs1_regs, hrcx]
    have hs1_rsi : s1.regs.get .rsi = addr a.config := by rw [hs1_regs, hrsi]
    have hs1_rdx : s1.regs.get .rdx = addr a.out := by rw [hs1_regs, hrdx]
    have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs, hrsp]
    have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs1_regs, hsaved g hg]

    -- +0x0b: jz +0x10 (-> +0x1d)
    have hcan29 : canonical (s1.rip + 2#64 + 0x10#64) = true := by
      have h29 : s1.rip + 2#64 + 0x10#64 = e.base + BitVec.ofNat 64 29 := by
        rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      rw [h29]; exact bytesLoaded_canonical_at hload 29 (by rw [hsz]; decide)
    have hf11 : e.fetch s1 = some i11 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ s1 11 i11 (hs1_mem ▸ hload) hs1_rip rfl (by rw [hsz]; decide)
    obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i11 s1 := ⟨_, rfl⟩
    have hst2 := step_i11_taken s1 hs1_live hs1_zf hcan29
    rw [← hs2_eq] at hst2
    obtain ⟨hs2_live, hs2_mem0, hs2_rip0, hs2_df0, hs2_regs⟩ := hst2
    have hs2_rip : s2.rip = e.base + 29#64 := by
      rw [hs2_rip0, hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_mem0, hs1_mem]
    have hs2_df : s2.flags.df = false := by rw [hs2_df0, hs1_df]
    have hs2_rcx : s2.regs.get .rcx = BitVec.ofNat 64 0 := by rw [hs2_regs, hs1_rcx]
    have hs2_rsi : s2.regs.get .rsi = addr a.config := by rw [hs2_regs, hs1_rsi]
    have hs2_rdx : s2.regs.get .rdx = addr a.out := by rw [hs2_regs, hs1_rdx]
    have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs, hs1_rsp]
    have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs2_regs, hs1_cs g hg]

    obtain ⟨f, hrun_ep, hcls_ep, hf_live, hf_df, hf_rax, hf_rsp, hf_cs, hf_rip, hf_mem,
        hobs_r, hobs_w, hobs_c, hobs_sp⟩ :=
      eval_epilogue e m a s2 0 (by decide) (hs2_mem ▸ hload) hfetch hs2_live hs2_rip hs2_df
        hs2_rsi hs2_rcx hs2_rdx hs2_rsp hs2_cs hs2_mem hm hent hapart_out hts hbound hretApart hretCan
    have hrun : Run e.fetch s (loopTrace m a e 0) f := by
      unfold loopTrace
      rw [show (e.base + 8#64) = s.rip from hrip.symm, show (e.base + 11#64) = s1.rip from hs1_rip.symm]
      exact .step hlive hf8 (hs1_eq ▸ .step hs1_live hf11 (hs2_eq ▸ hrun_ep))
    have hcls : closes 0 (loopTrace m a e 0) = true := by
      unfold loopTrace
      simp only [List.cons_append, List.nil_append, closes, isReturn, isCall, i8, i11, Bool.false_eq_true, ↓reduceIte]
      exact hcls_ep
    have hobs_eq : observe s ((loopTrace m a e 0).map Prod.snd) =
        [(s, i8), (s1, i11)] ++ observe s2 ((epilogueTrace e).map Prod.snd) := by
      unfold loopTrace
      rw [List.map_append, List.map_cons, List.map_cons, List.map_nil,
        List.cons_append, List.cons_append, List.nil_append,
        observe_cons, ← hs1_eq, observe_cons, ← hs2_eq]
      rfl
    have hacc8 : accessOf i8 s = [] := by simp [accessOf, dataAccesses, i8, operandAccess]
    have hacc11 : accessOf i11 s1 = [] := by simp [accessOf, dataAccesses, i11]
    have hr_pre : dataBytes e false [(s, i8), (s1, i11)] = [] := by
      rw [dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc8, dataBytes_single_nil _ _ _ _ hacc11]; rfl
    have hw_pre : dataBytes e true [(s, i8), (s1, i11)] = [] := by
      rw [dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc8, dataBytes_single_nil _ _ _ _ hacc11]; rfl
    have hc_pre : calls e [(s, i8), (s1, i11)] = [] :=
      calls_eq_nil_of_no_call e _ (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · rfl
        · rfl)
    refine ⟨f, hrun, hcls, hf_live, hf_df, hf_rax, hf_rsp, hf_cs, hf_rip, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [selectedVersionOffset] using hf_mem
    · rw [hobs_eq, dataBytes_append, hr_pre, List.nil_append, hobs_r]; rfl
    · rw [hobs_eq, dataBytes_append, hw_pre, List.nil_append, hobs_w]
    · rw [hobs_eq, calls_append, hc_pre, hobs_c]; rfl
    · rw [hobs_eq]
      intro p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hrsp
        · exact hs1_rsp
      · exact hobs_sp p hp

  | k + 1, hk, s, hlive, hrip, hdf, hmem, hrax, hrsi, hrcx, hrdx, hrsp, hsaved => by
    have hsz := forkBytes_size a.fork
    have hload_s : bytesLoaded (forkBytes a.fork) e.base s.mem := hmem ▸ hload
    have hfit_c : Fits a.config configSize := hent.2.2.2.1
    have hcmp_fit : Fits (a.config + 16 * (k + 1)) 8 := by
      unfold Fits at hfit_c ⊢; unfold configSize at hfit_c; omega

    -- +0x08: test rcx, rcx
    have hf8 : e.fetch s = some i8 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ s 8 i8 hload_s hrip rfl (by rw [hsz]; decide)
    obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i8 s := ⟨_, rfl⟩
    have hst1 := step_i8 s hlive
    rw [← hs1_eq] at hst1
    obtain ⟨hs1_live, hs1_mem0, hs1_rip0, hs1_df0, hs1_zf0, hs1_regs⟩ := hst1
    have hs1_rip : s1.rip = e.base + 11#64 := by
      rw [hs1_rip0, hrip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_mem0, hmem]
    have hs1_df : s1.flags.df = false := by rw [hs1_df0, hdf]
    have hs1_zf : s1.flags.zf = false := by
      rw [hs1_zf0, hrcx]
      apply Bool.eq_false_iff.mpr
      intro hbeq
      rw [beq_iff_eq] at hbeq
      have ht := congrArg BitVec.toNat hbeq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * (k + 1) < 2 ^ 64)] at ht
      change 16 * (k + 1) = 0 at ht
      omega
    have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by rw [hs1_regs, hrax]
    have hs1_rsi : s1.regs.get .rsi = addr a.config := by rw [hs1_regs, hrsi]
    have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 (16 * (k + 1)) := by rw [hs1_regs, hrcx]
    have hs1_rdx : s1.regs.get .rdx = addr a.out := by rw [hs1_regs, hrdx]
    have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs, hrsp]
    have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs1_regs, hsaved g hg]

    -- +0x0b: jz +0x10 (fallthrough to +0x0d)
    have hf11 : e.fetch s1 = some i11 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ s1 11 i11 (hs1_mem ▸ hload) hs1_rip rfl (by rw [hsz]; decide)
    obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i11 s1 := ⟨_, rfl⟩
    have hst2 := step_i11_fall s1 hs1_live hs1_zf
    rw [← hs2_eq] at hst2
    obtain ⟨hs2_live, hs2_mem0, hs2_rip0, hs2_df0, hs2_regs⟩ := hst2
    have hs2_rip : s2.rip = e.base + 13#64 := by
      rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_mem0, hs1_mem]
    have hs2_df : s2.flags.df = false := by rw [hs2_df0, hs1_df]
    have hs2_rax : s2.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by rw [hs2_regs, hs1_rax]
    have hs2_rsi : s2.regs.get .rsi = addr a.config := by rw [hs2_regs, hs1_rsi]
    have hs2_rcx : s2.regs.get .rcx = BitVec.ofNat 64 (16 * (k + 1)) := by rw [hs2_regs, hs1_rcx]
    have hs2_rdx : s2.regs.get .rdx = addr a.out := by rw [hs2_regs, hs1_rdx]
    have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs, hs1_rsp]
    have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs2_regs, hs1_cs g hg]
    have hs2_cmp_addr : s2.regs.get .rsi + s2.regs.get .rcx = addr (a.config + 16 * (k + 1)) := by
      rw [hs2_rsi, hs2_rcx]; exact addr_add_nat a.config (16 * (k + 1)) (by unfold Fits at hcmp_fit; omega)

    -- +0x0d: cmp (%rsi, %rcx), %rax
    have hf13 : e.fetch s2 = some i13 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ s2 13 i13 (hs2_mem ▸ hload) hs2_rip rfl (by rw [hsz]; decide)
    obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i13 s2 := ⟨_, rfl⟩
    have hst3 := step_i13 s2 hs2_live
    rw [← hs3_eq] at hst3
    obtain ⟨hs3_live, hs3_mem0, hs3_rip0, hs3_df0, hs3_cf0, hs3_regs⟩ := hst3
    have hs3_rip : s3.rip = e.base + 17#64 := by
      rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_mem0, hs2_mem]
    have hs3_df : s3.flags.df = false := by rw [hs3_df0, hs2_df]
    have hs3_cf : s3.flags.cf = decide (u64At m a.epoch < u64At m (a.config + 16 * (k + 1))) := by
      rw [hs3_cf0, hs2_rax, hs2_mem, hs2_cmp_addr]
      rw [readSize_q_u64At e.cpu.mem m (a.config + 16 * (k + 1)) hm hcmp_fit]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt m a.epoch)]
    have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by rw [hs3_regs, hs2_rax]
    have hs3_rsi : s3.regs.get .rsi = addr a.config := by rw [hs3_regs, hs2_rsi]
    have hs3_rcx : s3.regs.get .rcx = BitVec.ofNat 64 (16 * (k + 1)) := by rw [hs3_regs, hs2_rcx]
    have hs3_rdx : s3.regs.get .rdx = addr a.out := by rw [hs3_regs, hs2_rdx]
    have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs, hs2_rsp]
    have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs3_regs, hs2_cs g hg]

    have hf17 : e.fetch s3 = some i17 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ s3 17 i17 (hs3_mem ▸ hload) hs3_rip rfl (by rw [hsz]; decide)
    have hs1_sc : Scale.s1.toVal = 1#64 := rfl
    have hacc8 : accessOf i8 s = [] := by simp [accessOf, dataAccesses, i8, operandAccess]
    have hacc11 : accessOf i11 s1 = [] := by simp [accessOf, dataAccesses, i11]
    have hacc13 : accessOf i13 s2 = [⟨false, addr (a.config + 16 * (k + 1)), 8⟩] := by
      simp [accessOf, dataAccesses, i13, operandAccess, Ea.addr, Ea.offset, hs1_sc,
        BitVec.mul_one, hs2_cmp_addr, Size.bytes]
    have hacc17 : accessOf i17 s3 = [] := by simp [accessOf, dataAccesses, i17]

    by_cases hle : u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch
    · -- Match: jae +0x06 (-> +0x19)
      have hcf_f : s3.flags.cf = false := by rw [hs3_cf]; exact decide_eq_false (by omega)
      have hcan25 : canonical (s3.rip + 2#64 + 0x06#64) = true := by
        have h25 : s3.rip + 2#64 + 0x06#64 = e.base + BitVec.ofNat 64 25 := by
          rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        rw [h25]; exact bytesLoaded_canonical_at hload 25 (by rw [hsz]; decide)
      obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i17 s3 := ⟨_, rfl⟩
      have hst4 := step_i17_taken s3 hs3_live hcf_f hcan25
      rw [← hs4_eq] at hst4
      obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_df0, hs4_regs⟩ := hst4
      have hs4_rip : s4.rip = e.base + 25#64 := by
        rw [hs4_rip0, hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem0, hs3_mem]
      have hs4_df : s4.flags.df = false := by rw [hs4_df0, hs3_df]
      have hs4_rsi : s4.regs.get .rsi = addr a.config := by rw [hs4_regs, hs3_rsi]
      have hs4_rcx : s4.regs.get .rcx = BitVec.ofNat 64 (16 * (k + 1)) := by rw [hs4_regs, hs3_rcx]
      have hs4_rdx : s4.regs.get .rdx = addr a.out := by rw [hs4_regs, hs3_rdx]
      have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs, hs3_rsp]
      have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs4_regs, hs3_cs g hg]

      -- +0x19: sub $8, %rcx
      have hf25 : e.fetch s4 = some i25 := by
        rw [hfetch]; exact fetchAt_of_loaded _ _ _ s4 25 i25 (hs4_mem ▸ hload) hs4_rip rfl (by rw [hsz]; decide)
      obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i25 s4 := ⟨_, rfl⟩
      have hst5 := step_i25 s4 hs4_live
      rw [← hs5_eq] at hst5
      obtain ⟨hs5_live, hs5_mem0, hs5_rip0, hs5_df0, hs5_rcx0, hs5_regs⟩ := hst5
      have hs5_rip : s5.rip = e.base + 29#64 := by
        rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_mem0, hs4_mem]
      have hs5_df : s5.flags.df = false := by rw [hs5_df0, hs4_df]
      have hs5_rcx : s5.regs.get .rcx = BitVec.ofNat 64 (16 * (k + 1) - 8) := by
        rw [hs5_rcx0, hs4_rcx]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 * (k + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 16 * (k + 1) - 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64)]
        omega
      have hs5_rsi : s5.regs.get .rsi = addr a.config := by rw [hs5_regs .rsi (by decide), hs4_rsi]
      have hs5_rdx : s5.regs.get .rdx = addr a.out := by rw [hs5_regs .rdx (by decide), hs4_rdx]
      have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs .rsp (by decide), hs4_rsp]
      have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs5_regs g (by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
        exact hs4_cs g hg

      obtain ⟨f, hrun_ep, hcls_ep, hf_live, hf_df, hf_rax, hf_rsp, hf_cs, hf_rip, hf_mem,
          hobs_r, hobs_w, hobs_c, hobs_sp⟩ :=
        eval_epilogue e m a s5 (16 * (k + 1) - 8) (by omega) (hs5_mem ▸ hload) hfetch
          hs5_live hs5_rip hs5_df hs5_rsi hs5_rcx hs5_rdx hs5_rsp hs5_cs hs5_mem hm hent
          hapart_out hts hbound hretApart hretCan
      have hrun : Run e.fetch s (loopTrace m a e (k + 1)) f := by
        unfold loopTrace; rw [ite_eq_left hle]
        rw [show e.base + 8#64 = s.rip from hrip.symm, show e.base + 11#64 = s1.rip from hs1_rip.symm,
          show e.base + 13#64 = s2.rip from hs2_rip.symm, show e.base + 17#64 = s3.rip from hs3_rip.symm,
          show e.base + 25#64 = s4.rip from hs4_rip.symm]
        exact .step hlive hf8 (hs1_eq ▸ .step hs1_live hf11 (hs2_eq ▸ .step hs2_live hf13
          (hs3_eq ▸ .step hs3_live hf17 (hs4_eq ▸ .step hs4_live hf25 (hs5_eq ▸ hrun_ep)))))
      have hcls : closes 0 (loopTrace m a e (k + 1)) = true := by
        unfold loopTrace; rw [ite_eq_left hle]
        simp only [List.cons_append, List.nil_append, closes, isReturn, isCall,
          i8, i11, i13, i17, i25, Bool.false_eq_true, ↓reduceIte]
        exact hcls_ep
      have hobs_eq : observe s ((loopTrace m a e (k + 1)).map Prod.snd) =
          [(s, i8), (s1, i11), (s2, i13), (s3, i17), (s4, i25)] ++
            observe s5 ((epilogueTrace e).map Prod.snd) := by
        unfold loopTrace; rw [ite_eq_left hle]
        rw [List.map_append, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
          List.map_nil, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
          List.cons_append, List.nil_append,
          observe_cons, ← hs1_eq, observe_cons, ← hs2_eq, observe_cons, ← hs3_eq,
          observe_cons, ← hs4_eq, observe_cons, ← hs5_eq]
        rfl
      have hacc25 : accessOf i25 s4 = [] := by simp [accessOf, dataAccesses, i25, operandAccess]
      have hr_pre : dataBytes e false [(s, i8), (s1, i11), (s2, i13), (s3, i17), (s4, i25)] =
          filtAddr e ⟨false, addr (a.config + 16 * (k + 1)), 8⟩ := by
        rw [dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc8,
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc11,
          dataBytes_cons_single, dataBytes_single_eq _ _ _ _ _ hacc13 rfl,
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc17,
          dataBytes_single_nil _ _ _ _ hacc25]
        simp
      have hw_pre : dataBytes e true [(s, i8), (s1, i11), (s2, i13), (s3, i17), (s4, i25)] = [] := by
        rw [dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc8,
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc11,
          dataBytes_cons_single, dataBytes_single_ne _ _ _ _ _ hacc13 (by simp),
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc17,
          dataBytes_single_nil _ _ _ _ hacc25]
        rfl
      have hc_pre : calls e [(s, i8), (s1, i11), (s2, i13), (s3, i17), (s4, i25)] = [] :=
        calls_eq_nil_of_no_call e _ (fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl)
      refine ⟨f, hrun, hcls, hf_live, hf_df, hf_rax, hf_rsp, hf_cs, hf_rip, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [selectedVersionOffset, hle] using hf_mem
      · rw [hobs_eq, dataBytes_append, hr_pre, hobs_r]; unfold loopReads; rw [ite_eq_left hle]
      · rw [hobs_eq, dataBytes_append, hw_pre, List.nil_append, hobs_w]
      · rw [hobs_eq, calls_append, hc_pre, hobs_c]; rfl
      · rw [hobs_eq]
        intro p hp; rw [List.mem_append] at hp
        rcases hp with hp | hp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · exact hs1_rsp
          · exact hs2_rsp
          · exact hs3_rsp
          · exact hs4_rsp
        · exact hobs_sp p hp

    · -- Miss: fallthrough to +0x13, sub $16, jmp +0x08
      have hcf_t : s3.flags.cf = true := by rw [hs3_cf]; exact decide_eq_true (by omega)
      obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i17 s3 := ⟨_, rfl⟩
      have hst4 := step_i17_fall s3 hs3_live hcf_t
      rw [← hs4_eq] at hst4
      obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_df0, hs4_regs⟩ := hst4
      have hs4_rip : s4.rip = e.base + 19#64 := by
        rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem0, hs3_mem]
      have hs4_df : s4.flags.df = false := by rw [hs4_df0, hs3_df]
      have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by rw [hs4_regs, hs3_rax]
      have hs4_rsi : s4.regs.get .rsi = addr a.config := by rw [hs4_regs, hs3_rsi]
      have hs4_rcx : s4.regs.get .rcx = BitVec.ofNat 64 (16 * (k + 1)) := by rw [hs4_regs, hs3_rcx]
      have hs4_rdx : s4.regs.get .rdx = addr a.out := by rw [hs4_regs, hs3_rdx]
      have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs, hs3_rsp]
      have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs4_regs, hs3_cs g hg]

      -- +0x13: sub $16, %rcx
      have hf19 : e.fetch s4 = some i19 := by
        rw [hfetch]; exact fetchAt_of_loaded _ _ _ s4 19 i19 (hs4_mem ▸ hload) hs4_rip rfl (by rw [hsz]; decide)
      obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i19 s4 := ⟨_, rfl⟩
      have hst5 := step_i19 s4 hs4_live
      rw [← hs5_eq] at hst5
      obtain ⟨hs5_live, hs5_mem0, hs5_rip0, hs5_df0, hs5_rcx0, hs5_regs⟩ := hst5
      have hs5_rip : s5.rip = e.base + 23#64 := by
        rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_mem0, hs4_mem]
      have hs5_df : s5.flags.df = false := by rw [hs5_df0, hs4_df]
      have hs5_rcx : s5.regs.get .rcx = BitVec.ofNat 64 (16 * k) := by
        rw [hs5_rcx0, hs4_rcx]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 * (k + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 16 * k < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]
        omega
      have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by
        rw [hs5_regs .rax (by decide), hs4_rax]
      have hs5_rsi : s5.regs.get .rsi = addr a.config := by rw [hs5_regs .rsi (by decide), hs4_rsi]
      have hs5_rdx : s5.regs.get .rdx = addr a.out := by rw [hs5_regs .rdx (by decide), hs4_rdx]
      have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs .rsp (by decide), hs4_rsp]
      have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs5_regs g (by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
        exact hs4_cs g hg

      -- +0x17: jmp -0x11 (-> +0x08)
      have hcan8 : canonical (s5.rip + 2#64 + 0xffffffffffffffef#64) = true := by
        have h8 : s5.rip + 2#64 + 0xffffffffffffffef#64 = e.base + 8#64 := by
          rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        rw [h8]; exact bytesLoaded_canonical_at hload 8 (by rw [hsz]; decide)
      have hf23 : e.fetch s5 = some i23 := by
        rw [hfetch]; exact fetchAt_of_loaded _ _ _ s5 23 i23 (hs5_mem ▸ hload) hs5_rip rfl (by rw [hsz]; decide)
      obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i23 s5 := ⟨_, rfl⟩
      have hst6 := step_i23 s5 hs5_live hcan8
      rw [← hs6_eq] at hst6
      obtain ⟨hs6_live, hs6_mem0, hs6_rip0, hs6_df0, hs6_regs⟩ := hst6
      have hs6_rip : s6.rip = e.base + 8#64 := by
        rw [hs6_rip0, hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_mem0, hs5_mem]
      have hs6_df : s6.flags.df = false := by rw [hs6_df0, hs5_df]
      have hs6_rax : s6.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by rw [hs6_regs, hs5_rax]
      have hs6_rsi : s6.regs.get .rsi = addr a.config := by rw [hs6_regs, hs5_rsi]
      have hs6_rcx : s6.regs.get .rcx = BitVec.ofNat 64 (16 * k) := by rw [hs6_regs, hs5_rcx]
      have hs6_rdx : s6.regs.get .rdx = addr a.out := by rw [hs6_regs, hs5_rdx]
      have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs, hs5_rsp]
      have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs6_regs, hs5_cs g hg]

      obtain ⟨f, hrun_rec, hcls_rec, hf_live, hf_df, hf_rax, hf_rsp, hf_cs, hf_rip, hf_mem,
          hobs_r, hobs_w, hobs_c, hobs_sp⟩ :=
        eval_loop e m a hload hfetch hm hent hapart_out hts hbound hretApart hretCan k (by omega) s6
          hs6_live hs6_rip hs6_df hs6_mem hs6_rax hs6_rsi hs6_rcx hs6_rdx hs6_rsp hs6_cs
      have hlt_eq : loopTrace m a e (k + 1) =
          [(e.base + 8#64, i8), (e.base + 11#64, i11), (e.base + 13#64, i13),
           (e.base + 17#64, i17), (e.base + 19#64, i19), (e.base + 23#64, i23)] ++
          loopTrace m a e k := by
        change (if u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch then _ else _) = _
        rw [ite_eq_right hle]
      have hrun : Run e.fetch s (loopTrace m a e (k + 1)) f := by
        rw [hlt_eq]
        rw [show e.base + 8#64 = s.rip from hrip.symm, show e.base + 11#64 = s1.rip from hs1_rip.symm,
          show e.base + 13#64 = s2.rip from hs2_rip.symm, show e.base + 17#64 = s3.rip from hs3_rip.symm,
          show e.base + 19#64 = s4.rip from hs4_rip.symm, show e.base + 23#64 = s5.rip from hs5_rip.symm]
        exact .step hlive hf8 (hs1_eq ▸ .step hs1_live hf11 (hs2_eq ▸ .step hs2_live hf13
          (hs3_eq ▸ .step hs3_live hf17 (hs4_eq ▸ .step hs4_live hf19
            (hs5_eq ▸ .step hs5_live hf23 (hs6_eq ▸ hrun_rec))))))
      have hcls : closes 0 (loopTrace m a e (k + 1)) = true := by
        rw [hlt_eq]
        simp only [List.cons_append, List.nil_append, closes, isReturn, isCall,
          i8, i11, i13, i17, i19, i23, Bool.false_eq_true, ↓reduceIte]
        exact hcls_rec
      have hobs_eq : observe s ((loopTrace m a e (k + 1)).map Prod.snd) =
          [(s, i8), (s1, i11), (s2, i13), (s3, i17), (s4, i19), (s5, i23)] ++
            observe s6 ((loopTrace m a e k).map Prod.snd) := by
        rw [hlt_eq]
        rw [List.map_append, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
          List.map_cons, List.map_nil, List.cons_append, List.cons_append, List.cons_append,
          List.cons_append, List.cons_append, List.cons_append, List.nil_append,
          observe_cons, ← hs1_eq, observe_cons, ← hs2_eq, observe_cons, ← hs3_eq,
          observe_cons, ← hs4_eq, observe_cons, ← hs5_eq, observe_cons, ← hs6_eq]
        rfl
      have hacc19 : accessOf i19 s4 = [] := by simp [accessOf, dataAccesses, i19, operandAccess]
      have hacc23 : accessOf i23 s5 = [] := by simp [accessOf, dataAccesses, i23]
      have hr_pre : dataBytes e false [(s, i8), (s1, i11), (s2, i13), (s3, i17), (s4, i19), (s5, i23)] =
          filtAddr e ⟨false, addr (a.config + 16 * (k + 1)), 8⟩ := by
        rw [dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc8,
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc11,
          dataBytes_cons_single, dataBytes_single_eq _ _ _ _ _ hacc13 rfl,
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc17,
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc19,
          dataBytes_single_nil _ _ _ _ hacc23]
        simp
      have hw_pre : dataBytes e true [(s, i8), (s1, i11), (s2, i13), (s3, i17), (s4, i19), (s5, i23)] = [] := by
        rw [dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc8,
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc11,
          dataBytes_cons_single, dataBytes_single_ne _ _ _ _ _ hacc13 (by simp),
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc17,
          dataBytes_cons_single, dataBytes_single_nil _ _ _ _ hacc19,
          dataBytes_single_nil _ _ _ _ hacc23]
        rfl
      have hc_pre : calls e [(s, i8), (s1, i11), (s2, i13), (s3, i17), (s4, i19), (s5, i23)] = [] :=
        calls_eq_nil_of_no_call e _ (fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl)
      refine ⟨f, hrun, hcls, hf_live, hf_df, hf_rax, hf_rsp, hf_cs, hf_rip, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [selectedVersionOffset, hle] using hf_mem
      · rw [hobs_eq, dataBytes_append, hr_pre, hobs_r]
        have hl_eq : loopReads m a e (k + 1) =
            filtAddr e ⟨false, addr (a.config + 16 * (k + 1)), 8⟩ ++ loopReads m a e k := by
          change (if u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch then _ else _) = _
          rw [ite_eq_right hle]
        rw [hl_eq]
      · rw [hobs_eq, dataBytes_append, hw_pre, List.nil_append, hobs_w]
      · rw [hobs_eq, calls_append, hc_pre, hobs_c]; rfl
      · rw [hobs_eq]
        intro p hp; rw [List.mem_append] at hp
        rcases hp with hp | hp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · exact hs1_rsp
          · exact hs2_rsp
          · exact hs3_rsp
          · exact hs4_rsp
          · exact hs5_rsp
        · exact hobs_sp p hp

/-! ### Top-Level Entry Simulation & Contract Theorems -/

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hvm : VariantMatch e a.preset a.fork)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f,
      Run e.fetch e.cpu (runTrace m a e) f ∧
      closes 0 (runTrace m a e) = true ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      Returned e f ∧
      HoldsVersion f.mem.read a.out (ref m a) ∧
      (∀ p, ¬spec.writable m a p → f.mem.read p = m p) ∧
      dataBytes e false (observe e.cpu ((runTrace m a e).map Prod.snd)) =
        filtAddr e ⟨false, addr a.epoch, 8⟩ ++ loopReads m a e a.fork.number ∧
      dataBytes e true (observe e.cpu ((runTrace m a e).map Prod.snd)) =
        filtAddr e ⟨true, addr a.out, 4⟩ ∧
      calls e (observe e.cpu ((runTrace m a e).map Prod.snd)) = [] ∧
      stackUse e (observe e.cpu ((runTrace m a e).map Prod.snd)) = 8 := by
  obtain ⟨v, hv, _, hfk, him⟩ := hvm
  have hvarBytes := variantBytes_eq_forkBytes hv a.fork hfk
  have hidx := variant_imageIdx_eq hv hfk
  have hts : e.textSize = 37 := by rw [him.1, hvarBytes, forkBytes_size]
  have hload : bytesLoaded (forkBytes a.fork) e.base e.cpu.mem := by
    have hl := hadm.loaded; rw [him.2.2.2.1, hvarBytes] at hl; exact hl
  have hfetch : e.fetch = fetchAt (forkBytes a.fork) (instrAt a.fork.number) e.base := by
    rw [him.2.2.1, hvarBytes, hidx]
  have hsz := forkBytes_size a.fork
  have hlive := hadm.live
  have hrip0 : e.cpu.rip = e.base := by simpa [him.2.1] using hadm.pc
  have hrdi : e.cpu.regs.get .rdi = addr a.epoch := by
    simpa [argsList, ComputeForkVersion.argsList, sysvArgRegs] using hadm.argValues 0 (by simp [argsList, ComputeForkVersion.argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.config := by
    simpa [argsList, ComputeForkVersion.argsList, sysvArgRegs] using hadm.argValues 1 (by simp [argsList, ComputeForkVersion.argsList])
  have hrdx : e.cpu.regs.get .rdx = addr a.out := by
    simpa [argsList, ComputeForkVersion.argsList, sysvArgRegs] using hadm.argValues 2 (by simp [argsList, ComputeForkVersion.argsList])
  have hmem0 := hadm.memory
  have hretcan := hadm.returnCanonical
  have hdf := hadm.direction
  have hfit_e : Fits a.epoch 8 := hent.2.1
  have hfit_c : Fits a.config configSize := hent.2.2.2.1
  have hfit_o : Fits a.out 4 := hent.2.2.2.2.2.1
  have hsb : e.bound = 8 := by rw [hbound]; rfl
  have hapart_out : ∀ q, Within a.out 4 q → ¬((q - e.base).toNat < e.textSize) :=
    fun q hq => hadm.dataApart q hq
  have hretApart : ∀ j < 8, ¬Within a.out 4 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    have hst : Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold Contract.stack Contract.stackLow
      rw [hsb]
      change ((e.cpu.regs.get .rsp + BitVec.ofNat 64 j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
      rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp),
        BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
      exact hj
    exact (hadm.stackApart _ hst).2.2 hw

  -- +0x00: mov (%rdi), %rax
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ e.cpu 0 i0 hload (by simpa using hrip0) rfl (by rw [hsz]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hst1 := step_i0 e.cpu hlive
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df0, hs1_rax0, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 3#64 := by rw [hs1_rip0, hrip0]
  have hs1_df : s1.flags.df = false := by rw [hs1_df0, hdf]
  have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs1_rax0, hrdi]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m a.epoch hmem0 hfit_e
  have hs1_rsi : s1.regs.get .rsi = addr a.config := by rw [hs1_regs .rsi (by decide), hrsi]
  have hs1_rdx : s1.regs.get .rdx = addr a.out := by rw [hs1_regs .rdx (by decide), hrdx]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := hs1_regs .rsp (by decide)
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs1_regs g (by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]

  -- +0x03: mov $(16 * fk.number), %ecx
  have hfk_le : a.fork.number ≤ 7 := by cases a.fork <;> decide
  have hlen3 : (i3 a.fork.number).len = 5 := rfl
  have hf3 : e.fetch s1 = some (i3 a.fork.number) := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ s1 3 (i3 a.fork.number) (hs1_mem ▸ hload) hs1_rip rfl (by rw [hsz, hlen3]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step (i3 a.fork.number) s1 := ⟨_, rfl⟩
  have hst2 := step_i3 a.fork.number hfk_le s1 hs1_live
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem0, hs2_rip0, hs2_df0, hs2_rcx, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 8#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_df : s2.flags.df = false := by rw [hs2_df0, hs1_df]
  have hs2_rax : s2.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs2_regs .rax (by decide), hs1_rax]
  have hs2_rsi : s2.regs.get .rsi = addr a.config := by rw [hs2_regs .rsi (by decide), hs1_rsi]
  have hs2_rdx : s2.regs.get .rdx = addr a.out := by rw [hs2_regs .rdx (by decide), hs1_rdx]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs2_regs g (by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    exact hs1_cs g hg

  obtain ⟨f, hrun_lp, hcls_lp, hf_live, hf_df, hf_rax, hf_rsp, hf_cs, hf_rip, hf_mem,
      hobs_r, hobs_w, hobs_c, hobs_sp⟩ :=
    eval_loop e m a hload hfetch hmem0 hent hapart_out hts hsb hretApart hretcan
      a.fork.number hfk_le s2 hs2_live hs2_rip hs2_df hs2_mem hs2_rax hs2_rsi hs2_rcx hs2_rdx hs2_rsp hs2_cs

  have hrun : Run e.fetch e.cpu (runTrace m a e) f := by
    unfold runTrace
    rw [show e.base + 3#64 = s1.rip from hs1_rip.symm, show e.base = e.cpu.rip from hrip0.symm]
    exact .step hlive hf0 (hs1_eq ▸ .step hs1_live hf3 (hs2_eq ▸ hrun_lp))
  have hcls : closes 0 (runTrace m a e) = true := by
    unfold runTrace
    simp only [List.cons_append, List.nil_append, closes, isReturn, isCall, i0, i3, Bool.false_eq_true, ↓reduceIte]
    exact hcls_lp
  have hobs_eq : observe e.cpu ((runTrace m a e).map Prod.snd) =
      [(e.cpu, i0), (s1, i3 a.fork.number)] ++
        observe s2 ((loopTrace m a e a.fork.number).map Prod.snd) := by
    unfold runTrace
    rw [List.map_append, List.map_cons, List.map_cons, List.map_nil,
      List.cons_append, List.cons_append, List.nil_append,
      observe_cons, ← hs1_eq, observe_cons, ← hs2_eq]
    rfl
  have hacc0 : accessOf i0 e.cpu = [⟨false, addr a.epoch, 8⟩] := by
    simp [accessOf, dataAccesses, i0, operandAccess, Ea.addr, Ea.offset, hrdi, Size.bytes]
  have hacc3 : accessOf (i3 a.fork.number) s1 = [] := by
    simp [accessOf, dataAccesses, i3, operandAccess]
  have hr_pre : dataBytes e false [(e.cpu, i0), (s1, i3 a.fork.number)] =
      filtAddr e ⟨false, addr a.epoch, 8⟩ := by
    rw [dataBytes_cons_single, dataBytes_single_eq _ _ _ _ _ hacc0 rfl,
      dataBytes_single_nil _ _ _ _ hacc3]
    simp
  have hw_pre : dataBytes e true [(e.cpu, i0), (s1, i3 a.fork.number)] = [] := by
    rw [dataBytes_cons_single, dataBytes_single_ne _ _ _ _ _ hacc0 (by simp),
      dataBytes_single_nil _ _ _ _ hacc3]
    rfl
  have hc_pre : calls e [(e.cpu, i0), (s1, i3 a.fork.number)] = [] :=
    calls_eq_nil_of_no_call e _ (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · rfl
      · rfl)

  have hoff_le : selectedVersionOffset m a.config (u64At m a.epoch) a.fork.number ≤ 16 * 7 :=
    Nat.le_trans (selectedVersionOffset_le _ _ _ _) (Nat.mul_le_mul_left 16 hfk_le)
  have hsrc_fit : Fits (a.config + selectedVersionOffset m a.config (u64At m a.epoch) a.fork.number) 4 := by
    unfold Fits at hfit_c ⊢; unfold configSize at hfit_c; omega
  have hhold : HoldsVersion f.mem.read a.out (ref m a) := by
    rw [ref_eq_versionAt, hf_mem]
    exact readSize_d_writeSize_d_holdsVersion e.cpu.mem m hmem0 _ a.out hsrc_fit hfit_o
  have hunch : ∀ p, ¬spec.writable m a p → f.mem.read p = m p := fun p hnw => by
    rw [hf_mem, writeSize_d_unchanged e.cpu.mem a.out _ hfit_o p hnw, hmem0]

  refine ⟨f, hrun, hcls, by rw [hf_rax]; rfl, ⟨hf_rip, hf_rsp, hf_cs, hf_df⟩, hhold, hunch, ?_, ?_, ?_, ?_⟩
  · rw [hobs_eq, dataBytes_append, hr_pre, hobs_r]
  · rw [hobs_eq, dataBytes_append, hw_pre, List.nil_append, hobs_w]
  · rw [hobs_eq, calls_append, hc_pre, hobs_c]; rfl
  · rw [hobs_eq]
    apply stackUse_eq_of_const e _ 8 _ (by simp)
    intro p hp
    rw [List.mem_append] at hp
    have hsp : p.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      rcases hp with hp | hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> first | rfl | exact hs1_rsp
      · exact hobs_sp p hp
    have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
    simp only [hsp, BitVec.add_comm, BitVec.add_sub_cancel]; decide

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨_, hadm, hbound⟩, hvm⟩
  obtain ⟨f, hrun, hcls, hrax, hret, hhold, hunch, hr, hw, hc, hs⟩ :=
    eval_fn e m a hent hvm hadm hbound
  have hfit_e : Fits a.epoch 8 := hent.2.1
  have hfit_c : Fits a.config configSize := hent.2.2.2.1
  have hfit_o : Fits a.out 4 := hent.2.2.2.2.2.1
  have hfk_le : a.fork.number ≤ 7 := by cases a.fork <;> decide
  have hex : ∃ f run, machine.exec e f run := by
    refine ⟨f, Contract.project e f (runTrace m a e), runTrace m a e, hrun, hcls, rfl⟩
  refine ⟨hex, ?_⟩
  rintro f' run ⟨tr', hrun', hcls', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcls hrun' hcls'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hret⟩
  · refine ⟨?_, hhold⟩
    change (f.regs.get .rax).toNat = Status.OK
    exact hrax
  · intro p hp
    have hp' : p ∈ dataBytes e true (observe e.cpu ((runTrace m a e).map Prod.snd)) := by
      simpa [Contract.project] using hp
    rw [hw] at hp'
    unfold filtAddr at hp'
    simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at hp'
    rcases hp'.1 with ⟨j, hj, rfl⟩
    exact Or.inl (within_of_add hfit_o hj)
  · intro p hp
    have hp' : p ∈ dataBytes e false (observe e.cpu ((runTrace m a e).map Prod.snd)) := by
      simpa [Contract.project] using hp
    rw [hr, List.mem_append] at hp'
    rcases hp' with hp' | hp'
    · unfold filtAddr at hp'
      simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp'.1 with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inl (within_of_add hfit_e hj))
    · exact Or.inl (loopReads_readable m a e hfit_c a.fork.number hfk_le p hp')
  · intro p hnw _ _
    change f.mem.read p = m p
    exact hunch p hnw
  · intro _ p hs'; exact False.elim hs'
  · intro hnz; exfalso; apply hnz; exact hrax
  · intro c hcm
    have hcm' : c ∈ calls e (observe e.cpu ((runTrace m a e).map Prod.snd)) := by
      simpa [Contract.project] using hcm
    rw [hc] at hcm'; cases hcm'
  · change stackUse e (observe e.cpu ((runTrace m a e).map Prod.snd)) ≤ 8
    rw [hs]; exact Nat.le_refl _
  · change (runTrace m a e).length ≤ stepBound m a
    exact runTrace_length m a e
  · rfl

private theorem u64At_eq_of_readable {m₁ m₂ : Lantern.Reference.Memory}
    (hagree : ∀ p, Within off 8 p → m₁ p = m₂ p) (hfit : Fits off 8) :
    u64At m₁ off = u64At m₂ off := by
  have hle : ∀ (w a : Nat), a + w ≤ off + 8 → off ≤ a → readLE m₁ a w = readLE m₂ a w := by
    intro w
    induction w with
    | zero => intro _ _ _; rfl
    | succ w ih =>
      intro a hhi hlo
      unfold readLE byteAt
      have hp : m₁ (addr a) = m₂ (addr a) := by
        apply hagree
        dsimp only [Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
        omega
      rw [hp, ih (a + 1) (by omega) (by omega)]
  exact hle 8 off (by omega) (Nat.le_refl _)

private theorem filtAddr_eq_of_samePublic (e₁ e₂ : Contract.Env) (acc : DataAccess)
    (hstk : ∀ p, stack e₁ p ↔ stack e₂ p)
    (hcode : ∀ p, code e₁ p ↔ code e₂ p) :
    filtAddr e₁ acc = filtAddr e₂ acc := by
  unfold filtAddr
  refine congrArg (fun fn => (DataAccess.addresses acc).filter fn) (funext fun p => ?_)
  have hs : decide (stack e₁ p) = decide (stack e₂ p) := decide_eq_decide.mpr (hstk p)
  have hc : decide (code e₁ p) = decide (code e₂ p) := decide_eq_decide.mpr (hcode p)
  rw [hs, hc]

private theorem loopReads_succ (m : Lantern.Reference.Memory) (a : Args) (e : Contract.Env) (k : Nat) :
    loopReads m a e (k + 1) =
      if u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch then
        filtAddr e ⟨false, addr (a.config + 16 * (k + 1)), 8⟩ ++
          filtAddr e ⟨false, addr (a.config + (16 * (k + 1) - 8)), 4⟩
      else
        filtAddr e ⟨false, addr (a.config + 16 * (k + 1)), 8⟩ ++ loopReads m a e k := rfl

private theorem loopTrace_hit {m : Lantern.Reference.Memory} {a : Args} (e : Contract.Env) {k : Nat}
    (h : u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch) :
    loopTrace m a e (k + 1) =
      [(e.base + 8#64, i8), (e.base + 11#64, i11), (e.base + 13#64, i13),
       (e.base + 17#64, i17), (e.base + 25#64, i25)] ++ epilogueTrace e := by
  change (if u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch then _ else _) = _
  simp only [h, ↓reduceIte]

private theorem loopTrace_miss {m : Lantern.Reference.Memory} {a : Args} (e : Contract.Env) {k : Nat}
    (h : ¬(u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch)) :
    loopTrace m a e (k + 1) =
      [(e.base + 8#64, i8), (e.base + 11#64, i11), (e.base + 13#64, i13),
       (e.base + 17#64, i17), (e.base + 19#64, i19), (e.base + 23#64, i23)] ++ loopTrace m a e k := by
  change (if u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch then _ else _) = _
  simp only [h, ↓reduceIte]

private theorem loopReads_eq_of_eq (m₁ m₂ : Lantern.Reference.Memory) (a : Args) (e₁ e₂ : Contract.Env)
    (heq_ep : u64At m₁ a.epoch = u64At m₂ a.epoch)
    (heq_cfg : ∀ j, j ≤ 7 → u64At m₁ (a.config + 16 * j) = u64At m₂ (a.config + 16 * j))
    (hfilt_eq : ∀ acc : DataAccess, filtAddr e₁ acc = filtAddr e₂ acc) :
    ∀ k, k ≤ 7 → loopReads m₁ a e₁ k = loopReads m₂ a e₂ k
  | 0, _ => hfilt_eq _
  | k + 1, hk => by
    rw [loopReads_succ, loopReads_succ, heq_ep, heq_cfg (k + 1) hk]
    split
    · rw [hfilt_eq, hfilt_eq]
    · rw [hfilt_eq, loopReads_eq_of_eq m₁ m₂ a e₁ e₂ heq_ep heq_cfg hfilt_eq k (by omega)]

private theorem loopTrace_len_eq_of_eq (m₁ m₂ : Lantern.Reference.Memory) (a : Args) (e₁ e₂ : Contract.Env)
    (heq_ep : u64At m₁ a.epoch = u64At m₂ a.epoch)
    (heq_cfg : ∀ j, j ≤ 7 → u64At m₁ (a.config + 16 * j) = u64At m₂ (a.config + 16 * j)) :
    ∀ k, k ≤ 7 → (loopTrace m₁ a e₁ k).length = (loopTrace m₂ a e₂ k).length
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := loopTrace_len_eq_of_eq m₁ m₂ a e₁ e₂ heq_ep heq_cfg k (by omega)
    by_cases hhit : u64At m₁ (a.config + 16 * (k + 1)) ≤ u64At m₁ a.epoch
    · have hhit2 : u64At m₂ (a.config + 16 * (k + 1)) ≤ u64At m₂ a.epoch := by
        rw [← heq_ep, ← heq_cfg (k + 1) hk]; exact hhit
      rw [loopTrace_hit e₁ hhit, loopTrace_hit e₂ hhit2]; rfl
    · have hmiss2 : ¬(u64At m₂ (a.config + 16 * (k + 1)) ≤ u64At m₂ a.epoch) := by
        rw [← heq_ep, ← heq_cfg (k + 1) hk]; exact hhit
      rw [loopTrace_miss e₁ hhit, loopTrace_miss e₂ hmiss2, List.length_append, List.length_append, ih]
      simp only [List.length_cons, List.length_nil]

private theorem publicTrace_aux (e₁ e₂ : Contract.Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Args) (f₁ f₂ : Cpu) (r₁ r₂ : Contract.Run)
    (hent₁ : spec.entry m₁ a) (hent₂ : spec.entry m₂ a)
    (hadm₁ : machine.admissible e₁ m₁ a) (hadm₂ : machine.admissible e₂ m₂ a)
    (hpub : SamePublic e₁ e₂)
    (hmemeq : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (hex₁ : Exec e₁ f₁ r₁) (hex₂ : Exec e₂ f₂ r₂) :
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps := by
  rcases hadm₁ with ⟨⟨_, hadm₁, hbound₁⟩, hvm₁⟩
  rcases hadm₂ with ⟨⟨_, hadm₂, hbound₂⟩, hvm₂⟩
  rcases hex₁ with ⟨tr₁, hr₁, hc₁, rfl⟩
  rcases hex₂ with ⟨tr₂, hr₂, hc₂, rfl⟩
  obtain ⟨g₁, hrg₁, hcg₁, _, _, _, _, hobs_r₁, hobs_w₁, hobs_c₁, _⟩ :=
    eval_fn e₁ m₁ a hent₁ hvm₁ hadm₁ hbound₁
  obtain ⟨g₂, hrg₂, hcg₂, _, _, _, _, hobs_r₂, hobs_w₂, hobs_c₂, _⟩ :=
    eval_fn e₂ m₂ a hent₂ hvm₂ hadm₂ hbound₂
  obtain ⟨rfl, rfl⟩ := closes_unique hr₁ hc₁ hrg₁ hcg₁
  obtain ⟨rfl, rfl⟩ := closes_unique hr₂ hc₂ hrg₂ hcg₂

  have heq_ep : u64At m₁ a.epoch = u64At m₂ a.epoch :=
    u64At_eq_of_readable (fun p hp => hmemeq p (Or.inl hp) False.elim) hent₁.2.1
  have heq_cfg : ∀ j, j ≤ 7 → u64At m₁ (a.config + 16 * j) = u64At m₂ (a.config + 16 * j) := by
    intro j hj
    have hfit_c : Fits a.config configSize := hent₁.2.2.2.1
    have hj7 : 16 * j + 8 ≤ 1928 := by omega
    have hfit_j : Fits (a.config + 16 * j) 8 := by
      unfold Fits at hfit_c ⊢; unfold configSize at hfit_c; omega
    exact u64At_eq_of_readable (fun p hp => by
      apply hmemeq p
      · right
        unfold Within at hp ⊢
        unfold configSize
        omega
      · exact False.elim) hfit_j

  have hstk_eq : ∀ p, stack e₁ p ↔ stack e₂ p := fun p => by
    unfold stack stackLow
    rw [hpub.2.2.2.2.2.1, hpub.2.2.2.1]
  have hcode_eq : ∀ p, code e₁ p ↔ code e₂ p := fun p => by
    unfold code
    rw [hpub.1, hpub.2.1]
  have hfilt_eq : ∀ acc : DataAccess, filtAddr e₁ acc = filtAddr e₂ acc := fun acc =>
    filtAddr_eq_of_samePublic e₁ e₂ acc hstk_eq hcode_eq

  have hloopReads_eq := loopReads_eq_of_eq m₁ m₂ a e₁ e₂ heq_ep heq_cfg hfilt_eq
  have hloopTrace_len_eq := loopTrace_len_eq_of_eq m₁ m₂ a e₁ e₂ heq_ep heq_cfg

  have hfk_le : a.fork.number ≤ 7 := by cases a.fork <;> decide
  dsimp only [Contract.project]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hobs_r₁, hobs_r₂, hfilt_eq, hloopReads_eq a.fork.number hfk_le]
  · rw [hobs_w₁, hobs_w₂, hfilt_eq]
  · rw [hobs_c₁, hobs_c₂]
  · unfold runTrace
    simp [hloopTrace_len_eq a.fork.number hfk_le]

theorem publicTrace : spec.PublicTrace machine := publicTrace_aux

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, .phase0, 0x20000, 0x30000, 0x40000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs :=
    ((((({} : Regs).set .rsp rsp).set .rdi (addr a.epoch)).set .rsi (addr a.config)).set .rdx (addr a.out))
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun p => (p - base).toNat < bytes0.size ∨
        (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.readable mem.read a p ∨ spec.writable mem.read a p
      writable := fun p => (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.writable mem.read a p
      executable := fun p => (p - base).toNat < bytes0.size }
  let e : Contract.Env :=
    { base := base
      textSize := bytes0.size
      fetch := fetchAt bytes0 (instrAt 0) base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hload : bytesLoaded bytes0 base mem := mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  have him : HasImage e ⟨none, .mainnet, some .phase0, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨e, mem.read, a,
    ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits configSize; decide,
     by decide, by unfold Fits; decide, by unfold Apart; dsimp [a]; omega,
     by unfold Apart configSize; dsimp [a]; omega⟩,
    ⟨⟨⟨none, .mainnet, some .phase0, 0⟩, by simp [variants], him⟩, ?_, rfl⟩,
    ⟨⟨none, .mainnet, some .phase0, 0⟩, by simp [variants], rfl, rfl, him⟩⟩
  refine
    { valid := trivial
      loaded := hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        simp only [argsList, ComputeForkVersion.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList, ComputeForkVersion.argsList] at hi; omega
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
        · change ¬(p - 0x1000#64).toNat < 37; bv_omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp [a, configSize] at h1 h2 <;> omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        change ¬(p - 0x1000#64).toNat < 37
        dsimp [a] at h1 h2; bv_omega
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.Proofs.X86_64.lantern_compute_fork_version

namespace Lantern.X86_64.lantern_compute_fork_version

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeForkVersion.Args :=
  Lantern.Proofs.X86_64.lantern_compute_fork_version.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ComputeForkVersion.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_compute_fork_version.stepBound

theorem equal :
    Lantern.Reference.ComputeForkVersion.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_compute_fork_version.equal

theorem publicTrace :
    Lantern.Reference.ComputeForkVersion.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_compute_fork_version.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ComputeForkVersion.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_compute_fork_version.nonVacuity

end Lantern.X86_64.lantern_compute_fork_version
