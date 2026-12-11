import LanternReference.IsValidDependentRoot
import LanternModels.X86_64.lantern_is_valid_dependent_rootImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_is_valid_dependent_root` (`fork` object, 60 bytes,
presets `mainnet` and `minimal`, forks `fulu` and `gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_is_valid_dependent_root

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_valid_dependent_root
open Lantern.Reference
open Lantern.Reference.IsValidDependentRoot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.IsValidDependentRoot.spec
abbrev argsList := Lantern.Reference.IsValidDependentRoot.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  9 * blocksCount m a + 9

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, _, _⟩ => bytes0
  | ⟨none, .minimal, _, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem variantBytes_eq {v : Variant} (hv : v ∈ variants) {p : Preset}
    (hp : v.preset = p) : variantBytes v = presetBytes p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> (subst hp; rfl)

private theorem presetBytes_size (p : Preset) :
    (presetBytes p).size = 60 := by
  cases p <;> decide

private abbrev i00 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.reg .rcx), 3⟩
private abbrev i03 : Instr := ⟨.jcc .e 0x31#64, 2⟩
private abbrev i05 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := 0x110#64 }), 7⟩
private abbrev i0c : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 0x108#64 }), 7⟩
private abbrev i13 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private abbrev i16 : Instr := ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩
private abbrev i19 : Instr := ⟨.jcc .e 0x18#64, 2⟩
private abbrev i1b : Instr := ⟨.bin .cmp .q (.reg .rsi) (.mem { base := some .r8, disp := 0x50#64 }), 4⟩
private abbrev i1f : Instr := ⟨.jcc .ne 0x6#64, 2⟩
private abbrev i21 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.mem { base := some .r8, disp := 0x40#64 }), 4⟩
private abbrev i25 : Instr := ⟨.jcc .b 0xf#64, 2⟩
private abbrev i27 (p : Preset) : Instr :=
  ⟨.bin .add .q (.reg .r8) (.imm (BitVec.ofNat 64 (blockNodeSize p))), 7⟩
private abbrev i2e : Instr := ⟨.un .dec .q (.reg .r9), 3⟩
private abbrev i31 : Instr := ⟨.jmp (.rel 0xffffffffffffffe3#64), 2⟩
private abbrev i33 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i35 : Instr := ⟨.ret, 1⟩
private abbrev i36 : Instr := ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩
private abbrev i3b : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) : Nat → Option Instr
  | 0x00 => some i00
  | 0x03 => some i03
  | 0x05 => some i05
  | 0x0c => some i0c
  | 0x13 => some i13
  | 0x16 => some i16
  | 0x19 => some i19
  | 0x1b => some i1b
  | 0x1f => some i1f
  | 0x21 => some i21
  | 0x25 => some i25
  | 0x27 => some (i27 p)
  | 0x2e => some i2e
  | 0x31 => some i31
  | 0x33 => some i33
  | 0x35 => some i35
  | 0x36 => some i36
  | 0x3b => some i3b
  | _    => none

def HasImage (e : Env) (v : Variant) : Prop :=
  let bs := variantBytes v
  e.textSize = bs.size ∧
  e.fetch = fetchAt bs (instrAt v.preset) e.base ∧
  e.loaded = bytesLoaded bs e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset }

private theorem run_cons {fetch : Cpu → Option Instr} {s s1 f : Cpu} {i : Instr} {pc : Val}
    {tr : List (Val × Instr)} (hlive : s.ms = none) (hfetch : fetch s = some i)
    (hpc : s.rip = pc) (hstep : s1 = X86.step i s) (hrest : Run fetch s1 tr f) :
    Run fetch s ((pc, i) :: tr) f := by
  subst hpc; subst hstep; exact .step hlive hfetch hrest

/-! ### Instruction Step Lemmas -/

private theorem step_cmp_rr (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .cmp .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get dst = s.regs.get src) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_cmp_reg_reg .q dst src (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, getReg_q, trunc_q]
  by_cases heq : s.regs.get dst = s.regs.get src
  · rw [heq, BitVec.sub_self]; simp
  · have hnz : s.regs.get dst - s.regs.get src ≠ 0#64 := by
      intro hsub; apply heq; bv_omega
    simp [hnz, heq]

private theorem step_cmp_rm (dst base : GPR) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let rhs := s.mem.readSize .q (s.regs.get base + disp)
    let s' := X86.step ⟨.bin .cmp .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get dst = rhs) ∧
    s'.flags.cf = decide ((s.regs.get dst).toNat < rhs.toNat) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s =
      let a := s.getReg .q dst
      let b := s.mem.readSize .q (s.regs.get base + disp)
      ((s.setFlags (Flags.sub .q a b s.flags)).setRip (s.rip + BitVec.ofNat 64 len)) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, getReg_q, trunc_q]
    by_cases h1 : s.regs.get dst = s.mem.readSize .q (s.regs.get base + disp)
    · rw [h1, BitVec.sub_self]; simp
    · have hnz : s.regs.get dst - s.mem.readSize .q (s.regs.get base + disp) ≠ 0#64 := by
        intro hsub; apply h1; bv_omega
      simp [hnz, h1]
  · simp only [Cpu.setRip, Cpu.setFlags, Flags.sub, Flags.subCF, getReg_q, uval_q]

private theorem step_mov_rm (dst base : GPR) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get base + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_mem .q dst { base := some base, disp := disp } (len := len) hlive rfl
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Ea.addr, Ea.offset, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_mov_d_one (dst : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .d (.reg dst) (.imm 1#64), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = 1#64 ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_imm .d dst 1#64 (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView, Value.trunc, Size.mask]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_add_rr (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst + s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_reg .q dst src (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.addResult, getReg_q, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_add_ri (dst : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst + v ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg dst) (.imm v), len⟩ s =
      let a := s.getReg .q dst
      let b := Value.trunc .q v
      ((s.setFlags (Flags.add .q a b s.flags)).setReg .q dst (Flags.addResult .q a b)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.addResult, getReg_q, Value.writeView, Cpu.setReg, Cpu.setRip_regs, Regs.get_set_same]
  · intro g hg; simp [Cpu.setReg, Cpu.setRip_regs, Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_test_self (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .test .q (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get r = 0#64) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_test_reg_reg .q r r (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Flags.logic, Flags.fromResult, Value.isZero, getReg_q, trunc_q]
  have hand : s.regs.get r &&& s.regs.get r = s.regs.get r := BitVec.and_self
  rw [hand]
  by_cases h0 : s.regs.get r = 0#64
  · rw [h0]; decide
  · simp [h0]

private theorem step_dec_q (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.un .dec .q (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r - 1#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_dec_reg .q r (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.subResult, getReg_q, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_xor_zero_d (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get r = 0#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_xor_reg_reg .d r r (len := len) hlive
  rw [h]
  have hxor : Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r) = 0#64 := by
    have hx : s.getReg .d r ^^^ s.getReg .d r = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_xor, Nat.xor_self]; rfl)
    rw [hx]; simp [Value.trunc]
  have hwv : ∀ old : Val, Value.writeView .d old 0#64 = 0#64 := fun old => by
    simp [Value.writeView, Value.trunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [hxor, hwv]; exact Regs.get_set_same _ _ _
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_jcc_taken (c : Cc) (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hev : c.eval s.flags = true) (hcan : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jcc c d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + d ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_jcc c d (len := len) hlive (fun _ => hcan)
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_jcc_fall (c : Cc) (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hev : c.eval s.flags = false) :
    let s' := X86.step ⟨.jcc c d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_jcc c d (len := len) hlive (fun h => by simp [hev] at h)
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_jmp_inst (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jmp (.rel d), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + d ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_jmp_rel d (len := len) hlive hcan
  rw [h]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_ret_inst (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i35 s
    s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have h := step_ret_taken (len := 1) hlive (by simpa [Cpu.readMem] using hcan)
  rw [h]
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  · simp [Cpu.setReg, Value.writeView]
  · intro g hg; simp [Cpu.setReg, Regs.get_set_ne _ _ _ _ hg.symm]

/-! ### Public Trace Helpers -/

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.X86_64.Contract.code e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, hts, _, hbound, _, hrsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.X86_64.Contract.stack, stackLow,
    Lantern.Proofs.X86_64.Contract.code, hbase, hts, hbound, hrsp]

private def rawAddrs (a : Nat) : List Lantern.Reference.Address :=
  (DataAccess.mk false (addr a) 8).addresses

private def loopRawReads (m : Lantern.Reference.Memory) (a : Args) (idx rem : Nat) :
    List Lantern.Reference.Address :=
  match rem with
  | 0 => []
  | k + 1 =>
    rawAddrs (blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT) ++
    if nodeParent a.preset m a idx = a.node then
      rawAddrs (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT) ++
      if a.dependent_slot < nodeSlot a.preset m a idx then []
      else loopRawReads m a (idx + 1) k
    else loopRawReads m a (idx + 1) k

private def expectedRawReads (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  if a.node = a.head then []
  else
    rawAddrs (a.store + STORE_BLOCKS_COUNT) ++
    rawAddrs (a.store + STORE_BLOCKS_OFFSET) ++
    loopRawReads m a 0 (blocksCount m a)

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) (idx rem : Nat) : Nat :=
  match rem with
  | 0 => 4
  | k + 1 =>
    if nodeParent a.preset m a idx = a.node then
      if a.dependent_slot < nodeSlot a.preset m a idx then 8
      else 9 + loopSteps m a (idx + 1) k
    else 7 + loopSteps m a (idx + 1) k

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if a.node = a.head then 4 else 5 + loopSteps m a 0 (blocksCount m a)

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem idx, loopSteps m a idx rem ≤ 9 * rem + 4
  | 0, _ => by simp [loopSteps]
  | k + 1, idx => by
    have ih := loopSteps_le m a k (idx + 1)
    unfold loopSteps
    split
    · split <;> omega
    · omega

private theorem expectedSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    expectedSteps m a ≤ stepBound m a := by
  unfold expectedSteps stepBound
  split
  · omega
  · have h := loopSteps_le m a (blocksCount m a) 0; omega

private theorem dataBytes_cons (e : Env) (b : Bool) (x : Cpu × Instr) (xs : List (Cpu × Instr)) :
    dataBytes e b (x :: xs) = dataBytes e b [x] ++ dataBytes e b xs :=
  dataBytes_append e b [x] xs

private theorem dataBytes_single_read (e : Env) (s : Cpu) (i : Instr) (a : Nat)
    (hacc : dataAccesses i s = some [DataAccess.mk false (addr a) 8]) :
    dataBytes e false [(s, i)] = (rawAddrs a).filter (pubFilter e) := by
  simp [dataBytes, accessList, accessOf, hacc, rawAddrs]; rfl

private theorem dataBytes_nil_of_none (e : Env) (s : Cpu) (i : Instr)
    (hacc : dataAccesses i s = some []) :
    dataBytes e false [(s, i)] = [] := by
  simp [dataBytes, accessList, accessOf, hacc]

private theorem dataBytes_write_nil_of_none (e : Env) (s : Cpu) (i : Instr)
    (hacc : dataAccesses i s = some []) :
    dataBytes e true [(s, i)] = [] := by
  simp [dataBytes, accessList, accessOf, hacc]

private theorem dataBytes_write_nil_of_read (e : Env) (s : Cpu) (i : Instr) (p : Val)
    (hacc : dataAccesses i s = some [DataAccess.mk false p 8]) :
    dataBytes e true [(s, i)] = [] := by
  simp [dataBytes, accessList, accessOf, hacc]

private theorem mem_calleeSaved_ne_rsp {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rsp := by
  intro h; subst h; simp [sysvCalleeSaved] at hg

private theorem mem_calleeSaved_ne_rax {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rax := by
  intro h; subst h; simp [sysvCalleeSaved] at hg

private theorem mem_calleeSaved_ne_r8 {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .r8 := by
  intro h; subst h; simp [sysvCalleeSaved] at hg

private theorem mem_calleeSaved_ne_r9 {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .r9 := by
  intro h; subst h; simp [sysvCalleeSaved] at hg

/-! ### Exit Blocks (`0x33` False Exit and `0x36` True Exit) -/

private theorem eval_ret_false (e : Env) (a : Args) (s : Cpu)
    (hload : bytesLoaded (presetBytes a.preset) e.base s.mem)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hlive : s.ms = none) (hrip : s.rip = e.base + 0x33#64)
    (hdf : s.flags.df = false) (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hsaved : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hmem : s.mem = e.cpu.mem)
    (hbound : e.bound = 8)
    (hretcan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true) :
    ∃ f tr,
      Run e.fetch s tr f ∧ closes 0 tr = true ∧ tr.length = 2 ∧
      (∀ p ∈ tr, isCall p.2 = false) ∧
      dataBytes e false (observe s (tr.map Prod.snd)) = [] ∧
      dataBytes e true (observe s (tr.map Prod.snd)) = [] ∧
      (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      f.mem = e.cpu.mem ∧ (f.regs.get .rax).toNat = 0 ∧ Returned e f := by
  have hf33 : e.fetch s = some i33 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ e.base s 0x33 i33 hload hrip rfl
      (by rw [presetBytes_size]; cases a.preset <;> decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i33 s := ⟨_, rfl⟩
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rax, hs1_keep⟩ :=
    step_xor_zero_d .rax 2 s hlive
  rw [← hs1_eq] at hs1_live hs1_mem hs1_rip0 hs1_df hs1_rax hs1_keep
  have hs1_rip : s1.rip = e.base + 0x35#64 := by
    rw [hs1_rip0, hrip, BitVec.add_assoc]; rfl
  have hload1 : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload
  have hf35 : e.fetch s1 = some i35 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ e.base s1 0x35 i35 hload1 hs1_rip rfl
      (by rw [presetBytes_size]; cases a.preset <;> decide)
  obtain ⟨f, hf_eq⟩ : ∃ f, f = X86.step i35 s1 := ⟨_, rfl⟩
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs1_keep .rsp (by decide), hrsp]
  have hs1_retcan : canonical (s1.mem.readSize .q (s1.regs.get .rsp)) = true := by
    rw [hs1_mem, hmem, hs1_rsp]; exact hretcan
  obtain ⟨hf_mem, hf_rip, hf_rsp, hf_df, hf_keep⟩ := step_ret_inst s1 hs1_live hs1_retcan
  rw [← hf_eq] at hf_mem hf_rip hf_rsp hf_df hf_keep
  let tr : List (Val × Instr) := [(s.rip, i33), (s1.rip, i35)]
  have hrun : Run e.fetch s tr f :=
    run_cons hlive hf33 rfl hs1_eq <| run_cons hs1_live hf35 rfl hf_eq <| .nil f
  have hcl : closes 0 tr = true := by simp [tr, closes, isReturn, isCall]
  have hobs : observe s (tr.map Prod.snd) = [(s, i33), (s1, i35)] := by
    simp [tr, observe, hs1_eq]
  have hret_filt := ret_accesses_filtered e s1 i35 rfl (by omega) (by omega) hs1_rsp
  refine ⟨f, tr, hrun, hcl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · rw [hobs, dataBytes_cons, dataBytes_nil_of_none e s i33 rfl, List.nil_append]
    exact hret_filt.1
  · rw [hobs, dataBytes_cons, dataBytes_write_nil_of_none e s i33 rfl, List.nil_append]
    exact hret_filt.2
  · intro x hx
    rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hrsp
    · exact hs1_rsp
  · rw [hf_mem, hs1_mem, hmem]
  · rw [hf_keep .rax (by decide), hs1_rax]; rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf_rip, hs1_mem, hmem, hs1_rsp]
    · rw [hf_rsp, hs1_rsp]; rfl
    · intro g hg
      rw [hf_keep g (mem_calleeSaved_ne_rsp hg), hs1_keep g (mem_calleeSaved_ne_rax hg)]
      exact hsaved g hg
    · rw [hf_df, hs1_df, hdf]

private theorem eval_ret_true (e : Env) (a : Args) (s : Cpu)
    (hload : bytesLoaded (presetBytes a.preset) e.base s.mem)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hlive : s.ms = none) (hrip : s.rip = e.base + 0x36#64)
    (hdf : s.flags.df = false) (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hsaved : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hmem : s.mem = e.cpu.mem)
    (hbound : e.bound = 8)
    (hretcan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true) :
    ∃ f tr,
      Run e.fetch s tr f ∧ closes 0 tr = true ∧ tr.length = 2 ∧
      (∀ p ∈ tr, isCall p.2 = false) ∧
      dataBytes e false (observe s (tr.map Prod.snd)) = [] ∧
      dataBytes e true (observe s (tr.map Prod.snd)) = [] ∧
      (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      f.mem = e.cpu.mem ∧ (f.regs.get .rax).toNat = 1 ∧ Returned e f := by
  have hf36 : e.fetch s = some i36 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ e.base s 0x36 i36 hload hrip rfl
      (by rw [presetBytes_size]; cases a.preset <;> decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i36 s := ⟨_, rfl⟩
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rax, hs1_keep⟩ :=
    step_mov_d_one .rax 5 s hlive
  rw [← hs1_eq] at hs1_live hs1_mem hs1_rip0 hs1_df hs1_rax hs1_keep
  have hs1_rip : s1.rip = e.base + 0x3b#64 := by
    rw [hs1_rip0, hrip, BitVec.add_assoc]; rfl
  have hload1 : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload
  have hf3b : e.fetch s1 = some i3b := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ e.base s1 0x3b i3b hload1 hs1_rip rfl
      (by rw [presetBytes_size]; cases a.preset <;> decide)
  obtain ⟨f, hf_eq⟩ : ∃ f, f = X86.step i3b s1 := ⟨_, rfl⟩
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs1_keep .rsp (by decide), hrsp]
  have hs1_retcan : canonical (s1.mem.readSize .q (s1.regs.get .rsp)) = true := by
    rw [hs1_mem, hmem, hs1_rsp]; exact hretcan
  obtain ⟨hf_mem, hf_rip, hf_rsp, hf_df, hf_keep⟩ := step_ret_inst s1 hs1_live hs1_retcan
  rw [← hf_eq] at hf_mem hf_rip hf_rsp hf_df hf_keep
  let tr : List (Val × Instr) := [(s.rip, i36), (s1.rip, i3b)]
  have hrun : Run e.fetch s tr f :=
    run_cons hlive hf36 rfl hs1_eq <| run_cons hs1_live hf3b rfl hf_eq <| .nil f
  have hcl : closes 0 tr = true := by simp [tr, closes, isReturn, isCall]
  have hobs : observe s (tr.map Prod.snd) = [(s, i36), (s1, i3b)] := by
    simp [tr, observe, hs1_eq]
  have hret_filt := ret_accesses_filtered e s1 i3b rfl (by omega) (by omega) hs1_rsp
  refine ⟨f, tr, hrun, hcl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · rw [hobs, dataBytes_cons, dataBytes_nil_of_none e s i36 rfl, List.nil_append]
    exact hret_filt.1
  · rw [hobs, dataBytes_cons, dataBytes_write_nil_of_none e s i36 rfl, List.nil_append]
    exact hret_filt.2
  · intro x hx
    rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hrsp
    · exact hs1_rsp
  · rw [hf_mem, hs1_mem, hmem]
  · rw [hf_keep .rax (by decide), hs1_rax]; rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf_rip, hs1_mem, hmem, hs1_rsp]
    · rw [hf_rsp, hs1_rsp]; rfl
    · intro g hg
      rw [hf_keep g (mem_calleeSaved_ne_rsp hg), hs1_keep g (mem_calleeSaved_ne_rax hg)]
      exact hsaved g hg
    · rw [hf_df, hs1_df, hdf]

/-! ### Loop Proof (`0x16`) -/

private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hload : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hmem_read : ∀ p, e.cpu.mem.read p = m p)
    (hfit_base : Fits (blocksBase m a) (blocksCount m a * blockNodeSize a.preset))
    (hnode_lt : a.node < 2 ^ 64) (hdep_lt : a.dependent_slot < 2 ^ 64)
    (hbound : e.bound = 8)
    (hretcan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true) :
    ∀ (rem idx : Nat) (s : Cpu),
      idx + rem = blocksCount m a →
      s.ms = none →
      s.rip = e.base + 0x16#64 →
      s.flags.df = false →
      s.mem = e.cpu.mem →
      s.regs.get .rsi = addr a.node →
      s.regs.get .rdx = addr a.dependent_slot →
      s.regs.get .r8 = addr (blockNodeAddr a.preset m a idx) →
      s.regs.get .r9 = BitVec.ofNat 64 rem →
      s.regs.get .rsp = e.cpu.regs.get .rsp →
      (∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) →
      ∃ f tr,
        Run e.fetch s tr f ∧
        closes 0 tr = true ∧
        tr.length = loopSteps m a idx rem ∧
        (∀ p ∈ tr, isCall p.2 = false) ∧
        dataBytes e false (observe s (tr.map Prod.snd)) =
          (loopRawReads m a idx rem).filter (pubFilter e) ∧
        dataBytes e true (observe s (tr.map Prod.snd)) = [] ∧
        (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
        f.mem = e.cpu.mem ∧
        (f.regs.get .rax).toNat = (if hasChildAfter m a idx rem then 1 else 0) ∧
        Returned e f
  | 0, idx, s, _, hlive, hrip, hdf, hmem, _, _, _, hr9, hrsp, hsaved => by
    have hload_s : bytesLoaded (presetBytes a.preset) e.base s.mem := by rw [hmem]; exact hload
    have hf16 : e.fetch s = some i16 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ e.base s 0x16 i16 hload_s hrip rfl
        (by rw [presetBytes_size]; cases a.preset <;> decide)
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i16 s := ⟨_, rfl⟩
    obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_zf, hs1_keep⟩ :=
      step_test_self .r9 3 s hlive
    rw [← hs1_eq] at hs1_live hs1_mem hs1_rip0 hs1_df hs1_zf hs1_keep
    have hzf1 : s1.flags.zf = true := by rw [hs1_zf, hr9]; decide
    have hs1_rip : s1.rip = e.base + 0x19#64 := by rw [hs1_rip0, hrip, BitVec.add_assoc]; rfl
    have hload1 : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload_s
    have hf19 : e.fetch s1 = some i19 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ e.base s1 0x19 i19 hload1 hs1_rip rfl
        (by rw [presetBytes_size]; cases a.preset <;> decide)
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i19 s1 := ⟨_, rfl⟩
    have hcan33 : canonical (s1.rip + 2#64 + 0x18#64) = true := by
      rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc, show (0x19#64 : Val) + (2#64 + 0x18#64) = 0x33#64 from rfl]
      exact bytesLoaded_canonical_at hload 0x33 (by rw [presetBytes_size]; cases a.preset <;> decide)
    obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_keep⟩ :=
      step_jcc_taken .e 0x18#64 2 s1 hs1_live (by simp [Cc.eval, hzf1]) hcan33
    rw [← hs2_eq] at hs2_live hs2_mem hs2_rip0 hs2_df hs2_keep
    have hs2_rip : s2.rip = e.base + 0x33#64 := by
      rw [hs2_rip0, hs1_rip, BitVec.add_assoc, BitVec.add_assoc, show (0x19#64 : Val) + (2#64 + 0x18#64) = 0x33#64 from rfl]
    have hs2_df : s2.flags.df = false := by rw [hs2_df, hs1_df, hdf]
    have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_keep, hs1_keep, hrsp]
    have hs2_saved : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs2_keep, hs1_keep]; exact hsaved g hg
    have hs2_mem0 : s2.mem = e.cpu.mem := by rw [hs2_mem, hs1_mem, hmem]
    obtain ⟨f, tr_ret, hrun_ret, hcl_ret, hlen_ret, hnc_ret, hdr_ret, hdw_ret, hrsp_ret,
      hmem_ret, hrax_ret, hret_ret⟩ :=
      eval_ret_false e a s2 (by rw [hs2_mem0]; exact hload) hfetch hs2_live hs2_rip hs2_df
        hs2_rsp hs2_saved hs2_mem0 hbound hretcan
    let pre : List (Val × Instr) := [(s.rip, i16), (s1.rip, i19)]
    have hrun_pre : Run e.fetch s pre s2 :=
      run_cons hlive hf16 rfl hs1_eq <| run_cons hs1_live hf19 rfl hs2_eq <| .nil s2
    have hobs_pre : observe s (pre.map Prod.snd) = [(s, i16), (s1, i19)] := by
      simp [pre, observe, hs1_eq]
    have hobs_split : observe s ((pre ++ tr_ret).map Prod.snd) =
        observe s (pre.map Prod.snd) ++ observe s2 (tr_ret.map Prod.snd) := by
      rw [List.map_append, observe_append, run_foldl_eq hrun_pre]
    refine ⟨f, pre ++ tr_ret, hrun_pre.append hrun_ret, ?_, ?_, ?_, ?_, ?_, ?_, hmem_ret, ?_, hret_ret⟩
    · simpa [pre, closes, isReturn, isCall] using hcl_ret
    · simp [pre, hlen_ret, loopSteps]
    · intro p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> rfl
      · exact hnc_ret p hp
    · rw [hobs_split, dataBytes_append, hobs_pre, dataBytes_cons,
        dataBytes_nil_of_none e s i16 rfl, dataBytes_nil_of_none e s1 i19 rfl, hdr_ret]
      simp [loopRawReads]
    · rw [hobs_split, dataBytes_append, hobs_pre, dataBytes_cons,
        dataBytes_write_nil_of_none e s i16 rfl, dataBytes_write_nil_of_none e s1 i19 rfl, hdw_ret]
      rfl
    · intro x hx
      rw [hobs_split, List.mem_append] at hx
      rcases hx with hx | hx
      · rw [hobs_pre] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hrsp
        · rw [hs1_keep, hrsp]
      · exact hrsp_ret x hx
    · rw [hrax_ret]; rfl
  | k + 1, idx, s, hsum, hlive, hrip, hdf, hmem, hrsi, hrdx, hr8, hr9, hrsp, hsaved => by
    have hpar_fit : Fits (blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT) 8 := by
      unfold Fits blockNodeAddr BLOCK_NODE_PARENT
      have hsz : 88 ≤ blockNodeSize a.preset := by cases a.preset <;> decide
      have h2 : blocksBase m a + blocksCount m a * blockNodeSize a.preset ≤ 2 ^ 64 := hfit_base
      have h3 : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : idx * blockNodeSize a.preset + 88 ≤ (idx + 1) * blockNodeSize a.preset := by
        rw [Nat.succ_mul]; omega
      omega
    have hsl_fit : Fits (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT) 8 := by
      unfold Fits blockNodeAddr BLOCK_NODE_SLOT
      have hsz : 72 ≤ blockNodeSize a.preset := by cases a.preset <;> decide
      have h2 : blocksBase m a + blocksCount m a * blockNodeSize a.preset ≤ 2 ^ 64 := hfit_base
      have h3 : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : idx * blockNodeSize a.preset + 72 ≤ (idx + 1) * blockNodeSize a.preset := by
        rw [Nat.succ_mul]; omega
      omega
    have hpar_add_lt : blockNodeAddr a.preset m a idx + 0x50 < 2 ^ 64 := by
      unfold Fits BLOCK_NODE_PARENT at hpar_fit; omega
    have hsl_add_lt : blockNodeAddr a.preset m a idx + 0x40 < 2 ^ 64 := by
      unfold Fits BLOCK_NODE_SLOT at hsl_fit; omega
    have hpar_val : s.mem.readSize .q (s.regs.get .r8 + 0x50#64) =
        addr (nodeParent a.preset m a idx) := by
      have ha : s.regs.get .r8 + 0x50#64 = addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT) := by
        rw [hr8]
        simpa [BLOCK_NODE_PARENT] using addr_add_nat (blockNodeAddr a.preset m a idx) 0x50 hpar_add_lt
      rw [ha]
      exact readSize_q_eq_ofNat_u64At s.mem m (blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT)
        (fun p => by rw [hmem]; exact hmem_read p) hpar_fit
    have hsl_val : s.mem.readSize .q (s.regs.get .r8 + 0x40#64) =
        addr (nodeSlot a.preset m a idx) := by
      have ha : s.regs.get .r8 + 0x40#64 = addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT) := by
        rw [hr8]
        simpa [BLOCK_NODE_SLOT] using addr_add_nat (blockNodeAddr a.preset m a idx) 0x40 hsl_add_lt
      rw [ha]
      exact readSize_q_eq_ofNat_u64At s.mem m (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT)
        (fun p => by rw [hmem]; exact hmem_read p) hsl_fit
    have hload_s : bytesLoaded (presetBytes a.preset) e.base s.mem := by rw [hmem]; exact hload
    -- 0x16: test %r9, %r9
    have hf16 : e.fetch s = some i16 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ e.base s 0x16 i16 hload_s hrip rfl
        (by rw [presetBytes_size]; cases a.preset <;> decide)
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i16 s := ⟨_, rfl⟩
    obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_zf, hs1_keep⟩ :=
      step_test_self .r9 3 s hlive
    rw [← hs1_eq] at hs1_live hs1_mem hs1_rip0 hs1_df hs1_zf hs1_keep
    have hcnt_lt := blocksCount_lt m a
    have hr9_nz : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
      intro h0
      have h0' := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0'
      change k + 1 = 0 at h0'
      omega
    have hzf1 : s1.flags.zf = false := by
      rw [hs1_zf, hr9]; simp [hr9_nz]
    have hs1_rip : s1.rip = e.base + 0x19#64 := by rw [hs1_rip0, hrip, BitVec.add_assoc]; rfl
    have hload1 : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload_s
    -- 0x19: je +0x18 (not taken)
    have hf19 : e.fetch s1 = some i19 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ e.base s1 0x19 i19 hload1 hs1_rip rfl
        (by rw [presetBytes_size]; cases a.preset <;> decide)
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i19 s1 := ⟨_, rfl⟩
    obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_keep⟩ :=
      step_jcc_fall .e 0x18#64 2 s1 hs1_live (by simp [Cc.eval, hzf1])
    rw [← hs2_eq] at hs2_live hs2_mem hs2_rip0 hs2_df hs2_keep
    have hs2_rip : s2.rip = e.base + 0x1b#64 := by rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; rfl
    have hload2 : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload1
    -- 0x1b: cmp 0x50(%r8), %rsi
    have hf1b : e.fetch s2 = some i1b := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ e.base s2 0x1b i1b hload2 hs2_rip rfl
        (by rw [presetBytes_size]; cases a.preset <;> decide)
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i1b s2 := ⟨_, rfl⟩
    obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_zf, hs3_cf, hs3_keep⟩ :=
      step_cmp_rm .rsi .r8 0x50#64 4 s2 hs2_live
    rw [← hs3_eq] at hs3_live hs3_mem hs3_rip0 hs3_df hs3_zf hs3_cf hs3_keep
    have hs2_r8 : s2.regs.get .r8 = addr (blockNodeAddr a.preset m a idx) := by
      rw [hs2_keep, hs1_keep, hr8]
    have hs2_rsi : s2.regs.get .rsi = addr a.node := by rw [hs2_keep, hs1_keep, hrsi]
    have hs2_mem_s : s2.mem = s.mem := by rw [hs2_mem, hs1_mem]
    have hzf3 : s3.flags.zf = decide (nodeParent a.preset m a idx = a.node) := by
      rw [hs3_zf, hs2_rsi, hs2_mem_s]
      have hr8' : s2.regs.get .r8 + 0x50#64 = s.regs.get .r8 + 0x50#64 := by
        rw [hs2_keep, hs1_keep]
      rw [hr8', hpar_val, decide_eq_decide]
      constructor
      · intro heq
        have h' := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (nodeParent_lt _ _ _ _), Nat.mod_eq_of_lt hnode_lt] at h'
        exact h'.symm
      · intro heq; rw [heq]
    have hs3_rip : s3.rip = e.base + 0x1f#64 := by rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; rfl
    have hload3 : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload2
    have hacc1b : dataAccesses i1b s2 =
        some [DataAccess.mk false (addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT)) 8] := by
      have ha : s2.regs.get .r8 + 0x50#64 = addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT) := by
        rw [hs2_r8]
        simpa [BLOCK_NODE_PARENT] using addr_add_nat (blockNodeAddr a.preset m a idx) 0x50 hpar_add_lt
      simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, ha]
    -- 0x1f: jne +0x6
    have hf1f : e.fetch s3 = some i1f := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ e.base s3 0x1f i1f hload3 hs3_rip rfl
        (by rw [presetBytes_size]; cases a.preset <;> decide)
    by_cases hpar_eq : nodeParent a.preset m a idx = a.node
    · -- Parent matches: jne falls through to 0x21
      have hzf3_t : s3.flags.zf = true := by rw [hzf3]; simp [hpar_eq]
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i1f s3 := ⟨_, rfl⟩
      obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_keep⟩ :=
        step_jcc_fall .ne 0x6#64 2 s3 hs3_live (by simp [Cc.eval, hzf3_t])
      rw [← hs4_eq] at hs4_live hs4_mem hs4_rip0 hs4_df hs4_keep
      have hs4_rip : s4.rip = e.base + 0x21#64 := by rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; rfl
      have hload4 : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload3
      -- 0x21: cmp 0x40(%r8), %rdx
      have hf21 : e.fetch s4 = some i21 := by
        rw [hfetch]
        exact fetchAt_of_loaded _ _ e.base s4 0x21 i21 hload4 hs4_rip rfl
          (by rw [presetBytes_size]; cases a.preset <;> decide)
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i21 s4 := ⟨_, rfl⟩
      obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df, hs5_zf, hs5_cf, hs5_keep⟩ :=
        step_cmp_rm .rdx .r8 0x40#64 4 s4 hs4_live
      rw [← hs5_eq] at hs5_live hs5_mem hs5_rip0 hs5_df hs5_zf hs5_cf hs5_keep
      have hs4_r8 : s4.regs.get .r8 = addr (blockNodeAddr a.preset m a idx) := by
        rw [hs4_keep, hs3_keep, hs2_r8]
      have hs4_rdx : s4.regs.get .rdx = addr a.dependent_slot := by
        rw [hs4_keep, hs3_keep, hs2_keep, hs1_keep, hrdx]
      have hs4_mem_s : s4.mem = s.mem := by rw [hs4_mem, hs3_mem, hs2_mem_s]
      have hcf5 : s5.flags.cf = decide (a.dependent_slot < nodeSlot a.preset m a idx) := by
        rw [hs5_cf, hs4_rdx, hs4_mem_s]
        have hr8' : s4.regs.get .r8 + 0x40#64 = s.regs.get .r8 + 0x40#64 := by
          rw [hs4_keep, hs3_keep, hs2_keep, hs1_keep]
        rw [hr8', hsl_val, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hdep_lt, Nat.mod_eq_of_lt (nodeSlot_lt _ _ _ _)]
      have hs5_rip : s5.rip = e.base + 0x25#64 := by rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; rfl
      have hload5 : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload4
      have hacc21 : dataAccesses i21 s4 =
          some [DataAccess.mk false (addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT)) 8] := by
        have ha : s4.regs.get .r8 + 0x40#64 = addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT) := by
          rw [hs4_r8]
          simpa [BLOCK_NODE_SLOT] using addr_add_nat (blockNodeAddr a.preset m a idx) 0x40 hsl_add_lt
        simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, ha]
      -- 0x25: jb +0xf
      have hf25 : e.fetch s5 = some i25 := by
        rw [hfetch]
        exact fetchAt_of_loaded _ _ e.base s5 0x25 i25 hload5 hs5_rip rfl
          (by rw [presetBytes_size]; cases a.preset <;> decide)
      by_cases hsl_lt : a.dependent_slot < nodeSlot a.preset m a idx
      · -- Slot > dependent_slot: jb taken to 0x36 (return 1)
        have hcf5_t : s5.flags.cf = true := by rw [hcf5]; simp [hsl_lt]
        obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i25 s5 := ⟨_, rfl⟩
        have hcan36 : canonical (s5.rip + 2#64 + 0xf#64) = true := by
          rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc, show (0x25#64 : Val) + (2#64 + 0xf#64) = 0x36#64 from rfl]
          exact bytesLoaded_canonical_at hload 0x36 (by rw [presetBytes_size]; cases a.preset <;> decide)
        obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df, hs6_keep⟩ :=
          step_jcc_taken .b 0xf#64 2 s5 hs5_live (by simp [Cc.eval, hcf5_t]) hcan36
        rw [← hs6_eq] at hs6_live hs6_mem hs6_rip0 hs6_df hs6_keep
        have hs6_rip : s6.rip = e.base + 0x36#64 := by
          rw [hs6_rip0, hs5_rip, BitVec.add_assoc, BitVec.add_assoc, show (0x25#64 : Val) + (2#64 + 0xf#64) = 0x36#64 from rfl]
        have hs6_df0 : s6.flags.df = false := by
          rw [hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
        have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs6_keep, hs5_keep, hs4_keep, hs3_keep, hs2_keep, hs1_keep, hrsp]
        have hs6_saved : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := fun g hg => by
          rw [hs6_keep, hs5_keep, hs4_keep, hs3_keep, hs2_keep, hs1_keep]; exact hsaved g hg
        have hs6_mem0 : s6.mem = e.cpu.mem := by rw [hs6_mem, hs5_mem, hs4_mem_s, hmem]
        obtain ⟨f, tr_ret, hrun_ret, hcl_ret, hlen_ret, hnc_ret, hdr_ret, hdw_ret, hrsp_ret,
          hmem_ret, hrax_ret, hret_ret⟩ :=
          eval_ret_true e a s6 (by rw [hs6_mem0]; exact hload) hfetch hs6_live hs6_rip hs6_df0
            hs6_rsp hs6_saved hs6_mem0 hbound hretcan
        let pre : List (Val × Instr) :=
          [(s.rip, i16), (s1.rip, i19), (s2.rip, i1b), (s3.rip, i1f), (s4.rip, i21), (s5.rip, i25)]
        have hrun_pre : Run e.fetch s pre s6 :=
          run_cons hlive hf16 rfl hs1_eq <|
          run_cons hs1_live hf19 rfl hs2_eq <|
          run_cons hs2_live hf1b rfl hs3_eq <|
          run_cons hs3_live hf1f rfl hs4_eq <|
          run_cons hs4_live hf21 rfl hs5_eq <|
          run_cons hs5_live hf25 rfl hs6_eq <| .nil s6
        have hobs_pre : observe s (pre.map Prod.snd) =
            [(s, i16), (s1, i19), (s2, i1b), (s3, i1f), (s4, i21), (s5, i25)] := by
          simp [pre, observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq]
        have hobs_split : observe s ((pre ++ tr_ret).map Prod.snd) =
            observe s (pre.map Prod.snd) ++ observe s6 (tr_ret.map Prod.snd) := by
          rw [List.map_append, observe_append, run_foldl_eq hrun_pre]
        refine ⟨f, pre ++ tr_ret, hrun_pre.append hrun_ret, ?_, ?_, ?_, ?_, ?_, ?_, hmem_ret, ?_, hret_ret⟩
        · simpa [pre, closes, isReturn, isCall] using hcl_ret
        · simp [pre, hlen_ret, loopSteps, hpar_eq, hsl_lt]
        · intro p hp
          rw [List.mem_append] at hp
          rcases hp with hp | hp
          · simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · exact hnc_ret p hp
        · rw [hobs_split, dataBytes_append, hobs_pre,
            dataBytes_cons, dataBytes_nil_of_none e s i16 rfl,
            dataBytes_cons, dataBytes_nil_of_none e s1 i19 rfl,
            dataBytes_cons, dataBytes_single_read e s2 i1b _ hacc1b,
            dataBytes_cons, dataBytes_nil_of_none e s3 i1f rfl,
            dataBytes_cons, dataBytes_single_read e s4 i21 _ hacc21,
            dataBytes_nil_of_none e s5 i25 rfl, hdr_ret]
          simp [loopRawReads, hpar_eq, hsl_lt]
        · rw [hobs_split, dataBytes_append, hobs_pre,
            dataBytes_cons, dataBytes_write_nil_of_none e s i16 rfl,
            dataBytes_cons, dataBytes_write_nil_of_none e s1 i19 rfl,
            dataBytes_cons, dataBytes_write_nil_of_read e s2 i1b _ hacc1b,
            dataBytes_cons, dataBytes_write_nil_of_none e s3 i1f rfl,
            dataBytes_cons, dataBytes_write_nil_of_read e s4 i21 _ hacc21,
            dataBytes_write_nil_of_none e s5 i25 rfl, hdw_ret]
          rfl
        · intro x hx
          rw [hobs_split, List.mem_append] at hx
          rcases hx with hx | hx
          · rw [hobs_pre] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hrsp
            · rw [hs1_keep, hrsp]
            · rw [hs2_keep, hs1_keep, hrsp]
            · rw [hs3_keep, hs2_keep, hs1_keep, hrsp]
            · rw [hs4_keep, hs3_keep, hs2_keep, hs1_keep, hrsp]
            · rw [hs5_keep, hs4_keep, hs3_keep, hs2_keep, hs1_keep, hrsp]
          · exact hrsp_ret x hx
        · rw [hrax_ret]; simp [hasChildAfter, hpar_eq, hsl_lt]
      · -- Slot <= dependent_slot: jb falls through to 0x27
        have hcf5_f : s5.flags.cf = false := by rw [hcf5]; simp [hsl_lt]
        obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i25 s5 := ⟨_, rfl⟩
        obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df, hs6_keep⟩ :=
          step_jcc_fall .b 0xf#64 2 s5 hs5_live (by simp [Cc.eval, hcf5_f])
        rw [← hs6_eq] at hs6_live hs6_mem hs6_rip0 hs6_df hs6_keep
        have hs6_rip : s6.rip = e.base + 0x27#64 := by rw [hs6_rip0, hs5_rip, BitVec.add_assoc]; rfl
        have hload6 : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hload5
        -- 0x27: add $stride, %r8
        have hf27 : e.fetch s6 = some (i27 a.preset) := by
          rw [hfetch]
          exact fetchAt_of_loaded _ _ e.base s6 0x27 (i27 a.preset) hload6 hs6_rip rfl
            (by rw [presetBytes_size]; cases a.preset <;> decide)
        obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = X86.step (i27 a.preset) s6 := ⟨_, rfl⟩
        obtain ⟨hs7_live, hs7_mem, hs7_rip0, hs7_df, hs7_r8, hs7_keep⟩ :=
          step_add_ri .r8 (BitVec.ofNat 64 (blockNodeSize a.preset)) 7 s6 hs6_live
        rw [← hs7_eq] at hs7_live hs7_mem hs7_rip0 hs7_df hs7_r8 hs7_keep
        have hs7_rip : s7.rip = e.base + 0x2e#64 := by rw [hs7_rip0, hs6_rip, BitVec.add_assoc]; rfl
        have hload7 : bytesLoaded (presetBytes a.preset) e.base s7.mem := by rw [hs7_mem]; exact hload6
        -- 0x2e: dec %r9
        have hf2e : e.fetch s7 = some i2e := by
          rw [hfetch]
          exact fetchAt_of_loaded _ _ e.base s7 0x2e i2e hload7 hs7_rip rfl
            (by rw [presetBytes_size]; cases a.preset <;> decide)
        obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = X86.step i2e s7 := ⟨_, rfl⟩
        obtain ⟨hs8_live, hs8_mem, hs8_rip0, hs8_df, hs8_r9, hs8_keep⟩ :=
          step_dec_q .r9 3 s7 hs7_live
        rw [← hs8_eq] at hs8_live hs8_mem hs8_rip0 hs8_df hs8_r9 hs8_keep
        have hs8_rip : s8.rip = e.base + 0x31#64 := by rw [hs8_rip0, hs7_rip, BitVec.add_assoc]; rfl
        have hload8 : bytesLoaded (presetBytes a.preset) e.base s8.mem := by rw [hs8_mem]; exact hload7
        -- 0x31: jmp 0x16
        have hf31 : e.fetch s8 = some i31 := by
          rw [hfetch]
          exact fetchAt_of_loaded _ _ e.base s8 0x31 i31 hload8 hs8_rip rfl
            (by rw [presetBytes_size]; cases a.preset <;> decide)
        obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = X86.step i31 s8 := ⟨_, rfl⟩
        have hcan16 : canonical (s8.rip + 2#64 + 0xffffffffffffffe3#64) = true := by
          rw [hs8_rip, BitVec.add_assoc, BitVec.add_assoc,
            show (0x31#64 : Val) + (2#64 + 0xffffffffffffffe3#64) = 0x16#64 from rfl]
          exact bytesLoaded_canonical_at hload 0x16 (by rw [presetBytes_size]; cases a.preset <;> decide)
        obtain ⟨hs9_live, hs9_mem, hs9_rip0, hs9_df, hs9_keep⟩ :=
          step_jmp_inst 0xffffffffffffffe3#64 2 s8 hs8_live hcan16
        rw [← hs9_eq] at hs9_live hs9_mem hs9_rip0 hs9_df hs9_keep
        have hs9_rip : s9.rip = e.base + 0x16#64 := by
          rw [hs9_rip0, hs8_rip, BitVec.add_assoc, BitVec.add_assoc,
            show (0x31#64 : Val) + (2#64 + 0xffffffffffffffe3#64) = 0x16#64 from rfl]
        have hs9_df0 : s9.flags.df = false := by
          rw [hs9_df, hs8_df, hs7_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
        have hs9_mem0 : s9.mem = e.cpu.mem := by
          rw [hs9_mem, hs8_mem, hs7_mem, hs6_mem, hs5_mem, hs4_mem_s, hmem]
        have hs9_rsi : s9.regs.get .rsi = addr a.node := by
          rw [hs9_keep, hs8_keep .rsi (by decide), hs7_keep .rsi (by decide),
            hs6_keep, hs5_keep, hs4_keep, hs3_keep, hs2_rsi]
        have hs9_rdx : s9.regs.get .rdx = addr a.dependent_slot := by
          rw [hs9_keep, hs8_keep .rdx (by decide), hs7_keep .rdx (by decide),
            hs6_keep, hs5_keep, hs4_rdx]
        have hs9_r8 : s9.regs.get .r8 = addr (blockNodeAddr a.preset m a (idx + 1)) := by
          rw [hs9_keep, hs8_keep .r8 (by decide), hs7_r8, hs6_keep, hs5_keep, hs4_r8,
            show blockNodeAddr a.preset m a (idx + 1) =
              blockNodeAddr a.preset m a idx + blockNodeSize a.preset by
              unfold blockNodeAddr; rw [Nat.succ_mul]; omega]
          exact (BitVec.ofNat_add _ _).symm
        have hs9_r9 : s9.regs.get .r9 = BitVec.ofNat 64 k := by
          rw [hs9_keep, hs8_r9, hs7_keep .r9 (by decide), hs6_keep, hs5_keep, hs4_keep,
            hs3_keep, hs2_keep, hs1_keep, hr9]
          have hk_lt : k + 1 < 2 ^ 64 := by omega
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
            show 2 ^ 64 - 1 + (k + 1) = k + 2 ^ 64 by omega]
          simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
        have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs9_keep, hs8_keep .rsp (by decide), hs7_keep .rsp (by decide),
            hs6_keep, hs5_keep, hs4_keep, hs3_keep, hs2_keep, hs1_keep, hrsp]
        have hs9_saved : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := fun g hg => by
          rw [hs9_keep, hs8_keep g (mem_calleeSaved_ne_r9 hg), hs7_keep g (mem_calleeSaved_ne_r8 hg),
            hs6_keep, hs5_keep, hs4_keep, hs3_keep, hs2_keep, hs1_keep]
          exact hsaved g hg
        obtain ⟨f, tr_tail, hrun_tail, hcl_tail, hlen_tail, hnc_tail, hdr_tail, hdw_tail,
          hrsp_tail, hmem_tail, hrax_tail, hret_tail⟩ :=
          eval_loop e m a hload hfetch hmem_read hfit_base hnode_lt hdep_lt hbound hretcan
            k (idx + 1) s9 (by omega) hs9_live hs9_rip hs9_df0 hs9_mem0 hs9_rsi hs9_rdx
            hs9_r8 hs9_r9 hs9_rsp hs9_saved
        let pre : List (Val × Instr) :=
          [(s.rip, i16), (s1.rip, i19), (s2.rip, i1b), (s3.rip, i1f), (s4.rip, i21),
           (s5.rip, i25), (s6.rip, i27 a.preset), (s7.rip, i2e), (s8.rip, i31)]
        have hrun_pre : Run e.fetch s pre s9 :=
          run_cons hlive hf16 rfl hs1_eq <|
          run_cons hs1_live hf19 rfl hs2_eq <|
          run_cons hs2_live hf1b rfl hs3_eq <|
          run_cons hs3_live hf1f rfl hs4_eq <|
          run_cons hs4_live hf21 rfl hs5_eq <|
          run_cons hs5_live hf25 rfl hs6_eq <|
          run_cons hs6_live hf27 rfl hs7_eq <|
          run_cons hs7_live hf2e rfl hs8_eq <|
          run_cons hs8_live hf31 rfl hs9_eq <| .nil s9
        have hobs_pre : observe s (pre.map Prod.snd) =
            [(s, i16), (s1, i19), (s2, i1b), (s3, i1f), (s4, i21),
             (s5, i25), (s6, i27 a.preset), (s7, i2e), (s8, i31)] := by
          simp [pre, observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq, hs7_eq, hs8_eq]
        have hobs_split : observe s ((pre ++ tr_tail).map Prod.snd) =
            observe s (pre.map Prod.snd) ++ observe s9 (tr_tail.map Prod.snd) := by
          rw [List.map_append, observe_append, run_foldl_eq hrun_pre]
        refine ⟨f, pre ++ tr_tail, hrun_pre.append hrun_tail, ?_, ?_, ?_, ?_, ?_, ?_, hmem_tail, ?_, hret_tail⟩
        · simpa [pre, closes, isReturn, isCall] using hcl_tail
        · simp [pre, hlen_tail, loopSteps, hpar_eq, hsl_lt]; omega
        · intro p hp
          rw [List.mem_append] at hp
          rcases hp with hp | hp
          · simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · exact hnc_tail p hp
        · rw [hobs_split, dataBytes_append, hobs_pre,
            dataBytes_cons, dataBytes_nil_of_none e s i16 rfl,
            dataBytes_cons, dataBytes_nil_of_none e s1 i19 rfl,
            dataBytes_cons, dataBytes_single_read e s2 i1b _ hacc1b,
            dataBytes_cons, dataBytes_nil_of_none e s3 i1f rfl,
            dataBytes_cons, dataBytes_single_read e s4 i21 _ hacc21,
            dataBytes_cons, dataBytes_nil_of_none e s5 i25 rfl,
            dataBytes_cons, dataBytes_nil_of_none e s6 (i27 a.preset) rfl,
            dataBytes_cons, dataBytes_nil_of_none e s7 i2e rfl,
            dataBytes_nil_of_none e s8 i31 rfl, hdr_tail]
          simp [loopRawReads, hpar_eq, hsl_lt]
        · rw [hobs_split, dataBytes_append, hobs_pre,
            dataBytes_cons, dataBytes_write_nil_of_none e s i16 rfl,
            dataBytes_cons, dataBytes_write_nil_of_none e s1 i19 rfl,
            dataBytes_cons, dataBytes_write_nil_of_read e s2 i1b _ hacc1b,
            dataBytes_cons, dataBytes_write_nil_of_none e s3 i1f rfl,
            dataBytes_cons, dataBytes_write_nil_of_read e s4 i21 _ hacc21,
            dataBytes_cons, dataBytes_write_nil_of_none e s5 i25 rfl,
            dataBytes_cons, dataBytes_write_nil_of_none e s6 (i27 a.preset) rfl,
            dataBytes_cons, dataBytes_write_nil_of_none e s7 i2e rfl,
            dataBytes_write_nil_of_none e s8 i31 rfl, hdw_tail]
          rfl
        · intro x hx
          rw [hobs_split, List.mem_append] at hx
          rcases hx with hx | hx
          · rw [hobs_pre] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hrsp
            · rw [hs1_keep, hrsp]
            · rw [hs2_keep, hs1_keep, hrsp]
            · rw [hs3_keep, hs2_keep, hs1_keep, hrsp]
            · rw [hs4_keep, hs3_keep, hs2_keep, hs1_keep, hrsp]
            · rw [hs5_keep, hs4_keep, hs3_keep, hs2_keep, hs1_keep, hrsp]
            · rw [hs6_keep, hs5_keep, hs4_keep, hs3_keep, hs2_keep, hs1_keep, hrsp]
            · rw [hs7_keep .rsp (by decide), hs6_keep, hs5_keep, hs4_keep, hs3_keep, hs2_keep, hs1_keep, hrsp]
            · rw [hs8_keep .rsp (by decide), hs7_keep .rsp (by decide), hs6_keep, hs5_keep,
                hs4_keep, hs3_keep, hs2_keep, hs1_keep, hrsp]
          · exact hrsp_tail x hx
        · rw [hrax_tail]; simp [hasChildAfter, hpar_eq, hsl_lt]
    · -- Parent does not match: jne taken to 0x27
      have hzf3_f : s3.flags.zf = false := by rw [hzf3]; simp [hpar_eq]
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i1f s3 := ⟨_, rfl⟩
      have hcan27 : canonical (s3.rip + 2#64 + 0x6#64) = true := by
        rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc, show (0x1f#64 : Val) + (2#64 + 0x6#64) = 0x27#64 from rfl]
        exact bytesLoaded_canonical_at hload 0x27 (by rw [presetBytes_size]; cases a.preset <;> decide)
      obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_keep⟩ :=
        step_jcc_taken .ne 0x6#64 2 s3 hs3_live (by simp [Cc.eval, hzf3_f]) hcan27
      rw [← hs4_eq] at hs4_live hs4_mem hs4_rip0 hs4_df hs4_keep
      have hs4_rip : s4.rip = e.base + 0x27#64 := by
        rw [hs4_rip0, hs3_rip, BitVec.add_assoc, BitVec.add_assoc, show (0x1f#64 : Val) + (2#64 + 0x6#64) = 0x27#64 from rfl]
      have hload4 : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload3
      -- 0x27: add $stride, %r8
      have hf27 : e.fetch s4 = some (i27 a.preset) := by
        rw [hfetch]
        exact fetchAt_of_loaded _ _ e.base s4 0x27 (i27 a.preset) hload4 hs4_rip rfl
          (by rw [presetBytes_size]; cases a.preset <;> decide)
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step (i27 a.preset) s4 := ⟨_, rfl⟩
      obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df, hs5_r8, hs5_keep⟩ :=
        step_add_ri .r8 (BitVec.ofNat 64 (blockNodeSize a.preset)) 7 s4 hs4_live
      rw [← hs5_eq] at hs5_live hs5_mem hs5_rip0 hs5_df hs5_r8 hs5_keep
      have hs5_rip : s5.rip = e.base + 0x2e#64 := by rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; rfl
      have hload5 : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload4
      -- 0x2e: dec %r9
      have hf2e : e.fetch s5 = some i2e := by
        rw [hfetch]
        exact fetchAt_of_loaded _ _ e.base s5 0x2e i2e hload5 hs5_rip rfl
          (by rw [presetBytes_size]; cases a.preset <;> decide)
      obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i2e s5 := ⟨_, rfl⟩
      obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df, hs6_r9, hs6_keep⟩ :=
        step_dec_q .r9 3 s5 hs5_live
      rw [← hs6_eq] at hs6_live hs6_mem hs6_rip0 hs6_df hs6_r9 hs6_keep
      have hs6_rip : s6.rip = e.base + 0x31#64 := by rw [hs6_rip0, hs5_rip, BitVec.add_assoc]; rfl
      have hload6 : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6_mem]; exact hload5
      -- 0x31: jmp 0x16
      have hf31 : e.fetch s6 = some i31 := by
        rw [hfetch]
        exact fetchAt_of_loaded _ _ e.base s6 0x31 i31 hload6 hs6_rip rfl
          (by rw [presetBytes_size]; cases a.preset <;> decide)
      obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = X86.step i31 s6 := ⟨_, rfl⟩
      have hcan16 : canonical (s6.rip + 2#64 + 0xffffffffffffffe3#64) = true := by
        rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc,
          show (0x31#64 : Val) + (2#64 + 0xffffffffffffffe3#64) = 0x16#64 from rfl]
        exact bytesLoaded_canonical_at hload 0x16 (by rw [presetBytes_size]; cases a.preset <;> decide)
      obtain ⟨hs7_live, hs7_mem, hs7_rip0, hs7_df, hs7_keep⟩ :=
        step_jmp_inst 0xffffffffffffffe3#64 2 s6 hs6_live hcan16
      rw [← hs7_eq] at hs7_live hs7_mem hs7_rip0 hs7_df hs7_keep
      have hs7_rip : s7.rip = e.base + 0x16#64 := by
        rw [hs7_rip0, hs6_rip, BitVec.add_assoc, BitVec.add_assoc,
          show (0x31#64 : Val) + (2#64 + 0xffffffffffffffe3#64) = 0x16#64 from rfl]
      have hs7_df0 : s7.flags.df = false := by
        rw [hs7_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
      have hs7_mem0 : s7.mem = e.cpu.mem := by
        rw [hs7_mem, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem_s, hmem]
      have hs7_rsi : s7.regs.get .rsi = addr a.node := by
        rw [hs7_keep, hs6_keep .rsi (by decide), hs5_keep .rsi (by decide),
          hs4_keep, hs3_keep, hs2_rsi]
      have hs7_rdx : s7.regs.get .rdx = addr a.dependent_slot := by
        rw [hs7_keep, hs6_keep .rdx (by decide), hs5_keep .rdx (by decide),
          hs4_keep, hs3_keep, hs2_keep, hs1_keep, hrdx]
      have hs7_r8 : s7.regs.get .r8 = addr (blockNodeAddr a.preset m a (idx + 1)) := by
        rw [hs7_keep, hs6_keep .r8 (by decide), hs5_r8, hs4_keep, hs3_keep, hs2_r8,
          show blockNodeAddr a.preset m a (idx + 1) =
            blockNodeAddr a.preset m a idx + blockNodeSize a.preset by
            unfold blockNodeAddr; rw [Nat.succ_mul]; omega]
        exact (BitVec.ofNat_add _ _).symm
      have hs7_r9 : s7.regs.get .r9 = BitVec.ofNat 64 k := by
        rw [hs7_keep, hs6_r9, hs5_keep .r9 (by decide), hs4_keep, hs3_keep, hs2_keep, hs1_keep, hr9]
        have hk_lt : k + 1 < 2 ^ 64 := by omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
          show 2 ^ 64 - 1 + (k + 1) = k + 2 ^ 64 by omega]
        simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs7_keep, hs6_keep .rsp (by decide), hs5_keep .rsp (by decide),
          hs4_keep, hs3_keep, hs2_keep, hs1_keep, hrsp]
      have hs7_saved : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs7_keep, hs6_keep g (mem_calleeSaved_ne_r9 hg), hs5_keep g (mem_calleeSaved_ne_r8 hg),
          hs4_keep, hs3_keep, hs2_keep, hs1_keep]
        exact hsaved g hg
      obtain ⟨f, tr_tail, hrun_tail, hcl_tail, hlen_tail, hnc_tail, hdr_tail, hdw_tail,
        hrsp_tail, hmem_tail, hrax_tail, hret_tail⟩ :=
        eval_loop e m a hload hfetch hmem_read hfit_base hnode_lt hdep_lt hbound hretcan
          k (idx + 1) s7 (by omega) hs7_live hs7_rip hs7_df0 hs7_mem0 hs7_rsi hs7_rdx
          hs7_r8 hs7_r9 hs7_rsp hs7_saved
      let pre : List (Val × Instr) :=
        [(s.rip, i16), (s1.rip, i19), (s2.rip, i1b), (s3.rip, i1f),
         (s4.rip, i27 a.preset), (s5.rip, i2e), (s6.rip, i31)]
      have hrun_pre : Run e.fetch s pre s7 :=
        run_cons hlive hf16 rfl hs1_eq <|
        run_cons hs1_live hf19 rfl hs2_eq <|
        run_cons hs2_live hf1b rfl hs3_eq <|
        run_cons hs3_live hf1f rfl hs4_eq <|
        run_cons hs4_live hf27 rfl hs5_eq <|
        run_cons hs5_live hf2e rfl hs6_eq <|
        run_cons hs6_live hf31 rfl hs7_eq <| .nil s7
      have hobs_pre : observe s (pre.map Prod.snd) =
          [(s, i16), (s1, i19), (s2, i1b), (s3, i1f),
           (s4, i27 a.preset), (s5, i2e), (s6, i31)] := by
        simp [pre, observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq]
      have hobs_split : observe s ((pre ++ tr_tail).map Prod.snd) =
          observe s (pre.map Prod.snd) ++ observe s7 (tr_tail.map Prod.snd) := by
        rw [List.map_append, observe_append, run_foldl_eq hrun_pre]
      refine ⟨f, pre ++ tr_tail, hrun_pre.append hrun_tail, ?_, ?_, ?_, ?_, ?_, ?_, hmem_tail, ?_, hret_tail⟩
      · simpa [pre, closes, isReturn, isCall] using hcl_tail
      · simp [pre, hlen_tail, loopSteps, hpar_eq]; omega
      · intro p hp
        rw [List.mem_append] at hp
        rcases hp with hp | hp
        · simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · exact hnc_tail p hp
      · rw [hobs_split, dataBytes_append, hobs_pre,
          dataBytes_cons, dataBytes_nil_of_none e s i16 rfl,
          dataBytes_cons, dataBytes_nil_of_none e s1 i19 rfl,
          dataBytes_cons, dataBytes_single_read e s2 i1b _ hacc1b,
          dataBytes_cons, dataBytes_nil_of_none e s3 i1f rfl,
          dataBytes_cons, dataBytes_nil_of_none e s4 (i27 a.preset) rfl,
          dataBytes_cons, dataBytes_nil_of_none e s5 i2e rfl,
          dataBytes_nil_of_none e s6 i31 rfl, hdr_tail]
        simp [loopRawReads, hpar_eq]
      · rw [hobs_split, dataBytes_append, hobs_pre,
          dataBytes_cons, dataBytes_write_nil_of_none e s i16 rfl,
          dataBytes_cons, dataBytes_write_nil_of_none e s1 i19 rfl,
          dataBytes_cons, dataBytes_write_nil_of_read e s2 i1b _ hacc1b,
          dataBytes_cons, dataBytes_write_nil_of_none e s3 i1f rfl,
          dataBytes_cons, dataBytes_write_nil_of_none e s4 (i27 a.preset) rfl,
          dataBytes_cons, dataBytes_write_nil_of_none e s5 i2e rfl,
          dataBytes_write_nil_of_none e s6 i31 rfl, hdw_tail]
        rfl
      · intro x hx
        rw [hobs_split, List.mem_append] at hx
        rcases hx with hx | hx
        · rw [hobs_pre] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hs1_keep, hrsp]
          · rw [hs2_keep, hs1_keep, hrsp]
          · rw [hs3_keep, hs2_keep, hs1_keep, hrsp]
          · rw [hs4_keep, hs3_keep, hs2_keep, hs1_keep, hrsp]
          · rw [hs5_keep .rsp (by decide), hs4_keep, hs3_keep, hs2_keep, hs1_keep, hrsp]
          · rw [hs6_keep .rsp (by decide), hs5_keep .rsp (by decide), hs4_keep, hs3_keep,
              hs2_keep, hs1_keep, hrsp]
        · exact hrsp_tail x hx
      · rw [hrax_tail]; simp [hasChildAfter, hpar_eq]

/-! ### Top-Level Evaluation (`eval_fn`, `equal`, `publicTrace`, `nonVacuity`) -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hvar : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      (project e f trace).reads = (expectedRawReads m a).filter (pubFilter e) ∧
      (project e f trace).writes = [] ∧
      (project e f trace).calls = [] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = expectedSteps m a ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f := by
  obtain ⟨v, hv, hvp, htext, hfetch, hload_v, hentry, _⟩ := hvar
  have hvb := variantBytes_eq hv hvp
  rw [hvb] at htext hfetch hload_v
  rw [hvp] at hfetch
  rcases hent with ⟨hstore_al, hstore_fit, hbo_al, hbo_ge, hfit_base,
    hnode_lt_cnt, hhead_lt_cnt, hdep_lt, _, _⟩
  have hcnt_lt := blocksCount_lt m a
  have hnode_lt : a.node < 2 ^ 64 := Nat.lt_trans hnode_lt_cnt hcnt_lt
  have hhead_lt : a.head < 2 ^ 64 := Nat.lt_trans hhead_lt_cnt hcnt_lt
  have hload : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    have := hadm.loaded; rw [hload_v] at this; exact this
  have hlive : e.cpu.ms = none := hadm.live
  have hrip : e.cpu.rip = e.base + 0x0#64 := by rw [hadm.pc, hentry]
  have hdf : e.cpu.flags.df = false := hadm.direction
  have hbound8 : e.bound = 8 := hbound
  have hretcan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true :=
    hadm.returnCanonical
  have hrdi : e.cpu.regs.get .rdi = addr a.store := by
    simpa [argsList, IsValidDependentRoot.argsList, sysvArgRegs] using
      hadm.argValues 0 (by simp [argsList, IsValidDependentRoot.argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.node := by
    simpa [argsList, IsValidDependentRoot.argsList, sysvArgRegs] using
      hadm.argValues 1 (by simp [argsList, IsValidDependentRoot.argsList])
  have hrdx : e.cpu.regs.get .rdx = addr a.dependent_slot := by
    simpa [argsList, IsValidDependentRoot.argsList, sysvArgRegs] using
      hadm.argValues 2 (by simp [argsList, IsValidDependentRoot.argsList])
  have hrcx : e.cpu.regs.get .rcx = addr a.head := by
    simpa [argsList, IsValidDependentRoot.argsList, sysvArgRegs] using
      hadm.argValues 3 (by simp [argsList, IsValidDependentRoot.argsList])
  have hmem_read : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  -- 0x00: cmp %rcx, %rsi
  have hf00 : e.fetch e.cpu = some i00 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ e.base e.cpu 0x00 i00 hload hrip rfl
      (by rw [presetBytes_size]; cases a.preset <;> decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i00 e.cpu := ⟨_, rfl⟩
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_zf, hs1_keep⟩ :=
    step_cmp_rr .rsi .rcx 3 e.cpu hlive
  rw [← hs1_eq] at hs1_live hs1_mem hs1_rip0 hs1_df hs1_zf hs1_keep
  have hzf1 : s1.flags.zf = decide (a.node = a.head) := by
    rw [hs1_zf, hrsi, hrcx, decide_eq_decide]
    constructor
    · intro heq
      have h' := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hnode_lt, Nat.mod_eq_of_lt hhead_lt] at h'
      exact h'
    · intro heq; rw [heq]
  have hs1_rip : s1.rip = e.base + 0x03#64 := by rw [hs1_rip0, hrip, BitVec.add_assoc]; rfl
  have hload1 : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload
  -- 0x03: je +0x31
  have hf03 : e.fetch s1 = some i03 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ e.base s1 0x03 i03 hload1 hs1_rip rfl
      (by rw [presetBytes_size]; cases a.preset <;> decide)
  by_cases hnh : a.node = a.head
  · -- Fast path: node = head
    have hzf1_t : s1.flags.zf = true := by rw [hzf1]; simp [hnh]
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i03 s1 := ⟨_, rfl⟩
    have hcan36 : canonical (s1.rip + 2#64 + 0x31#64) = true := by
      rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc, show (0x03#64 : Val) + (2#64 + 0x31#64) = 0x36#64 from rfl]
      exact bytesLoaded_canonical_at hload 0x36 (by rw [presetBytes_size]; cases a.preset <;> decide)
    obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_keep⟩ :=
      step_jcc_taken .e 0x31#64 2 s1 hs1_live (by simp [Cc.eval, hzf1_t]) hcan36
    rw [← hs2_eq] at hs2_live hs2_mem hs2_rip0 hs2_df hs2_keep
    have hs2_rip : s2.rip = e.base + 0x36#64 := by
      rw [hs2_rip0, hs1_rip, BitVec.add_assoc, BitVec.add_assoc, show (0x03#64 : Val) + (2#64 + 0x31#64) = 0x36#64 from rfl]
    have hs2_df0 : s2.flags.df = false := by rw [hs2_df, hs1_df, hdf]
    have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_keep, hs1_keep]
    have hs2_saved : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g _ => by
      rw [hs2_keep, hs1_keep]
    have hs2_mem0 : s2.mem = e.cpu.mem := by rw [hs2_mem, hs1_mem]
    obtain ⟨f, tr_ret, hrun_ret, hcl_ret, hlen_ret, hnc_ret, hdr_ret, hdw_ret, hrsp_ret,
      hmem_ret, hrax_ret, hret_ret⟩ :=
      eval_ret_true e a s2 (by rw [hs2_mem0]; exact hload) hfetch hs2_live hs2_rip hs2_df0
        hs2_rsp hs2_saved hs2_mem0 hbound8 hretcan
    let pre : List (Val × Instr) := [(e.cpu.rip, i00), (s1.rip, i03)]
    have hrun_pre : Run e.fetch e.cpu pre s2 :=
      run_cons hlive hf00 rfl hs1_eq <| run_cons hs1_live hf03 rfl hs2_eq <| .nil s2
    have hobs_pre : observe e.cpu (pre.map Prod.snd) = [(e.cpu, i00), (s1, i03)] := by
      simp [pre, observe, hs1_eq]
    have hobs_split : observe e.cpu ((pre ++ tr_ret).map Prod.snd) =
        observe e.cpu (pre.map Prod.snd) ++ observe s2 (tr_ret.map Prod.snd) := by
      rw [List.map_append, observe_append, run_foldl_eq hrun_pre]
    have hreads : (project e f (pre ++ tr_ret)).reads = (expectedRawReads m a).filter (pubFilter e) := by
      dsimp only [project]
      rw [hobs_split, dataBytes_append, hobs_pre,
        dataBytes_cons, dataBytes_nil_of_none e e.cpu i00 rfl,
        dataBytes_nil_of_none e s1 i03 rfl, hdr_ret]
      simp [expectedRawReads, hnh]
    have hwrites : (project e f (pre ++ tr_ret)).writes = [] := by
      dsimp only [project]
      rw [hobs_split, dataBytes_append, hobs_pre, dataBytes_cons,
        dataBytes_write_nil_of_none e e.cpu i00 rfl,
        dataBytes_write_nil_of_none e s1 i03 rfl, hdw_ret]
      rfl
    have hcalls : (project e f (pre ++ tr_ret)).calls = [] := by
      dsimp only [project]
      apply calls_eq_nil_of_no_call
      intro y hy
      rw [hobs_split, List.mem_append] at hy
      rcases hy with hy | hy
      · rw [hobs_pre] at hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> rfl
      · have := observe_mem_snd hy
        rw [List.mem_map] at this
        obtain ⟨⟨pc, ins⟩, hp, rfl⟩ := this
        exact hnc_ret _ hp
    have hstack : (project e f (pre ++ tr_ret)).stack = 8 := by
      dsimp only [project]
      apply stackUse_eq_of_const _ _ 8
      · intro y hy
        rw [hobs_split, List.mem_append] at hy
        rcases hy with hy | hy
        · rw [hobs_pre] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · bv_omega
          · rw [hs1_keep .rsp]; bv_omega
        · rw [hrsp_ret y hy]; bv_omega
      · rw [hobs_split, hobs_pre]; exact List.cons_ne_nil _ _
    have hsteps : (project e f (pre ++ tr_ret)).steps = expectedSteps m a := by
      simp [project, pre, hlen_ret, expectedSteps, hnh]
    refine ⟨f, pre ++ tr_ret, hrun_pre.append hrun_ret, ?_, hreads, hwrites, hcalls, rfl, hsteps, ?_, hret_ret⟩
    · simpa [pre, closes, isReturn, isCall] using hcl_ret
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun p => ?_, ?_⟩
        · change f.mem.read p = m p
          rw [hmem_ret]; exact hadm.memory p
        · change (f.regs.get .rax).toNat = _
          rw [hrax_ret]; simp [expectedBool, hnh]
      · intro p hp; rw [hwrites] at hp; cases hp
      · intro p hp
        rw [hreads] at hp
        have hmem_raw : p ∈ expectedRawReads m a := (List.mem_filter.mp hp).1
        simp only [expectedRawReads, hnh, ↓reduceIte, List.not_mem_nil] at hmem_raw
      · intro p _ _ _
        change f.mem.read p = m p
        rw [hmem_ret]; exact hadm.memory p
      · intro _ p hp; cases hp
      · intro _; rfl
      · intro c hc; rw [hcalls] at hc; cases hc
      · rw [hstack]; exact Nat.le_refl _
      · rw [hsteps]; exact expectedSteps_le m a
      · rfl
  · -- Loop path: node ≠ head
    have hzf1_f : s1.flags.zf = false := by rw [hzf1]; simp [hnh]
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i03 s1 := ⟨_, rfl⟩
    obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_keep⟩ :=
      step_jcc_fall .e 0x31#64 2 s1 hs1_live (by simp [Cc.eval, hzf1_f])
    rw [← hs2_eq] at hs2_live hs2_mem hs2_rip0 hs2_df hs2_keep
    have hs2_rip : s2.rip = e.base + 0x05#64 := by rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; rfl
    have hload2 : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload1
    -- 0x05: mov 0x110(%rdi), %r9
    have hf05 : e.fetch s2 = some i05 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ e.base s2 0x05 i05 hload2 hs2_rip rfl
        (by rw [presetBytes_size]; cases a.preset <;> decide)
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i05 s2 := ⟨_, rfl⟩
    obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_r9, hs3_keep⟩ :=
      step_mov_rm .r9 .rdi 0x110#64 7 s2 hs2_live
    rw [← hs3_eq] at hs3_live hs3_mem hs3_rip0 hs3_df hs3_r9 hs3_keep
    have hs2_rdi : s2.regs.get .rdi = addr a.store := by rw [hs2_keep, hs1_keep, hrdi]
    have hs2_mem0 : s2.mem = e.cpu.mem := by rw [hs2_mem, hs1_mem]
    have hcnt_fit : Fits (a.store + STORE_BLOCKS_COUNT) 8 := by
      unfold Fits STORE_BLOCKS_COUNT; unfold Fits STORE_FIXED CONFIG_SIZE at hstore_fit; omega
    have hcnt_add_lt : a.store + 0x110 < 2 ^ 64 := by
      unfold Fits STORE_BLOCKS_COUNT at hcnt_fit; omega
    have hr9_val : s3.regs.get .r9 = BitVec.ofNat 64 (blocksCount m a) := by
      rw [hs3_r9, hs2_mem0, hs2_rdi]
      have ha : addr a.store + 0x110#64 = addr (a.store + STORE_BLOCKS_COUNT) :=
        by simpa [STORE_BLOCKS_COUNT] using addr_add_nat a.store 0x110 hcnt_add_lt
      rw [ha]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.store + STORE_BLOCKS_COUNT) hmem_read hcnt_fit
    have hacc05 : dataAccesses i05 s2 =
        some [DataAccess.mk false (addr (a.store + STORE_BLOCKS_COUNT)) 8] := by
      have ha : s2.regs.get .rdi + 0x110#64 = addr (a.store + STORE_BLOCKS_COUNT) := by
        rw [hs2_rdi]
        simpa [STORE_BLOCKS_COUNT] using addr_add_nat a.store 0x110 hcnt_add_lt
      simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, ha]
    have hs3_rip : s3.rip = e.base + 0x0c#64 := by rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; rfl
    have hload3 : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload2
    -- 0x0c: mov 0x108(%rdi), %r8
    have hf0c : e.fetch s3 = some i0c := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ e.base s3 0x0c i0c hload3 hs3_rip rfl
        (by rw [presetBytes_size]; cases a.preset <;> decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i0c s3 := ⟨_, rfl⟩
    obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_r8, hs4_keep⟩ :=
      step_mov_rm .r8 .rdi 0x108#64 7 s3 hs3_live
    rw [← hs4_eq] at hs4_live hs4_mem hs4_rip0 hs4_df hs4_r8 hs4_keep
    have hs3_rdi : s3.regs.get .rdi = addr a.store := by rw [hs3_keep .rdi (by decide), hs2_rdi]
    have hs3_mem0 : s3.mem = e.cpu.mem := by rw [hs3_mem, hs2_mem0]
    have hbo_fit : Fits (a.store + STORE_BLOCKS_OFFSET) 8 := by
      unfold Fits STORE_BLOCKS_OFFSET; unfold Fits STORE_FIXED CONFIG_SIZE at hstore_fit; omega
    have hbo_add_lt : a.store + 0x108 < 2 ^ 64 := by
      unfold Fits STORE_BLOCKS_OFFSET at hbo_fit; omega
    have hr8_val : s4.regs.get .r8 = addr (blocksPartOffset m a) := by
      rw [hs4_r8, hs3_mem0, hs3_rdi]
      have ha : addr a.store + 0x108#64 = addr (a.store + STORE_BLOCKS_OFFSET) :=
        by simpa [STORE_BLOCKS_OFFSET] using addr_add_nat a.store 0x108 hbo_add_lt
      rw [ha]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.store + STORE_BLOCKS_OFFSET) hmem_read hbo_fit
    have hacc0c : dataAccesses i0c s3 =
        some [DataAccess.mk false (addr (a.store + STORE_BLOCKS_OFFSET)) 8] := by
      have ha : s3.regs.get .rdi + 0x108#64 = addr (a.store + STORE_BLOCKS_OFFSET) := by
        rw [hs3_rdi]
        simpa [STORE_BLOCKS_OFFSET] using addr_add_nat a.store 0x108 hbo_add_lt
      simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, ha]
    have hs4_rip : s4.rip = e.base + 0x13#64 := by rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; rfl
    have hload4 : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload3
    -- 0x13: add %rdi, %r8
    have hf13 : e.fetch s4 = some i13 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ e.base s4 0x13 i13 hload4 hs4_rip rfl
        (by rw [presetBytes_size]; cases a.preset <;> decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i13 s4 := ⟨_, rfl⟩
    obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df, hs5_r8, hs5_keep⟩ :=
      step_add_rr .r8 .rdi 3 s4 hs4_live
    rw [← hs5_eq] at hs5_live hs5_mem hs5_rip0 hs5_df hs5_r8 hs5_keep
    have hs5_rip : s5.rip = e.base + 0x16#64 := by rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; rfl
    have hs5_df0 : s5.flags.df = false := by
      rw [hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
    have hs5_mem0 : s5.mem = e.cpu.mem := by rw [hs5_mem, hs4_mem, hs3_mem0]
    have hs5_rsi : s5.regs.get .rsi = addr a.node := by
      rw [hs5_keep .rsi (by decide), hs4_keep .rsi (by decide), hs3_keep .rsi (by decide),
        hs2_keep, hs1_keep, hrsi]
    have hs5_rdx : s5.regs.get .rdx = addr a.dependent_slot := by
      rw [hs5_keep .rdx (by decide), hs4_keep .rdx (by decide), hs3_keep .rdx (by decide),
        hs2_keep, hs1_keep, hrdx]
    have hs5_r8 : s5.regs.get .r8 = addr (blockNodeAddr a.preset m a 0) := by
      rw [hs5_r8, hr8_val, hs4_keep .rdi (by decide), hs3_rdi]
      change addr (blocksPartOffset m a) + addr a.store = addr (blocksBase m a + 0 * blockNodeSize a.preset)
      rw [Nat.zero_mul, Nat.add_zero, blocksBase, Nat.add_comm a.store (blocksPartOffset m a)]
      exact (BitVec.ofNat_add _ _).symm
    have hs5_r9 : s5.regs.get .r9 = BitVec.ofNat 64 (blocksCount m a) := by
      rw [hs5_keep .r9 (by decide), hs4_keep .r9 (by decide), hr9_val]
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs5_keep .rsp (by decide), hs4_keep .rsp (by decide), hs3_keep .rsp (by decide),
        hs2_keep, hs1_keep]
    have hs5_saved : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs5_keep g (mem_calleeSaved_ne_r8 hg), hs4_keep g (mem_calleeSaved_ne_r8 hg),
        hs3_keep g (mem_calleeSaved_ne_r9 hg), hs2_keep, hs1_keep]
    obtain ⟨f, tr_loop, hrun_loop, hcl_loop, hlen_loop, hnc_loop, hdr_loop, hdw_loop,
      hrsp_loop, hmem_loop, hrax_loop, hret_loop⟩ :=
      eval_loop e m a hload hfetch hmem_read hfit_base hnode_lt hdep_lt hbound8 hretcan
        (blocksCount m a) 0 s5 (Nat.zero_add _) hs5_live hs5_rip hs5_df0 hs5_mem0 hs5_rsi hs5_rdx
        hs5_r8 hs5_r9 hs5_rsp hs5_saved
    let pre : List (Val × Instr) :=
      [(e.cpu.rip, i00), (s1.rip, i03), (s2.rip, i05), (s3.rip, i0c), (s4.rip, i13)]
    have hrun_pre : Run e.fetch e.cpu pre s5 :=
      run_cons hlive hf00 rfl hs1_eq <|
      run_cons hs1_live hf03 rfl hs2_eq <|
      run_cons hs2_live hf05 rfl hs3_eq <|
      run_cons hs3_live hf0c rfl hs4_eq <|
      run_cons hs4_live hf13 rfl hs5_eq <| .nil s5
    have hobs_pre : observe e.cpu (pre.map Prod.snd) =
        [(e.cpu, i00), (s1, i03), (s2, i05), (s3, i0c), (s4, i13)] := by
      simp [pre, observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq]
    have hobs_split : observe e.cpu ((pre ++ tr_loop).map Prod.snd) =
        observe e.cpu (pre.map Prod.snd) ++ observe s5 (tr_loop.map Prod.snd) := by
      rw [List.map_append, observe_append, run_foldl_eq hrun_pre]
    have hreads : (project e f (pre ++ tr_loop)).reads = (expectedRawReads m a).filter (pubFilter e) := by
      dsimp only [project]
      rw [hobs_split, dataBytes_append, hobs_pre,
        dataBytes_cons, dataBytes_nil_of_none e e.cpu i00 rfl,
        dataBytes_cons, dataBytes_nil_of_none e s1 i03 rfl,
        dataBytes_cons, dataBytes_single_read e s2 i05 _ hacc05,
        dataBytes_cons, dataBytes_single_read e s3 i0c _ hacc0c,
        dataBytes_nil_of_none e s4 i13 rfl, hdr_loop]
      simp [expectedRawReads, hnh]
    have hwrites : (project e f (pre ++ tr_loop)).writes = [] := by
      dsimp only [project]
      rw [hobs_split, dataBytes_append, hobs_pre,
        dataBytes_cons, dataBytes_write_nil_of_none e e.cpu i00 rfl,
        dataBytes_cons, dataBytes_write_nil_of_none e s1 i03 rfl,
        dataBytes_cons, dataBytes_write_nil_of_read e s2 i05 _ hacc05,
        dataBytes_cons, dataBytes_write_nil_of_read e s3 i0c _ hacc0c,
        dataBytes_write_nil_of_none e s4 i13 rfl, hdw_loop]
      rfl
    have hcalls : (project e f (pre ++ tr_loop)).calls = [] := by
      dsimp only [project]
      apply calls_eq_nil_of_no_call
      intro y hy
      rw [hobs_split, List.mem_append] at hy
      rcases hy with hy | hy
      · rw [hobs_pre] at hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> rfl
      · have := observe_mem_snd hy
        rw [List.mem_map] at this
        obtain ⟨⟨pc, ins⟩, hp, rfl⟩ := this
        exact hnc_loop _ hp
    have hstack : (project e f (pre ++ tr_loop)).stack = 8 := by
      dsimp only [project]
      apply stackUse_eq_of_const _ _ 8
      · intro y hy
        rw [hobs_split, List.mem_append] at hy
        rcases hy with hy | hy
        · rw [hobs_pre] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl
          · bv_omega
          · rw [hs1_keep .rsp]; bv_omega
          · rw [hs2_keep, hs1_keep]; bv_omega
          · rw [hs3_keep .rsp (by decide), hs2_keep, hs1_keep]; bv_omega
          · rw [hs4_keep .rsp (by decide), hs3_keep .rsp (by decide), hs2_keep, hs1_keep]; bv_omega
        · rw [hrsp_loop y hy]; bv_omega
      · rw [hobs_split, hobs_pre]; exact List.cons_ne_nil _ _
    have hsteps : (project e f (pre ++ tr_loop)).steps = expectedSteps m a := by
      simp [project, pre, hlen_loop, expectedSteps, hnh]; omega
    refine ⟨f, pre ++ tr_loop, hrun_pre.append hrun_loop, ?_, hreads, hwrites, hcalls, rfl, hsteps, ?_, hret_loop⟩
    · simpa [pre, closes, isReturn, isCall] using hcl_loop
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun p => ?_, ?_⟩
        · change f.mem.read p = m p
          rw [hmem_loop]; exact hadm.memory p
        · change (f.regs.get .rax).toNat = _
          rw [hrax_loop]; simp [expectedBool, hnh]
      · intro p hp; rw [hwrites] at hp; cases hp
      · intro p hp
        rw [hreads] at hp
        have hmem_raw : p ∈ expectedRawReads m a := (List.mem_filter.mp hp).1
        simp only [expectedRawReads, hnh, ↓reduceIte, List.mem_append] at hmem_raw
        rcases hmem_raw with (hmem_cnt | hmem_off) | hmem_lp
        · obtain ⟨j, hj, hp_eq⟩ : ∃ j < 8, addr (a.store + STORE_BLOCKS_COUNT) + BitVec.ofNat 64 j = p := by
            simpa [rawAddrs, DataAccess.addresses, List.mem_map] using hmem_cnt
          subst hp_eq
          refine Or.inl (Or.inl ?_)
          rw [addr_add_nat _ _ (by unfold Fits STORE_BLOCKS_COUNT at hcnt_fit; unfold STORE_BLOCKS_COUNT; omega)]
          have hin := within_of_add (a := a.store) (n := STORE_FIXED) hstore_fit
            (by unfold STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; omega : STORE_BLOCKS_COUNT + j < STORE_FIXED)
          rw [addr_add_nat a.store _ (by unfold Fits STORE_FIXED CONFIG_SIZE at hstore_fit; unfold STORE_BLOCKS_COUNT; omega),
            ← Nat.add_assoc] at hin
          exact hin
        · obtain ⟨j, hj, hp_eq⟩ : ∃ j < 8, addr (a.store + STORE_BLOCKS_OFFSET) + BitVec.ofNat 64 j = p := by
            simpa [rawAddrs, DataAccess.addresses, List.mem_map] using hmem_off
          subst hp_eq
          refine Or.inl (Or.inl ?_)
          rw [addr_add_nat _ _ (by unfold Fits STORE_BLOCKS_OFFSET at hbo_fit; unfold STORE_BLOCKS_OFFSET; omega)]
          have hin := within_of_add (a := a.store) (n := STORE_FIXED) hstore_fit
            (by unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; omega : STORE_BLOCKS_OFFSET + j < STORE_FIXED)
          rw [addr_add_nat a.store _ (by unfold Fits STORE_FIXED CONFIG_SIZE at hstore_fit; unfold STORE_BLOCKS_OFFSET; omega),
            ← Nat.add_assoc] at hin
          exact hin
        · have hmem_in : ∀ rem idx, idx + rem = blocksCount m a →
              p ∈ loopRawReads m a idx rem →
              Within (blocksBase m a) (blocksCount m a * blockNodeSize a.preset) p := by
            intro rem
            induction rem with
            | zero => intro idx _ hp0; simp [loopRawReads] at hp0
            | succ k ih =>
              intro idx hsum hpk
              simp only [loopRawReads, List.mem_append] at hpk
              have hstride_le : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m a * blockNodeSize a.preset :=
                Nat.mul_le_mul_right _ (by omega)
              rcases hpk with hpar_m | hrest
              · obtain ⟨j, hj, hp_eq⟩ :
                    ∃ j < 8, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT) + BitVec.ofNat 64 j = p := by
                  simpa [rawAddrs, DataAccess.addresses, List.mem_map] using hpar_m
                subst hp_eq
                have hsz : BLOCK_NODE_PARENT + 8 ≤ blockNodeSize a.preset := by
                  unfold BLOCK_NODE_PARENT; cases a.preset <;> decide
                have hlt_blk : idx * blockNodeSize a.preset + (BLOCK_NODE_PARENT + j) <
                    blocksCount m a * blockNodeSize a.preset := by
                  calc idx * blockNodeSize a.preset + (BLOCK_NODE_PARENT + j)
                      < idx * blockNodeSize a.preset + blockNodeSize a.preset := by omega
                    _ = (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
                    _ ≤ blocksCount m a * blockNodeSize a.preset := hstride_le
                have hfit_p : blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT + j < 2 ^ 64 := by
                  have h2 : blocksBase m a + blocksCount m a * blockNodeSize a.preset ≤ 2 ^ 64 := hfit_base
                  unfold blockNodeAddr; omega
                rw [addr_add_nat _ _ hfit_p]
                have hin := within_of_add (a := blocksBase m a) (n := blocksCount m a * blockNodeSize a.preset) hfit_base hlt_blk
                rw [addr_add_nat (blocksBase m a) _ (by unfold Fits at hfit_base; omega)] at hin
                rwa [show blocksBase m a + (idx * blockNodeSize a.preset + (BLOCK_NODE_PARENT + j)) =
                    blockNodeAddr a.preset m a idx + BLOCK_NODE_PARENT + j by unfold blockNodeAddr; omega] at hin
              · split at hrest
                · simp only [List.mem_append] at hrest
                  rcases hrest with hsl_m | hrest2
                  · obtain ⟨j, hj, hp_eq⟩ :
                        ∃ j < 8, addr (blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT) + BitVec.ofNat 64 j = p := by
                      simpa [rawAddrs, DataAccess.addresses, List.mem_map] using hsl_m
                    subst hp_eq
                    have hsz : BLOCK_NODE_SLOT + 8 ≤ blockNodeSize a.preset := by
                      unfold BLOCK_NODE_SLOT; cases a.preset <;> decide
                    have hlt_blk : idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j) <
                        blocksCount m a * blockNodeSize a.preset := by
                      calc idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j)
                          < idx * blockNodeSize a.preset + blockNodeSize a.preset := by omega
                        _ = (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
                        _ ≤ blocksCount m a * blockNodeSize a.preset := hstride_le
                    have hfit_p : blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT + j < 2 ^ 64 := by
                      have h2 : blocksBase m a + blocksCount m a * blockNodeSize a.preset ≤ 2 ^ 64 := hfit_base
                      unfold blockNodeAddr; omega
                    rw [addr_add_nat _ _ hfit_p]
                    have hin := within_of_add (a := blocksBase m a) (n := blocksCount m a * blockNodeSize a.preset) hfit_base hlt_blk
                    rw [addr_add_nat (blocksBase m a) _ (by unfold Fits at hfit_base; omega)] at hin
                    rwa [show blocksBase m a + (idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j)) =
                        blockNodeAddr a.preset m a idx + BLOCK_NODE_SLOT + j by unfold blockNodeAddr; omega] at hin
                  · split at hrest2
                    · cases hrest2
                    · exact ih (idx + 1) (by omega) hrest2
                · exact ih (idx + 1) (by omega) hrest
          exact Or.inl (Or.inr (hmem_in (blocksCount m a) 0 (Nat.zero_add _) hmem_lp))
      · intro p _ _ _
        change f.mem.read p = m p
        rw [hmem_loop]; exact hadm.memory p
      · intro _ p hp; cases hp
      · intro _; rfl
      · intro c hc; rw [hcalls] at hc; cases hc
      · rw [hstack]; exact Nat.le_refl _
      · rw [hsteps]; exact expectedSteps_le m a
      · rfl

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hvar⟩
  obtain ⟨f, tr, hrun, hcl, _, _, _, _, _, hguar, hret⟩ :=
    eval_fn e m a hent hvar hadm hbound
  refine ⟨⟨f, project e f tr, tr, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem readLE_congr (m₁ m₂ : Lantern.Reference.Memory) (b : Nat) :
    ∀ w, (∀ j < w, m₁ (addr (b + j)) = m₂ (addr (b + j))) →
      readLE m₁ b w = readLE m₂ b w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 := h 0 (by omega)
    have hrest : readLE m₁ (b + 1) w = readLE m₂ (b + 1) w :=
      readLE_congr m₁ m₂ (b + 1) w fun j hj => by
        have := h (j + 1) (by omega)
        rwa [Nat.add_comm j 1, ← Nat.add_assoc] at this
    simp only [readLE, byteAt, Nat.add_zero] at *
    rw [h0, hrest]

private theorem u64At_congr {m₁ m₂ : Lantern.Reference.Memory} {b₁ b₂ : Nat}
    (hb : b₁ = b₂) (h : ∀ j < 8, m₁ (addr (b₁ + j)) = m₂ (addr (b₂ + j))) :
    u64At m₁ b₁ = u64At m₂ b₂ := by
  subst hb
  exact readLE_congr m₁ m₂ b₁ 8 h

private theorem readable_congr_params {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p) :
    blocksPartOffset m₁ a = blocksPartOffset m₂ a ∧
    blocksCount m₁ a = blocksCount m₂ a := by
  have hfit : Fits a.store STORE_FIXED := hent1.2.1
  constructor
  · apply u64At_congr rfl; intro j hj
    apply hagree; refine Or.inl ?_
    have hlt : STORE_BLOCKS_OFFSET + j < STORE_FIXED := by
      unfold STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; omega
    have hin := within_of_add (a := a.store) (n := STORE_FIXED) hfit hlt
    rwa [addr_add_nat a.store _ (by unfold Fits at hfit; omega), ← Nat.add_assoc] at hin
  · apply u64At_congr rfl; intro j hj
    apply hagree; refine Or.inl ?_
    have hlt : STORE_BLOCKS_COUNT + j < STORE_FIXED := by
      unfold STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; omega
    have hin := within_of_add (a := a.store) (n := STORE_FIXED) hfit hlt
    rwa [addr_add_nat a.store _ (by unfold Fits at hfit; omega), ← Nat.add_assoc] at hin

private theorem nodeFields_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent1 : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hbo : blocksPartOffset m₁ a = blocksPartOffset m₂ a)
    {idx : Nat} (hidx : idx < blocksCount m₁ a) :
    blockNodeAddr a.preset m₁ a idx = blockNodeAddr a.preset m₂ a idx ∧
    nodeParent a.preset m₁ a idx = nodeParent a.preset m₂ a idx ∧
    nodeSlot a.preset m₁ a idx = nodeSlot a.preset m₂ a idx := by
  have hfit_base : Fits (blocksBase m₁ a) (blocksCount m₁ a * blockNodeSize a.preset) :=
    hent1.2.2.2.2.1
  have hstride_le : (idx + 1) * blockNodeSize a.preset ≤ blocksCount m₁ a * blockNodeSize a.preset :=
    Nat.mul_le_mul_right _ (by omega)
  have haddr : blockNodeAddr a.preset m₁ a idx = blockNodeAddr a.preset m₂ a idx := by
    simp [blockNodeAddr, blocksBase, hbo]
  refine ⟨haddr, ?_, ?_⟩
  · apply u64At_congr (by rw [haddr])
    intro j hj
    rw [← haddr]
    apply hagree; refine Or.inr ?_
    have hsz : BLOCK_NODE_PARENT + 8 ≤ blockNodeSize a.preset := by
      unfold BLOCK_NODE_PARENT; cases a.preset <;> decide
    have hlt_blk : idx * blockNodeSize a.preset + (BLOCK_NODE_PARENT + j) <
        blocksCount m₁ a * blockNodeSize a.preset := by
      calc idx * blockNodeSize a.preset + (BLOCK_NODE_PARENT + j)
          < idx * blockNodeSize a.preset + blockNodeSize a.preset := by omega
        _ = (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
        _ ≤ blocksCount m₁ a * blockNodeSize a.preset := hstride_le
    have hin := within_of_add (a := blocksBase m₁ a) (n := blocksCount m₁ a * blockNodeSize a.preset)
      hfit_base hlt_blk
    rw [addr_add_nat (blocksBase m₁ a) _ (by unfold Fits at hfit_base; omega)] at hin
    rwa [show blocksBase m₁ a + (idx * blockNodeSize a.preset + (BLOCK_NODE_PARENT + j)) =
        blockNodeAddr a.preset m₁ a idx + BLOCK_NODE_PARENT + j by unfold blockNodeAddr; omega] at hin
  · apply u64At_congr (by rw [haddr])
    intro j hj
    rw [← haddr]
    apply hagree; refine Or.inr ?_
    have hsz : BLOCK_NODE_SLOT + 8 ≤ blockNodeSize a.preset := by
      unfold BLOCK_NODE_SLOT; cases a.preset <;> decide
    have hlt_blk : idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j) <
        blocksCount m₁ a * blockNodeSize a.preset := by
      calc idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j)
          < idx * blockNodeSize a.preset + blockNodeSize a.preset := by omega
        _ = (idx + 1) * blockNodeSize a.preset := (Nat.succ_mul idx _).symm
        _ ≤ blocksCount m₁ a * blockNodeSize a.preset := hstride_le
    have hin := within_of_add (a := blocksBase m₁ a) (n := blocksCount m₁ a * blockNodeSize a.preset)
      hfit_base hlt_blk
    rw [addr_add_nat (blocksBase m₁ a) _ (by unfold Fits at hfit_base; omega)] at hin
    rwa [show blocksBase m₁ a + (idx * blockNodeSize a.preset + (BLOCK_NODE_SLOT + j)) =
        blockNodeAddr a.preset m₁ a idx + BLOCK_NODE_SLOT + j by unfold blockNodeAddr; omega] at hin

private theorem loop_congr (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (hent1 : spec.entry m₁ a) (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hbo : blocksPartOffset m₁ a = blocksPartOffset m₂ a) :
    ∀ rem idx, idx + rem ≤ blocksCount m₁ a →
      loopRawReads m₁ a idx rem = loopRawReads m₂ a idx rem ∧
      loopSteps m₁ a idx rem = loopSteps m₂ a idx rem
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, idx, hle => by
    have hidx : idx < blocksCount m₁ a := by omega
    obtain ⟨haddr, hpar, hsl⟩ := nodeFields_congr hent1 hagree hbo hidx
    obtain ⟨ihr, ihs⟩ := loop_congr m₁ m₂ a hent1 hagree hbo k (idx + 1) (by omega)
    constructor
    · unfold loopRawReads
      rw [haddr, hpar, hsl, ihr]
    · unfold loopSteps
      rw [hpar, hsl, ihs]

private theorem eval_proj (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hvar : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      (project e f trace).reads = (expectedRawReads m a).filter (pubFilter e) ∧
      (project e f trace).writes = [] ∧
      (project e f trace).calls = [] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = expectedSteps m a := by
  obtain ⟨f, tr, hrun, hcl, hr, hw, hc, he, hs, _, _⟩ := eval_fn e m a hent hvar hadm hbound
  exact ⟨f, tr, hrun, hcl, hr, hw, hc, he, hs⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨_, hadm1, hb1⟩, hvar1⟩ ⟨⟨_, hadm2, hb2⟩, hvar2⟩
    hpub hnonsec hex1 hex2
  rcases hex1 with ⟨tr₁', hr₁', hc₁', hproj₁⟩
  rcases hex2 with ⟨tr₂', hr₂', hc₂', hproj₂⟩
  obtain ⟨f₁', tr₁, hrun₁, hcl₁, hr₁, hw₁, hc₁, he₁, hs₁⟩ :=
    eval_proj e₁ m₁ a hent1 hvar1 hadm1 hb1
  have hcu1 := closes_unique hrun₁ hcl₁ hr₁' hc₁'
  obtain ⟨f₂', tr₂, hrun₂, hcl₂, hr₂, hw₂, hc₂, he₂, hs₂⟩ :=
    eval_proj e₂ m₂ a hent2 hvar2 hadm2 hb2
  have hcu2 := closes_unique hrun₂ hcl₂ hr₂' hc₂'
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hnonsec p hp id
  obtain ⟨hbo, hbc⟩ := readable_congr_params hent1 hagree
  obtain ⟨hlr, hls⟩ := loop_congr m₁ m₂ a hent1 hagree hbo (blocksCount m₁ a) 0 (Nat.le_of_eq (Nat.zero_add _))
  have hpf := pubFilter_eq hpub
  rw [hproj₁, hproj₂, ← hcu1.1, ← hcu1.2, ← hcu2.1, ← hcu2.2]
  refine ⟨?_, hw₁.trans hw₂.symm, hc₁.trans hc₂.symm, he₁.trans he₂.symm, ?_⟩
  · rw [hr₁, hr₂, hpf]
    unfold expectedRawReads
    rw [hlr, hbc]
  · rw [hs₁, hs₂]
    unfold expectedSteps
    rw [hls, hbc]

/-! ### Non-Vacuity Witness -/

private abbrev nvBase : Val := 0x10000#64
private abbrev nvRsp : Val := 0x20008#64
private abbrev nvStore : Nat := 0x100000
private abbrev nvArgs : Args := ⟨.mainnet, nvStore, 0, 0, 0⟩

private def nvMem0 : Mem := mkCodeMem nvBase bytes0
private def nvMem1 : Mem := nvMem0.writeSize .q (addr (nvStore + STORE_BLOCKS_OFFSET)) (BitVec.ofNat 64 STORE_FIXED)
private def nvMem2 : Mem := nvMem1.writeSize .q (addr (nvStore + STORE_BLOCKS_COUNT)) 1#64
private def nvMem3 : Mem := nvMem2.writeSize .q (addr (nvStore + STORE_FIXED)) 1#64
private def nvMem : Mem := nvMem3.writeSize .q (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)) 1#64

private theorem nvMem0_read_outside (p : Val) (h : ¬(p - nvBase).toNat < 60) :
    nvMem0.read p = 0#8 := by
  simp only [nvMem0, Mem.read, mkCodeMem]
  have hnone : ∀ k : Fin bytes0.size, (nvBase + BitVec.ofNat 64 k.val == p) = false := by
    intro k
    apply beq_false_of_ne
    intro heq
    apply h
    rw [← heq]
    have hk := k.isLt
    have hsz : bytes0.size = 60 := by decide
    bv_omega
  rw [List.find?_eq_none.mpr (by intro x hx; rw [List.mem_map] at hx; obtain ⟨k, _, rfl⟩ := hx; simp [hnone k])]; rfl

private theorem nvLoad : bytesLoaded bytes0 nvBase nvMem := by
  have h0 := mkCodeMem_bytesLoaded nvBase bytes0 (by decide) (by decide)
  have hdisj : ∀ (b : Nat) (v : Val), 0x100000 ≤ b → b + 8 ≤ 2 ^ 64 →
      ∀ (mem : Mem), bytesLoaded bytes0 nvBase mem →
        bytesLoaded bytes0 nvBase (mem.writeN (addr b) v 8) := by
    intro b v hb hfit mem hld
    refine ⟨hld.1, fun k => ⟨(hld.2 k).1, ?_⟩⟩
    have hnot : ¬Within b 8 (nvBase + BitVec.ofNat 64 k.val) := by
      intro hw
      have hk := k.isLt
      have : bytes0.size = 60 := by decide
      unfold Within at hw; bv_omega
    exact (writeN_read_outside_within mem v 8 b hfit _ hnot).trans (hld.2 k).2
  have h1 := hdisj (nvStore + STORE_BLOCKS_OFFSET) (BitVec.ofNat 64 STORE_FIXED)
    (by unfold STORE_BLOCKS_OFFSET; decide) (by unfold STORE_BLOCKS_OFFSET; decide) nvMem0 h0
  have h2 := hdisj (nvStore + STORE_BLOCKS_COUNT) 1#64
    (by unfold STORE_BLOCKS_COUNT; decide) (by unfold STORE_BLOCKS_COUNT; decide) nvMem1 h1
  have h3 := hdisj (nvStore + STORE_FIXED) 1#64
    (by unfold STORE_FIXED CONFIG_SIZE; decide) (by unfold STORE_FIXED CONFIG_SIZE; decide) nvMem2 h2
  exact hdisj (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 1#64
    (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide)
    (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) nvMem3 h3

private theorem nvBo : blocksPartOffset nvMem.read nvArgs = STORE_FIXED := by
  unfold blocksPartOffset u64At
  have hcongr : ∀ j < 8, nvMem.read (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
      nvMem1.read (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
    intro j hj
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; bv_omega
    have h3 : ¬Within (nvStore + STORE_FIXED) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; bv_omega
    have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (addr (nvStore + STORE_BLOCKS_OFFSET + j)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_BLOCKS_COUNT; bv_omega
    have heq4 : nvMem.read (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
        nvMem3.read (addr (nvStore + STORE_BLOCKS_OFFSET + j)) :=
      writeN_read_outside_within nvMem3 1#64 8 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)
        (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) _ h4
    have heq3 : nvMem3.read (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
        nvMem2.read (addr (nvStore + STORE_BLOCKS_OFFSET + j)) :=
      writeN_read_outside_within nvMem2 1#64 8 (nvStore + STORE_FIXED)
        (by unfold STORE_FIXED CONFIG_SIZE; decide) _ h3
    have heq2 : nvMem2.read (addr (nvStore + STORE_BLOCKS_OFFSET + j)) =
        nvMem1.read (addr (nvStore + STORE_BLOCKS_OFFSET + j)) :=
      writeN_read_outside_within nvMem1 1#64 8 (nvStore + STORE_BLOCKS_COUNT)
        (by unfold STORE_BLOCKS_COUNT; decide) _ h2
    exact heq4.trans (heq3.trans heq2)
  rw [readLE_congr nvMem.read nvMem1.read (nvStore + STORE_BLOCKS_OFFSET) 8 hcongr]
  have hle := readLE_write8 nvMem0 (nvStore + STORE_BLOCKS_OFFSET) (BitVec.ofNat 64 STORE_FIXED)
    (by unfold Fits STORE_BLOCKS_OFFSET; decide)
  change readLE (nvMem0.writeN (addr (nvStore + STORE_BLOCKS_OFFSET)) (BitVec.ofNat 64 STORE_FIXED) 8).read
    (nvStore + STORE_BLOCKS_OFFSET) 8 = STORE_FIXED
  rw [hle]
  unfold STORE_FIXED CONFIG_SIZE; decide

private theorem nvBc : blocksCount nvMem.read nvArgs = 1 := by
  unfold blocksCount u64At
  have hcongr : ∀ j < 8, nvMem.read (addr (nvStore + STORE_BLOCKS_COUNT + j)) =
      nvMem2.read (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
    intro j hj
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; bv_omega
    have h3 : ¬Within (nvStore + STORE_FIXED) 8 (addr (nvStore + STORE_BLOCKS_COUNT + j)) := by
      unfold Within STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; bv_omega
    have heq4 : nvMem.read (addr (nvStore + STORE_BLOCKS_COUNT + j)) =
        nvMem3.read (addr (nvStore + STORE_BLOCKS_COUNT + j)) :=
      writeN_read_outside_within nvMem3 1#64 8 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)
        (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) _ h4
    have heq3 : nvMem3.read (addr (nvStore + STORE_BLOCKS_COUNT + j)) =
        nvMem2.read (addr (nvStore + STORE_BLOCKS_COUNT + j)) :=
      writeN_read_outside_within nvMem2 1#64 8 (nvStore + STORE_FIXED)
        (by unfold STORE_FIXED CONFIG_SIZE; decide) _ h3
    exact heq4.trans heq3
  rw [readLE_congr nvMem.read nvMem2.read (nvStore + STORE_BLOCKS_COUNT) 8 hcongr]
  have hle := readLE_write8 nvMem1 (nvStore + STORE_BLOCKS_COUNT) 1#64
    (by unfold Fits STORE_BLOCKS_COUNT; decide)
  change readLE (nvMem1.writeN (addr (nvStore + STORE_BLOCKS_COUNT)) 1#64 8).read
    (nvStore + STORE_BLOCKS_COUNT) 8 = 1
  rw [hle]; decide

private theorem nvPar0 : nodeParent .mainnet nvMem.read nvArgs 0 = 1 := by
  unfold nodeParent blockNodeAddr blocksBase
  rw [nvBo, Nat.zero_mul, Nat.add_zero]
  unfold u64At
  have hle := readLE_write8 nvMem3 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 1#64
    (by unfold Fits STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide)
  change readLE (nvMem3.writeN (addr (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)) 1#64 8).read
    (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 = 1
  rw [hle]; decide

private theorem nvRoot0_ne_parentRoot0 :
    nodeParentRoot .mainnet nvMem.read nvArgs 0 ≠ nodeRoot .mainnet nvMem.read nvArgs 0 := by
  intro heq
  have h0 := congrArg (fun v : EthLib.Consensus.Root => v[0]) heq
  have haddr : blockNodeAddr .mainnet nvMem.read nvArgs 0 = nvStore + STORE_FIXED := by
    unfold blockNodeAddr blocksBase; rw [nvBo, Nat.zero_mul, Nat.add_zero]
  simp only [nodeParentRoot, nodeRoot, Vector.getElem_ofFn, byteAt, haddr,
    BLOCK_NODE_PARENT_ROOT, BLOCK_NODE_ROOT, Nat.add_zero] at h0
  have hb_root : nvMem.read (addr (nvStore + STORE_FIXED)) = 1#8 := by
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_FIXED)) := by
      unfold Within STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide
    have heq4 : nvMem.read (addr (nvStore + STORE_FIXED)) = nvMem3.read (addr (nvStore + STORE_FIXED)) :=
      writeN_read_outside_within nvMem3 1#64 8 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)
        (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) _ h4
    have hin := writeN_read_inside nvMem2 1#64 8 (nvStore + STORE_FIXED)
      (by unfold STORE_FIXED CONFIG_SIZE; decide) 0 (by decide)
    rw [heq4]
    simpa [nvMem3, Mem.writeSize] using hin
  have hb_pr : nvMem.read (addr (nvStore + STORE_FIXED + 32)) = 0#8 := by
    have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (nvStore + STORE_FIXED + 32)) := by
      unfold Within STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide
    have h3 : ¬Within (nvStore + STORE_FIXED) 8 (addr (nvStore + STORE_FIXED + 32)) := by
      unfold Within STORE_FIXED CONFIG_SIZE; decide
    have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (addr (nvStore + STORE_FIXED + 32)) := by
      unfold Within STORE_BLOCKS_COUNT STORE_FIXED CONFIG_SIZE; decide
    have h1 : ¬Within (nvStore + STORE_BLOCKS_OFFSET) 8 (addr (nvStore + STORE_FIXED + 32)) := by
      unfold Within STORE_BLOCKS_OFFSET STORE_FIXED CONFIG_SIZE; decide
    have heq4 : nvMem.read (addr (nvStore + STORE_FIXED + 32)) = nvMem3.read (addr (nvStore + STORE_FIXED + 32)) :=
      writeN_read_outside_within nvMem3 1#64 8 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)
        (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) _ h4
    have heq3 : nvMem3.read (addr (nvStore + STORE_FIXED + 32)) = nvMem2.read (addr (nvStore + STORE_FIXED + 32)) :=
      writeN_read_outside_within nvMem2 1#64 8 (nvStore + STORE_FIXED)
        (by unfold STORE_FIXED CONFIG_SIZE; decide) _ h3
    have heq2 : nvMem2.read (addr (nvStore + STORE_FIXED + 32)) = nvMem1.read (addr (nvStore + STORE_FIXED + 32)) :=
      writeN_read_outside_within nvMem1 1#64 8 (nvStore + STORE_BLOCKS_COUNT)
        (by unfold STORE_BLOCKS_COUNT; decide) _ h2
    have heq1 : nvMem1.read (addr (nvStore + STORE_FIXED + 32)) = nvMem0.read (addr (nvStore + STORE_FIXED + 32)) :=
      writeN_read_outside_within nvMem0 (BitVec.ofNat 64 STORE_FIXED) 8 (nvStore + STORE_BLOCKS_OFFSET)
        (by unfold STORE_BLOCKS_OFFSET; decide) _ h1
    rw [heq4, heq3, heq2, heq1]
    exact nvMem0_read_outside _ (by unfold STORE_FIXED CONFIG_SIZE; decide)
  rw [hb_root, hb_pr] at h0
  cases h0

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let regs : Regs :=
    ((((({} : Regs).set .rsp nvRsp).set .rdi (addr nvArgs.store)).set .rsi (addr nvArgs.node)).set
      .rdx (addr nvArgs.dependent_slot)).set .rcx (addr nvArgs.head)
  let cpu : Cpu := { regs := regs, rip := nvBase, flags := {}, mem := nvMem, ms := none }
  let auth : Authority :=
    { readable := fun _ => True
      writable := fun p => (p - (nvRsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - nvBase).toNat < bytes0.size }
  let e : Env :=
    { base := nvBase
      textSize := bytes0.size
      fetch := fetchAt bytes0 (instrAt .mainnet) nvBase
      loaded := bytesLoaded bytes0 nvBase
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hv : ⟨none, .mainnet, some .fulu, 0⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .mainnet, some .fulu, 0⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hretcan : canonical (nvMem.readSize .q nvRsp) = true := by
    have hcongr : ∀ j < 8, nvMem.read (addr (0x20008 + j)) = 0#8 := by
      intro j hj
      have haddr_lt : 0x20008 + j < 2 ^ 64 := by omega
      have h4 : ¬Within (nvStore + STORE_FIXED + BLOCK_NODE_PARENT) 8 (addr (0x20008 + j)) := by
        unfold Within nvStore STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr_lt]; omega
      have h3 : ¬Within (nvStore + STORE_FIXED) 8 (addr (0x20008 + j)) := by
        unfold Within nvStore STORE_FIXED CONFIG_SIZE
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr_lt]; omega
      have h2 : ¬Within (nvStore + STORE_BLOCKS_COUNT) 8 (addr (0x20008 + j)) := by
        unfold Within nvStore STORE_BLOCKS_COUNT
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr_lt]; omega
      have h1 : ¬Within (nvStore + STORE_BLOCKS_OFFSET) 8 (addr (0x20008 + j)) := by
        unfold Within nvStore STORE_BLOCKS_OFFSET
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr_lt]; omega
      have heq4 : nvMem.read (addr (0x20008 + j)) = nvMem3.read (addr (0x20008 + j)) :=
        writeN_read_outside_within nvMem3 1#64 8 (nvStore + STORE_FIXED + BLOCK_NODE_PARENT)
          (by unfold STORE_FIXED CONFIG_SIZE BLOCK_NODE_PARENT; decide) _ h4
      have heq3 : nvMem3.read (addr (0x20008 + j)) = nvMem2.read (addr (0x20008 + j)) :=
        writeN_read_outside_within nvMem2 1#64 8 (nvStore + STORE_FIXED)
          (by unfold STORE_FIXED CONFIG_SIZE; decide) _ h3
      have heq2 : nvMem2.read (addr (0x20008 + j)) = nvMem1.read (addr (0x20008 + j)) :=
        writeN_read_outside_within nvMem1 1#64 8 (nvStore + STORE_BLOCKS_COUNT)
          (by unfold STORE_BLOCKS_COUNT; decide) _ h2
      have heq1 : nvMem1.read (addr (0x20008 + j)) = nvMem0.read (addr (0x20008 + j)) :=
        writeN_read_outside_within nvMem0 (BitVec.ofNat 64 STORE_FIXED) 8 (nvStore + STORE_BLOCKS_OFFSET)
          (by unfold STORE_BLOCKS_OFFSET; decide) _ h1
      rw [heq4, heq3, heq2, heq1]
      exact nvMem0_read_outside _ (by
        intro hw
        have h1' : (addr (0x20008 + j) - nvBase).toNat = 0x10008 + j := by
          unfold addr nvBase
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt haddr_lt, Nat.mod_eq_of_lt (by decide : 0x10000 < 2 ^ 64)]
          omega
        omega)
    have hr0 := readSize_q_u64At nvMem nvMem.read 0x20008 (fun _ => rfl) (by unfold Fits; decide)
    have hz0 : nvMem.read (addr 0x20008) = 0#8 := hcongr 0 (by omega)
    have hz1 : nvMem.read (addr (0x20008 + 1)) = 0#8 := hcongr 1 (by omega)
    have hz2 : nvMem.read (addr (0x20008 + 1 + 1)) = 0#8 := hcongr 2 (by omega)
    have hz3 : nvMem.read (addr (0x20008 + 1 + 1 + 1)) = 0#8 := hcongr 3 (by omega)
    have hz4 : nvMem.read (addr (0x20008 + 1 + 1 + 1 + 1)) = 0#8 := hcongr 4 (by omega)
    have hz5 : nvMem.read (addr (0x20008 + 1 + 1 + 1 + 1 + 1)) = 0#8 := hcongr 5 (by omega)
    have hz6 : nvMem.read (addr (0x20008 + 1 + 1 + 1 + 1 + 1 + 1)) = 0#8 := hcongr 6 (by omega)
    have hz7 : nvMem.read (addr (0x20008 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) = 0#8 := hcongr 7 (by omega)
    have hle0 : u64At nvMem.read 0x20008 = 0 := by
      unfold u64At
      simp only [readLE, byteAt]
      rw [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7]
      decide
    have h0 : nvMem.readSize .q nvRsp = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      change (nvMem.readSize .q (addr 0x20008)).toNat = 0
      rw [hr0, hle0]
    rw [h0]; decide
  refine ⟨e, nvMem.read, nvArgs, ?_, ⟨⟨⟨_, hv, himg⟩, ?_, rfl⟩, ⟨_, hv, rfl, himg⟩⟩⟩
  · refine ⟨by decide, by unfold Fits STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBo]; unfold STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBo]; exact Nat.le_refl _,
      by unfold blocksBase; rw [nvBo, nvBc]; unfold Fits blockNodeSize STORE_FIXED CONFIG_SIZE; decide,
      by rw [nvBc]; decide,
      by rw [nvBc]; decide,
      by decide,
      fun i j hi hj hne => by rw [nvBc] at hi hj; omega,
      fun i hi => by
        rw [nvBc] at hi
        have : i = 0 := by omega
        subst this
        constructor
        · intro h; rw [nvPar0] at h; cases h
        · intro h; exact absurd h nvRoot0_ne_parentRoot0⟩
  · refine
      { valid := trivial
        loaded := nvLoad
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp [argsList, IsValidDependentRoot.argsList] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi4 : i < 4 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
            simp [e, cpu, regs, argsList, IsValidDependentRoot.argsList, sysvArgRegs,
              Regs.get_set_same, Regs.get_set_ne]
        direction := rfl
        aligned := by
          have h : e.cpu.regs.get .rsp = nvRsp := by
            simp [e, cpu, regs, Regs.get_set_same, Regs.get_set_ne]
          rw [h]; decide
        stackFits := by
          have h : e.cpu.regs.get .rsp = nvRsp := by
            simp [e, cpu, regs, Regs.get_set_same, Regs.get_set_ne]
          rw [h]; change 8 ≤ nvRsp.toNat + 8 ∧ nvRsp.toNat + 8 ≤ 2 ^ 64; decide
        returnCanonical := hretcan
        stackApart := fun p hp => by
          have hp' : (p - 0x20008#64).toNat < 8 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
              e, cpu, regs, nvRsp] using hp
          have hp_nat : 0x20008 ≤ p.toNat ∧ p.toNat < 0x20010 := by bv_omega
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x10000#64).toNat < 60
            bv_omega
          · intro hread
            rcases hread with h1 | h2
            · change Within nvStore STORE_FIXED p at h1
              unfold Within nvStore STORE_FIXED CONFIG_SIZE at h1; omega
            · change Within (blocksBase nvMem.read nvArgs) (blocksCount nvMem.read nvArgs * blockNodeSize .mainnet) p at h2
              unfold blocksBase at h2; rw [nvBo, nvBc] at h2
              unfold Within nvArgs nvStore STORE_FIXED CONFIG_SIZE at h2; dsimp only [blockNodeSize] at h2; omega
          · intro hf; cases hf
        dataApart := fun p hp => by cases hp
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => by cases hw }

end Lantern.X86_64.lantern_is_valid_dependent_root
