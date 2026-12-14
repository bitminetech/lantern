import LanternReference.UpdateCheckpoints
import LanternReference.OnTickPerSlot
import LanternModels.X86_64.lantern_update_checkpointsImage
import LanternModels.X86_64.lantern_on_tick_per_slotImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_update_checkpoints.Equal
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_on_tick_per_slot` (`fork` object, 95 bytes, presets `mainnet`
and `minimal`, all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`),
composing `Lantern.X86_64.lantern_update_checkpoints.equal` across the tail jump at `+0x59`.
-/
namespace Lantern.X86_64.lantern_on_tick_per_slot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_on_tick_per_slot
open Lantern.Reference
open Lantern.Reference.OnTickPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

private abbrev X64Run := Lantern.Models.X86_64.Run
open Lantern.X86_64.lantern_update_checkpoints (fnDataAccesses fnAccessOf fnAccessList fnDataBytes fnProject fnExec)
private abbrev ucBytes := Lantern.Models.X86_64.lantern_update_checkpoints.bytes0
private abbrev ucInstrAt := Lantern.X86_64.lantern_update_checkpoints.instrAt

abbrev spec := Lantern.Reference.OnTickPerSlot.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.OnTickPerSlot.argsList a

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 43

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def linkedBytes (p : Preset) (disp : Val) : ByteArray :=
  ByteArray.mk #[
    0x48, 0x8b, 0x47, 0x08, 0x48, 0x2b, 0x47, 0x10, 0x72, 0x54, 0x31, 0xd2, 0x48, 0xf7, 0xb7, 0xa0,
    0x01, 0x00, 0x00, 0x48, 0x89, 0xc1, 0x48, 0x89, 0x77, 0x08, 0x48, 0x8b, 0x47, 0x08, 0x48, 0x2b,
    0x47, 0x10, 0x72, 0x3a, 0x31, 0xd2, 0x48, 0xf7, 0xb7, 0xa0, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8,
    0x76, 0x2c, 0x66, 0x0f, 0xef, 0xc0, 0xf3, 0x0f, 0x7f, 0x87, 0xb8, 0x00, 0x00, 0x00, 0xf3, 0x0f,
    0x7f, 0x87, 0xc8, 0x00, 0x00, 0x00, 0x48, 0xa9,
    (if p = .mainnet then 0x1f else 0x07), 0x00, 0x00, 0x00,
    0x75, 0x10, 0x48, 0x8d, 0x77, 0x68, 0x48, 0x8d, 0x97, 0x90, 0x00, 0x00, 0x00,
    0xe9,
    UInt8.ofNat disp.toNat,
    UInt8.ofNat (disp.toNat >>> 8),
    UInt8.ofNat (disp.toNat >>> 16),
    UInt8.ofNat (disp.toNat >>> 24),
    0xc3
  ]

private theorem linkedBytes_size (p : Preset) (disp : Val) : (linkedBytes p disp).size = 95 := by
  cases p <;> rfl

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 95 := by
  cases p <;> decide

private theorem ucBytes_size : ucBytes.size = 77 := by decide

private abbrev i00 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 8#64 }), 4⟩
private abbrev i04 : Instr := ⟨.bin .sub .q (.reg .rax) (.mem { base := some .rdi, disp := 16#64 }), 4⟩
private abbrev i08 : Instr := ⟨.jcc .b 0x54#64, 2⟩
private abbrev i0a : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private abbrev i0c : Instr := ⟨.muldiv .div .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩
private abbrev i13 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
private abbrev i16 : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := 8#64 }) (.reg .rsi), 4⟩
private abbrev i1a : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 8#64 }), 4⟩
private abbrev i1e : Instr := ⟨.bin .sub .q (.reg .rax) (.mem { base := some .rdi, disp := 16#64 }), 4⟩
private abbrev i22 : Instr := ⟨.jcc .b 0x3a#64, 2⟩
private abbrev i24 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private abbrev i26 : Instr := ⟨.muldiv .div .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩
private abbrev i2d : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
private abbrev i30 : Instr := ⟨.jcc .be 0x2c#64, 2⟩
private abbrev i32 : Instr := ⟨.vbin .xor .x0 .x0, 4⟩
private abbrev i36 : Instr := ⟨.vstore .dqu { base := some .rdi, disp := 0xb8#64 } .x0, 8⟩
private abbrev i3e : Instr := ⟨.vstore .dqu { base := some .rdi, disp := 0xc8#64 } .x0, 8⟩
private abbrev i46 (p : Preset) : Instr :=
  ⟨.bin .test .q (.reg .rax) (.imm (if p = .mainnet then 0x1f#64 else 0x07#64)), 6⟩
private abbrev i4c : Instr := ⟨.jcc .ne 0x10#64, 2⟩
private abbrev i4e : Instr := ⟨.lea .q .rsi { base := some .rdi, disp := 0x68#64 }, 4⟩
private abbrev i52 : Instr := ⟨.lea .q .rdx { base := some .rdi, disp := 0x90#64 }, 7⟩
private def i59 (disp : Val) : Instr := ⟨.jmp (.rel disp), 5⟩
private abbrev i5e : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) (disp : Val) (off : Nat) : Option Instr :=
  match off with
  | 0  => some i00
  | 4  => some i04
  | 8  => some i08
  | 10 => some i0a
  | 12 => some i0c
  | 19 => some i13
  | 22 => some i16
  | 26 => some i1a
  | 30 => some i1e
  | 34 => some i22
  | 36 => some i24
  | 38 => some i26
  | 45 => some i2d
  | 48 => some i30
  | 50 => some i32
  | 54 => some i36
  | 62 => some i3e
  | 70 => some (i46 p)
  | 76 => some i4c
  | 78 => some i4e
  | 82 => some i52
  | 89 => some (i59 disp)
  | 94 => some i5e
  | _  => none

def combinedFetch (p : Preset) (disp callerBase calleeBase : Val) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes p disp) (instrAt p disp) callerBase s with
  | some i => some i
  | none => fetchAt ucBytes ucInstrAt calleeBase s

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  e.textSize = (presetBytes p).size ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ calleeBase : Val,
    let disp := calleeBase - (e.base + 94#64)
    disp = (disp.setWidth 32).signExtend 64 ∧
    canonical calleeBase = true ∧
    (∀ q, (q - calleeBase).toNat < ucBytes.size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, code e q → ¬((q - calleeBase).toNat < ucBytes.size)) ∧
    e.fetch = combinedFetch p disp e.base calleeBase ∧
    e.loaded = (fun mem => bytesLoaded (linkedBytes p disp) e.base mem ∧
      bytesLoaded ucBytes calleeBase mem)

def fixEnv (e : Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with
    admissible := fun e m a =>
      HasCalleePreset e a.preset ∧
      Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m ∧
      e.bound = spec.stackBound .x86_64 m a
    exec := fnExec }

/-! ## Helpers & Step Lemmas -/

private theorem store_fixed_eq : STORE_FIXED = 2224 := rfl
private theorem uc_store_fixed_eq : UpdateCheckpoints.STORE_FIXED = 2224 := rfl

private theorem instrAt_lt {p : Preset} {disp : Val} {off : Nat} {ins : Instr}
    (h : instrAt p disp off = some ins) : off < 95 := by
  unfold instrAt at h
  split at h <;> first | exact (by decide) | cases h

private theorem ucInstrAt_lt {off : Nat} {ins : Instr}
    (h : ucInstrAt off = some ins) : off < 77 := by
  dsimp only [ucInstrAt] at h
  unfold Lantern.X86_64.lantern_update_checkpoints.instrAt at h
  split at h
  · exact by omega
  · split at h
    · omega
    · split at h
      · omega
      · split at h
        · omega
        · split at h
          · omega
          · cases h

private theorem closes_append_nonret {d : Nat} {t1 t2 : List (Val × Instr)}
    (hnr : ∀ x ∈ t1, isReturn x.2 = false ∧ isCall x.2 = false)
    (hcl : closes d t2 = true) :
    closes d (t1 ++ t2) = true := by
  induction t1 with
  | nil => exact hcl
  | cons x xs ih =>
    have hx := hnr x (by simp)
    have hxs : ∀ y ∈ xs, isReturn y.2 = false ∧ isCall y.2 = false := fun y hy => hnr y (by simp [hy])
    simp [closes, hx.1, hx.2, ih hxs]

private theorem fetchAt_caller (p : Preset) (disp callerBase calleeBase : Val) (s : Cpu)
    (off : Nat) (ins : Instr)
    (hload : bytesLoaded (linkedBytes p disp) callerBase s.mem)
    (hrip : s.rip = callerBase + BitVec.ofNat 64 off)
    (hins : instrAt p disp off = some ins)
    (hfit : off + ins.len ≤ 95) :
    combinedFetch p disp callerBase calleeBase s = some ins := by
  have hfc := fetchAt_of_loaded (linkedBytes p disp) (instrAt p disp) callerBase s off ins
    hload hrip hins (by rw [linkedBytes_size]; exact hfit) (by omega)
  simp [combinedFetch, hfc]

private theorem fetchAt_callee_lift (p : Preset) (disp callerBase calleeBase : Val)
    (hdisj : ∀ q, (q - callerBase).toNat < 95 → ¬((q - calleeBase).toNat < 77))
    (s : Cpu) (ins : Instr)
    (hf : fetchAt ucBytes ucInstrAt calleeBase s = some ins) :
    combinedFetch p disp callerBase calleeBase s = some ins := by
  have hmemC : (s.rip - calleeBase).toNat < ucBytes.size := by
    unfold fetchAt at hf; dsimp only at hf
    cases hi : ucInstrAt (s.rip - calleeBase).toNat with
    | none => rw [hi] at hf; cases hf
    | some ins' => rw [ucBytes_size]; exact ucInstrAt_lt hi
  have hncode : ¬((s.rip - callerBase).toNat < (linkedBytes p disp).size) := by
    rw [linkedBytes_size]; rw [ucBytes_size] at hmemC
    exact fun hc => hdisj s.rip hc hmemC
  have hcallerNone : fetchAt (linkedBytes p disp) (instrAt p disp) callerBase s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt p disp (s.rip - callerBase).toNat with
    | none => rfl
    | some ins' =>
      exfalso; apply hncode; rw [linkedBytes_size]; exact instrAt_lt hi
  simp [combinedFetch, hcallerNone, hf]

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

private theorem step_mov_mr (base : GPR) (disp : Val) (src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.mem { base := some base, disp := disp }) (.reg src), len⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeSize .q (s.regs.get base + disp) (s.regs.get src) ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem { base := some base, disp := disp }) (.reg src), len⟩ s =
      (s.writeMem .q (s.regs.get base + disp) (s.getReg .q src)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_mov_rr (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get dst = s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_reg .q dst src (s := s) (len := len) (by simp [Live, hlive])
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView, getReg_q]
  · intro g hg; simp [regs_set_ne _ dst g hg.symm]

private theorem step_sub_rm (dst base : GPR) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let a := s.regs.get dst
    let b := s.mem.readSize .q (s.regs.get base + disp)
    let s' := X86.step ⟨.bin .sub .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (a.toNat < b.toNat) ∧
    s'.regs.get dst = a - b ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .sub .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s =
      let a := s.getReg .q dst
      let b := s.mem.readSize .q (s.regs.get base + disp)
      ((s.setReg .q dst (Flags.subResult .q a b)).setFlags (Flags.sub .q a b s.flags)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.sub, Flags.subCF, uval_q, getReg_q]
  · dsimp only; rw [Cpu.setRip_regs]; simp [Cpu.setFlags, setReg_q_same, Flags.subResult, getReg_q]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setFlags, Cpu.setReg, regs_set_ne _ dst g hg.symm]

private theorem step_xor_edx (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0a s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rdx = 0#64 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0a s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx))
        s.undefBit.1 s.flags)).setReg .d .rdx
        (Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rdx g hg.symm]

private theorem step_divq (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64)
    (hdnz : s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64) ≠ 0#64) :
    let d := s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)
    let s' := X86.step i0c s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / d.toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 7#64) (.mem { base := some .rdi, disp := 0x1a0#64 }) =
      s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64) := by
    simp [Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset]
  have hcnz : (s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)).toNat ≠ 0 := by
    intro h0; apply hdnz; apply BitVec.eq_of_toNat_eq; simpa using h0
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 7#64) (.mem { base := some .rdi, disp := 0x1a0#64 })) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)).toNat)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step i0c s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 7#64) (.mem { base := some .rdi, disp := 0x1a0#64 })) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 7#64)) := by
    simp [X86.step, hstop, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, regs_set_ne _ .rdx .rax (by decide)]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, regs_set_ne _ .rdx g hg2.symm,
      regs_set_ne _ .rax g hg1.symm]

private theorem step_cmp_rr (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .cmp .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get dst = s.regs.get src) ∧
    s'.flags.cf = decide ((s.regs.get dst).toNat < (s.regs.get src).toNat) ∧
    s'.regs = s.regs := by
  have h := step_cmp_reg_reg .q dst src (s := s) (len := len) (by simp [Live, hlive])
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, getReg_q, trunc_q]
    by_cases h1 : s.regs.get dst = s.regs.get src
    · rw [h1, BitVec.sub_self]; simp
    · have hnz : s.regs.get dst - s.regs.get src ≠ 0#64 := by intro hsub; apply h1; bv_omega
      simp [hnz, h1]
  · simp [Flags.sub, Flags.subCF, getReg_q, uval_q]
  · rfl

private theorem step_cmp_rm (dst base : GPR) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let rhs := s.mem.readSize .q (s.regs.get base + disp)
    let s' := X86.step ⟨.bin .cmp .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get dst = rhs) ∧
    s'.flags.cf = decide ((s.regs.get dst).toNat < rhs.toNat) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.reg dst) (.mem { base := some base, disp := disp }), len⟩ s =
      let a := s.getReg .q dst
      let b := s.mem.readSize .q (s.regs.get base + disp)
      ((s.setFlags (Flags.sub .q a b s.flags)).setRip (s.rip + BitVec.ofNat 64 len)) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, getReg_q, trunc_q]
    by_cases h1 : s.regs.get dst = s.mem.readSize .q (s.regs.get base + disp)
    · rw [h1, BitVec.sub_self]; simp
    · have hnz : s.regs.get dst - s.mem.readSize .q (s.regs.get base + disp) ≠ 0#64 := by
        intro hsub; apply h1; bv_omega
      simp [hnz, h1]
  · simp [Flags.sub, Flags.subCF, getReg_q, uval_q]

private theorem step_test_imm (r : GPR) (imm : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .test .q (.reg r) (.imm imm), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide ((s.regs.get r &&& imm) = 0#64) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .test .q (.reg r) (.imm imm), len⟩ s =
      (s.undefBit.2.setFlags (Flags.logic .q (Value.trunc .q (s.getReg .q r &&& Value.trunc .q imm))
        s.undefBit.1 s.flags)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, by simp [Cpu.setRip, Cpu.setFlags, Cpu.undefBit]⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.logic, Flags.fromResult, Value.isZero,
    trunc_q, getReg_q]
  rfl

private theorem step_jcc_taken (c : Cc) (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hev : c.eval s.flags = true) (hcan : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jcc c d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + d ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have h := step_jcc c d (len := len) hlive (fun _ => hcan)
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_jcc_not (c : Cc) (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hev : c.eval s.flags = false) :
    let s' := X86.step ⟨.jcc c d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have h := step_jcc c d (len := len) hlive (fun h => by simp [hev] at h)
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_pxor_x0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i32 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.flags = s.flags ∧
    s'.rip = s.rip + 4#64 ∧ s'.getXmm .x0 = 0#128 := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i32 s =
      (s.setXmm .x0 (s.getXmm .x0 ^^^ s.getXmm .x0)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, vbinFlags, VBinKind.isMinMax, vbinApply,
      show (VBinKind.xor == VBinKind.minps) = false from rfl,
      show (VBinKind.xor == VBinKind.maxps) = false from rfl]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_⟩
  simp [Cpu.getXmm, Cpu.setRip, Cpu.setXmm, BitVec.xor_self]

private theorem step_vload_dqu {s : Cpu} {len : Nat} (d : XmmReg) (ea : Ea)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.vload .dqu d ea, len⟩ s =
      { s with xmm := s.xmm.set d (s.readMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len))),
               rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, Cpu.setXmm, Cpu.setRip, Op.lockIllegal, Op.anyLocked,
    Op.lockable, VMovKind.aligned]

private theorem step_vstore_dqu {s : Cpu} {len : Nat} (ea : Ea) (r : XmmReg)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.vstore .dqu ea r, len⟩ s =
      { (s.writeMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.getXmm r)) with
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable,
    VMovKind.aligned]

private theorem step_vstore_zero (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hx0 : s.getXmm .x0 = 0#128) :
    let a := s.regs.get .rdi + disp
    let s' := X86.step ⟨.vstore .dqu { base := some .rdi, disp := disp } .x0, len⟩ s
    s'.ms = none ∧ s'.regs = s.regs ∧ s'.flags = s.flags ∧ s'.xmm = s.xmm ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.mem = (s.mem.writeN a 0#64 8).writeN (a + 8) 0#64 8 := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hlo : ((0#128 : BitVec 128).setWidth 64) = 0#64 := by decide
  have heq : X86.step ⟨.vstore .dqu { base := some .rdi, disp := disp } .x0, len⟩ s =
      { (s.writeMem128 (s.regs.get .rdi + disp) 0#128) with rip := s.rip + BitVec.ofNat 64 len } := by
    simp [X86.step, hstop, Op.lockIllegal, Op.anyLocked, Op.lockable, VMovKind.aligned,
      Ea.addr, Ea.offset, hx0, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_⟩
  simp [Cpu.writeMem128, Cpu.writeMem, Mem.writeSize, Size.bytes, hlo]

private theorem step_lea_disp (dst base : GPR) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.lea .q dst { base := some base, disp := disp }, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get dst = s.regs.get base + disp ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_lea .q dst { base := some base, disp := disp } (len := len) hlive rfl
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Ea.offset, Value.writeView]
  · intro g hg; simp [regs_set_ne _ dst g hg.symm]

private theorem step_jmp_rel (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    let s' := X86.step ⟨.jmp (.rel disp), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + disp ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.jmp (.rel disp), len⟩ s =
      { s with rip := s.rip + BitVec.ofNat 64 len + disp } := by
    simp [X86.step, hstop, Cpu.setRipChecked, hcan]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_ret_plain (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i5e s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i5e s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem test_mask_mod_iff (p : Preset) (x : Val) :
    (x &&& (if p = .mainnet then 0x1f#64 else 0x07#64) = 0#64) ↔
      x.toNat % slotsPerEpoch p = 0 := by
  have hmod : (x &&& (if p = .mainnet then 0x1f#64 else 0x07#64)).toNat =
      x.toNat % slotsPerEpoch p := by
    cases p
    · change (x &&& (2 ^ 5 - 1 : Val)).toNat = x.toNat % 32
      rw [BitVec.toNat_and]
      have h31 : ((2 ^ 5 - 1 : Val)).toNat = 2 ^ 5 - 1 := by decide
      rw [h31, Nat.and_two_pow_sub_one_eq_mod]
    · change (x &&& (2 ^ 3 - 1 : Val)).toNat = x.toNat % 8
      rw [BitVec.toNat_and]
      have h7 : ((2 ^ 3 - 1 : Val)).toNat = 2 ^ 3 - 1 := by decide
      rw [h7, Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h; have h' := congrArg BitVec.toNat h; simpa [hmod] using h'
  · intro h; apply BitVec.eq_of_toNat_eq; simpa [hmod] using h

private theorem writeSize_q_bytesLoaded {mem : Mem} {base : Val} {bs : ByteArray}
    (hsz : bs.size < 2 ^ 64)
    (hload : bytesLoaded bs base mem) (aNat : Nat) (v : Val) (hfit : Fits aNat 8)
    (hdisj : ∀ p, Within aNat 8 p → ¬((p - base).toNat < bs.size)) :
    bytesLoaded bs base (mem.writeSize .q (addr aNat) v) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hnot : ¬Within aNat 8 (base + BitVec.ofNat 64 k.val) := by
    intro hw
    apply hdisj _ hw
    have hk64 : k.val < 2 ^ 64 := Nat.lt_trans k.isLt hsz
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
    exact k.isLt
  rw [Mem.writeSize, Size.bytes, writeN_read_outside_within mem v 8 aNat hfit _ hnot]
  exact (hload.2 k).2

private theorem writeN_zero_bytesLoaded {mem : Mem} {base : Val} {bs : ByteArray}
    (hsz : bs.size < 2 ^ 64)
    (hload : bytesLoaded bs base mem) (aNat : Nat) (hfit : Fits aNat 8)
    (hdisj : ∀ p, Within aNat 8 p → ¬((p - base).toNat < bs.size)) :
    bytesLoaded bs base (mem.writeN (addr aNat) 0#64 8) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hnot : ¬Within aNat 8 (base + BitVec.ofNat 64 k.val) := by
    intro hw
    apply hdisj _ hw
    have hk64 : k.val < 2 ^ 64 := Nat.lt_trans k.isLt hsz
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
    exact k.isLt
  rw [writeN_read_outside_within mem 0#64 8 aNat hfit _ hnot]
  exact (hload.2 k).2

private theorem writeN_zero_mem_agrees {mem : Mem} (a : Nat) (hfit : Fits a 8) :
    ∀ i < 8, (mem.writeN (addr a) 0#64 8).read (addr (a + i)) = 0#8 := by
  intro i hi
  rw [writeN_read_inside mem 0#64 8 a hfit i hi]
  have hsh : (0#64 : Val) >>> (8 * i) = 0#64 := by simp
  rw [hsh]; rfl

private theorem holdsU64_of_writeSize_q (mem : Mem) (a : Nat) (v : Val) (hfit : Fits a 8) :
    HoldsU64 (mem.writeSize .q (addr a) v).read a v.toNat := by
  refine ⟨v.isLt, ?_⟩
  unfold u64At
  rw [Mem.writeSize, Size.bytes, readLE_write8 mem a v hfit]

private theorem readN_eq_of_pointwise (m1 m2 : Mem) :
    ∀ n a, (∀ j < n, m1.read (a + BitVec.ofNat 64 j) = m2.read (a + BitVec.ofNat 64 j)) →
      m1.readN a n = m2.readN a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have h0 : m1.read a = m2.read a := by simpa using h 0 (by omega)
    have htl := readN_eq_of_pointwise m1 m2 n (a + 1) fun j hj => by
      have h1 := h (j + 1) (by omega)
      rwa [show a + BitVec.ofNat 64 (j + 1) = a + 1 + BitVec.ofNat 64 j by
        rw [BitVec.add_assoc]; congr 1; rw [show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]; congr 1; omega] at h1
    rw [Mem.readN, Mem.readN, h0, htl]

private theorem readSize_q_eq_of_pointwise (m1 m2 : Mem) (a : Val)
    (h : ∀ j < 8, m1.read (a + BitVec.ofNat 64 j) = m2.read (a + BitVec.ofNat 64 j)) :
    m1.readSize .q a = m2.readSize .q a :=
  readN_eq_of_pointwise m1 m2 8 a h

private theorem readLE_eq_of_pointwise (m1 m2 : Lantern.Reference.Memory) :
    ∀ w a, (∀ j < w, m1 (addr (a + j)) = m2 (addr (a + j))) → readLE m1 a w = readLE m2 a w
  | 0, _, _ => rfl
  | w + 1, a, h => by
    have h0 : byteAt m1 a = byteAt m2 a := by
      have hb := h 0 (by omega)
      simp only [Nat.add_zero] at hb
      exact congrArg (fun b => (⟨b⟩ : UInt8)) hb
    have htl := readLE_eq_of_pointwise m1 m2 w (a + 1) fun j hj => by
      have h1 := h (j + 1) (by omega)
      rwa [show a + (j + 1) = a + 1 + j by omega] at h1
    simp [readLE, h0, htl]

private theorem fnDataBytes_append (e : Env) (b : Bool) (l1 l2 : List (Cpu × Instr)) :
    fnDataBytes e b (l1 ++ l2) = fnDataBytes e b l1 ++ fnDataBytes e b l2 := by
  simp [fnDataBytes, fnAccessList]

private theorem fnDataBytes_ret_nil (e : Env) (s : Cpu)
    (hbound : 8 ≤ e.bound) (hbound_lt : e.bound < 2 ^ 64)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    fnDataBytes e false [(s, i5e)] = [] := by
  simpa [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, accessOf, i5e] using
    (ret_accesses_filtered e s i5e rfl hbound hbound_lt hrsp).1

private theorem fnDataBytes_ret_write_nil (e : Env) (s : Cpu) :
    fnDataBytes e true [(s, i5e)] = [] := by
  rfl

private theorem closes_prefix_step {d : Nat} {x : Val × Instr} {rest : List (Val × Instr)}
    (hnr : isReturn x.2 = false) (hnc : isCall x.2 = false) (hcl : closes d rest = true) :
    closes d (x :: rest) = true := by
  simp [closes, hnr, hnc, hcl]

private theorem stackUse_foldl_const (e : Env) {obs : List (Cpu × Instr)}
    (hrsp0 : ∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) :
    ∀ acc, obs.foldl (fun a x => max a (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat) acc =
      if obs.isEmpty then acc else max acc 8 := by
  induction obs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    have hx := hrsp0 x (by simp)
    have hxs : ∀ y ∈ xs, y.1.regs.get .rsp = e.cpu.regs.get .rsp := fun y hy => hrsp0 y (by simp [hy])
    have hval : (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8 := by
      rw [hx]; have h8 : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
      rw [h8]; decide
    simp only [List.foldl_cons, hval, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [ih hxs]
    cases xs with
    | nil => simp
    | cons y ys => simp [Nat.max_assoc]

/-! ## `lantern_update_checkpoints` Trace Shape (for `PublicTrace` with arbitrary `calleeBase`) -/

private def ucPubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) && !(decide (code e p))

private abbrev uc_rMov (src : GPR) : Instr := ⟨.mov .q (.reg .r10) (.mem { base := some src, disp := 0#64 }), 3⟩
private abbrev uc_rCmp : Instr := ⟨.bin .cmp .q (.reg .r10) (.mem { base := some .rax, disp := 0#64 }), 3⟩
private abbrev uc_rJbe : Instr := ⟨.jcc .be 0x1a#64, 2⟩
private abbrev uc_rVl0 (src : GPR) : Instr := ⟨.vload .dqu .x0 { base := some src }, 4⟩
private abbrev uc_rVl1 (src : GPR) : Instr := ⟨.vload .dqu .x1 { base := some src, disp := 0x10#64 }, 5⟩
private abbrev uc_rVs0 : Instr := ⟨.vstore .dqu { base := some .rax } .x0, 4⟩
private abbrev uc_rVs1 : Instr := ⟨.vstore .dqu { base := some .rax, disp := 0x10#64 } .x1, 5⟩
private abbrev uc_rMtail (src : GPR) : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some src, disp := 0x20#64 }), 4⟩
private abbrev uc_rStail : Instr := ⟨.mov .q (.mem { base := some .rax, disp := 0x20#64 }) (.reg .r11), 4⟩

private theorem uc_raise_trace (e_caller : Env) (calleeBase : Val) (s : Cpu)
    (srcReg : GPR) (baseOff dstAddr srcAddr : Nat)
    (hblock : baseOff = 4 ∧ srcReg = .rsi ∨ baseOff = 42 ∧ srcReg = .rdx)
    (hlive : s.ms = none)
    (hrip : s.rip = calleeBase + BitVec.ofNat 64 baseOff)
    (hrax : s.regs.get .rax = addr dstAddr)
    (hsrc : s.regs.get srcReg = addr srcAddr)
    (hDstFit : Fits dstAddr 40)
    (hSrcFit : Fits srcAddr 40)
    (hload : bytesLoaded ucBytes calleeBase s.mem)
    (hDstDisjCallee : ∀ p, Within dstAddr 40 p → ¬((p - calleeBase).toNat < 77)) :
    ∃ f trace,
      X64Run (fetchAt ucBytes ucInstrAt calleeBase) s trace f ∧
      f.ms = none ∧
      f.rip = calleeBase + BitVec.ofNat 64 (baseOff + 34) ∧
      f.regs.get .rdi = s.regs.get .rdi ∧
      f.regs.get .rdx = s.regs.get .rdx ∧
      f.regs.get .rsp = s.regs.get .rsp ∧
      bytesLoaded ucBytes calleeBase f.mem ∧
      (∀ p, ¬Within dstAddr 40 p → f.mem.read p = s.mem.read p) ∧
      (∀ x ∈ trace, isReturn x.2 = false ∧ isCall x.2 = false) ∧
      fnDataBytes e_caller false (observe s (trace.map Prod.snd)) =
        (if u64At s.mem.read dstAddr < u64At s.mem.read srcAddr then
          ((List.range 8).map (fun j => addr (srcAddr + j)) ++
           (List.range 8).map (fun j => addr (dstAddr + j)) ++
           (List.range 16).map (fun j => addr (srcAddr + j)) ++
           (List.range 16).map (fun j => addr (srcAddr + 16 + j)) ++
           (List.range 8).map (fun j => addr (srcAddr + 32 + j))).filter (ucPubFilter e_caller)
        else
          ((List.range 8).map (fun j => addr (srcAddr + j)) ++
           (List.range 8).map (fun j => addr (dstAddr + j))).filter (ucPubFilter e_caller)) ∧
      fnDataBytes e_caller true (observe s (trace.map Prod.snd)) =
        (if u64At s.mem.read dstAddr < u64At s.mem.read srcAddr then
          ((List.range 16).map (fun j => addr (dstAddr + j)) ++
           (List.range 16).map (fun j => addr (dstAddr + 16 + j)) ++
           (List.range 8).map (fun j => addr (dstAddr + 32 + j))).filter (ucPubFilter e_caller)
        else []) ∧
      calls e_caller (observe s (trace.map Prod.snd)) = [] ∧
      trace.length = (if u64At s.mem.read dstAddr < u64At s.mem.read srcAddr then 9 else 3) := by
  have hSrcNe : srcReg ≠ .rax ∧ srcReg ≠ .r10 ∧ srcReg ≠ .r11 ∧ srcReg ≠ .rsp := by
    rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have hDstFit0 : Fits dstAddr 8 := by unfold Fits at hDstFit ⊢; omega
  have hDstFit16 : Fits (dstAddr + 16) 8 := by unfold Fits at hDstFit ⊢; omega
  have hDstFit24 : Fits (dstAddr + 24) 8 := by unfold Fits at hDstFit ⊢; omega
  have hDstFit32 : Fits (dstAddr + 32) 8 := by unfold Fits at hDstFit ⊢; omega
  have hSrcFit0 : Fits srcAddr 8 := by unfold Fits at hSrcFit ⊢; omega
  have hf_at : ∀ k (ins : Instr), ucInstrAt (baseOff + k) = some ins → baseOff + k + ins.len ≤ 77 →
      ∀ st, st.rip = calleeBase + BitVec.ofNat 64 (baseOff + k) → bytesLoaded ucBytes calleeBase st.mem →
      fetchAt ucBytes ucInstrAt calleeBase st = some ins := by
    intro k ins hins hfit st hst hld
    exact fetchAt_of_loaded ucBytes ucInstrAt calleeBase st (baseOff + k) ins hld hst hins
      (by rw [ucBytes_size]; exact hfit) (by omega)
  have hins0 : ucInstrAt (baseOff + 0) = some (uc_rMov srcReg) := by
    rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hins3 : ucInstrAt (baseOff + 3) = some uc_rCmp := by
    rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hins6 : ucInstrAt (baseOff + 6) = some uc_rJbe := by
    rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hfit0 : baseOff + 0 + (uc_rMov srcReg).len ≤ 77 := by
    rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hfit3 : baseOff + 3 + uc_rCmp.len ≤ 77 := by
    rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hfit6 : baseOff + 6 + uc_rJbe.len ≤ 77 := by
    rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hf0 := hf_at 0 (uc_rMov srcReg) hins0 hfit0 s hrip hload
  let s1 := X86.step (uc_rMov srcReg) s
  obtain ⟨hlive1, hmem1, hrip1, _, hr10_1, hreg1⟩ := step_mov_rm .r10 srcReg 0#64 3 s hlive
  have hrip1' : s1.rip = calleeBase + BitVec.ofNat 64 (baseOff + 3) := by
    change (X86.step _ s).rip = _; rw [hrip1, hrip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload1 : bytesLoaded ucBytes calleeBase s1.mem := by
    change bytesLoaded ucBytes calleeBase (X86.step _ s).mem; rw [hmem1]; exact hload
  have hf3 := hf_at 3 uc_rCmp hins3 hfit3 s1 hrip1' hload1
  let s2 := X86.step uc_rCmp s1
  obtain ⟨hlive2, hmem2, hrip2, _, hzf2, hcf2, hreg2⟩ := step_cmp_rm .r10 .rax 0#64 3 s1 hlive1
  have hrip2' : s2.rip = calleeBase + BitVec.ofNat 64 (baseOff + 6) := by
    change (X86.step _ s1).rip = _; rw [hrip2, hrip1', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload2 : bytesLoaded ucBytes calleeBase s2.mem := by
    change bytesLoaded ucBytes calleeBase (X86.step _ s1).mem; rw [hmem2]; exact hload1
  have hf6 := hf_at 6 uc_rJbe hins6 hfit6 s2 hrip2' hload2
  have hs1_rax : s1.regs.get .rax = addr dstAddr := by change (X86.step _ s).regs.get .rax = _; rw [hreg1 .rax (by decide), hrax]
  have hs2_r10 : s2.regs.get .r10 = s.mem.readSize .q (addr srcAddr) := by
    change (X86.step _ s1).regs.get .r10 = _
    rw [hreg2, hr10_1, hsrc]; simp
  have hs2_rax : s2.regs.get .rax = addr dstAddr := by
    change (X86.step _ s1).regs.get .rax = _
    rw [hreg2, hs1_rax]
  have hs2_mem : s2.mem = s.mem := by
    change (X86.step _ s1).mem = _
    rw [hmem2]; exact hmem1
  have hnew_nat : (s.mem.readSize .q (addr srcAddr)).toNat = u64At s.mem.read srcAddr :=
    readSize_q_u64At s.mem s.mem.read srcAddr (fun _ => rfl) hSrcFit0
  have hold_nat : (s.mem.readSize .q (addr dstAddr)).toNat = u64At s.mem.read dstAddr :=
    readSize_q_u64At s.mem s.mem.read dstAddr (fun _ => rfl) hDstFit0
  have heval_be : (Cc.be.eval s2.flags) =
      decide (u64At s.mem.read srcAddr ≤ u64At s.mem.read dstAddr) := by
    have hz : s2.flags.zf = decide (s.mem.readSize .q (addr srcAddr) = s.mem.readSize .q (addr dstAddr)) := by
      change (X86.step _ s1).flags.zf = _
      rw [hzf2, hr10_1, hsrc, hs1_rax, hmem1]; simp
    have hc : s2.flags.cf = decide ((s.mem.readSize .q (addr srcAddr)).toNat < (s.mem.readSize .q (addr dstAddr)).toNat) := by
      change (X86.step _ s1).flags.cf = _
      rw [hcf2, hr10_1, hsrc, hs1_rax, hmem1]; simp
    change (s2.flags.cf || s2.flags.zf) = _
    rw [hc, hz, ← hnew_nat, ← hold_nat]
    by_cases h1 : (s.mem.readSize .q (addr srcAddr)).toNat < (s.mem.readSize .q (addr dstAddr)).toNat
    · have hle : (s.mem.readSize .q (addr srcAddr)).toNat ≤ (s.mem.readSize .q (addr dstAddr)).toNat := by omega
      simp [h1, hle]
    · by_cases heq : s.mem.readSize .q (addr srcAddr) = s.mem.readSize .q (addr dstAddr)
      · have heqn : (s.mem.readSize .q (addr srcAddr)).toNat = (s.mem.readSize .q (addr dstAddr)).toNat :=
          congrArg BitVec.toNat heq
        simp [heq]
      · have hne : (s.mem.readSize .q (addr srcAddr)).toNat ≠ (s.mem.readSize .q (addr dstAddr)).toNat :=
          fun hn => heq (BitVec.eq_of_toNat_eq hn)
        have hnle : ¬((s.mem.readSize .q (addr srcAddr)).toNat ≤ (s.mem.readSize .q (addr dstAddr)).toNat) := by omega
        simp [h1, heq, hnle]
  have hacc0 : fnAccessOf (uc_rMov srcReg) s = [⟨false, addr srcAddr, 8⟩] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hsrc]
  have hacc1 : fnAccessOf uc_rCmp s1 = [⟨false, addr dstAddr, 8⟩] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs1_rax]
  have hacc2 : fnAccessOf uc_rJbe s2 = [] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses]
  have haddr_src0 : (List.range 8).map (fun k => addr srcAddr + BitVec.ofNat 64 k) =
      (List.range 8).map (fun k => addr (srcAddr + k)) := by
    apply List.map_congr_left; intro k hk
    exact addr_add_nat srcAddr k (by rw [List.mem_range] at hk; unfold Fits at hSrcFit; omega)
  have haddr_dst0 : (List.range 8).map (fun k => addr dstAddr + BitVec.ofNat 64 k) =
      (List.range 8).map (fun k => addr (dstAddr + k)) := by
    apply List.map_congr_left; intro k hk
    exact addr_add_nat dstAddr k (by rw [List.mem_range] at hk; unfold Fits at hDstFit; omega)
  by_cases hlt : u64At s.mem.read dstAddr < u64At s.mem.read srcAddr
  · have hev_f : Cc.be.eval s2.flags = false := by
      rw [heval_be]; simp [show ¬(u64At s.mem.read srcAddr ≤ u64At s.mem.read dstAddr) by omega]
    let s3 := X86.step uc_rJbe s2
    obtain ⟨hlive3, hmem3, hrip3, _, hreg3⟩ := step_jcc_not .be 0x1a#64 2 s2 hlive2 hev_f
    have hrip3' : s3.rip = calleeBase + BitVec.ofNat 64 (baseOff + 8) := by
      change (X86.step _ s2).rip = _; rw [hrip3, hrip2', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmem3_eq : s3.mem = s.mem := by change (X86.step _ s2).mem = _; rw [hmem3]; exact hs2_mem
    have hload3 : bytesLoaded ucBytes calleeBase s3.mem := by rw [hmem3_eq]; exact hload
    have hs3_rax : s3.regs.get .rax = addr dstAddr := by change (X86.step _ s2).regs.get .rax = _; rw [hreg3, hs2_rax]
    have hs3_src : s3.regs.get srcReg = addr srcAddr := by
      change (X86.step _ s2).regs.get srcReg = _; rw [hreg3, hreg2, hreg1 srcReg hSrcNe.2.1, hsrc]
    have hs3_rdi : s3.regs.get .rdi = s.regs.get .rdi := by
      change (X86.step _ s2).regs.get .rdi = _; rw [hreg3, hreg2, hreg1 .rdi (by decide)]
    have hs3_rdx : s3.regs.get .rdx = s.regs.get .rdx := by
      change (X86.step _ s2).regs.get .rdx = _; rw [hreg3, hreg2, hreg1 .rdx (by decide)]
    have hs3_rsp : s3.regs.get .rsp = s.regs.get .rsp := by
      change (X86.step _ s2).regs.get .rsp = _; rw [hreg3, hreg2, hreg1 .rsp (by decide)]
    have hins8 : ucInstrAt (baseOff + 8) = some (uc_rVl0 srcReg) := by rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hins12 : ucInstrAt (baseOff + 12) = some (uc_rVl1 srcReg) := by rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hins17 : ucInstrAt (baseOff + 17) = some uc_rVs0 := by rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hins21 : ucInstrAt (baseOff + 21) = some uc_rVs1 := by rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hins26 : ucInstrAt (baseOff + 26) = some (uc_rMtail srcReg) := by rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hins30 : ucInstrAt (baseOff + 30) = some uc_rStail := by rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hfit8 : baseOff + 8 + (uc_rVl0 srcReg).len ≤ 77 := by rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hfit12 : baseOff + 12 + (uc_rVl1 srcReg).len ≤ 77 := by rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hfit17 : baseOff + 17 + uc_rVs0.len ≤ 77 := by rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hfit21 : baseOff + 21 + uc_rVs1.len ≤ 77 := by rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hfit26 : baseOff + 26 + (uc_rMtail srcReg).len ≤ 77 := by rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hfit30 : baseOff + 30 + uc_rStail.len ≤ 77 := by rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hf8 := hf_at 8 (uc_rVl0 srcReg) hins8 hfit8 s3 hrip3' hload3
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step (uc_rVl0 srcReg) s3 := ⟨_, rfl⟩
    have hs4_eq : s4 = { s3 with xmm := s3.xmm.set .x0 (s3.readMem128 (addr srcAddr)), rip := s3.rip + 4#64 } := by
      rw [hs4_raw]; rw [step_vload_dqu .x0 { base := some srcReg } hlive3 rfl]
      have hEa : Ea.addr { base := some srcReg } s3 (s3.rip + BitVec.ofNat 64 4) = addr srcAddr := by
        simp [Ea.addr, Ea.offset, hs3_src]
      rw [hEa]
    have hlive4 : s4.ms = none := by rw [hs4_eq]; exact hlive3
    have hrip4' : s4.rip = calleeBase + BitVec.ofNat 64 (baseOff + 12) := by
      rw [hs4_eq]; dsimp only; rw [hrip3', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmem4_eq : s4.mem = s.mem := by rw [hs4_eq]; exact hmem3_eq
    have hload4 : bytesLoaded ucBytes calleeBase s4.mem := by rw [hmem4_eq]; exact hload
    have hf12 := hf_at 12 (uc_rVl1 srcReg) hins12 hfit12 s4 hrip4' hload4
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step (uc_rVl1 srcReg) s4 := ⟨_, rfl⟩
    have hs5_eq : s5 = { s4 with xmm := s4.xmm.set .x1 (s4.readMem128 (addr srcAddr + 0x10#64)), rip := s4.rip + 5#64 } := by
      rw [hs5_raw]; rw [step_vload_dqu .x1 { base := some srcReg, disp := 0x10#64 } hlive4 rfl]
      have hs4_src : s4.regs.get srcReg = addr srcAddr := by rw [hs4_eq]; exact hs3_src
      have hEa : Ea.addr { base := some srcReg, disp := 0x10#64 } s4 (s4.rip + BitVec.ofNat 64 5) = addr srcAddr + 0x10#64 := by
        simp [Ea.addr, Ea.offset, hs4_src]
      rw [hEa]
    have hlive5 : s5.ms = none := by rw [hs5_eq]; exact hlive4
    have hrip5' : s5.rip = calleeBase + BitVec.ofNat 64 (baseOff + 17) := by
      rw [hs5_eq]; dsimp only; rw [hrip4', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmem5_eq : s5.mem = s.mem := by rw [hs5_eq]; exact hmem4_eq
    have hload5 : bytesLoaded ucBytes calleeBase s5.mem := by rw [hmem5_eq]; exact hload
    have hf17 := hf_at 17 uc_rVs0 hins17 hfit17 s5 hrip5' hload5
    obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step uc_rVs0 s5 := ⟨_, rfl⟩
    have hs6_eq : s6 = { (s5.writeMem128 (addr dstAddr) (s5.getXmm .x0)) with rip := s5.rip + 4#64 } := by
      rw [hs6_raw]; rw [step_vstore_dqu { base := some .rax } .x0 hlive5 rfl]
      have hs5_rax : s5.regs.get .rax = addr dstAddr := by rw [hs5_eq, hs4_eq]; exact hs3_rax
      have hEa : Ea.addr { base := some .rax } s5 (s5.rip + BitVec.ofNat 64 4) = addr dstAddr := by
        simp [Ea.addr, Ea.offset, hs5_rax]
      rw [hEa]
    have hlive6 : s6.ms = none := by rw [hs6_eq]; exact hlive5
    have hrip6' : s6.rip = calleeBase + BitVec.ofNat 64 (baseOff + 21) := by
      rw [hs6_eq]; dsimp only; rw [hrip5', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs6_mem_sub : ∀ (m0 : Mem) (v : BitVec 128),
        (Cpu.writeMem128 { s5 with mem := m0 } (addr dstAddr) v).mem =
          (m0.writeN (addr dstAddr) (v.setWidth 64) 8).writeN (addr (dstAddr + 8)) ((v >>> 64).setWidth 64) 8 := by
      intro m0 v
      have hadd8 : addr dstAddr + 8 = addr (dstAddr + 8) := addr_add_nat dstAddr 8 (by unfold Fits at hDstFit; omega)
      simp only [Cpu.writeMem128, Cpu.writeMem, Mem.writeSize, Size.bytes]
      rw [hadd8]
    have hload6 : bytesLoaded ucBytes calleeBase s6.mem := by
      rw [hs6_eq]; dsimp only; rw [hs6_mem_sub s5.mem (s5.getXmm .x0)]
      refine ⟨hload5.1, fun k => ⟨(hload5.2 k).1, ?_⟩⟩
      have hk64 : k.val < 2 ^ 64 := Nat.lt_trans k.isLt (by rw [ucBytes_size]; decide)
      have hnot8 : ¬Within (dstAddr + 8) 8 (calleeBase + BitVec.ofNat 64 k.val) := by
        intro hw; apply hDstDisjCallee (calleeBase + BitVec.ofNat 64 k.val) (by unfold Within at hw ⊢; omega)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact k.isLt
      have hnot0 : ¬Within dstAddr 8 (calleeBase + BitVec.ofNat 64 k.val) := by
        intro hw; apply hDstDisjCallee (calleeBase + BitVec.ofNat 64 k.val) (by unfold Within at hw ⊢; omega)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact k.isLt
      have hDstFit8 : Fits (dstAddr + 8) 8 := by unfold Fits at hDstFit ⊢; omega
      rw [writeN_read_outside_within _ _ 8 (dstAddr + 8) hDstFit8 _ hnot8,
          writeN_read_outside_within _ _ 8 dstAddr hDstFit0 _ hnot0]
      exact (hload5.2 k).2
    have hf21 := hf_at 21 uc_rVs1 hins21 hfit21 s6 hrip6' hload6
    obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step uc_rVs1 s6 := ⟨_, rfl⟩
    have hs7_eq : s7 = { (s6.writeMem128 (addr (dstAddr + 16)) (s6.getXmm .x1)) with rip := s6.rip + 5#64 } := by
      rw [hs7_raw]; rw [step_vstore_dqu { base := some .rax, disp := 0x10#64 } .x1 hlive6 rfl]
      have hs6_rax : s6.regs.get .rax = addr dstAddr := by rw [hs6_eq]; simp [Cpu.writeMem128, Cpu.writeMem, hs5_eq, hs4_eq, hs3_rax]
      have hadd16 : addr dstAddr + 0x10#64 = addr (dstAddr + 16) := addr_add_nat dstAddr 16 (by unfold Fits at hDstFit; omega)
      have hEa : Ea.addr { base := some .rax, disp := 0x10#64 } s6 (s6.rip + BitVec.ofNat 64 5) = addr (dstAddr + 16) := by
        simp [Ea.addr, Ea.offset, hs6_rax, hadd16]
      rw [hEa]
    have hlive7 : s7.ms = none := by rw [hs7_eq]; exact hlive6
    have hrip7' : s7.rip = calleeBase + BitVec.ofNat 64 (baseOff + 26) := by
      rw [hs7_eq]; dsimp only; rw [hrip6', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hload7 : bytesLoaded ucBytes calleeBase s7.mem := by
      rw [hs7_eq]; dsimp only
      have hadd24 : addr (dstAddr + 16) + 8 = addr (dstAddr + 24) := addr_add_nat (dstAddr + 16) 8 (by unfold Fits at hDstFit; omega)
      simp only [Cpu.writeMem128, Cpu.writeMem, Mem.writeSize, Size.bytes, hadd24]
      refine ⟨hload6.1, fun k => ⟨(hload6.2 k).1, ?_⟩⟩
      have hk64 : k.val < 2 ^ 64 := Nat.lt_trans k.isLt (by rw [ucBytes_size]; decide)
      have hnot24 : ¬Within (dstAddr + 24) 8 (calleeBase + BitVec.ofNat 64 k.val) := by
        intro hw; apply hDstDisjCallee (calleeBase + BitVec.ofNat 64 k.val) (by unfold Within at hw ⊢; omega)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact k.isLt
      have hnot16 : ¬Within (dstAddr + 16) 8 (calleeBase + BitVec.ofNat 64 k.val) := by
        intro hw; apply hDstDisjCallee (calleeBase + BitVec.ofNat 64 k.val) (by unfold Within at hw ⊢; omega)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact k.isLt
      rw [writeN_read_outside_within _ _ 8 (dstAddr + 24) hDstFit24 _ hnot24,
          writeN_read_outside_within _ _ 8 (dstAddr + 16) hDstFit16 _ hnot16]
      exact (hload6.2 k).2
    have hf26 := hf_at 26 (uc_rMtail srcReg) hins26 hfit26 s7 hrip7' hload7
    obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step (uc_rMtail srcReg) s7 := ⟨_, rfl⟩
    obtain ⟨hlive8, hmem8, hrip8, _, _, hreg8⟩ := by
      have h := step_mov_rm .r11 srcReg 0x20#64 4 s7 hlive7; rwa [← hs8_raw] at h
    have hrip8' : s8.rip = calleeBase + BitVec.ofNat 64 (baseOff + 30) := by
      rw [hrip8, hrip7', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmem8_eq : s8.mem = s7.mem := hmem8
    have hload8 : bytesLoaded ucBytes calleeBase s8.mem := by rw [hmem8_eq]; exact hload7
    have hf30 := hf_at 30 uc_rStail hins30 hfit30 s8 hrip8' hload8
    obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step uc_rStail s8 := ⟨_, rfl⟩
    obtain ⟨hlive9, hmem9, hrip9, _, hregs9⟩ := by
      have h := step_mov_mr .rax 0x20#64 .r11 4 s8 hlive8; rwa [← hs9_raw] at h
    have hrip9' : s9.rip = calleeBase + BitVec.ofNat 64 (baseOff + 34) := by
      rw [hrip9, hrip8', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hregs7 : ∀ g, g ≠ .r11 → s7.regs.get g = s3.regs.get g := by
      intro g _; rw [hs7_eq]; dsimp only [Cpu.writeMem128, Cpu.writeMem]; rw [hs6_eq]; dsimp only [Cpu.writeMem128, Cpu.writeMem]; rw [hs5_eq, hs4_eq]
    have hs8_rax : s8.regs.get .rax = addr dstAddr := by
      rw [hreg8 .rax (by decide), hregs7 .rax (by decide)]; exact hs3_rax
    have hs9_rdi : s9.regs.get .rdi = s.regs.get .rdi := by
      rw [hregs9, hreg8 .rdi (by decide), hregs7 .rdi (by decide)]; exact hs3_rdi
    have hs9_rdx : s9.regs.get .rdx = s.regs.get .rdx := by
      rw [hregs9, hreg8 .rdx (by decide), hregs7 .rdx (by decide)]; exact hs3_rdx
    have hs9_rsp : s9.regs.get .rsp = s.regs.get .rsp := by
      rw [hregs9, hreg8 .rsp (by decide), hregs7 .rsp (by decide)]; exact hs3_rsp
    have hadd32 : addr dstAddr + 0x20#64 = addr (dstAddr + 32) := addr_add_nat dstAddr 32 (by unfold Fits at hDstFit; omega)
    have hload9 : bytesLoaded ucBytes calleeBase s9.mem := by
      rw [hmem9, hs8_rax, hadd32]
      exact writeSize_q_bytesLoaded (bs := ucBytes) (by rw [ucBytes_size]; decide) hload8 (dstAddr + 32) _ hDstFit32
        (fun p hw => hDstDisjCallee p ⟨by unfold Within at hw; omega, by unfold Within at hw; omega⟩)
    have hinch : ∀ p, ¬Within dstAddr 40 p → s9.mem.read p = s.mem.read p := by
      intro p hnp
      have hnp0 : ¬Within dstAddr 8 p := fun h => hnp ⟨h.1, by unfold Within at h; omega⟩
      have hnp8 : ¬Within (dstAddr + 8) 8 p := fun h => hnp ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnp16 : ¬Within (dstAddr + 16) 8 p := fun h => hnp ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnp24 : ¬Within (dstAddr + 24) 8 p := fun h => hnp ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      have hnp32 : ¬Within (dstAddr + 32) 8 p := fun h => hnp ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
      rw [hmem9, hs8_rax, hadd32, Mem.writeSize, Size.bytes, writeN_read_outside_within _ _ 8 (dstAddr + 32) hDstFit32 p hnp32]
      rw [hmem8_eq, hs7_eq]; dsimp only
      have hadd24 : addr (dstAddr + 16) + 8 = addr (dstAddr + 24) := addr_add_nat (dstAddr + 16) 8 (by unfold Fits at hDstFit; omega)
      simp only [Cpu.writeMem128, Cpu.writeMem, Mem.writeSize, Size.bytes, hadd24]
      rw [writeN_read_outside_within _ _ 8 (dstAddr + 24) hDstFit24 p hnp24,
          writeN_read_outside_within _ _ 8 (dstAddr + 16) hDstFit16 p hnp16]
      rw [hs6_eq]; dsimp only; rw [hs6_mem_sub s5.mem (s5.getXmm .x0)]
      have hDstFit8 : Fits (dstAddr + 8) 8 := by unfold Fits at hDstFit ⊢; omega
      rw [writeN_read_outside_within _ _ 8 (dstAddr + 8) hDstFit8 p hnp8,
          writeN_read_outside_within _ _ 8 dstAddr hDstFit0 p hnp0]
      rw [hmem5_eq]
    let tr : List (Val × Instr) :=
      [(s.rip, uc_rMov srcReg), (s1.rip, uc_rCmp), (s2.rip, uc_rJbe),
       (s3.rip, uc_rVl0 srcReg), (s4.rip, uc_rVl1 srcReg), (s5.rip, uc_rVs0),
       (s6.rip, uc_rVs1), (s7.rip, uc_rMtail srcReg), (s8.rip, uc_rStail)]
    have run_step : ∀ {sa sb ins tr0}, sa.ms = none →
        fetchAt ucBytes ucInstrAt calleeBase sa = some ins → sb = X86.step ins sa →
        X64Run (fetchAt ucBytes ucInstrAt calleeBase) sb tr0 s9 →
        X64Run (fetchAt ucBytes ucInstrAt calleeBase) sa ((sa.rip, ins) :: tr0) s9 :=
      fun hl hf hsb hr => .step hl hf (hsb ▸ hr)
    have hrun : X64Run (fetchAt ucBytes ucInstrAt calleeBase) s tr s9 :=
      .step hlive hf0 (.step hlive1 hf3 (.step hlive2 hf6
        (run_step hlive3 hf8 hs4_raw (run_step hlive4 hf12 hs5_raw
          (run_step hlive5 hf17 hs6_raw (run_step hlive6 hf21 hs7_raw
            (run_step hlive7 hf26 hs8_raw (run_step hlive8 hf30 hs9_raw (.nil s9)))))))))
    have hs4_src : s4.regs.get srcReg = addr srcAddr := by rw [hs4_eq]; exact hs3_src
    have hs5_rax : s5.regs.get .rax = addr dstAddr := by rw [hs5_eq, hs4_eq]; exact hs3_rax
    have hs6_rax : s6.regs.get .rax = addr dstAddr := by rw [hs6_eq]; exact hs5_rax
    have hacc3 : fnAccessOf (uc_rVl0 srcReg) s3 = [⟨false, addr srcAddr, 16⟩] := by
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hs3_src]
    have hacc4 : fnAccessOf (uc_rVl1 srcReg) s4 = [⟨false, addr (srcAddr + 16), 16⟩] := by
      have hadd16 : addr srcAddr + 0x10#64 = addr (srcAddr + 16) := addr_add_nat srcAddr 16 (by unfold Fits at hSrcFit; omega)
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hs4_src, hadd16]
    have hacc5 : fnAccessOf uc_rVs0 s5 = [⟨true, addr dstAddr, 16⟩] := by
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hs5_rax]
    have hacc6 : fnAccessOf uc_rVs1 s6 = [⟨true, addr (dstAddr + 16), 16⟩] := by
      have hadd16 : addr dstAddr + 0x10#64 = addr (dstAddr + 16) := addr_add_nat dstAddr 16 (by unfold Fits at hDstFit; omega)
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hs6_rax, hadd16]
    have hacc7 : fnAccessOf (uc_rMtail srcReg) s7 = [⟨false, addr (srcAddr + 32), 8⟩] := by
      have hs7_src : s7.regs.get srcReg = addr srcAddr := by rw [hregs7 srcReg hSrcNe.2.2.1]; exact hs3_src
      have hadd32s : addr srcAddr + 0x20#64 = addr (srcAddr + 32) := addr_add_nat srcAddr 32 (by unfold Fits at hSrcFit; omega)
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs7_src, hadd32s]
    have hacc8 : fnAccessOf uc_rStail s8 = [⟨true, addr (dstAddr + 32), 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs8_rax, hadd32]
    have haddr_s16 : (List.range 16).map (fun k => addr srcAddr + BitVec.ofNat 64 k) =
        (List.range 16).map (fun k => addr (srcAddr + k)) := by
      apply List.map_congr_left; intro k hk
      exact addr_add_nat srcAddr k (by rw [List.mem_range] at hk; unfold Fits at hSrcFit; omega)
    have haddr_s16b : (List.range 16).map (fun k => addr (srcAddr + 16) + BitVec.ofNat 64 k) =
        (List.range 16).map (fun k => addr (srcAddr + 16 + k)) := by
      apply List.map_congr_left; intro k hk
      exact addr_add_nat (srcAddr + 16) k (by rw [List.mem_range] at hk; unfold Fits at hSrcFit; omega)
    have haddr_s32 : (List.range 8).map (fun k => addr (srcAddr + 32) + BitVec.ofNat 64 k) =
        (List.range 8).map (fun k => addr (srcAddr + 32 + k)) := by
      apply List.map_congr_left; intro k hk
      exact addr_add_nat (srcAddr + 32) k (by rw [List.mem_range] at hk; unfold Fits at hSrcFit; omega)
    have haddr_d16 : (List.range 16).map (fun k => addr dstAddr + BitVec.ofNat 64 k) =
        (List.range 16).map (fun k => addr (dstAddr + k)) := by
      apply List.map_congr_left; intro k hk
      exact addr_add_nat dstAddr k (by rw [List.mem_range] at hk; unfold Fits at hDstFit; omega)
    have haddr_d16b : (List.range 16).map (fun k => addr (dstAddr + 16) + BitVec.ofNat 64 k) =
        (List.range 16).map (fun k => addr (dstAddr + 16 + k)) := by
      apply List.map_congr_left; intro k hk
      exact addr_add_nat (dstAddr + 16) k (by rw [List.mem_range] at hk; unfold Fits at hDstFit; omega)
    have haddr_d32 : (List.range 8).map (fun k => addr (dstAddr + 32) + BitVec.ofNat 64 k) =
        (List.range 8).map (fun k => addr (dstAddr + 32 + k)) := by
      apply List.map_congr_left; intro k hk
      exact addr_add_nat (dstAddr + 32) k (by rw [List.mem_range] at hk; unfold Fits at hDstFit; omega)
    have hobs : observe s (tr.map Prod.snd) =
        [(s, uc_rMov srcReg), (s1, uc_rCmp), (s2, uc_rJbe), (s3, uc_rVl0 srcReg),
         (s4, uc_rVl1 srcReg), (s5, uc_rVs0), (s6, uc_rVs1), (s7, uc_rMtail srcReg), (s8, uc_rStail)] := by
      dsimp only [tr, List.map]
      rw [observe, observe, observe, observe, ← hs4_raw, observe, ← hs5_raw, observe, ← hs6_raw,
        observe, ← hs7_raw, observe, ← hs8_raw, observe, observe]
    refine ⟨s9, tr, hrun, hlive9, hrip9', hs9_rdi, hs9_rdx, hs9_rsp, hload9, hinch, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      cases hx
    · simp only [hlt, ↓reduceIte, hobs]
      simp [fnDataBytes, fnAccessList, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8,
        DataAccess.addresses, haddr_src0, haddr_dst0, haddr_s16, haddr_s16b, haddr_s32]; rfl
    · simp only [hlt, ↓reduceIte, hobs]
      simp [fnDataBytes, fnAccessList, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8,
        DataAccess.addresses, haddr_d16, haddr_d16b, haddr_d32]; rfl
    · rw [hobs]; rfl
    · simp [tr, hlt]
  · have hev_t : Cc.be.eval s2.flags = true := by
      rw [heval_be]; simp [show u64At s.mem.read srcAddr ≤ u64At s.mem.read dstAddr by omega]
    have hcanon_t : canonical (s2.rip + 2#64 + 0x1a#64) = true := by
      rw [hrip2', BitVec.add_assoc, BitVec.add_assoc,
        show (2#64 : Val) + 0x1a#64 = BitVec.ofNat 64 (2 + 0x1a) from rfl,
        ← BitVec.ofNat_add]
      have hfit34 : baseOff + 6 + (2 + 0x1a) < 77 := by rcases hblock with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      exact bytesLoaded_canonical_at hload (baseOff + 6 + (2 + 0x1a)) (by rw [ucBytes_size]; exact hfit34)
    let s3 := X86.step uc_rJbe s2
    obtain ⟨hlive3, hmem3, hrip3, _, hreg3⟩ := step_jcc_taken .be 0x1a#64 2 s2 hlive2 hev_t hcanon_t
    have hrip3' : s3.rip = calleeBase + BitVec.ofNat 64 (baseOff + 34) := by
      change (X86.step _ s2).rip = _
      rw [hrip3, hrip2', BitVec.add_assoc, BitVec.add_assoc,
        show (BitVec.ofNat 64 (baseOff + 6) + (2#64 + 0x1a#64)) =
          BitVec.ofNat 64 (baseOff + 34) from by
          rcases hblock with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide]
    have hmem3_eq : s3.mem = s.mem := by change (X86.step _ s2).mem = _; rw [hmem3]; exact hs2_mem
    have hload3 : bytesLoaded ucBytes calleeBase s3.mem := by rw [hmem3_eq]; exact hload
    have hs3_rdi : s3.regs.get .rdi = s.regs.get .rdi := by
      change (X86.step _ s2).regs.get .rdi = _; rw [hreg3, hreg2, hreg1 .rdi (by decide)]
    have hs3_rdx : s3.regs.get .rdx = s.regs.get .rdx := by
      change (X86.step _ s2).regs.get .rdx = _; rw [hreg3, hreg2, hreg1 .rdx (by decide)]
    have hs3_rsp : s3.regs.get .rsp = s.regs.get .rsp := by
      change (X86.step _ s2).regs.get .rsp = _; rw [hreg3, hreg2, hreg1 .rsp (by decide)]
    let tr : List (Val × Instr) := [(s.rip, uc_rMov srcReg), (s1.rip, uc_rCmp), (s2.rip, uc_rJbe)]
    have hrun : X64Run (fetchAt ucBytes ucInstrAt calleeBase) s tr s3 :=
      .step hlive hf0 (.step hlive1 hf3 (.step hlive2 hf6 (.nil s3)))
    have hobs : observe s (tr.map Prod.snd) = [(s, uc_rMov srcReg), (s1, uc_rCmp), (s2, uc_rJbe)] := rfl
    refine ⟨s3, tr, hrun, hlive3, hrip3', hs3_rdi, hs3_rdx, hs3_rsp, hload3,
      (fun p _ => by rw [hmem3_eq]), ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      cases hx
    · simp only [hlt, ↓reduceIte, hobs]
      simp [fnDataBytes, fnAccessList, hacc0, hacc1, hacc2, DataAccess.addresses, haddr_src0, haddr_dst0]; rfl
    · simp only [hlt, ↓reduceIte, hobs]
      simp [fnDataBytes, fnAccessList, hacc0, hacc1, hacc2]
    · rw [hobs]; rfl
    · simp [tr, hlt]

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {s : Cpu} {tr : List (Val × Instr)} {f : Cpu}, X64Run f1 s tr f → X64Run f2 s tr f
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem uc_trace_shape (e_caller : Env) (calleeBase : Val) (s0 : Cpu)
    (storeAddr : Nat) (hstoreFit : Fits storeAddr STORE_FIXED)
    (hlive : s0.ms = none)
    (hrip : s0.rip = calleeBase)
    (hrdi : s0.regs.get .rdi = addr storeAddr)
    (hrsi : s0.regs.get .rsi = addr (storeAddr + 104))
    (hrdx : s0.regs.get .rdx = addr (storeAddr + 144))
    (hrsp : s0.regs.get .rsp = e_caller.cpu.regs.get .rsp)
    (hload : bytesLoaded ucBytes calleeBase s0.mem)
    (hcanRet : canonical (s0.mem.readSize .q (s0.regs.get .rsp)) = true)
    (hbound : e_caller.bound = 8)
    (hStoreDisjRsp : ∀ p, Within storeAddr STORE_FIXED p → ¬stack e_caller p)
    (hStoreDisjCallee : ∀ p, Within (storeAddr + 24) 80 p → ¬((p - calleeBase).toNat < 77)) :
    ∃ fc trC,
      X64Run (fetchAt ucBytes ucInstrAt calleeBase) s0 trC fc ∧
      closes 0 trC = true ∧
      fnDataBytes e_caller false (observe s0 (trC.map Prod.snd)) =
        ((if u64At s0.mem.read (storeAddr + 24) < u64At s0.mem.read (storeAddr + 104) then
          ((List.range 8).map (fun j => addr (storeAddr + 104 + j)) ++
           (List.range 8).map (fun j => addr (storeAddr + 24 + j)) ++
           (List.range 16).map (fun j => addr (storeAddr + 104 + j)) ++
           (List.range 16).map (fun j => addr (storeAddr + 120 + j)) ++
           (List.range 8).map (fun j => addr (storeAddr + 136 + j))).filter (ucPubFilter e_caller)
        else
          ((List.range 8).map (fun j => addr (storeAddr + 104 + j)) ++
           (List.range 8).map (fun j => addr (storeAddr + 24 + j))).filter (ucPubFilter e_caller)) ++
        (if u64At s0.mem.read (storeAddr + 64) < u64At s0.mem.read (storeAddr + 144) then
          ((List.range 8).map (fun j => addr (storeAddr + 144 + j)) ++
           (List.range 8).map (fun j => addr (storeAddr + 64 + j)) ++
           (List.range 16).map (fun j => addr (storeAddr + 144 + j)) ++
           (List.range 16).map (fun j => addr (storeAddr + 160 + j)) ++
           (List.range 8).map (fun j => addr (storeAddr + 176 + j))).filter (ucPubFilter e_caller)
        else
          ((List.range 8).map (fun j => addr (storeAddr + 144 + j)) ++
           (List.range 8).map (fun j => addr (storeAddr + 64 + j))).filter (ucPubFilter e_caller))) ∧
      fnDataBytes e_caller true (observe s0 (trC.map Prod.snd)) =
        ((if u64At s0.mem.read (storeAddr + 24) < u64At s0.mem.read (storeAddr + 104) then
          ((List.range 16).map (fun j => addr (storeAddr + 24 + j)) ++
           (List.range 16).map (fun j => addr (storeAddr + 40 + j)) ++
           (List.range 8).map (fun j => addr (storeAddr + 56 + j))).filter (ucPubFilter e_caller)
        else []) ++
        (if u64At s0.mem.read (storeAddr + 64) < u64At s0.mem.read (storeAddr + 144) then
          ((List.range 16).map (fun j => addr (storeAddr + 64 + j)) ++
           (List.range 16).map (fun j => addr (storeAddr + 80 + j)) ++
           (List.range 8).map (fun j => addr (storeAddr + 96 + j))).filter (ucPubFilter e_caller)
        else [])) ∧
      calls e_caller (observe s0 (trC.map Prod.snd)) = [] ∧
      trC.length =
        3 +
        (if u64At s0.mem.read (storeAddr + 24) < u64At s0.mem.read (storeAddr + 104) then 9 else 3) +
        (if u64At s0.mem.read (storeAddr + 64) < u64At s0.mem.read (storeAddr + 144) then 9 else 3) := by
  have hFit24 : Fits (storeAddr + 24) 40 := by unfold Fits at hstoreFit ⊢; rw [store_fixed_eq] at hstoreFit; omega
  have hFit64 : Fits (storeAddr + 64) 40 := by unfold Fits at hstoreFit ⊢; rw [store_fixed_eq] at hstoreFit; omega
  have hFit104 : Fits (storeAddr + 104) 40 := by unfold Fits at hstoreFit ⊢; rw [store_fixed_eq] at hstoreFit; omega
  have hFit144 : Fits (storeAddr + 144) 40 := by unfold Fits at hstoreFit ⊢; rw [store_fixed_eq] at hstoreFit; omega
  let iLeaJ : Instr := ⟨.lea .q .rax { base := some .rdi, disp := 0x18#64 }, 4⟩
  let iLeaF : Instr := ⟨.lea .q .rax { base := some .rdi, disp := 0x40#64 }, 4⟩
  have hf0 : fetchAt ucBytes ucInstrAt calleeBase s0 = some iLeaJ :=
    fetchAt_of_loaded ucBytes ucInstrAt calleeBase s0 0 iLeaJ hload (by simpa using hrip) rfl (by rw [ucBytes_size]; decide)
  let s1 := X86.step iLeaJ s0
  obtain ⟨hlive1, hmem1, hrip1, _, hrax1, hreg1⟩ := step_lea_disp .rax .rdi 0x18#64 4 s0 hlive
  have hrip1' : s1.rip = calleeBase + BitVec.ofNat 64 4 := by
    change (X86.step _ s0).rip = _; rw [hrip1, hrip]
  have hs1_rax : s1.regs.get .rax = addr (storeAddr + 24) := by
    change (X86.step _ s0).regs.get .rax = _
    rw [hrax1, hrdi]; exact addr_add_nat storeAddr 24 (by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega)
  have hs1_rsi : s1.regs.get .rsi = addr (storeAddr + 104) := by
    change (X86.step _ s0).regs.get .rsi = _; rw [hreg1 .rsi (by decide), hrsi]
  have hs1_mem : s1.mem = s0.mem := by change (X86.step _ s0).mem = _; exact hmem1
  have hload1 : bytesLoaded ucBytes calleeBase s1.mem := by rw [hs1_mem]; exact hload
  obtain ⟨s2, tr1, hrun1, hlive2, hrip2', hs2_rdi, hs2_rdx, hs2_rsp, hload2, hs2_unch, hnr1,
      hfr1, hfw1, hcalls1, hlen1⟩ :=
    uc_raise_trace e_caller calleeBase s1 .rsi 4 (storeAddr + 24) (storeAddr + 104)
      (Or.inl ⟨rfl, rfl⟩) hlive1 hrip1' hs1_rax hs1_rsi hFit24 hFit104 hload1
      (fun p hp => hStoreDisjCallee p ⟨by unfold Within at hp; omega, by unfold Within at hp; omega⟩)
  have hf38 : fetchAt ucBytes ucInstrAt calleeBase s2 = some iLeaF :=
    fetchAt_of_loaded ucBytes ucInstrAt calleeBase s2 38 iLeaF hload2 hrip2' rfl (by rw [ucBytes_size]; decide)
  let s3 := X86.step iLeaF s2
  obtain ⟨hlive3, hmem3, hrip3, _, hrax3, hreg3⟩ := step_lea_disp .rax .rdi 0x40#64 4 s2 hlive2
  have hrip3' : s3.rip = calleeBase + BitVec.ofNat 64 42 := by
    change (X86.step _ s2).rip = _; rw [hrip3, hrip2', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_rax : s3.regs.get .rax = addr (storeAddr + 64) := by
    change (X86.step _ s2).regs.get .rax = _
    rw [hrax3, hs2_rdi, hreg1 .rdi (by decide), hrdi]
    exact addr_add_nat storeAddr 64 (by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega)
  have hs3_rdx : s3.regs.get .rdx = addr (storeAddr + 144) := by
    change (X86.step _ s2).regs.get .rdx = _
    rw [hreg3 .rdx (by decide), hs2_rdx, hreg1 .rdx (by decide), hrdx]
  have hs3_mem : s3.mem = s2.mem := by change (X86.step _ s2).mem = _; exact hmem3
  have hload3 : bytesLoaded ucBytes calleeBase s3.mem := by rw [hs3_mem]; exact hload2
  obtain ⟨s4, tr2, hrun2, hlive4, hrip4', _, _, hs4_rsp, hload4, hs4_unch, hnr2,
      hfr2, hfw2, hcalls2, hlen2⟩ :=
    uc_raise_trace e_caller calleeBase s3 .rdx 42 (storeAddr + 64) (storeAddr + 144)
      (Or.inr ⟨rfl, rfl⟩) hlive3 hrip3' hs3_rax hs3_rdx hFit64 hFit144 hload3
      (fun p hp => hStoreDisjCallee p ⟨by unfold Within at hp; omega, by unfold Within at hp; omega⟩)
  have hs4_rsp0 : s4.regs.get .rsp = s0.regs.get .rsp := by
    rw [hs4_rsp]; change (X86.step _ s2).regs.get .rsp = _
    rw [hreg3 .rsp (by decide), hs2_rsp]; change (X86.step _ s0).regs.get .rsp = _
    exact hreg1 .rsp (by decide)
  have hcan4 : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
    rw [hs4_rsp0]
    have hmem_rsp : s4.mem.readSize .q (s0.regs.get .rsp) = s0.mem.readSize .q (s0.regs.get .rsp) := by
      apply readSize_q_eq_of_pointwise
      intro j hj
      have hstk : stack e_caller (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
        rw [hrsp]; unfold stack stackLow; rw [hbound]
        have hlow : e_caller.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e_caller.cpu.regs.get .rsp := by bv_omega
        rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hj
      have hnotS : ¬Within storeAddr STORE_FIXED (s0.regs.get .rsp + BitVec.ofNat 64 j) :=
        fun h => hStoreDisjRsp _ h hstk
      have hnot24 : ¬Within (storeAddr + 24) 40 (s0.regs.get .rsp + BitVec.ofNat 64 j) := fun h =>
        hnotS ⟨by unfold Within at h; omega, by unfold Within at h; rw [store_fixed_eq]; omega⟩
      have hnot64 : ¬Within (storeAddr + 64) 40 (s0.regs.get .rsp + BitVec.ofNat 64 j) := fun h =>
        hnotS ⟨by unfold Within at h; omega, by unfold Within at h; rw [store_fixed_eq]; omega⟩
      rw [hs4_unch _ hnot64, hs3_mem, hs2_unch _ hnot24, hs1_mem]
    rw [hmem_rsp]; exact hcanRet
  have hf76 : fetchAt ucBytes ucInstrAt calleeBase s4 = some i5e :=
    fetchAt_of_loaded ucBytes ucInstrAt calleeBase s4 76 i5e hload4 hrip4' rfl (by rw [ucBytes_size]; decide)
  let s5 := X86.step i5e s4
  obtain ⟨hlive5, _, _, _, _, _⟩ := step_ret_plain s4 hlive4 hcan4
  let trC : List (Val × Instr) := (s0.rip, iLeaJ) :: (tr1 ++ (s2.rip, iLeaF) :: (tr2 ++ [(s4.rip, i5e)]))
  have hrunC : X64Run (fetchAt ucBytes ucInstrAt calleeBase) s0 trC s5 :=
    .step hlive hf0 (Run.append hrun1 (.step hlive2 hf38 (Run.append hrun2 (.step hlive4 hf76 (.nil s5)))))
  have hclC : closes 0 trC = true := by
    dsimp only [trC]
    refine closes_prefix_step rfl rfl (closes_append_nonret hnr1 (closes_prefix_step rfl rfl ?_))
    exact closes_append_ret (fun p hp => ⟨(hnr2 p hp).2, (hnr2 p hp).1⟩) rfl
  have hfin_u64_eq : ∀ off (hoff : 64 ≤ off ∧ off + 8 ≤ STORE_FIXED),
      u64At s3.mem.read (storeAddr + off) = u64At s0.mem.read (storeAddr + off) := by
    intro off _
    apply readLE_eq_of_pointwise
    intro j hj
    have hnot : ¬Within (storeAddr + 24) 40 (addr (storeAddr + off + j)) := by
      unfold Within
      have hlt64 : storeAddr + off + j < 2 ^ 64 := by unfold Fits at hstoreFit; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
    rw [hs3_mem, hs2_unch _ hnot, hs1_mem]
  have hs3_64 : u64At s3.mem.read (storeAddr + 64) = u64At s0.mem.read (storeAddr + 64) :=
    hfin_u64_eq 64 ⟨by omega, by rw [store_fixed_eq]; omega⟩
  have hs3_144 : u64At s3.mem.read (storeAddr + 144) = u64At s0.mem.read (storeAddr + 144) :=
    hfin_u64_eq 144 ⟨by omega, by rw [store_fixed_eq]; omega⟩
  have hs1_24 : u64At s1.mem.read (storeAddr + 24) = u64At s0.mem.read (storeAddr + 24) := by rw [hs1_mem]
  have hs1_104 : u64At s1.mem.read (storeAddr + 104) = u64At s0.mem.read (storeAddr + 104) := by rw [hs1_mem]
  have hs1_state : observe s0 (trC.map Prod.snd) =
      [(s0, iLeaJ)] ++ (observe s1 (tr1.map Prod.snd) ++ ([(s2, iLeaF)] ++
        (observe s3 (tr2.map Prod.snd) ++ [(s4, i5e)]))) := by
    dsimp only [trC]
    simp only [List.map_cons, List.map_append, List.map_nil]
    rw [show iLeaJ :: (tr1.map Prod.snd ++ iLeaF :: (tr2.map Prod.snd ++ [i5e])) =
      [iLeaJ] ++ (tr1.map Prod.snd ++ ([iLeaF] ++ (tr2.map Prod.snd ++ [i5e]))) from rfl]
    rw [observe_append, observe_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [show X86.step iLeaJ s0 = s1 from rfl, run_foldl_eq hrun1]
    rw [observe_append, observe_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [show X86.step iLeaF s2 = s3 from rfl, run_foldl_eq hrun2]
    rfl
  have haccJ : fnAccessOf iLeaJ s0 = [] := rfl
  have haccF : fnAccessOf iLeaF s2 = [] := rfl
  have hret_r : fnDataBytes e_caller false [(s4, i5e)] = [] :=
    fnDataBytes_ret_nil e_caller s4 (by omega) (by omega) (hs4_rsp0.trans hrsp)
  have hret_w : fnDataBytes e_caller true [(s4, i5e)] = [] :=
    fnDataBytes_ret_write_nil e_caller s4
  have hobs_reads : fnDataBytes e_caller false (observe s0 (trC.map Prod.snd)) =
      fnDataBytes e_caller false (observe s1 (tr1.map Prod.snd)) ++
      fnDataBytes e_caller false (observe s3 (tr2.map Prod.snd)) := by
    rw [hs1_state, fnDataBytes_append, show fnDataBytes e_caller false [(s0, iLeaJ)] = [] from rfl,
      List.nil_append, fnDataBytes_append, fnDataBytes_append,
      show fnDataBytes e_caller false [(s2, iLeaF)] = [] from rfl,
      List.nil_append, fnDataBytes_append, hret_r, List.append_nil]
  have hobs_writes : fnDataBytes e_caller true (observe s0 (trC.map Prod.snd)) =
      fnDataBytes e_caller true (observe s1 (tr1.map Prod.snd)) ++
      fnDataBytes e_caller true (observe s3 (tr2.map Prod.snd)) := by
    rw [hs1_state, fnDataBytes_append, show fnDataBytes e_caller true [(s0, iLeaJ)] = [] from rfl,
      List.nil_append, fnDataBytes_append, fnDataBytes_append,
      show fnDataBytes e_caller true [(s2, iLeaF)] = [] from rfl,
      List.nil_append, fnDataBytes_append, hret_w, List.append_nil]
  refine ⟨s5, trC, hrunC, hclC, ?_, ?_, ?_, ?_⟩
  · rw [hobs_reads, hfr1, hfr2, hs1_24, hs1_104, hs3_64, hs3_144]
  · rw [hobs_writes, hfw1, hfw2, hs1_24, hs1_104, hs3_64, hs3_144]
  · rw [hs1_state, calls_append, show calls e_caller [(s0, iLeaJ)] = [] from rfl, List.nil_append,
      calls_append, calls_append, show calls e_caller [(s2, iLeaF)] = [] from rfl, List.nil_append,
      calls_append, hcalls1, hcalls2, show calls e_caller [(s4, i5e)] = [] from rfl, List.nil_append, List.nil_append]
  · dsimp only [trC]
    rw [List.length_cons, List.length_append, List.length_cons, List.length_append, List.length_singleton,
      hlen1, hlen2, hs1_24, hs1_104, hs3_64, hs3_144]
    omega

/-! ## Main Simulation, `equal`, `publicTrace`, and `nonVacuity` -/

private theorem eval_fn_mod0 (e : Env) (m : Memory) (a : Args) (calleeBase : Val)
    (hBaseAdm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound_eq : e.bound = 8) (htext : e.textSize = (presetBytes a.preset).size)
    (hCalleeCanon : canonical calleeBase = true)
    (hCalleeAuth : ∀ q, (q - calleeBase).toNat < ucBytes.size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q)
    (hCalleeDisj : ∀ q, code e q → ¬((q - calleeBase).toNat < ucBytes.size))
    (hfetch : e.fetch = combinedFetch a.preset (calleeBase - (e.base + 94#64)) e.base calleeBase)
    (hstore8 : a.store % 8 = 0) (hstoreFit : Fits a.store STORE_FIXED)
    (htimeLt : a.timeMs < 2 ^ 64) (hprev_le : genesisTimeMs m a ≤ storeTimeMs m a)
    (hcurrLe : genesisTimeMs m a ≤ a.timeMs) (hdurNz : slotDurationMs m a ≠ 0)
    (_hunder : ¬(storeTimeMs m a < genesisTimeMs m a)) (hnew_slot : prevSlot m a < currSlot m a)
    (hmod0 : currSlot m a % slotsPerEpoch a.preset = 0)
    (hadd104 : addr a.store + 0x68#64 = addr (a.store + 104))
    (hadd144 : addr a.store + 0x90#64 = addr (a.store + 144))
    (hmem0_read : e.cpu.mem.read = m)
    (hstack_ne_store : ∀ p, Within a.store STORE_FIXED p → ¬stack e p)
    (s17 s18 s19 : Cpu) (pref19 : List (Val × Instr)) (obs19 : List (Cpu × Instr))
    (hrun19 : X64Run e.fetch e.cpu pref19 s19)
    (hobs19 : observe e.cpu (pref19.map Prod.snd) = obs19)
    (hpref19_len : pref19.length = 19)
    (hcl19_nr : ∀ x ∈ pref19, isReturn x.2 = false ∧ isCall x.2 = false)
    (hlive19 : s19.ms = none)
    (hrip19' : s19.rip = e.base + BitVec.ofNat 64 78)
    (hmem19_eq : s19.mem = s17.mem)
    (hload19 : bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 94#64))) e.base s19.mem)
    (hs19_rdi : s19.regs.get .rdi = addr a.store)
    (hs19_rsp_eq : s19.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs19_saved : ∀ g ∈ sysvCalleeSaved, s19.regs.get g = e.cpu.regs.get g)
    (hs19_df : s19.flags.df = false)
    (hload17 : bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 94#64))) e.base s17.mem)
    (hload17C : bytesLoaded ucBytes calleeBase s17.mem)
    (hs18_mem : s18.mem = s17.mem)
    (hs18_rsp : s18.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs18_canRet : canonical (s18.mem.readSize .q (s18.regs.get .rsp)) = true)
    (hs17_unch : ∀ p, ¬Within (a.store + 8) 8 p → ¬Within (a.store + 184) 32 p → s17.mem.read p = m p)
    (hs17_time_ok : HoldsU64 s17.mem.read (a.store + 8) (UInt64.ofNat a.timeMs).toNat)
    (hs17_pbr_zero : HoldsRoot s17.mem.read (a.store + 184) (Vector.replicate 32 0))
    (hs18_obs_reads : fnDataBytes e false obs19 =
      ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 416 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 416 + j))).filter (ucPubFilter e))
    (hs18_obs_writes : fnDataBytes e true obs19 =
      ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 16).map (fun j => addr (a.store + 184 + j)) ++
       (List.range 16).map (fun j => addr (a.store + 200 + j))).filter (ucPubFilter e))
    (hs18_rsp_all : ∀ x ∈ obs19, x.1.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcalls19 : calls e obs19 = []) :
    ∃ f trace,
      X64Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (fnProject e f trace) ∧
      Returned e f ∧
      (fnProject e f trace).reads =
        ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 416 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 8 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 416 + j)) ++
         ((if u64At m (a.store + 24) < u64At m (a.store + 104) then
           (List.range 8).map (fun j => addr (a.store + 104 + j)) ++
           (List.range 8).map (fun j => addr (a.store + 24 + j)) ++
           (List.range 16).map (fun j => addr (a.store + 104 + j)) ++
           (List.range 16).map (fun j => addr (a.store + 120 + j)) ++
           (List.range 8).map (fun j => addr (a.store + 136 + j))
          else
           (List.range 8).map (fun j => addr (a.store + 104 + j)) ++
           (List.range 8).map (fun j => addr (a.store + 24 + j))) ++
          (if u64At m (a.store + 64) < u64At m (a.store + 144) then
           (List.range 8).map (fun j => addr (a.store + 144 + j)) ++
           (List.range 8).map (fun j => addr (a.store + 64 + j)) ++
           (List.range 16).map (fun j => addr (a.store + 144 + j)) ++
           (List.range 16).map (fun j => addr (a.store + 160 + j)) ++
           (List.range 8).map (fun j => addr (a.store + 176 + j))
          else
           (List.range 8).map (fun j => addr (a.store + 144 + j)) ++
           (List.range 8).map (fun j => addr (a.store + 64 + j))))).filter (ucPubFilter e) ∧
      (fnProject e f trace).writes =
        ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
         (List.range 16).map (fun j => addr (a.store + 184 + j)) ++
         (List.range 16).map (fun j => addr (a.store + 200 + j)) ++
         ((if u64At m (a.store + 24) < u64At m (a.store + 104) then
           (List.range 16).map (fun j => addr (a.store + 24 + j)) ++
           (List.range 16).map (fun j => addr (a.store + 40 + j)) ++
           (List.range 8).map (fun j => addr (a.store + 56 + j))
          else []) ++
          (if u64At m (a.store + 64) < u64At m (a.store + 144) then
           (List.range 16).map (fun j => addr (a.store + 64 + j)) ++
           (List.range 16).map (fun j => addr (a.store + 80 + j)) ++
           (List.range 8).map (fun j => addr (a.store + 96 + j))
          else []))).filter (ucPubFilter e) ∧
      (fnProject e f trace).calls = [] ∧
      (fnProject e f trace).steps =
        25 +
        (if u64At m (a.store + 24) < u64At m (a.store + 104) then 9 else 3) +
        (if u64At m (a.store + 64) < u64At m (a.store + 144) then 9 else 3) := by
  let disp := calleeBase - (e.base + 94#64)
  have hs19_rsp : s19.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs19_rsp_eq]
  -- Step 19: i4e (lea 0x68(%rdi), %rsi)
  have hf19 : e.fetch s19 = some i4e := by
    rw [hfetch]; exact fetchAt_caller a.preset (calleeBase - (e.base + 94#64)) e.base calleeBase s19 78 i4e hload19 hrip19' rfl (by decide)
  obtain ⟨s20, hs20_def⟩ : ∃ s, s = X86.step i4e s19 := ⟨_, rfl⟩
  obtain ⟨hlive20, hmem20, hrip20, hdf20, hrsi20, hreg20⟩ := step_lea_disp .rsi .rdi 0x68#64 4 s19 hlive19
  have hlive20' : s20.ms = none := by rw [hs20_def]; exact hlive20
  have hrip20' : s20.rip = e.base + BitVec.ofNat 64 82 := by
    rw [hs20_def, hrip20, hrip19', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem20_eq : s20.mem = s17.mem := by rw [hs20_def, hmem20, hmem19_eq]
  have hload20 : bytesLoaded (linkedBytes a.preset disp) e.base s20.mem := by rw [hmem20_eq]; exact hload17
  have hs20_rdi : s20.regs.get .rdi = addr a.store := by
    rw [hs20_def, hreg20 .rdi (by decide), hs19_rdi]
  have hs20_rsi : s20.regs.get .rsi = addr (a.store + 104) := by
    rw [hs20_def, hrsi20, hs19_rdi, hadd104]
  have hs20_rsp : s20.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs20_def, hreg20 .rsp (by decide), hs19_rsp]
  -- Step 20: i52 (lea 0x90(%rdi), %rdx)
  have hf20 : e.fetch s20 = some i52 := by
    rw [hfetch]; exact fetchAt_caller a.preset (calleeBase - (e.base + 94#64)) e.base calleeBase s20 82 i52 hload20 hrip20' rfl (by decide)
  obtain ⟨s21, hs21_def⟩ : ∃ s, s = X86.step i52 s20 := ⟨_, rfl⟩
  obtain ⟨hlive21, hmem21, hrip21, hdf21, hrdx21, hreg21⟩ := step_lea_disp .rdx .rdi 0x90#64 7 s20 hlive20'
  have hlive21' : s21.ms = none := by rw [hs21_def]; exact hlive21
  have hrip21' : s21.rip = e.base + BitVec.ofNat 64 89 := by
    rw [hs21_def, hrip21, hrip20', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem21_eq : s21.mem = s17.mem := by rw [hs21_def, hmem21, hmem20_eq]
  have hload21 : bytesLoaded (linkedBytes a.preset disp) e.base s21.mem := by rw [hmem21_eq]; exact hload17
  have hs21_rdi : s21.regs.get .rdi = addr a.store := by
    rw [hs21_def, hreg21 .rdi (by decide), hs20_rdi]
  have hs21_rsi : s21.regs.get .rsi = addr (a.store + 104) := by
    rw [hs21_def, hreg21 .rsi (by decide), hs20_rsi]
  have hs21_rdx : s21.regs.get .rdx = addr (a.store + 144) := by
    rw [hs21_def, hrdx21, hs20_rdi, hadd144]
  have hs21_rsp : s21.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs21_def, hreg21 .rsp (by decide), hs20_rsp]
  -- Step 21: i59 disp (jmp calleeBase)
  have hf21 : e.fetch s21 = some (i59 disp) := by
    rw [hfetch]; exact fetchAt_caller a.preset (calleeBase - (e.base + 94#64)) e.base calleeBase s21 89 (i59 (calleeBase - (e.base + 94#64))) hload21 hrip21' rfl (by dsimp [i59]; decide)
  have hrip22_cb : s21.rip + 5#64 + disp = calleeBase := by
    rw [hrip21']; dsimp only [disp]
    rw [BitVec.add_assoc e.base (BitVec.ofNat 64 89) 5#64, show (BitVec.ofNat 64 89 : Val) + 5#64 = 94#64 from rfl, BitVec.add_comm, BitVec.sub_add_cancel]
  obtain ⟨s22, hs22_def⟩ : ∃ s, s = X86.step (i59 disp) s21 := ⟨_, rfl⟩
  obtain ⟨hlive22, hmem22, hrip22, hdf22, hreg22⟩ :=
    step_jmp_rel disp 5 s21 hlive21' (by rw [hrip22_cb]; exact hCalleeCanon)
  have hlive22' : s22.ms = none := by rw [hs22_def]; exact hlive22
  have hrip22_eq : s22.rip = calleeBase := by
    rw [hs22_def]; dsimp only [i59]; rw [hrip22, hrip22_cb]
  have hmem22_eq : s22.mem = s17.mem := by rw [hs22_def]; dsimp only [i59]; rw [hmem22, hmem21_eq]
  have hload22C : bytesLoaded ucBytes calleeBase s22.mem := by rw [hmem22_eq]; exact hload17C
  have hs22_rdi : s22.regs.get .rdi = addr a.store := by rw [hs22_def]; dsimp only [i59]; rw [hreg22, hs21_rdi]
  have hs22_rsi : s22.regs.get .rsi = addr (a.store + 104) := by rw [hs22_def]; dsimp only [i59]; rw [hreg22, hs21_rsi]
  have hs22_rdx : s22.regs.get .rdx = addr (a.store + 144) := by rw [hs22_def]; dsimp only [i59]; rw [hreg22, hs21_rdx]
  have hs22_rsp : s22.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs22_def]; dsimp only [i59]; rw [hreg22, hs21_rsp]
  have hs22_saved : ∀ g ∈ sysvCalleeSaved, s22.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne_si : g ≠ .rsi := fun h => by subst h; simp [sysvCalleeSaved] at hg
    have hne_dx : g ≠ .rdx := fun h => by subst h; simp [sysvCalleeSaved] at hg
    rw [hs22_def]; dsimp only [i59]
    rw [hreg22, hs21_def, hreg21 g hne_dx, hs20_def, hreg20 g hne_si, hs19_saved g hg]
  have hs22_df : s22.flags.df = false := by
    rw [hs22_def]; dsimp only [i59]
    rw [hdf22, hs21_def, hdf21, hs20_def, hdf20, hs19_df]
  have hs22_canRet : canonical (s22.mem.readSize .q (s22.regs.get .rsp)) = true := by
    rw [hmem22_eq, hs22_rsp, ← hs18_mem, ← hs18_rsp]; exact hs18_canRet
  -- Build callee environment and invoke `Lantern.X86_64.lantern_update_checkpoints.equal`
  let cArgs : UpdateCheckpoints.Args := ⟨a.store, a.store + 104, a.store + 144⟩
  have hcEnt : UpdateCheckpoints.spec.entry s22.mem.read cArgs := by
    dsimp only [UpdateCheckpoints.spec, UpdateCheckpoints.entry, cArgs]
    unfold Fits at hstoreFit ⊢; rw [store_fixed_eq] at hstoreFit
    unfold UpdateCheckpoints.STORE_FIXED UpdateCheckpoints.STORE_CONFIG_OFFSET UpdateCheckpoints.CONFIG_SIZE
      UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET
      UpdateCheckpoints.CHECKPOINT_BYTES
    refine ⟨hstore8, by omega, by omega, by omega, by omega, by omega, Or.inl (by omega), Or.inl (by omega)⟩
  let eC : Env :=
    { base := calleeBase
      textSize := ucBytes.size
      fetch := fetchAt ucBytes ucInstrAt calleeBase
      loaded := bytesLoaded ucBytes calleeBase
      valid := True
      calleeName := e.calleeName
      cpu := s22
      authority := e.authority
      bound := 8
      entryOffset := 0 }
  have hCImg : Lantern.X86_64.lantern_update_checkpoints.HasImage eC := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hCAdm : Lantern.X86_64.lantern_update_checkpoints.machine.admissible eC s22.mem.read cArgs := by
    refine ⟨hCImg, ?_, rfl⟩
    refine
      { valid := trivial
        loaded := hload22C
        live := hlive22'
        pc := by simpa [eC] using hrip22_eq
        memory := fun _ => rfl
        argCount := by simp [Lantern.X86_64.lantern_update_checkpoints.argsList, UpdateCheckpoints.argsList]
        argFit := fun x hx => by
          simp [Lantern.X86_64.lantern_update_checkpoints.argsList, UpdateCheckpoints.argsList, cArgs] at hx
          unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit
          rcases hx with rfl | rfl | rfl <;> omega
        argValues := fun i hi => by
          match i with
          | 0 => simpa [Lantern.X86_64.lantern_update_checkpoints.argsList, UpdateCheckpoints.argsList, cArgs, sysvArgRegs] using hs22_rdi
          | 1 => simpa [Lantern.X86_64.lantern_update_checkpoints.argsList, UpdateCheckpoints.argsList, cArgs, sysvArgRegs] using hs22_rsi
          | 2 => simpa [Lantern.X86_64.lantern_update_checkpoints.argsList, UpdateCheckpoints.argsList, cArgs, sysvArgRegs] using hs22_rdx
          | n + 3 => simp [Lantern.X86_64.lantern_update_checkpoints.argsList, UpdateCheckpoints.argsList] at hi; omega
        direction := hs22_df
        aligned := by rw [hs22_rsp]; exact hBaseAdm.aligned
        stackFits := by dsimp [eC]; rw [hs22_rsp]; simpa [hbound_eq] using hBaseAdm.stackFits
        returnCanonical := hs22_canRet
        stackApart := fun p hp => by
          have hp' : stack e p := by
            unfold stack stackLow at hp ⊢; rw [hbound_eq]; simpa [eC, hs22_rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · intro hc; exact (hCalleeAuth p hc).2.2 (hBaseAdm.stackPerm p hp').2
          · intro hr
            apply (hBaseAdm.stackApart p hp').2.1
            change Within a.store STORE_FIXED p
            rcases hr with hr | hr | hr | hr <;>
              (simp only [cArgs, Within, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
                UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET, UpdateCheckpoints.CHECKPOINT_BYTES] at hr ⊢;
               rw [store_fixed_eq]; omega)
          · intro hw
            apply (hBaseAdm.stackApart p hp').2.2
            rcases hw with hw | hw <;>
              exact Or.inr (Or.inl (by
                simp only [cArgs, Within, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
                  UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET, UpdateCheckpoints.CHECKPOINT_BYTES,
                  STORE_JUSTIFIED_CHECKPOINT_OFFSET, CHECKPOINT_BYTES] at hw ⊢
                omega))
        dataApart := fun p hw hc => by
          have hw' : spec.writable m a p := by
            rcases hw with hw | hw <;>
              exact Or.inr (Or.inl (by
                simp only [cArgs, Within, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
                  UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET, UpdateCheckpoints.CHECKPOINT_BYTES,
                  STORE_JUSTIFIED_CHECKPOINT_OFFSET, CHECKPOINT_BYTES] at hw ⊢
                omega))
          exact (hCalleeAuth p hc).2.2 (hBaseAdm.writePerm p hw').2
        codePerm := fun p hc => ⟨(hCalleeAuth p hc).1, (hCalleeAuth p hc).2.1⟩
        stackPerm := fun p hp => by
          have hp' : stack e p := by
            unfold stack stackLow at hp ⊢; rw [hbound_eq]; simpa [eC, hs22_rsp] using hp
          exact hBaseAdm.stackPerm p hp'
        readPerm := fun p hr => by
          apply hBaseAdm.readPerm p
          change Within a.store STORE_FIXED p
          rcases hr with hr | hr | hr | hr <;>
            (simp only [cArgs, Within, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
              UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET, UpdateCheckpoints.CHECKPOINT_BYTES] at hr ⊢;
             rw [store_fixed_eq]; omega)
        writePerm := fun p hw => by
          apply hBaseAdm.writePerm p
          rcases hw with hw | hw <;>
            exact Or.inr (Or.inl (by
              simp only [cArgs, Within, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
                UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET, UpdateCheckpoints.CHECKPOINT_BYTES,
                STORE_JUSTIFIED_CHECKPOINT_OFFSET, CHECKPOINT_BYTES] at hw ⊢
              omega)) }
  obtain ⟨⟨fc, runC, trC, hrunC, hclC, rfl⟩, hForallC⟩ :=
    Lantern.X86_64.lantern_update_checkpoints.equal eC s22.mem.read cArgs hcEnt hCAdm
  obtain ⟨hGC, hRetC⟩ := hForallC fc (fnProject eC fc trC) ⟨trC, hrunC, hclC, rfl⟩
  -- Obtain exact trace shape for PublicTrace
  obtain ⟨fc_sh, trC_sh, hrunC_sh, hclC_sh, hreadsC_sh, hwritesC_sh, hcallsC_sh, hlenC_sh⟩ :=
    uc_trace_shape e calleeBase s22 a.store hstoreFit hlive22' hrip22_eq hs22_rdi hs22_rsi hs22_rdx
      hs22_rsp hload22C hs22_canRet hbound_eq hstack_ne_store
      (fun p hp hc => (hCalleeAuth p hc).2.2 (hBaseAdm.writePerm p (Or.inr (Or.inl hp))).2)
  obtain ⟨htrC_eq, hfc_eq⟩ := closes_unique hrunC hclC hrunC_sh hclC_sh
  -- Lift callee Run to caller fetch and prepend 22 prefix instructions
  have hdisjCode : ∀ q, (q - e.base).toNat < 95 → ¬((q - calleeBase).toNat < 77) :=
    fun q hq => hCalleeDisj q (by simpa [code, htext, presetBytes_size] using hq)
  have hAgree : ∀ s i, fetchAt ucBytes ucInstrAt calleeBase s = some i → e.fetch s = some i := by
    intro s i hf; rw [hfetch]; exact fetchAt_callee_lift a.preset disp e.base calleeBase hdisjCode s i hf
  have hrunC_lifted : X64Run e.fetch s22 trC fc := run_mono hAgree hrunC
  let tr2022 : List (Val × Instr) := [(s19.rip, i4e), (s20.rip, i52), (s21.rip, i59 disp)]
  let tr : List (Val × Instr) := pref19 ++ (tr2022 ++ trC)
  have hrun1922 : X64Run e.fetch s19 tr2022 s22 := by
    refine .step hlive19 hf19 ?_
    rw [← hs20_def]; refine .step hlive20' hf20 ?_
    rw [← hs21_def]; refine .step hlive21' hf21 ?_
    rw [← hs22_def]; exact .nil s22
  have hrun : X64Run e.fetch e.cpu tr fc :=
    Run.append hrun19 (Run.append hrun1922 hrunC_lifted)
  have hcl : closes 0 tr = true := by
    dsimp only [tr, tr2022]
    exact closes_append_nonret hcl19_nr
      (closes_prefix_step rfl rfl (closes_prefix_step rfl rfl (closes_prefix_step rfl rfl hclC)))
  -- Cleaner: prove exact s22_unch_outside directly!
  have hs22_mem_outside : ∀ p, ¬Within (a.store + 8) 8 p → ¬Within (a.store + 184) 32 p →
      s22.mem.read p = m p := fun p hn8 hn32 => by rw [hmem22_eq]; exact hs17_unch p hn8 hn32
  have hfc_unch_uc : ∀ p, ¬Within (a.store + 24) 80 p → ¬stack e p → fc.mem.read p = s22.mem.read p := by
    intro p hnw hnst
    have hnwC : ¬UpdateCheckpoints.spec.writable s22.mem.read cArgs p := by
      intro hw; apply hnw
      rcases hw with hw | hw <;>
        (simp only [cArgs, Within, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
          UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET, UpdateCheckpoints.CHECKPOINT_BYTES] at hw ⊢; omega)
    have hnstC : ¬stack eC p := by
      intro hst; apply hnst
      unfold stack stackLow at hst ⊢; rw [hbound_eq]; simpa [eC, hs22_rsp] using hst
    exact hGC.unchanged p hnwC (fun h => h) hnstC
  have hres : spec.result m a (fnProject e fc tr).status (fnProject e fc tr).after := by
    dsimp only [spec, OnTickPerSlot.spec]; unfold OnTickPerSlot.result
    obtain ⟨st, hst_eq, hst_t, hst_p, hst_j, hst_f⟩ := ref_ok_fields htimeLt hprev_le hcurrLe hdurNz
    rw [hst_eq]; dsimp only; rw [hst_t, hst_p, hst_j, hst_f]
    simp only [hnew_slot, hmod0, and_self, ↓reduceIte]
    have htime_ok : HoldsU64 fc.mem.read (a.store + 8) (UInt64.ofNat a.timeMs).toNat := by
      have hpt : ∀ j < 8, fc.mem.read (addr (a.store + 8 + j)) = s17.mem.read (addr (a.store + 8 + j)) := by
        intro j hj
        have hlt64 : a.store + 8 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
        have hn80 : ¬Within (a.store + 24) 80 (addr (a.store + 8 + j)) := by
          unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
        have hnst : ¬stack e (addr (a.store + 8 + j)) :=
          hstack_ne_store _ ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega,
                             by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; rw [store_fixed_eq]; omega⟩
        rw [hfc_unch_uc _ hn80 hnst, hmem22_eq]
      refine ⟨by rw [UInt64.toNat_ofNat_of_lt' htimeLt]; exact htimeLt, ?_⟩
      unfold u64At; rw [readLE_eq_of_pointwise _ _ 8 (a.store + 8) hpt]
      exact hs17_time_ok.2
    have hroot_ok : HoldsRoot fc.mem.read (a.store + 184) (Vector.replicate 32 0) := by
      rw [holdsRoot_zero_iff]; intro i hi
      have hlt64 : a.store + 184 + i < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
      have hn80 : ¬Within (a.store + 24) 80 (addr (a.store + 184 + i)) := by
        unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
      have hnst : ¬stack e (addr (a.store + 184 + i)) :=
        hstack_ne_store _ ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega,
                           by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; rw [store_fixed_eq]; omega⟩
      change fc.mem.read (addr (a.store + 184 + i)) = 0#8
      rw [hfc_unch_uc _ hn80 hnst, hmem22_eq]
      have hb := (holdsRoot_zero_iff s17.mem.read (a.store + 184)).mp hs17_pbr_zero i hi
      exact hb
    have hm_eq_chk : ∀ off, (off = 24 ∨ off = 64 ∨ off = 104 ∨ off = 144) →
        u64At s22.mem.read (a.store + off) = u64At m (a.store + off) := by
      intro off hoff
      apply readLE_eq_of_pointwise; intro j hj
      have hlt64 : a.store + off + j < 2 ^ 64 := by
        unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit
        rcases hoff with rfl | rfl | rfl | rfl <;> omega
      apply hs22_mem_outside
      · unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; rcases hoff with rfl | rfl | rfl | rfl <;> omega
      · unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; rcases hoff with rfl | rfl | rfl | rfl <;> omega
    have hm_eq_cp : ∀ off, (off = 24 ∨ off = 64 ∨ off = 104 ∨ off = 144) →
        UpdateCheckpoints.checkpointAt s22.mem.read (a.store + off) =
        UpdateCheckpoints.checkpointAt m (a.store + off) := by
      intro off hoff
      have hpt : ∀ i < 40, s22.mem.read (addr (a.store + off + i)) = m (addr (a.store + off + i)) := by
        intro i hi
        have hlt64 : a.store + off + i < 2 ^ 64 := by
          unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit
          rcases hoff with rfl | rfl | rfl | rfl <;> omega
        apply hs22_mem_outside
        · unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; rcases hoff with rfl | rfl | rfl | rfl <;> omega
        · unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; rcases hoff with rfl | rfl | rfl | rfl <;> omega
      unfold UpdateCheckpoints.checkpointAt UpdateCheckpoints.CHECKPOINT_EPOCH_OFFSET UpdateCheckpoints.CHECKPOINT_ROOT_OFFSET
      simp only [Nat.add_zero]
      have hE : UInt64.ofNat (u64At s22.mem.read (a.store + off)) = UInt64.ofNat (u64At m (a.store + off)) :=
        congrArg UInt64.ofNat (hm_eq_chk off hoff)
      have hR : Vector.ofFn (fun i : Fin 32 => byteAt s22.mem.read (a.store + off + 8 + i.val)) =
          Vector.ofFn (fun i : Fin 32 => byteAt m (a.store + off + 8 + i.val)) := by
        refine congrArg Vector.ofFn (funext fun i => ?_)
        dsimp only [byteAt]; rw [Nat.add_assoc, hpt (8 + i.val) (by omega)]
      rw [hE, hR]
    have hresC := hGC.result
    dsimp only [Lantern.X86_64.lantern_update_checkpoints.spec, UpdateCheckpoints.spec,
      Spec.result, UpdateCheckpoints.result, fnProject] at hresC
    rw [UpdateCheckpoints.expectedStore_justifiedCheckpoint, UpdateCheckpoints.expectedStore_finalizedCheckpoint] at hresC
    dsimp only [cArgs, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
      UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET] at hresC
    simp only [hm_eq_chk 24 (Or.inl rfl), hm_eq_chk 104 (Or.inr (Or.inr (Or.inl rfl))),
        hm_eq_chk 64 (Or.inr (Or.inl rfl)), hm_eq_chk 144 (Or.inr (Or.inr (Or.inr rfl))),
        hm_eq_cp 24 (Or.inl rfl), hm_eq_cp 104 (Or.inr (Or.inr (Or.inl rfl))),
        hm_eq_cp 64 (Or.inr (Or.inl rfl)), hm_eq_cp 144 (Or.inr (Or.inr (Or.inr rfl)))] at hresC
    dsimp only [STORE_JUSTIFIED_CHECKPOINT_OFFSET, STORE_UNREALIZED_JUSTIFIED_CHECKPOINT_OFFSET,
      STORE_FINALIZED_CHECKPOINT_OFFSET, STORE_UNREALIZED_FINALIZED_CHECKPOINT_OFFSET]
    exact ⟨htime_ok, hroot_ok, hresC.1, hresC.2⟩
  have hret : Returned e fc := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := hRetC.1
      change fc.rip = s22.mem.readSize .q (s22.regs.get .rsp) at h1
      have hmr : s22.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        apply readSize_q_eq_of_pointwise; intro j hj
        have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          unfold stack stackLow; rw [hbound_eq]
          have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by bv_omega
          rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact hj
        have hn8 : ¬Within (a.store + 8) 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun hw =>
          hstack_ne_store _ ⟨by unfold Within at hw; omega, by unfold Within at hw; rw [store_fixed_eq]; omega⟩ hstk
        have hn32 : ¬Within (a.store + 184) 32 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun hw =>
          hstack_ne_store _ ⟨by unfold Within at hw; omega, by unfold Within at hw; rw [store_fixed_eq]; omega⟩ hstk
        rw [hs22_mem_outside _ hn8 hn32, hmem0_read]
      rw [h1, hs22_rsp, hmr]
    · have h1 := hRetC.2.1; change fc.regs.get .rsp = s22.regs.get .rsp + 8 at h1; rw [h1, hs22_rsp]
    · intro g hg; have h1 := hRetC.2.2.1 g hg; change fc.regs.get g = s22.regs.get g at h1; rw [h1, hs22_saved g hg]
    · exact hRetC.2.2.2
  have hobs_prefix_split :
      observe e.cpu (tr.map Prod.snd) =
        (obs19 ++ [(s19, i4e), (s20, i52), (s21, i59 disp)]) ++ observe s22 (trC.map Prod.snd) := by
    dsimp only [tr, tr2022]
    rw [List.map_append, List.map_append, observe_append, run_foldl_eq hrun19, hobs19,
      observe_append, run_foldl_eq hrun1922, List.append_assoc]
    rw [show observe s19 (List.map Prod.snd [(s19.rip, i4e), (s20.rip, i52), (s21.rip, i59 disp)]) =
      [(s19, i4e), (s20, i52), (s21, i59 disp)] by
        simp only [List.map_cons, List.map_nil, observe, ← hs20_def, ← hs21_def]]
  have h1921_r : fnDataBytes e false [(s19, i4e), (s20, i52), (s21, i59 disp)] = [] := by
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, i4e, i52, i59]
  have h1921_w : fnDataBytes e true [(s19, i4e), (s20, i52), (s21, i59 disp)] = [] := by
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, i4e, i52, i59]
  have hs22_24 : u64At s22.mem.read (a.store + 24) = u64At m (a.store + 24) := by
    apply readLE_eq_of_pointwise; intro j hj
    have hlt64 : a.store + 24 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
    exact hs22_mem_outside _ (by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)
      (by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)
  have hs22_64 : u64At s22.mem.read (a.store + 64) = u64At m (a.store + 64) := by
    apply readLE_eq_of_pointwise; intro j hj
    have hlt64 : a.store + 64 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
    exact hs22_mem_outside _ (by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)
      (by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)
  have hs22_104 : u64At s22.mem.read (a.store + 104) = u64At m (a.store + 104) := by
    apply readLE_eq_of_pointwise; intro j hj
    have hlt64 : a.store + 104 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
    exact hs22_mem_outside _ (by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)
      (by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)
  have hs22_144 : u64At s22.mem.read (a.store + 144) = u64At m (a.store + 144) := by
    apply readLE_eq_of_pointwise; intro j hj
    have hlt64 : a.store + 144 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
    exact hs22_mem_outside _ (by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)
      (by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)
  have hreads : (fnProject e fc tr).reads =
      ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 416 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 416 + j)) ++
       (if u64At m (a.store + 24) < u64At m (a.store + 104) then
         (List.range 8).map (fun j => addr (a.store + 104 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 24 + j)) ++
         (List.range 16).map (fun j => addr (a.store + 104 + j)) ++
         (List.range 16).map (fun j => addr (a.store + 120 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 136 + j))
       else
         (List.range 8).map (fun j => addr (a.store + 104 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 24 + j))) ++
       (if u64At m (a.store + 64) < u64At m (a.store + 144) then
         (List.range 8).map (fun j => addr (a.store + 144 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 64 + j)) ++
         (List.range 16).map (fun j => addr (a.store + 144 + j)) ++
         (List.range 16).map (fun j => addr (a.store + 160 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 176 + j))
       else
         (List.range 8).map (fun j => addr (a.store + 144 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 64 + j)))).filter (ucPubFilter e) := by
    dsimp only [fnProject]
    rw [hobs_prefix_split, fnDataBytes_append, fnDataBytes_append, h1921_r, List.append_nil, hs18_obs_reads,
      htrC_eq, hreadsC_sh, hs22_24, hs22_104, hs22_64, hs22_144]
    split <;> split <;> simp only [List.filter_append, List.append_assoc]
  have hwrites : (fnProject e fc tr).writes =
      ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 16).map (fun j => addr (a.store + 184 + j)) ++
       (List.range 16).map (fun j => addr (a.store + 200 + j)) ++
       (if u64At m (a.store + 24) < u64At m (a.store + 104) then
         (List.range 16).map (fun j => addr (a.store + 24 + j)) ++
         (List.range 16).map (fun j => addr (a.store + 40 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 56 + j))
       else []) ++
       (if u64At m (a.store + 64) < u64At m (a.store + 144) then
         (List.range 16).map (fun j => addr (a.store + 64 + j)) ++
         (List.range 16).map (fun j => addr (a.store + 80 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 96 + j))
       else [])).filter (ucPubFilter e) := by
    dsimp only [fnProject]
    rw [hobs_prefix_split, fnDataBytes_append, fnDataBytes_append, h1921_w, List.append_nil, hs18_obs_writes,
      htrC_eq, hwritesC_sh, hs22_24, hs22_104, hs22_64, hs22_144]
    split <;> split <;> simp only [List.filter_append, List.filter_nil, List.append_assoc]
  have hcalls : (fnProject e fc tr).calls = [] := by
    dsimp only [fnProject]
    rw [hobs_prefix_split, calls_append, calls_append, hcalls19, htrC_eq, hcallsC_sh]; rfl
  have hstack : (fnProject e fc tr).stack ≤ 8 := by
    dsimp only [fnProject]
    rw [hobs_prefix_split]
    have hst_p : ∀ x ∈ obs19 ++ [(s19, i4e), (s20, i52), (s21, i59 disp)],
        x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hs18_rsp_all x h1
      · rcases List.mem_cons.mp h2 with rfl | h2; · exact hs19_rsp
        rcases List.mem_cons.mp h2 with rfl | h2; · exact hs20_rsp
        rcases List.mem_cons.mp h2 with rfl | h2; · exact hs21_rsp
        cases h2
    have hst_c : stackUse e (observe s22 (trC.map Prod.snd)) ≤ 8 := by
      have hc := hGC.stack
      dsimp only [fnProject, stackUse, eC, Lantern.X86_64.lantern_update_checkpoints.spec, UpdateCheckpoints.spec, Spec.stackBound, UpdateCheckpoints.stackBytes] at hc
      simpa [stackUse, hs22_rsp] using hc
    have hne_pref : (obs19 ++ [(s19, i4e), (s20, i52), (s21, i59 disp)]).isEmpty = false := by
      cases obs19 <;> rfl
    change ((obs19 ++ [(s19, i4e), (s20, i52), (s21, i59 disp)]) ++ observe s22 (trC.map Prod.snd)).foldl
        (fun acc x => max acc (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat) 0 ≤ 8
    rw [List.foldl_append, stackUse_foldl_const e hst_p, hne_pref]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_max]
    -- Now foldl over obsC starting at 8, while hst_c starts at 0
    suffices ∀ {l : List (Cpu × Instr)} {a b : Nat},
        l.foldl (fun acc x => max acc (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat) (max a b) =
        max a (l.foldl (fun acc x => max acc (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat) b) by
      have h8 : (8 : Nat) = max 8 0 := rfl
      rw [h8, this]
      exact Nat.max_le.mpr ⟨Nat.le_refl 8, by simpa [stackUse] using hst_c⟩
    intro l
    induction l with
    | nil => intro a b; rfl
    | cons y ys ih => intro a b; simp only [List.foldl_cons, Nat.max_assoc, ih]
  have hsteps : (fnProject e fc tr).steps =
      25 +
      (if u64At m (a.store + 24) < u64At m (a.store + 104) then 9 else 3) +
      (if u64At m (a.store + 64) < u64At m (a.store + 144) then 9 else 3) := by
    dsimp only [fnProject, tr, tr2022]
    rw [List.length_append, List.length_append, hpref19_len, htrC_eq, hlenC_sh,
      hs22_24, hs22_104, hs22_64, hs22_144]
    simp [Nat.add_assoc]; omega
  refine ⟨fc, tr, hrun, hcl, ⟨hres, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, hret, ?_, ?_, hcalls, ?_⟩
  · intro p hp
    rw [hwrites] at hp
    have hm := (List.mem_filter.mp hp).1
    have h_in8 : p ∈ (List.range 8).map (fun j => addr (a.store + 8 + j)) → spec.writable m a p := by
      intro hpm; rcases List.mem_map.mp hpm with ⟨j, hj, rfl⟩
      have hj8 := List.mem_range.mp hj
      have hlt64 : a.store + 8 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
      exact Or.inl ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold STORE_TIME_MS_OFFSET; omega,
                    by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold STORE_TIME_MS_OFFSET; omega⟩
    have h_in16 : ∀ off, (off = 184 ∨ off = 200) →
        p ∈ (List.range 16).map (fun j => addr (a.store + off + j)) → spec.writable m a p := by
      intro off hoff hpm; rcases List.mem_map.mp hpm with ⟨j, hj, rfl⟩
      have hj16 := List.mem_range.mp hj
      have hlt64 : a.store + off + j < 2 ^ 64 := by
        unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit
        rcases hoff with rfl | rfl <;> omega
      exact Or.inr (Or.inr ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold STORE_PROPOSER_BOOST_ROOT_OFFSET; rcases hoff with rfl | rfl <;> omega,
                             by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES; rcases hoff with rfl | rfl <;> omega⟩)
    have h_in_cp : ∀ off len, (24 ≤ off ∧ off + len ≤ 104) →
        p ∈ (List.range len).map (fun j => addr (a.store + off + j)) → spec.writable m a p := by
      intro off len hle hpm; rcases List.mem_map.mp hpm with ⟨j, hj, rfl⟩
      have hjL := List.mem_range.mp hj
      have hlt64 : a.store + off + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
      exact Or.inr (Or.inl ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET; omega,
                             by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES UpdateCheckpoints.CHECKPOINT_BYTES; omega⟩)
    simp only [List.mem_append] at hm
    rcases hm with (((h1 | h1) | h1) | h1) | h1
    · left; exact h_in8 h1
    · left; exact h_in16 184 (Or.inl rfl) h1
    · left; exact h_in16 200 (Or.inr rfl) h1
    · left; split at h1
      · rcases List.mem_append.mp h1 with h1 | h1
        · rcases List.mem_append.mp h1 with h1 | h1
          · exact h_in_cp 24 16 (by omega) h1
          · exact h_in_cp 40 16 (by omega) h1
        · exact h_in_cp 56 8 (by omega) h1
      · cases h1
    · left; split at h1
      · rcases List.mem_append.mp h1 with h1 | h1
        · rcases List.mem_append.mp h1 with h1 | h1
          · exact h_in_cp 64 16 (by omega) h1
          · exact h_in_cp 80 16 (by omega) h1
        · exact h_in_cp 96 8 (by omega) h1
      · cases h1
  · intro p hp
    rw [hreads] at hp
    have hm := (List.mem_filter.mp hp).1
    have h_in : ∀ off len, off + len ≤ STORE_FIXED →
        p ∈ (List.range len).map (fun j => addr (a.store + off + j)) → spec.readable m a p := by
      intro off len hle hpm; rcases List.mem_map.mp hpm with ⟨j, hj, rfl⟩
      have hjL := List.mem_range.mp hj
      have hlt64 : a.store + off + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit hle; omega
      exact ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega,
             by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega⟩
    simp only [List.mem_append] at hm
    rcases hm with (((((((h1 | h1) | h1) | h1) | h1) | h1) | h1) | h1)
    · left; exact h_in 8 8 (by rw [store_fixed_eq]; omega) h1
    · left; exact h_in 16 8 (by rw [store_fixed_eq]; omega) h1
    · left; exact h_in 416 8 (by rw [store_fixed_eq]; omega) h1
    · left; exact h_in 8 8 (by rw [store_fixed_eq]; omega) h1
    · left; exact h_in 16 8 (by rw [store_fixed_eq]; omega) h1
    · left; exact h_in 416 8 (by rw [store_fixed_eq]; omega) h1
    · left; split at h1
      · rcases List.mem_append.mp h1 with h1 | h1
        · rcases List.mem_append.mp h1 with h1 | h1
          · rcases List.mem_append.mp h1 with h1 | h1
            · rcases List.mem_append.mp h1 with h1 | h1
              · exact h_in 104 8 (by rw [store_fixed_eq]; omega) h1
              · exact h_in 24 8 (by rw [store_fixed_eq]; omega) h1
            · exact h_in 104 16 (by rw [store_fixed_eq]; omega) h1
          · exact h_in 120 16 (by rw [store_fixed_eq]; omega) h1
        · exact h_in 136 8 (by rw [store_fixed_eq]; omega) h1
      · rcases List.mem_append.mp h1 with h1 | h1
        · exact h_in 104 8 (by rw [store_fixed_eq]; omega) h1
        · exact h_in 24 8 (by rw [store_fixed_eq]; omega) h1
    · left; split at h1
      · rcases List.mem_append.mp h1 with h1 | h1
        · rcases List.mem_append.mp h1 with h1 | h1
          · rcases List.mem_append.mp h1 with h1 | h1
            · rcases List.mem_append.mp h1 with h1 | h1
              · exact h_in 144 8 (by rw [store_fixed_eq]; omega) h1
              · exact h_in 64 8 (by rw [store_fixed_eq]; omega) h1
            · exact h_in 144 16 (by rw [store_fixed_eq]; omega) h1
          · exact h_in 160 16 (by rw [store_fixed_eq]; omega) h1
        · exact h_in 176 8 (by rw [store_fixed_eq]; omega) h1
      · rcases List.mem_append.mp h1 with h1 | h1
        · exact h_in 144 8 (by rw [store_fixed_eq]; omega) h1
        · exact h_in 64 8 (by rw [store_fixed_eq]; omega) h1
  · intro p hnw _ hnst
    have hn8 : ¬Within (a.store + 8) 8 p := fun h => hnw (Or.inl h)
    have hn80 : ¬Within (a.store + 24) 80 p := fun h => hnw (Or.inr (Or.inl h))
    have hn32 : ¬Within (a.store + 184) 32 p := fun h => hnw (Or.inr (Or.inr h))
    change fc.mem.read p = m p
    rw [hfc_unch_uc p hn80 hnst, hs22_mem_outside p hn8 hn32]
  · intro _ p hst; exact False.elim hst
  · intro _; rfl
  · intro c hc; rw [hcalls] at hc; cases hc
  · exact Nat.le_trans hstack (by dsimp only [spec, Spec.stackBound, OnTickPerSlot.spec, stackBytes]; omega)
  · rw [hsteps]; dsimp only [stepBound]
    by_cases hA : u64At m (a.store + 24) < u64At m (a.store + 104) <;>
      by_cases hB : u64At m (a.store + 64) < u64At m (a.store + 144) <;>
      simp only [hA, hB, ↓reduceIte] <;> decide
  · rw [hreads]; simp only [List.append_assoc]
  · rw [hwrites]; simp only [List.append_assoc]
  · exact hsteps

private theorem eval_fn_nomod (e : Env) (m : Memory) (a : Args)
    (hBaseAdm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound_eq : e.bound = 8)
    (hstoreFit : Fits a.store STORE_FIXED)
    (htimeLt : a.timeMs < 2 ^ 64) (hprev_le : genesisTimeMs m a ≤ storeTimeMs m a)
    (hcurrLe : genesisTimeMs m a ≤ a.timeMs) (hdurNz : slotDurationMs m a ≠ 0)
    (hnew_slot : prevSlot m a < currSlot m a) (hmod0 : currSlot m a % slotsPerEpoch a.preset ≠ 0)
    (hmem0_read : e.cpu.mem.read = m)
    (hstack_ne_store : ∀ p, Within a.store STORE_FIXED p → ¬stack e p)
    (s17 s18 s19 : Cpu) (pref19 : List (Val × Instr)) (obs19 : List (Cpu × Instr))
    (hrun19 : X64Run e.fetch e.cpu pref19 s19)
    (hobs19 : observe e.cpu (pref19.map Prod.snd) = obs19)
    (hpref19_len : pref19.length = 19)
    (hcl19_nr : ∀ x ∈ pref19, isReturn x.2 = false ∧ isCall x.2 = false)
    (hlive19 : s19.ms = none)
    (hf19 : e.fetch s19 = some i5e)
    (hmem19_eq : s19.mem = s17.mem)
    (hs19_rsp : s19.regs.get .rsp = e.cpu.regs.get .rsp)
    (hreg19 : s19.regs = s18.regs)
    (hdf19 : s19.flags.df = s18.flags.df)
    (hs18_saved : ∀ g ∈ sysvCalleeSaved, s18.regs.get g = e.cpu.regs.get g)
    (hs18_df : s18.flags.df = false)
    (hs17_unch : ∀ p, ¬Within (a.store + 8) 8 p → ¬Within (a.store + 184) 32 p → s17.mem.read p = m p)
    (hs17_time_ok : HoldsU64 s17.mem.read (a.store + 8) (UInt64.ofNat a.timeMs).toNat)
    (hs17_pbr_zero : HoldsRoot s17.mem.read (a.store + 184) (Vector.replicate 32 0))
    (hs18_obs_reads : fnDataBytes e false obs19 =
      ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 416 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 416 + j))).filter (ucPubFilter e))
    (hs18_obs_writes : fnDataBytes e true obs19 =
      ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 16).map (fun j => addr (a.store + 184 + j)) ++
       (List.range 16).map (fun j => addr (a.store + 200 + j))).filter (ucPubFilter e))
    (hs18_rsp_all : ∀ x ∈ obs19, x.1.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcalls19 : calls e obs19 = []) :
    ∃ f trace,
      X64Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (fnProject e f trace) ∧
      Returned e f ∧
      (fnProject e f trace).reads =
        ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 416 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 8 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 416 + j))).filter (ucPubFilter e) ∧
      (fnProject e f trace).writes =
        ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
         (List.range 16).map (fun j => addr (a.store + 184 + j)) ++
         (List.range 16).map (fun j => addr (a.store + 200 + j))).filter (ucPubFilter e) ∧
      (fnProject e f trace).calls = [] ∧
      (fnProject e f trace).steps = 20 := by
  have hs19_mem_rsp : s19.mem.readSize .q (s19.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hmem19_eq, hs19_rsp]; apply readSize_q_eq_of_pointwise; intro j hj
    have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold stack stackLow; rw [hbound_eq]
      have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by bv_omega
      rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hj
    have hn8 : ¬Within (a.store + 8) 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun hw =>
      hstack_ne_store _ ⟨by unfold Within at hw; omega, by unfold Within at hw; rw [store_fixed_eq]; omega⟩ hstk
    have hn32 : ¬Within (a.store + 184) 32 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun hw =>
      hstack_ne_store _ ⟨by unfold Within at hw; omega, by unfold Within at hw; rw [store_fixed_eq]; omega⟩ hstk
    rw [hs17_unch _ hn8 hn32, hmem0_read]
  let s20 := X86.step i5e s19
  obtain ⟨hlive20, hmem20, hrip20, hdf20, hrsp20, hreg20⟩ :=
    step_ret_plain s19 hlive19 (by rw [hs19_mem_rsp]; exact hBaseAdm.returnCanonical)
  let tr : List (Val × Instr) := pref19 ++ [(s19.rip, i5e)]
  have hrun : X64Run e.fetch e.cpu tr s20 :=
    Run.append hrun19 (.step hlive19 hf19 (.nil s20))
  have hcl : closes 0 tr = true :=
    closes_append_ret (fun x hx => ⟨(hcl19_nr x hx).2, (hcl19_nr x hx).1⟩) rfl
  have hmem20_eq : s20.mem = s17.mem := by change (X86.step _ s19).mem = _; rw [hmem20, hmem19_eq]
  have hres : spec.result m a (fnProject e s20 tr).status (fnProject e s20 tr).after := by
    dsimp only [spec, OnTickPerSlot.spec]; unfold OnTickPerSlot.result
    obtain ⟨st, hst_eq, hst_t, hst_p, hst_j, hst_f⟩ := ref_ok_fields htimeLt hprev_le hcurrLe hdurNz
    rw [hst_eq]; dsimp only; rw [hst_t, hst_p, hst_j, hst_f]
    simp only [hnew_slot, hmod0, and_false, ↓reduceIte]
    have hjust_ok : UpdateCheckpoints.HoldsCheckpoint s20.mem.read (a.store + 24)
        (UpdateCheckpoints.checkpointAt m (a.store + 24)) := by
      rw [UpdateCheckpoints.holdsCheckpoint_checkpointAt_iff]; intro i hi
      change s20.mem.read (addr (a.store + 24 + i)) = m (addr (a.store + 24 + i))
      rw [hmem20_eq]
      have hlt64 : a.store + 24 + i < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; unfold UpdateCheckpoints.CHECKPOINT_BYTES at hi; omega
      exact hs17_unch _ (by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)
        (by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold UpdateCheckpoints.CHECKPOINT_BYTES at hi; omega)
    have hfin_ok : UpdateCheckpoints.HoldsCheckpoint s20.mem.read (a.store + 64)
        (UpdateCheckpoints.checkpointAt m (a.store + 64)) := by
      rw [UpdateCheckpoints.holdsCheckpoint_checkpointAt_iff]; intro i hi
      change s20.mem.read (addr (a.store + 64 + i)) = m (addr (a.store + 64 + i))
      rw [hmem20_eq]
      have hlt64 : a.store + 64 + i < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; unfold UpdateCheckpoints.CHECKPOINT_BYTES at hi; omega
      exact hs17_unch _ (by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega)
        (by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold UpdateCheckpoints.CHECKPOINT_BYTES at hi; omega)
    refine ⟨?_, ?_, hjust_ok, hfin_ok⟩
    · dsimp only [fnProject]; rw [hmem20_eq]; exact hs17_time_ok
    · dsimp only [fnProject]; rw [hmem20_eq]; exact hs17_pbr_zero
  have hret : Returned e s20 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (X86.step _ s19).rip = _
      rw [hrip20, hs19_mem_rsp]
    · change (X86.step _ s19).regs.get .rsp = _; rw [hrsp20, hs19_rsp]
    · intro g hg
      have hne : g ≠ .rsp := fun h => by subst h; simp [sysvCalleeSaved] at hg
      change (X86.step _ s19).regs.get g = _
      rw [hreg20 g hne]; change s19.regs.get g = _; rw [hreg19, hs18_saved g hg]
    · change (X86.step _ s19).flags.df = false; rw [hdf20, hdf19, hs18_df]
  have hobs : observe e.cpu (tr.map Prod.snd) = obs19 ++ [(s19, i5e)] := by
    dsimp only [tr]
    rw [List.map_append, observe_append, run_foldl_eq hrun19, hobs19]
    rfl
  have hreads : (fnProject e s20 tr).reads =
      ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 416 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 416 + j))).filter (ucPubFilter e) := by
    dsimp only [fnProject]; rw [hobs, fnDataBytes_append, fnDataBytes_ret_nil e s19 (by omega) (by omega) hs19_rsp,
      List.append_nil, hs18_obs_reads]
  have hwrites : (fnProject e s20 tr).writes =
      ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 16).map (fun j => addr (a.store + 184 + j)) ++
       (List.range 16).map (fun j => addr (a.store + 200 + j))).filter (ucPubFilter e) := by
    dsimp only [fnProject]; rw [hobs, fnDataBytes_append, fnDataBytes_ret_write_nil, List.append_nil, hs18_obs_writes]
  have hcalls : (fnProject e s20 tr).calls = [] := by
    dsimp only [fnProject]; rw [hobs, calls_append, hcalls19]; rfl
  have hstack : (fnProject e s20 tr).stack = 8 := by
    dsimp only [fnProject, stackUse]; rw [hobs]
    rw [stackUse_foldl_const e fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hs18_rsp_all x h1
      · rcases List.mem_singleton.mp h2 with rfl; exact hs19_rsp]
    have hne : (obs19 ++ [(s19, i5e)]).isEmpty = false := by cases obs19 <;> rfl
    rw [hne]; rfl
  refine ⟨s20, tr, hrun, hcl, ⟨hres, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, hret, ?_, ?_, hcalls, ?_⟩
  · intro p hp; rw [hwrites] at hp
    have hm := (List.mem_filter.mp hp).1
    simp only [List.mem_append] at hm
    rcases hm with (h1 | h1) | h1
    · left; rcases List.mem_map.mp h1 with ⟨j, hj, rfl⟩
      have hj8 := List.mem_range.mp hj
      have hlt64 : a.store + 8 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
      exact Or.inl ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold STORE_TIME_MS_OFFSET; omega,
                    by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold STORE_TIME_MS_OFFSET; omega⟩
    · left; rcases List.mem_map.mp h1 with ⟨j, hj, rfl⟩
      have hj16 := List.mem_range.mp hj
      have hlt64 : a.store + 184 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
      exact Or.inr (Or.inr ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold STORE_PROPOSER_BOOST_ROOT_OFFSET; omega,
                             by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES; omega⟩)
    · left; rcases List.mem_map.mp h1 with ⟨j, hj, rfl⟩
      have hj16 := List.mem_range.mp hj
      have hlt64 : a.store + 200 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
      exact Or.inr (Or.inr ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold STORE_PROPOSER_BOOST_ROOT_OFFSET; omega,
                             by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES; omega⟩)
  · intro p hp; rw [hreads] at hp
    have hm := (List.mem_filter.mp hp).1
    have h_in : ∀ {off} (hoff : off + 8 ≤ STORE_FIXED),
        p ∈ (List.range 8).map (fun j => addr (a.store + off + j)) → spec.readable m a p := by
      intro off hoff hpm
      rcases List.mem_map.mp hpm with ⟨j, hj, rfl⟩
      have hj8 := List.mem_range.mp hj
      have hlt64 : a.store + off + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit hoff; omega
      exact ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega,
             by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega⟩
    simp only [List.mem_append] at hm
    rcases hm with ((((h1 | h1) | h1) | h1) | h1) | h1
    · left; exact h_in (by rw [store_fixed_eq]; omega) h1
    · left; exact h_in (by rw [store_fixed_eq]; omega) h1
    · left; exact h_in (by rw [store_fixed_eq]; omega) h1
    · left; exact h_in (by rw [store_fixed_eq]; omega) h1
    · left; exact h_in (by rw [store_fixed_eq]; omega) h1
    · left; exact h_in (by rw [store_fixed_eq]; omega) h1
  · intro p hnw _ _; change s20.mem.read p = m p
    have hn8 : ¬Within (a.store + 8) 8 p := fun h => hnw (Or.inl h)
    have hn32 : ¬Within (a.store + 184) 32 p := fun h => hnw (Or.inr (Or.inr h))
    rw [hmem20_eq]; exact hs17_unch p hn8 hn32
  · intro _ p hst; exact False.elim hst
  · intro _; rfl
  · intro c hc; rw [hcalls] at hc; cases hc
  · rw [hstack]; dsimp only [spec, Spec.stackBound, OnTickPerSlot.spec, stackBytes]; omega
  · dsimp only [fnProject, tr, stepBound]; rw [List.length_append, hpref19_len]; simp only [List.length_singleton]; omega
  · exact hreads
  · exact hwrites
  · dsimp only [fnProject, tr]; rw [List.length_append, hpref19_len]; rfl

private theorem eval_fn (e : Env) (m : Memory) (a : Args)
    (hCalleePreset : HasCalleePreset e a.preset)
    (hBaseAdm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hentry : spec.entry m a) :
    ∃ f trace,
      X64Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (fnProject e f trace) ∧
      Returned e f ∧
      (fnProject e f trace).reads =
        ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
         if storeTimeMs m a < genesisTimeMs m a then []
         else
           (List.range 8).map (fun j => addr (a.store + 416 + j)) ++
           (List.range 8).map (fun j => addr (a.store + 8 + j)) ++
           (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
           (List.range 8).map (fun j => addr (a.store + 416 + j)) ++
           if prevSlot m a < currSlot m a then
             if currSlot m a % slotsPerEpoch a.preset = 0 then
               (if u64At m (a.store + 24) < u64At m (a.store + 104) then
                 (List.range 8).map (fun j => addr (a.store + 104 + j)) ++
                 (List.range 8).map (fun j => addr (a.store + 24 + j)) ++
                 (List.range 16).map (fun j => addr (a.store + 104 + j)) ++
                 (List.range 16).map (fun j => addr (a.store + 120 + j)) ++
                 (List.range 8).map (fun j => addr (a.store + 136 + j))
               else
                 (List.range 8).map (fun j => addr (a.store + 104 + j)) ++
                 (List.range 8).map (fun j => addr (a.store + 24 + j))) ++
               (if u64At m (a.store + 64) < u64At m (a.store + 144) then
                 (List.range 8).map (fun j => addr (a.store + 144 + j)) ++
                 (List.range 8).map (fun j => addr (a.store + 64 + j)) ++
                 (List.range 16).map (fun j => addr (a.store + 144 + j)) ++
                 (List.range 16).map (fun j => addr (a.store + 160 + j)) ++
                 (List.range 8).map (fun j => addr (a.store + 176 + j))
               else
                 (List.range 8).map (fun j => addr (a.store + 144 + j)) ++
                 (List.range 8).map (fun j => addr (a.store + 64 + j)))
             else []
           else []).filter (ucPubFilter e) ∧
      (fnProject e f trace).writes =
        (if storeTimeMs m a < genesisTimeMs m a then []
         else
           (List.range 8).map (fun j => addr (a.store + 8 + j)) ++
           if prevSlot m a < currSlot m a then
             (List.range 16).map (fun j => addr (a.store + 184 + j)) ++
             (List.range 16).map (fun j => addr (a.store + 200 + j)) ++
             if currSlot m a % slotsPerEpoch a.preset = 0 then
               (if u64At m (a.store + 24) < u64At m (a.store + 104) then
                 (List.range 16).map (fun j => addr (a.store + 24 + j)) ++
                 (List.range 16).map (fun j => addr (a.store + 40 + j)) ++
                 (List.range 8).map (fun j => addr (a.store + 56 + j))
               else []) ++
               (if u64At m (a.store + 64) < u64At m (a.store + 144) then
                 (List.range 16).map (fun j => addr (a.store + 64 + j)) ++
                 (List.range 16).map (fun j => addr (a.store + 80 + j)) ++
                 (List.range 8).map (fun j => addr (a.store + 96 + j))
               else [])
             else []
           else []).filter (ucPubFilter e) ∧
      (fnProject e f trace).calls = [] ∧
      (fnProject e f trace).steps =
        if storeTimeMs m a < genesisTimeMs m a then 4
        else if currSlot m a ≤ prevSlot m a then 15
        else if currSlot m a % slotsPerEpoch a.preset ≠ 0 then 20
        else
          25 +
          (if u64At m (a.store + 24) < u64At m (a.store + 104) then 9 else 3) +
          (if u64At m (a.store + 64) < u64At m (a.store + 144) then 9 else 3) := by
  rcases hCalleePreset with ⟨htext, heo, hval, calleeBase, hdisp, hCalleeCanon,
    hCalleeAuth, hCalleeDisj, hfetch, hload⟩
  let disp := calleeBase - (e.base + 94#64)
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hBaseAdm.pc, heo]
  have hrdi0 : e.cpu.regs.get .rdi = addr a.store := by
    simpa [argsList, OnTickPerSlot.argsList, sysvArgRegs] using hBaseAdm.argValues 0 (by simp [argsList, OnTickPerSlot.argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.timeMs := by
    simpa [argsList, OnTickPerSlot.argsList, sysvArgRegs] using hBaseAdm.argValues 1 (by simp [argsList, OnTickPerSlot.argsList])
  have hloadPair : bytesLoaded (linkedBytes a.preset disp) e.base e.cpu.mem ∧
      bytesLoaded ucBytes calleeBase e.cpu.mem := by
    simpa [hload] using hBaseAdm.loaded
  obtain ⟨hloadCaller, hloadCallee⟩ := hloadPair
  rcases hentry with ⟨hstore8, hstoreFit, htimeLt, hcurrLe, hdurNz⟩
  have hFit8 : Fits (a.store + 8) 8 := by unfold Fits at hstoreFit ⊢; rw [store_fixed_eq] at hstoreFit; omega
  have hFit16 : Fits (a.store + 16) 8 := by unfold Fits at hstoreFit ⊢; rw [store_fixed_eq] at hstoreFit; omega
  have hFit416 : Fits (a.store + 416) 8 := by unfold Fits at hstoreFit ⊢; rw [store_fixed_eq] at hstoreFit; omega
  have hFit184 : Fits (a.store + 184) 8 := by unfold Fits at hstoreFit ⊢; rw [store_fixed_eq] at hstoreFit; omega
  have hFit192 : Fits (a.store + 192) 8 := by unfold Fits at hstoreFit ⊢; rw [store_fixed_eq] at hstoreFit; omega
  have hFit200 : Fits (a.store + 200) 8 := by unfold Fits at hstoreFit ⊢; rw [store_fixed_eq] at hstoreFit; omega
  have hFit208 : Fits (a.store + 208) 8 := by unfold Fits at hstoreFit ⊢; rw [store_fixed_eq] at hstoreFit; omega
  have hadd8 : addr a.store + 8#64 = addr (a.store + 8) := addr_add_nat a.store 8 (by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega)
  have hadd16 : addr a.store + 16#64 = addr (a.store + 16) := addr_add_nat a.store 16 (by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega)
  have hadd416 : addr a.store + 0x1a0#64 = addr (a.store + 416) := addr_add_nat a.store 416 (by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega)
  have hadd184 : addr a.store + 0xb8#64 = addr (a.store + 184) := addr_add_nat a.store 184 (by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega)
  have hadd200 : addr a.store + 0xc8#64 = addr (a.store + 200) := addr_add_nat a.store 200 (by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega)
  have hadd104 : addr a.store + 0x68#64 = addr (a.store + 104) := addr_add_nat a.store 104 (by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega)
  have hadd144 : addr a.store + 0x90#64 = addr (a.store + 144) := addr_add_nat a.store 144 (by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega)
  have hcanon_94 : canonical (e.base + BitVec.ofNat 64 94) = true :=
    bytesLoaded_canonical_at hloadCaller 94 (by rw [linkedBytes_size]; decide)
  have hmem0_read : e.cpu.mem.read = m := funext hBaseAdm.memory
  have htime_nat : (e.cpu.mem.readSize .q (addr (a.store + 8))).toNat = storeTimeMs m a := by
    rw [readSize_q_u64At e.cpu.mem m (a.store + 8) hBaseAdm.memory hFit8]; rfl
  have hgen_nat : (e.cpu.mem.readSize .q (addr (a.store + 16))).toNat = genesisTimeMs m a := by
    rw [readSize_q_u64At e.cpu.mem m (a.store + 16) hBaseAdm.memory hFit16]; rfl
  have hdur_nat : (e.cpu.mem.readSize .q (addr (a.store + 416))).toNat = slotDurationMs m a := by
    rw [readSize_q_u64At e.cpu.mem m (a.store + 416) hBaseAdm.memory hFit416]; rfl
  have hdur_nz : e.cpu.mem.readSize .q (addr (a.store + 416)) ≠ 0#64 := by
    intro h0; apply hdurNz; have := congrArg BitVec.toNat h0; simpa [hdur_nat] using this
  have hbound_eq : e.bound = 8 := by rw [hbound]; rfl
  have hstack_ne_store : ∀ p, Within a.store STORE_FIXED p → ¬stack e p := fun p hp hst =>
    (hBaseAdm.stackApart p hst).2.1 hp
  -- WAIT: check if read can overlap code! No, `ucPubFilter` filters `!code e p`, which is why `ucPubFilter e` stays in the reads/writes formula!
  -- Step 0: i00 (mov 8(%rdi), %rax)
  have hf0 : e.fetch e.cpu = some i00 := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase e.cpu 0 i00 hloadCaller hpc0 rfl (by decide)
  let s1 := X86.step i00 e.cpu
  obtain ⟨hlive1, hmem1, hrip1, hdf1, hrax1, hreg1⟩ := step_mov_rm .rax .rdi 8#64 4 e.cpu hBaseAdm.live
  have hrip1' : s1.rip = e.base + BitVec.ofNat 64 4 := by
    change (X86.step _ e.cpu).rip = _; rw [hrip1, hpc0, BitVec.add_assoc]; rfl
  have hload1 : bytesLoaded (linkedBytes a.preset disp) e.base s1.mem := by
    change bytesLoaded _ _ (X86.step _ e.cpu).mem; rw [hmem1]; exact hloadCaller
  -- Step 1: i04 (sub 16(%rdi), %rax)
  have hf1 : e.fetch s1 = some i04 := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s1 4 i04 hload1 hrip1' rfl (by decide)
  let s2 := X86.step i04 s1
  obtain ⟨hlive2, hmem2, hrip2, hdf2, hcf2, hrax2, hreg2⟩ := step_sub_rm .rax .rdi 16#64 4 s1 hlive1
  have hrip2' : s2.rip = e.base + BitVec.ofNat 64 8 := by
    change (X86.step _ s1).rip = _; rw [hrip2, hrip1', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload2 : bytesLoaded (linkedBytes a.preset disp) e.base s2.mem := by
    change bytesLoaded _ _ (X86.step _ s1).mem; rw [hmem2]; exact hload1
  have hcf2_eq : s2.flags.cf = decide (storeTimeMs m a < genesisTimeMs m a) := by
    change (X86.step _ s1).flags.cf = _
    rw [hcf2, hrax1, hrdi0, hadd8, hmem1, hreg1 .rdi (by decide), hrdi0, hadd16, htime_nat, hgen_nat]
  -- Step 2: i08 (jb 0x54)
  have hf2 : e.fetch s2 = some i08 := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s2 8 i08 hload2 hrip2' rfl (by decide)
  have hacc0 : fnAccessOf i00 e.cpu = [⟨false, addr (a.store + 8), 8⟩] := by
    simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hrdi0, hadd8]
  have hacc1 : fnAccessOf i04 s1 = [⟨false, addr (a.store + 16), 8⟩] := by
    have hs1_rdi : s1.regs.get .rdi = addr a.store := by rw [hreg1 .rdi (by decide), hrdi0]
    simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs1_rdi, hadd16]
  have hacc2 : fnAccessOf i08 s2 = [] := rfl
  have haddr_8 : (List.range 8).map (fun k => addr (a.store + 8) + BitVec.ofNat 64 k) =
      (List.range 8).map (fun k => addr (a.store + 8 + k)) := by
    apply List.map_congr_left; intro k hk
    exact addr_add_nat (a.store + 8) k (by rw [List.mem_range] at hk; unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega)
  have haddr_16 : (List.range 8).map (fun k => addr (a.store + 16) + BitVec.ofNat 64 k) =
      (List.range 8).map (fun k => addr (a.store + 16 + k)) := by
    apply List.map_congr_left; intro k hk
    exact addr_add_nat (a.store + 16) k (by rw [List.mem_range] at hk; unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega)
  have haddr_416 : (List.range 8).map (fun k => addr (a.store + 416) + BitVec.ofNat 64 k) =
      (List.range 8).map (fun k => addr (a.store + 416 + k)) := by
    apply List.map_congr_left; intro k hk
    exact addr_add_nat (a.store + 416) k (by rw [List.mem_range] at hk; unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega)
  have haddr_184 : (List.range 16).map (fun k => addr (a.store + 184) + BitVec.ofNat 64 k) =
      (List.range 16).map (fun k => addr (a.store + 184 + k)) := by
    apply List.map_congr_left; intro k hk
    exact addr_add_nat (a.store + 184) k (by rw [List.mem_range] at hk; unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega)
  have haddr_200 : (List.range 16).map (fun k => addr (a.store + 200) + BitVec.ofNat 64 k) =
      (List.range 16).map (fun k => addr (a.store + 200 + k)) := by
    apply List.map_congr_left; intro k hk
    exact addr_add_nat (a.store + 200) k (by rw [List.mem_range] at hk; unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega)
  -- Case split 1: storeTimeMs m a < genesisTimeMs m a
  by_cases hunder : storeTimeMs m a < genesisTimeMs m a
  · have hev2 : Cc.b.eval s2.flags = true := by change s2.flags.cf = true; rw [hcf2_eq, decide_eq_true hunder]
    have hcan2 : canonical (s2.rip + 2#64 + 0x54#64) = true := by
      rw [hrip2', BitVec.add_assoc, BitVec.add_assoc, show (2#64 : Val) + 0x54#64 = BitVec.ofNat 64 (2 + 0x54) from rfl, ← BitVec.ofNat_add]
      simpa using hcanon_94
    let s3 := X86.step i08 s2
    obtain ⟨hlive3, hmem3, hrip3, hdf3, hreg3⟩ := step_jcc_taken .b 0x54#64 2 s2 hlive2 hev2 hcan2
    have hrip3' : s3.rip = e.base + BitVec.ofNat 64 94 := by
      change (X86.step _ s2).rip = _; rw [hrip3, hrip2', BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hmem3_eq : s3.mem = e.cpu.mem := by
      change (X86.step _ s2).mem = _; rw [hmem3, hmem2, hmem1]
    have hload3 : bytesLoaded (linkedBytes a.preset disp) e.base s3.mem := by rw [hmem3_eq]; exact hloadCaller
    have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
      change (X86.step _ s2).regs.get .rsp = _; rw [hreg3, hreg2 .rsp (by decide), hreg1 .rsp (by decide)]
    have hf3 : e.fetch s3 = some i5e := by
      rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s3 94 i5e hload3 hrip3' rfl (by decide)
    let s4 := X86.step i5e s3
    obtain ⟨hlive4, hmem4, hrip4, hdf4, hrsp4, hreg4⟩ :=
      step_ret_plain s3 hlive3 (by rw [hmem3_eq, hs3_rsp]; exact hBaseAdm.returnCanonical)
    let tr : List (Val × Instr) := [(e.cpu.rip, i00), (s1.rip, i04), (s2.rip, i08), (s3.rip, i5e)]
    have hrun : X64Run e.fetch e.cpu tr s4 :=
      .step hBaseAdm.live hf0 (.step hlive1 hf1 (.step hlive2 hf2 (.step hlive3 hf3 (.nil s4))))
    have hcl : closes 0 tr = true := by
      refine closes_prefix_step rfl rfl (closes_prefix_step rfl rfl (closes_prefix_step rfl rfl rfl))
    have hmem4_eq : s4.mem = e.cpu.mem := by change (X86.step _ s3).mem = _; rw [hmem4, hmem3_eq]
    have hres : spec.result m a (fnProject e s4 tr).status (fnProject e s4 tr).after := by
      dsimp only [spec, OnTickPerSlot.spec]; unfold OnTickPerSlot.result
      rw [ref_underflow hunder]
      intro p; change s4.mem.read p = m p; rw [hmem4_eq, hmem0_read]
    have hret : Returned e s4 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (X86.step _ s3).rip = _; rw [hrip4, hmem3_eq, hs3_rsp]
      · change (X86.step _ s3).regs.get .rsp = _; rw [hrsp4, hs3_rsp]
      · intro g hg
        have hne : g ≠ .rsp := fun h => by subst h; simp [sysvCalleeSaved] at hg
        have hne_ax : g ≠ .rax := fun h => by subst h; simp [sysvCalleeSaved] at hg
        change (X86.step _ s3).regs.get g = _
        rw [hreg4 g hne, hreg3, hreg2 g hne_ax, hreg1 g hne_ax]
      · change (X86.step _ s3).flags.df = false
        rw [hdf4, hdf3, hdf2, hdf1, hBaseAdm.direction]
    have hobs : observe e.cpu (tr.map Prod.snd) = [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i5e)] := rfl
    have hreads : (fnProject e s4 tr).reads =
        ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 16 + j))).filter (ucPubFilter e) := by
      dsimp only [fnProject]; rw [hobs]
      have hrr : fnDataBytes e false [(s3, i5e)] = [] := fnDataBytes_ret_nil e s3 (by omega) (by omega) hs3_rsp
      change fnDataBytes e false ([(e.cpu, i00), (s1, i04), (s2, i08)] ++ [(s3, i5e)]) = _
      rw [fnDataBytes_append, hrr, List.append_nil]
      simp [fnDataBytes, fnAccessList, hacc0, hacc1, hacc2, DataAccess.addresses, haddr_8, haddr_16]; rfl
    have hwrites : (fnProject e s4 tr).writes = [] := by
      dsimp only [fnProject]; rw [hobs]
      have hww : fnDataBytes e true [(s3, i5e)] = [] := fnDataBytes_ret_write_nil e s3
      change fnDataBytes e true ([(e.cpu, i00), (s1, i04), (s2, i08)] ++ [(s3, i5e)]) = _
      rw [fnDataBytes_append, hww, List.append_nil]
      simp [fnDataBytes, fnAccessList, hacc0, hacc1, hacc2]
    have hcalls : (fnProject e s4 tr).calls = [] := by
      dsimp only [fnProject]; rw [hobs]; rfl
    have hstack : (fnProject e s4 tr).stack = 8 := by
      dsimp only [fnProject, stackUse]; rw [hobs]
      rw [stackUse_foldl_const e fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx; · rfl
        rcases List.mem_cons.mp hx with rfl | hx; · exact hreg1 .rsp (by decide)
        rcases List.mem_cons.mp hx with rfl | hx; · rw [hreg2 .rsp (by decide), hreg1 .rsp (by decide)]
        rcases List.mem_cons.mp hx with rfl | hx; · exact hs3_rsp
        cases hx]
      rfl
    refine ⟨s4, tr, hrun, hcl, ⟨hres, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, hret, ?_, ?_, hcalls, ?_⟩
    · intro p hp; rw [hwrites] at hp; cases hp
    · intro p hp; rw [hreads] at hp
      have hm := (List.mem_filter.mp hp).1
      rcases List.mem_append.mp hm with h1 | h2
      · left; rcases List.mem_map.mp h1 with ⟨j, hj, rfl⟩
        have hj8 := List.mem_range.mp hj
        have hlt64 : a.store + 8 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
        exact ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega,
               by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; rw [store_fixed_eq]; omega⟩
      · left; rcases List.mem_map.mp h2 with ⟨j, hj, rfl⟩
        have hj8 := List.mem_range.mp hj
        have hlt64 : a.store + 16 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
        exact ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega,
               by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; rw [store_fixed_eq]; omega⟩
    · intro p _ _ _; change s4.mem.read p = m p; rw [hmem4_eq, hmem0_read]
    · intro _ p hst; exact False.elim hst
    · intro _; rfl
    · intro c hc; rw [hcalls] at hc; cases hc
    · rw [hstack]; dsimp only [spec, Spec.stackBound, OnTickPerSlot.spec, stackBytes]; omega
    · dsimp only [fnProject, tr, stepBound]; simp only [List.length_cons, List.length_nil]; omega
    · rw [hreads]; simp [hunder, List.filter_append]
    · rw [hwrites]; simp [hunder]
    · change tr.length = _; simp [tr, hunder]
  -- Non-underflow paths: genesisTimeMs m a ≤ storeTimeMs m a
  have hprev_le : genesisTimeMs m a ≤ storeTimeMs m a := by omega
  have hev2_f : Cc.b.eval s2.flags = false := by
    change s2.flags.cf = false; rw [hcf2_eq, decide_eq_false hunder]
  let s3 := X86.step i08 s2
  obtain ⟨hlive3, hmem3, hrip3, hdf3, hreg3⟩ := step_jcc_not .b 0x54#64 2 s2 hlive2 hev2_f
  have hrip3' : s3.rip = e.base + BitVec.ofNat 64 10 := by
    change (X86.step _ s2).rip = _; rw [hrip3, hrip2', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem3_eq : s3.mem = e.cpu.mem := by change (X86.step _ s2).mem = _; rw [hmem3, hmem2, hmem1]
  have hload3 : bytesLoaded (linkedBytes a.preset disp) e.base s3.mem := by rw [hmem3_eq]; exact hloadCaller
  -- Step 3: i0a (xor edx, edx)
  have hf3 : e.fetch s3 = some i0a := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s3 10 i0a hload3 hrip3' rfl (by decide)
  let s4 := X86.step i0a s3
  obtain ⟨hlive4, hmem4, hrip4, hdf4, hrdx4, hreg4⟩ := step_xor_edx s3 hlive3
  have hrip4' : s4.rip = e.base + BitVec.ofNat 64 12 := by
    change (X86.step _ s3).rip = _; rw [hrip4, hrip3', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem4_eq : s4.mem = e.cpu.mem := by change (X86.step _ s3).mem = _; rw [hmem4, hmem3_eq]
  have hload4 : bytesLoaded (linkedBytes a.preset disp) e.base s4.mem := by rw [hmem4_eq]; exact hloadCaller
  -- Step 4: i0c (divq 0x1a0(%rdi))
  have hf4 : e.fetch s4 = some i0c := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s4 12 i0c hload4 hrip4' rfl (by decide)
  have hs4_rdi : s4.regs.get .rdi = addr a.store := by
    change (X86.step _ s3).regs.get .rdi = _; rw [hreg4 .rdi (by decide), hreg3, hreg2 .rdi (by decide), hreg1 .rdi (by decide), hrdi0]
  have hs4_dnz : s4.mem.readSize .q (s4.regs.get .rdi + 0x1a0#64) ≠ 0#64 := by
    rw [hmem4_eq, hs4_rdi, hadd416]; exact hdur_nz
  let s5 := X86.step i0c s4
  obtain ⟨hlive5, hmem5, hrip5, hdf5, hrax5, hreg5⟩ := step_divq s4 hlive4 (by change (X86.step _ s3).regs.get .rdx = _; exact hrdx4) hs4_dnz
  have hrip5' : s5.rip = e.base + BitVec.ofNat 64 19 := by
    change (X86.step _ s4).rip = _; rw [hrip5, hrip4', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem5_eq : s5.mem = e.cpu.mem := by change (X86.step _ s4).mem = _; rw [hmem5, hmem4_eq]
  have hload5 : bytesLoaded (linkedBytes a.preset disp) e.base s5.mem := by rw [hmem5_eq]; exact hloadCaller
  have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 (prevSlot m a) := by
    change (X86.step _ s4).regs.get .rax = _
    rw [hrax5, hmem4_eq, hs4_rdi, hadd416, hdur_nat]
    have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (storeTimeMs m a - genesisTimeMs m a) := by
      change (X86.step _ s3).regs.get .rax = _
      rw [hreg4 .rax (by decide), hreg3, hrax2, hrax1, hrdi0, hadd8, hmem1, hreg1 .rdi (by decide), hrdi0, hadd16]
      have hle_bv : e.cpu.mem.readSize .q (addr (a.store + 16)) ≤ e.cpu.mem.readSize .q (addr (a.store + 8)) := by
        change (e.cpu.mem.readSize .q (addr (a.store + 16))).toNat ≤ (e.cpu.mem.readSize .q (addr (a.store + 8))).toNat
        rw [hgen_nat, htime_nat]; exact hprev_le
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le hle_bv, htime_nat, hgen_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := OnTickPerSlot.u64At_lt m (a.store + 8); unfold storeTimeMs at this; omega)]
    rw [hs4_rax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := OnTickPerSlot.u64At_lt m (a.store + 8); unfold storeTimeMs at this; omega)]
    rfl
  -- Step 5: i13 (mov %rax, %rcx)
  have hf5 : e.fetch s5 = some i13 := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s5 19 i13 hload5 hrip5' rfl (by decide)
  let s6 := X86.step i13 s5
  obtain ⟨hlive6, hmem6, hrip6, hdf6, hrcx6, hreg6⟩ := step_mov_rr .rcx .rax 3 s5 hlive5
  have hrip6' : s6.rip = e.base + BitVec.ofNat 64 22 := by
    change (X86.step _ s5).rip = _; rw [hrip6, hrip5', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem6_eq : s6.mem = e.cpu.mem := by change (X86.step _ s5).mem = _; rw [hmem6, hmem5_eq]
  have hload6 : bytesLoaded (linkedBytes a.preset disp) e.base s6.mem := by rw [hmem6_eq]; exact hloadCaller
  have hs6_rcx : s6.regs.get .rcx = BitVec.ofNat 64 (prevSlot m a) := by
    change (X86.step _ s5).regs.get .rcx = _; rw [hrcx6, hs5_rax]
  -- Step 6: i16 (mov %rsi, 8(%rdi))
  have hf6 : e.fetch s6 = some i16 := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s6 22 i16 hload6 hrip6' rfl (by decide)
  have hs6_rdi : s6.regs.get .rdi = addr a.store := by
    change (X86.step _ s5).regs.get .rdi = _
    rw [hreg6 .rdi (by decide), hreg5 .rdi (by decide) (by decide), hs4_rdi]
  have hs6_rsi : s6.regs.get .rsi = addr a.timeMs := by
    change (X86.step _ s5).regs.get .rsi = _
    rw [hreg6 .rsi (by decide), hreg5 .rsi (by decide) (by decide), hreg4 .rsi (by decide), hreg3, hreg2 .rsi (by decide), hreg1 .rsi (by decide), hrsi0]
  let s7 := X86.step i16 s6
  obtain ⟨hlive7, hmem7, hrip7, hdf7, hreg7⟩ := step_mov_mr .rdi 8#64 .rsi 4 s6 hlive6
  have hrip7' : s7.rip = e.base + BitVec.ofNat 64 26 := by
    change (X86.step _ s6).rip = _; rw [hrip7, hrip6', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem7_eq : s7.mem = e.cpu.mem.writeSize .q (addr (a.store + 8)) (addr a.timeMs) := by
    change (X86.step _ s6).mem = _; rw [hmem7, hs6_rdi, hs6_rsi, hadd8, hmem6_eq]
  have hdisj_8_code : ∀ p, Within (a.store + 8) 8 p → ¬((p - e.base).toNat < (linkedBytes a.preset disp).size) := by
    intro p hp hc
    -- Wait: code e p vs Within (a.store+8) 8 p!
    -- By Admissible: dataApart says spec.writable m a p → ¬code e p!
    have hw : spec.writable m a p := Or.inl hp
    have hc' : code e p := by change (p - e.base).toNat < e.textSize; rw [htext, presetBytes_size]; simpa [linkedBytes_size] using hc
    exact hBaseAdm.dataApart p hw hc'
  have hdisj_8_callee : ∀ p, Within (a.store + 8) 8 p → ¬((p - calleeBase).toNat < ucBytes.size) := by
    intro p hp hc
    exact (hCalleeAuth p hc).2.2 (hBaseAdm.writePerm p (Or.inl hp)).2
  have hload7 : bytesLoaded (linkedBytes a.preset disp) e.base s7.mem := by
    rw [hmem7_eq]
    exact writeSize_q_bytesLoaded (bs := linkedBytes a.preset disp) (by rw [linkedBytes_size]; decide)
      hloadCaller (a.store + 8) (addr a.timeMs) hFit8 hdisj_8_code
  have hload7C : bytesLoaded ucBytes calleeBase s7.mem := by
    rw [hmem7_eq]
    exact writeSize_q_bytesLoaded (bs := ucBytes) (by rw [ucBytes_size]; decide)
      hloadCallee (a.store + 8) (addr a.timeMs) hFit8 hdisj_8_callee
  -- Step 7: i1a (mov 8(%rdi), %rax)
  have hf7 : e.fetch s7 = some i1a := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s7 26 i1a hload7 hrip7' rfl (by decide)
  let s8 := X86.step i1a s7
  obtain ⟨hlive8, hmem8, hrip8, hdf8, hrax8, hreg8⟩ := step_mov_rm .rax .rdi 8#64 4 s7 hlive7
  have hrip8' : s8.rip = e.base + BitVec.ofNat 64 30 := by
    change (X86.step _ s7).rip = _; rw [hrip8, hrip7', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload8 : bytesLoaded (linkedBytes a.preset disp) e.base s8.mem := by
    change bytesLoaded _ _ (X86.step _ s7).mem; rw [hmem8]; exact hload7
  -- Step 8: i1e (sub 16(%rdi), %rax)
  have hf8 : e.fetch s8 = some i1e := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s8 30 i1e hload8 hrip8' rfl (by decide)
  let s9 := X86.step i1e s8
  obtain ⟨hlive9, hmem9, hrip9, hdf9, hcf9, hrax9, hreg9⟩ := step_sub_rm .rax .rdi 16#64 4 s8 hlive8
  have hrip9' : s9.rip = e.base + BitVec.ofNat 64 34 := by
    change (X86.step _ s8).rip = _; rw [hrip9, hrip8', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload9 : bytesLoaded (linkedBytes a.preset disp) e.base s9.mem := by
    change bytesLoaded _ _ (X86.step _ s8).mem; rw [hmem9]; exact hload8
  have hs7_rdi : s7.regs.get .rdi = addr a.store := by
    change (X86.step _ s6).regs.get .rdi = _; rw [hreg7]; exact hs6_rdi
  have hs7_read_8 : s7.mem.readSize .q (addr (a.store + 8)) = addr a.timeMs := by
    rw [hmem7_eq, readSize_q_eq_ofNat_u64At _ _ (a.store + 8) (fun _ => rfl) hFit8,
      (holdsU64_of_writeSize_q e.cpu.mem (a.store + 8) (addr a.timeMs) hFit8).2,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt htimeLt]
  have hs7_unch_not8 : ∀ p, ¬Within (a.store + 8) 8 p → s7.mem.read p = m p := by
    intro p hp; rw [hmem7_eq, Mem.writeSize, Size.bytes,
      writeN_read_outside_within _ _ 8 (a.store + 8) hFit8 p hp, hBaseAdm.memory]
  have hs7_read_16 : s7.mem.readSize .q (addr (a.store + 16)) = BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [readSize_q_eq_ofNat_u64At s7.mem s7.mem.read (a.store + 16) (fun _ => rfl) hFit16]
    have heq : u64At s7.mem.read (a.store + 16) = genesisTimeMs m a := by
      apply readLE_eq_of_pointwise; intro j hj
      exact hs7_unch_not8 _ (fun hw => by
        unfold Within at hw
        have hlt64 : a.store + 16 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega)
    rw [heq]
  have hs7_read_416 : s7.mem.readSize .q (addr (a.store + 416)) = BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [readSize_q_eq_ofNat_u64At s7.mem s7.mem.read (a.store + 416) (fun _ => rfl) hFit416]
    have heq : u64At s7.mem.read (a.store + 416) = slotDurationMs m a := by
      apply readLE_eq_of_pointwise; intro j hj
      exact hs7_unch_not8 _ (fun hw => by
        unfold Within at hw
        have hlt64 : a.store + 416 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega)
    rw [heq]
  have hcf9_f : s9.flags.cf = false := by
    change (X86.step _ s8).flags.cf = false
    rw [hcf9, hrax8, hs7_rdi, hadd8, hs7_read_8, hmem8, hreg8 .rdi (by decide), hs7_rdi, hadd16, hs7_read_16]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htimeLt]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold genesisTimeMs; exact OnTickPerSlot.u64At_lt m _)]
    exact decide_eq_false (by omega)
  -- Step 9: i22 (jb 0x3a) — NOT taken
  have hf9 : e.fetch s9 = some i22 := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s9 34 i22 hload9 hrip9' rfl (by decide)
  let s10 := X86.step i22 s9
  obtain ⟨hlive10, hmem10, hrip10, hdf10, hreg10⟩ := step_jcc_not .b 0x3a#64 2 s9 hlive9 hcf9_f
  have hrip10' : s10.rip = e.base + BitVec.ofNat 64 36 := by
    change (X86.step _ s9).rip = _; rw [hrip10, hrip9', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem10_eq : s10.mem = s7.mem := by change (X86.step _ s9).mem = _; rw [hmem10, hmem9, hmem8]
  have hload10 : bytesLoaded (linkedBytes a.preset disp) e.base s10.mem := by rw [hmem10_eq]; exact hload7
  -- Step 10: i24 (xor edx, edx)
  have hf10 : e.fetch s10 = some i24 := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s10 36 i24 hload10 hrip10' rfl (by decide)
  let s11 := X86.step i24 s10
  obtain ⟨hlive11, hmem11, hrip11, hdf11, hrdx11, hreg11⟩ := step_xor_edx s10 hlive10
  have hrip11' : s11.rip = e.base + BitVec.ofNat 64 38 := by
    change (X86.step _ s10).rip = _; rw [hrip11, hrip10', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem11_eq : s11.mem = s7.mem := by change (X86.step _ s10).mem = _; rw [hmem11, hmem10_eq]
  have hload11 : bytesLoaded (linkedBytes a.preset disp) e.base s11.mem := by rw [hmem11_eq]; exact hload7
  -- Step 11: i26 (divq 0x1a0(%rdi))
  have hf11 : e.fetch s11 = some i26 := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s11 38 i26 hload11 hrip11' rfl (by decide)
  have hs11_rdi : s11.regs.get .rdi = addr a.store := by
    change (X86.step _ s10).regs.get .rdi = _; rw [hreg11 .rdi (by decide), hreg10, hreg9 .rdi (by decide), hreg8 .rdi (by decide), hs7_rdi]
  have hs11_dnz : s11.mem.readSize .q (s11.regs.get .rdi + 0x1a0#64) ≠ 0#64 := by
    rw [hmem11_eq, hs11_rdi, hadd416, hs7_read_416]
    intro h0; apply hdurNz; have := congrArg BitVec.toNat h0
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold slotDurationMs; exact OnTickPerSlot.u64At_lt m _)] at this
  let s12 := X86.step i26 s11
  obtain ⟨hlive12, hmem12, hrip12, hdf12, hrax12, hreg12⟩ := step_divq s11 hlive11 hrdx11 hs11_dnz
  have hrip12' : s12.rip = e.base + BitVec.ofNat 64 45 := by
    change (X86.step _ s11).rip = _; rw [hrip12, hrip11', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem12_eq : s12.mem = s7.mem := by change (X86.step _ s11).mem = _; rw [hmem12, hmem11_eq]
  have hload12 : bytesLoaded (linkedBytes a.preset disp) e.base s12.mem := by rw [hmem12_eq]; exact hload7
  have hs12_rax : s12.regs.get .rax = BitVec.ofNat 64 (currSlot m a) := by
    change (X86.step _ s11).regs.get .rax = _
    rw [hrax12, hmem11_eq, hs11_rdi, hadd416, hs7_read_416]
    have hs11_rax : s11.regs.get .rax = BitVec.ofNat 64 (a.timeMs - genesisTimeMs m a) := by
      change (X86.step _ s10).regs.get .rax = _
      rw [hreg11 .rax (by decide), hreg10, hrax9, hrax8, hs7_rdi, hadd8, hs7_read_8,
        hmem8, hreg8 .rdi (by decide), hs7_rdi, hadd16, hs7_read_16]
      have hle_bv : BitVec.ofNat 64 (genesisTimeMs m a) ≤ addr a.timeMs := by
        change (BitVec.ofNat 64 (genesisTimeMs m a)).toNat ≤ (addr a.timeMs).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold genesisTimeMs; exact OnTickPerSlot.u64At_lt m _), BitVec.toNat_ofNat, Nat.mod_eq_of_lt htimeLt]
        exact hcurrLe
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htimeLt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold genesisTimeMs; exact OnTickPerSlot.u64At_lt m _), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    rw [hs11_rax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold slotDurationMs; exact OnTickPerSlot.u64At_lt m _)]
    rfl
  -- Step 12: i2d (cmp %rcx, %rax)
  have hf12 : e.fetch s12 = some i2d := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s12 45 i2d hload12 hrip12' rfl (by decide)
  let s13 := X86.step i2d s12
  obtain ⟨hlive13, hmem13, hrip13, hdf13, hzf13, hcf13, hreg13⟩ := step_cmp_rr .rax .rcx 3 s12 hlive12
  have hrip13' : s13.rip = e.base + BitVec.ofNat 64 48 := by
    change (X86.step _ s12).rip = _; rw [hrip13, hrip12', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem13_eq : s13.mem = s7.mem := by change (X86.step _ s12).mem = _; rw [hmem13, hmem12_eq]
  have hload13 : bytesLoaded (linkedBytes a.preset disp) e.base s13.mem := by rw [hmem13_eq]; exact hload7
  have hs12_rcx : s12.regs.get .rcx = BitVec.ofNat 64 (prevSlot m a) := by
    change (X86.step _ s11).regs.get .rcx = _
    rw [hreg12 .rcx (by decide) (by decide), hreg11 .rcx (by decide), hreg10, hreg9 .rcx (by decide), hreg8 .rcx (by decide)]
    change (X86.step _ s6).regs.get .rcx = _; rw [hreg7, hs6_rcx]
  have heval_be13 : Cc.be.eval s13.flags = decide (currSlot m a ≤ prevSlot m a) := by
    change (s13.flags.cf || s13.flags.zf) = _
    have hc : s13.flags.cf = decide (currSlot m a < prevSlot m a) := by
      change (X86.step _ s12).flags.cf = _; rw [hcf13, hs12_rax, hs12_rcx]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (currSlot_lt m a htimeLt),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (prevSlot_lt m a)]
    have hz : s13.flags.zf = decide (currSlot m a = prevSlot m a) := by
      change (X86.step _ s12).flags.zf = _; rw [hzf13, hs12_rax, hs12_rcx]
      by_cases h : currSlot m a = prevSlot m a
      · simp [h]
      · have hne : BitVec.ofNat 64 (currSlot m a) ≠ BitVec.ofNat 64 (prevSlot m a) := by
          intro heq; apply h; have h1 := congrArg BitVec.toNat heq
          rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (currSlot_lt m a htimeLt),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (prevSlot_lt m a)] at h1
        simp [h, hne]
    rw [hc, hz]
    by_cases h1 : currSlot m a < prevSlot m a <;> by_cases h2 : currSlot m a = prevSlot m a <;>
      simp [h1, h2, show (currSlot m a ≤ prevSlot m a) ↔ (currSlot m a < prevSlot m a ∨ currSlot m a = prevSlot m a) by omega]
  -- Step 13: i30 (jbe 0x2c)
  have hf13 : e.fetch s13 = some i30 := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s13 48 i30 hload13 hrip13' rfl (by decide)
  have hs6_obs_prefix : ∀ x ∈ [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0a), (s4, i0c),
      (s5, i13), (s6, i16), (s7, i1a), (s8, i1e), (s9, i22), (s10, i24), (s11, i26), (s12, i2d), (s13, i30)],
      x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
    intro x hx
    have hr1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := hreg1 .rsp (by decide)
    have hr2 : s2.regs.get .rsp = e.cpu.regs.get .rsp := by change (X86.step _ s1).regs.get .rsp = _; rw [hreg2 .rsp (by decide), hr1]
    have hr3 : s3.regs.get .rsp = e.cpu.regs.get .rsp := by change (X86.step _ s2).regs.get .rsp = _; rw [hreg3, hr2]
    have hr4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by change (X86.step _ s3).regs.get .rsp = _; rw [hreg4 .rsp (by decide), hr3]
    have hr5 : s5.regs.get .rsp = e.cpu.regs.get .rsp := by change (X86.step _ s4).regs.get .rsp = _; rw [hreg5 .rsp (by decide) (by decide), hr4]
    have hr6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := by change (X86.step _ s5).regs.get .rsp = _; rw [hreg6 .rsp (by decide), hr5]
    have hr7 : s7.regs.get .rsp = e.cpu.regs.get .rsp := by change (X86.step _ s6).regs.get .rsp = _; rw [hreg7, hr6]
    have hr8 : s8.regs.get .rsp = e.cpu.regs.get .rsp := by change (X86.step _ s7).regs.get .rsp = _; rw [hreg8 .rsp (by decide), hr7]
    have hr9 : s9.regs.get .rsp = e.cpu.regs.get .rsp := by change (X86.step _ s8).regs.get .rsp = _; rw [hreg9 .rsp (by decide), hr8]
    have hr10 : s10.regs.get .rsp = e.cpu.regs.get .rsp := by change (X86.step _ s9).regs.get .rsp = _; rw [hreg10, hr9]
    have hr11 : s11.regs.get .rsp = e.cpu.regs.get .rsp := by change (X86.step _ s10).regs.get .rsp = _; rw [hreg11 .rsp (by decide), hr10]
    have hr12 : s12.regs.get .rsp = e.cpu.regs.get .rsp := by change (X86.step _ s11).regs.get .rsp = _; rw [hreg12 .rsp (by decide) (by decide), hr11]
    have hr13 : s13.regs.get .rsp = e.cpu.regs.get .rsp := by change (X86.step _ s12).regs.get .rsp = _; rw [hreg13, hr12]
    rcases List.mem_cons.mp hx with rfl | hx; · rfl
    rcases List.mem_cons.mp hx with rfl | hx; · exact hr1
    rcases List.mem_cons.mp hx with rfl | hx; · exact hr2
    rcases List.mem_cons.mp hx with rfl | hx; · exact hr3
    rcases List.mem_cons.mp hx with rfl | hx; · exact hr4
    rcases List.mem_cons.mp hx with rfl | hx; · exact hr5
    rcases List.mem_cons.mp hx with rfl | hx; · exact hr6
    rcases List.mem_cons.mp hx with rfl | hx; · exact hr7
    rcases List.mem_cons.mp hx with rfl | hx; · exact hr8
    rcases List.mem_cons.mp hx with rfl | hx; · exact hr9
    rcases List.mem_cons.mp hx with rfl | hx; · exact hr10
    rcases List.mem_cons.mp hx with rfl | hx; · exact hr11
    rcases List.mem_cons.mp hx with rfl | hx; · exact hr12
    rcases List.mem_cons.mp hx with rfl | hx; · exact hr13
    cases hx
  have hs13_rsp : s13.regs.get .rsp = e.cpu.regs.get .rsp := hs6_obs_prefix (s13, i30) (by simp)
  have hs13_rdi : s13.regs.get .rdi = addr a.store := by
    change (X86.step _ s12).regs.get .rdi = _
    rw [hreg13, hreg12 .rdi (by decide) (by decide), hs11_rdi]
  have hs13_saved : ∀ g ∈ sysvCalleeSaved, s13.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne_ax : g ≠ .rax := fun h => by subst h; simp [sysvCalleeSaved] at hg
    have hne_cx : g ≠ .rcx := fun h => by subst h; simp [sysvCalleeSaved] at hg
    have hne_dx : g ≠ .rdx := fun h => by subst h; simp [sysvCalleeSaved] at hg
    have hr1 : s1.regs.get g = e.cpu.regs.get g := hreg1 g hne_ax
    have hr2 : s2.regs.get g = e.cpu.regs.get g := by change (X86.step _ s1).regs.get g = _; rw [hreg2 g hne_ax, hr1]
    have hr3 : s3.regs.get g = e.cpu.regs.get g := by change (X86.step _ s2).regs.get g = _; rw [hreg3, hr2]
    have hr4 : s4.regs.get g = e.cpu.regs.get g := by change (X86.step _ s3).regs.get g = _; rw [hreg4 g hne_dx, hr3]
    have hr5 : s5.regs.get g = e.cpu.regs.get g := by change (X86.step _ s4).regs.get g = _; rw [hreg5 g hne_ax hne_dx, hr4]
    have hr6 : s6.regs.get g = e.cpu.regs.get g := by change (X86.step _ s5).regs.get g = _; rw [hreg6 g hne_cx, hr5]
    have hr7 : s7.regs.get g = e.cpu.regs.get g := by change (X86.step _ s6).regs.get g = _; rw [hreg7, hr6]
    have hr8 : s8.regs.get g = e.cpu.regs.get g := by change (X86.step _ s7).regs.get g = _; rw [hreg8 g hne_ax, hr7]
    have hr9 : s9.regs.get g = e.cpu.regs.get g := by change (X86.step _ s8).regs.get g = _; rw [hreg9 g hne_ax, hr8]
    have hr10 : s10.regs.get g = e.cpu.regs.get g := by change (X86.step _ s9).regs.get g = _; rw [hreg10, hr9]
    have hr11 : s11.regs.get g = e.cpu.regs.get g := by change (X86.step _ s10).regs.get g = _; rw [hreg11 g hne_dx, hr10]
    have hr12 : s12.regs.get g = e.cpu.regs.get g := by change (X86.step _ s11).regs.get g = _; rw [hreg12 g hne_ax hne_dx, hr11]
    change (X86.step _ s12).regs.get g = _; rw [hreg13, hr12]
  have hs13_df : s13.flags.df = false := by
    have : s13.flags.df = e.cpu.flags.df := by
      change (X86.step _ s12).flags.df = _
      rw [hdf13, hdf12, hdf11, hdf10, hdf9, hdf8, hdf7, hdf6, hdf5, hdf4, hdf3, hdf2, hdf1]
    rw [this, hBaseAdm.direction]
  have hs13_canRet : canonical (s13.mem.readSize .q (s13.regs.get .rsp)) = true := by
    rw [hs13_rsp]
    have hmem_rsp : s13.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      apply readSize_q_eq_of_pointwise; intro j hj
      have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        unfold stack stackLow; rw [hbound_eq]
        have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by bv_omega
        rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hj
      have hnot8 : ¬Within (a.store + 8) 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun hw =>
        hstack_ne_store _ ⟨by unfold Within at hw; omega, by unfold Within at hw; rw [store_fixed_eq]; omega⟩ hstk
      rw [hmem13_eq, hs7_unch_not8 _ hnot8, hmem0_read]
    rw [hmem_rsp]; exact hBaseAdm.returnCanonical
  have hs13_acc_reads : fnDataBytes e false
      [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0a), (s4, i0c),
       (s5, i13), (s6, i16), (s7, i1a), (s8, i1e), (s9, i22), (s10, i24), (s11, i26), (s12, i2d), (s13, i30)] =
      ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 416 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 416 + j))).filter (ucPubFilter e) := by
    have hacc4 : fnAccessOf i0c s4 = [⟨false, addr (a.store + 416), 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs4_rdi, hadd416]
    have hacc7 : fnAccessOf i1a s7 = [⟨false, addr (a.store + 8), 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs7_rdi, hadd8]
    have hacc8 : fnAccessOf i1e s8 = [⟨false, addr (a.store + 16), 8⟩] := by
      have hs8_rdi : s8.regs.get .rdi = addr a.store := by rw [hreg8 .rdi (by decide), hs7_rdi]
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs8_rdi, hadd16]
    have hacc11 : fnAccessOf i26 s11 = [⟨false, addr (a.store + 416), 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs11_rdi, hadd416]
    have hacc3 : fnAccessOf i0a s3 = [] := rfl
    have hacc5 : fnAccessOf i13 s5 = [] := rfl
    have hacc6 : fnAccessOf i16 s6 = [⟨true, addr (a.store + 8), 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs6_rdi, hadd8]
    have hacc9 : fnAccessOf i22 s9 = [] := rfl
    have hacc10 : fnAccessOf i24 s10 = [] := rfl
    have hacc12 : fnAccessOf i2d s12 = [] := rfl
    have hacc13 : fnAccessOf i30 s13 = [] := rfl
    simp [fnDataBytes, fnAccessList, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8,
      hacc9, hacc10, hacc11, hacc12, hacc13, DataAccess.addresses, haddr_8, haddr_16, haddr_416]; rfl
  have hs13_acc_writes : fnDataBytes e true
      [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0a), (s4, i0c),
       (s5, i13), (s6, i16), (s7, i1a), (s8, i1e), (s9, i22), (s10, i24), (s11, i26), (s12, i2d), (s13, i30)] =
      ((List.range 8).map (fun j => addr (a.store + 8 + j))).filter (ucPubFilter e) := by
    have hacc6 : fnAccessOf i16 s6 = [⟨true, addr (a.store + 8), 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs6_rdi, hadd8]
    have hacc4 : fnAccessOf i0c s4 = [⟨false, addr (a.store + 416), 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs4_rdi, hadd416]
    have hacc7 : fnAccessOf i1a s7 = [⟨false, addr (a.store + 8), 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs7_rdi, hadd8]
    have hacc8 : fnAccessOf i1e s8 = [⟨false, addr (a.store + 16), 8⟩] := by
      have hs8_rdi : s8.regs.get .rdi = addr a.store := by rw [hreg8 .rdi (by decide), hs7_rdi]
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs8_rdi, hadd16]
    have hacc11 : fnAccessOf i26 s11 = [⟨false, addr (a.store + 416), 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes, Ea.addr, Ea.offset, hs11_rdi, hadd416]
    have hacc3 : fnAccessOf i0a s3 = [] := rfl
    have hacc5 : fnAccessOf i13 s5 = [] := rfl
    have hacc9 : fnAccessOf i22 s9 = [] := rfl
    have hacc10 : fnAccessOf i24 s10 = [] := rfl
    have hacc12 : fnAccessOf i2d s12 = [] := rfl
    have hacc13 : fnAccessOf i30 s13 = [] := rfl
    simp [fnDataBytes, fnAccessList, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8,
      hacc9, hacc10, hacc11, hacc12, hacc13, DataAccess.addresses, haddr_8]; rfl
  -- Case split 2: currSlot m a ≤ prevSlot m a
  by_cases hle_slot : currSlot m a ≤ prevSlot m a
  · have hev13 : Cc.be.eval s13.flags = true := by rw [heval_be13, decide_eq_true hle_slot]
    have hcan13 : canonical (s13.rip + 2#64 + 0x2c#64) = true := by
      rw [hrip13', BitVec.add_assoc, BitVec.add_assoc, show (2#64 : Val) + 0x2c#64 = BitVec.ofNat 64 (2 + 0x2c) from rfl, ← BitVec.ofNat_add]
      simpa using hcanon_94
    let s14 := X86.step i30 s13
    obtain ⟨hlive14, hmem14, hrip14, hdf14, hreg14⟩ := step_jcc_taken .be 0x2c#64 2 s13 hlive13 hev13 hcan13
    have hrip14' : s14.rip = e.base + BitVec.ofNat 64 94 := by
      change (X86.step _ s13).rip = _; rw [hrip14, hrip13', BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hmem14_eq : s14.mem = s7.mem := by change (X86.step _ s13).mem = _; rw [hmem14, hmem13_eq]
    have hload14 : bytesLoaded (linkedBytes a.preset disp) e.base s14.mem := by rw [hmem14_eq]; exact hload7
    have hs14_rsp : s14.regs.get .rsp = e.cpu.regs.get .rsp := by
      change (X86.step _ s13).regs.get .rsp = _; rw [hreg14, hs13_rsp]
    have hf14 : e.fetch s14 = some i5e := by
      rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s14 94 i5e hload14 hrip14' rfl (by decide)
    have hs14_mem_rsp : s14.mem.readSize .q (s14.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hmem14_eq, hs14_rsp]; apply readSize_q_eq_of_pointwise; intro j hj
      have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        unfold stack stackLow; rw [hbound_eq]
        have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by bv_omega
        rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hj
      have hnot8 : ¬Within (a.store + 8) 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun hw =>
        hstack_ne_store _ ⟨by unfold Within at hw; omega, by unfold Within at hw; rw [store_fixed_eq]; omega⟩ hstk
      rw [hs7_unch_not8 _ hnot8, hmem0_read]
    let s15 := X86.step i5e s14
    obtain ⟨hlive15, hmem15, hrip15, hdf15, hrsp15, hreg15⟩ :=
      step_ret_plain s14 hlive14 (by rw [hs14_mem_rsp]; exact hBaseAdm.returnCanonical)
    let tr : List (Val × Instr) :=
      [(e.cpu.rip, i00), (s1.rip, i04), (s2.rip, i08), (s3.rip, i0a), (s4.rip, i0c),
       (s5.rip, i13), (s6.rip, i16), (s7.rip, i1a), (s8.rip, i1e), (s9.rip, i22),
       (s10.rip, i24), (s11.rip, i26), (s12.rip, i2d), (s13.rip, i30), (s14.rip, i5e)]
    have hrun : X64Run e.fetch e.cpu tr s15 :=
      .step hBaseAdm.live hf0 (.step hlive1 hf1 (.step hlive2 hf2 (.step hlive3 hf3
        (.step hlive4 hf4 (.step hlive5 hf5 (.step hlive6 hf6 (.step hlive7 hf7
          (.step hlive8 hf8 (.step hlive9 hf9 (.step hlive10 hf10 (.step hlive11 hf11
            (.step hlive12 hf12 (.step hlive13 hf13 (.step hlive14 hf14 (.nil s15)))))))))))))))
    have hcl : closes 0 tr = true := by
      repeat (first | exact rfl | apply closes_prefix_step rfl rfl)
    have hmem15_eq : s15.mem = s7.mem := by change (X86.step _ s14).mem = _; rw [hmem15, hmem14_eq]
    have hres : spec.result m a (fnProject e s15 tr).status (fnProject e s15 tr).after := by
      dsimp only [spec, OnTickPerSlot.spec]; unfold OnTickPerSlot.result
      obtain ⟨st, hst_eq, hst_t, hst_p, hst_j, hst_f⟩ := ref_ok_fields htimeLt hprev_le hcurrLe hdurNz
      rw [hst_eq]; dsimp only; rw [hst_t, hst_p, hst_j, hst_f]
      have hnot_new : ¬(prevSlot m a < currSlot m a) := by omega
      simp only [hnot_new, false_and, ↓reduceIte]
      have htime_ok : HoldsU64 s15.mem.read (a.store + 8) (UInt64.ofNat a.timeMs).toNat := by
        rw [hmem15_eq, hmem7_eq, UInt64.toNat_ofNat_of_lt' htimeLt]
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htimeLt] using
          holdsU64_of_writeSize_q e.cpu.mem (a.store + 8) (addr a.timeMs) hFit8
      have hroot_ok : HoldsRoot s15.mem.read (a.store + 184) (rootAt m (a.store + 184)) := by
        rw [holdsRoot_rootAt_iff]; intro i hi
        change s15.mem.read (addr (a.store + 184 + i)) = m (addr (a.store + 184 + i))
        rw [hmem15_eq]; exact hs7_unch_not8 _ (fun hw => by
          unfold Within at hw
          have hlt64 : a.store + 184 + i < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
          simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega)
      have hjust_ok : UpdateCheckpoints.HoldsCheckpoint s15.mem.read (a.store + 24)
          (UpdateCheckpoints.checkpointAt m (a.store + 24)) := by
        rw [UpdateCheckpoints.holdsCheckpoint_checkpointAt_iff]; intro i hi
        change s15.mem.read (addr (a.store + 24 + i)) = m (addr (a.store + 24 + i))
        rw [hmem15_eq]; exact hs7_unch_not8 _ (fun hw => by
          unfold Within at hw; unfold UpdateCheckpoints.CHECKPOINT_BYTES at hi
          have hlt64 : a.store + 24 + i < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
          simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega)
      have hfin_ok : UpdateCheckpoints.HoldsCheckpoint s15.mem.read (a.store + 64)
          (UpdateCheckpoints.checkpointAt m (a.store + 64)) := by
        rw [UpdateCheckpoints.holdsCheckpoint_checkpointAt_iff]; intro i hi
        change s15.mem.read (addr (a.store + 64 + i)) = m (addr (a.store + 64 + i))
        rw [hmem15_eq]; exact hs7_unch_not8 _ (fun hw => by
          unfold Within at hw; unfold UpdateCheckpoints.CHECKPOINT_BYTES at hi
          have hlt64 : a.store + 64 + i < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
          simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega)
      exact ⟨htime_ok, hroot_ok, hjust_ok, hfin_ok⟩
    have hret : Returned e s15 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (X86.step _ s14).rip = _
        rw [hrip15, hs14_mem_rsp]
      · change (X86.step _ s14).regs.get .rsp = _; rw [hrsp15, hs14_rsp]
      · intro g hg
        have hne : g ≠ .rsp := fun h => by subst h; simp [sysvCalleeSaved] at hg
        change (X86.step _ s14).regs.get g = _
        rw [hreg15 g hne, hreg14, hs13_saved g hg]
      · change (X86.step _ s14).flags.df = false; rw [hdf15, hdf14, hs13_df]
    have hobs : observe e.cpu (tr.map Prod.snd) =
        [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0a), (s4, i0c),
         (s5, i13), (s6, i16), (s7, i1a), (s8, i1e), (s9, i22),
         (s10, i24), (s11, i26), (s12, i2d), (s13, i30)] ++ [(s14, i5e)] := rfl
    have hreads : (fnProject e s15 tr).reads =
        ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 416 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 8 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
         (List.range 8).map (fun j => addr (a.store + 416 + j))).filter (ucPubFilter e) := by
      dsimp only [fnProject]; rw [hobs, fnDataBytes_append, fnDataBytes_ret_nil e s14 (by omega) (by omega) hs14_rsp,
        List.append_nil, hs13_acc_reads]
    have hwrites : (fnProject e s15 tr).writes =
        ((List.range 8).map (fun j => addr (a.store + 8 + j))).filter (ucPubFilter e) := by
      dsimp only [fnProject]; rw [hobs, fnDataBytes_append, fnDataBytes_ret_write_nil, List.append_nil, hs13_acc_writes]
    have hcalls : (fnProject e s15 tr).calls = [] := by
      dsimp only [fnProject]; rw [hobs]; rfl
    have hstack : (fnProject e s15 tr).stack = 8 := by
      dsimp only [fnProject, stackUse]; rw [hobs]
      rw [stackUse_foldl_const e fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact hs6_obs_prefix x h1
        · rcases List.mem_singleton.mp h2 with rfl; exact hs14_rsp]
      rfl
    refine ⟨s15, tr, hrun, hcl, ⟨hres, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, hret, ?_, ?_, hcalls, ?_⟩
    · intro p hp; rw [hwrites] at hp
      have hm := (List.mem_filter.mp hp).1
      rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩
      have hj8 := List.mem_range.mp hj
      have hlt64 : a.store + 8 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
      exact Or.inl (Or.inl ⟨by unfold STORE_TIME_MS_OFFSET; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64],
                            by unfold STORE_TIME_MS_OFFSET; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega⟩)
    · intro p hp; rw [hreads] at hp
      have hm := (List.mem_filter.mp hp).1
      have h_in : ∀ {off} (hoff : off + 8 ≤ STORE_FIXED),
          p ∈ (List.range 8).map (fun j => addr (a.store + off + j)) → spec.readable m a p := by
        intro off hoff hpm
        rcases List.mem_map.mp hpm with ⟨j, hj, rfl⟩
        have hj8 := List.mem_range.mp hj
        have hlt64 : a.store + off + j < 2 ^ 64 := by unfold Fits at hstoreFit; omega
        exact ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega,
               by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega⟩
      simp only [List.mem_append] at hm
      rcases hm with ((((h1 | h1) | h1) | h1) | h1) | h1
      · left; exact h_in (by rw [store_fixed_eq]; omega) h1
      · left; exact h_in (by rw [store_fixed_eq]; omega) h1
      · left; exact h_in (by rw [store_fixed_eq]; omega) h1
      · left; exact h_in (by rw [store_fixed_eq]; omega) h1
      · left; exact h_in (by rw [store_fixed_eq]; omega) h1
      · left; exact h_in (by rw [store_fixed_eq]; omega) h1
    · intro p hnw _ _; change s15.mem.read p = m p
      have hn8 : ¬Within (a.store + 8) 8 p := fun h => hnw (Or.inl h)
      rw [hmem15_eq]; exact hs7_unch_not8 p hn8
    · intro _ p hst; exact False.elim hst
    · intro _; rfl
    · intro c hc; rw [hcalls] at hc; cases hc
    · rw [hstack]; dsimp only [spec, Spec.stackBound, OnTickPerSlot.spec, stackBytes]; omega
    · dsimp only [fnProject, tr, stepBound]; simp only [List.length_cons, List.length_nil]; omega
    · rw [hreads]; simp [hunder, show ¬(prevSlot m a < currSlot m a) by omega, List.filter_append, List.append_assoc]
    · rw [hwrites]; simp [hunder, show ¬(prevSlot m a < currSlot m a) by omega]
    · change tr.length = _; simp [tr, hunder, hle_slot]
  -- prevSlot m a < currSlot m a
  have hnew_slot : prevSlot m a < currSlot m a := by omega
  have hev13_f : Cc.be.eval s13.flags = false := by rw [heval_be13, decide_eq_false hle_slot]
  let s14 := X86.step i30 s13
  obtain ⟨hlive14, hmem14, hrip14, hdf14, hreg14⟩ := step_jcc_not .be 0x2c#64 2 s13 hlive13 hev13_f
  have hrip14' : s14.rip = e.base + BitVec.ofNat 64 50 := by
    change (X86.step _ s13).rip = _; rw [hrip14, hrip13', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem14_eq : s14.mem = s7.mem := by change (X86.step _ s13).mem = _; rw [hmem14, hmem13_eq]
  have hload14 : bytesLoaded (linkedBytes a.preset disp) e.base s14.mem := by rw [hmem14_eq]; exact hload7
  -- Step 14: i32 (pxor %xmm0, %xmm0)
  have hf14 : e.fetch s14 = some i32 := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s14 50 i32 hload14 hrip14' rfl (by decide)
  let s15 := X86.step i32 s14
  obtain ⟨hlive15, hmem15, hreg15, hfl15, hrip15, hx0_15⟩ := step_pxor_x0 s14 hlive14
  have hrip15' : s15.rip = e.base + BitVec.ofNat 64 54 := by
    change (X86.step _ s14).rip = _; rw [hrip15, hrip14', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem15_eq : s15.mem = s7.mem := by change (X86.step _ s14).mem = _; rw [hmem15, hmem14_eq]
  have hload15 : bytesLoaded (linkedBytes a.preset disp) e.base s15.mem := by rw [hmem15_eq]; exact hload7
  have hs15_rdi : s15.regs.get .rdi = addr a.store := by
    change (X86.step _ s14).regs.get .rdi = _; rw [hreg15, hreg14, hs13_rdi]
  -- Step 15: i36 (movdqu %xmm0, 0xb8(%rdi))
  have hf15 : e.fetch s15 = some i36 := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s15 54 i36 hload15 hrip15' rfl (by decide)
  let s16 := X86.step i36 s15
  obtain ⟨hlive16, hreg16, hfl16, hxmm16, hrip16, hmem16⟩ := step_vstore_zero 0xb8#64 8 s15 hlive15 hx0_15
  have hrip16' : s16.rip = e.base + BitVec.ofNat 64 62 := by
    change (X86.step _ s15).rip = _; rw [hrip16, hrip15', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem16_eq : s16.mem = ((s7.mem.writeN (addr (a.store + 184)) 0#64 8).writeN (addr (a.store + 192)) 0#64 8) := by
    change (X86.step _ s15).mem = _
    have hadd192 : addr (a.store + 184) + 8 = addr (a.store + 192) := addr_add_nat (a.store + 184) 8 (by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega)
    rw [hmem16, hs15_rdi, hadd184, hadd192, hmem15_eq]
  have hdisj_pbr_code : ∀ off (hoff : 184 ≤ off ∧ off + 8 ≤ 216), ∀ p, Within (a.store + off) 8 p →
      ¬((p - e.base).toNat < (linkedBytes a.preset disp).size) := by
    intro off hoff p hp hc
    have hw : spec.writable m a p := Or.inr (Or.inr ⟨by unfold Within at hp; unfold STORE_PROPOSER_BOOST_ROOT_OFFSET; omega, by unfold Within at hp; unfold STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES; omega⟩)
    have hc' : code e p := by change (p - e.base).toNat < e.textSize; rw [htext, presetBytes_size]; simpa [linkedBytes_size] using hc
    exact hBaseAdm.dataApart p hw hc'
  have hdisj_pbr_callee : ∀ off (hoff : 184 ≤ off ∧ off + 8 ≤ 216), ∀ p, Within (a.store + off) 8 p →
      ¬((p - calleeBase).toNat < ucBytes.size) := by
    intro off hoff p hp hc
    have hw : spec.writable m a p := Or.inr (Or.inr ⟨by unfold Within at hp; unfold STORE_PROPOSER_BOOST_ROOT_OFFSET; omega, by unfold Within at hp; unfold STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES; omega⟩)
    exact (hCalleeAuth p hc).2.2 (hBaseAdm.writePerm p hw).2
  have hload16 : bytesLoaded (linkedBytes a.preset disp) e.base s16.mem := by
    rw [hmem16_eq]
    have hL1 := writeN_zero_bytesLoaded (bs := linkedBytes a.preset disp) (by rw [linkedBytes_size]; decide)
      hload7 (a.store + 184) hFit184 (hdisj_pbr_code 184 ⟨by omega, by omega⟩)
    exact writeN_zero_bytesLoaded (bs := linkedBytes a.preset disp) (by rw [linkedBytes_size]; decide)
      hL1 (a.store + 192) hFit192 (hdisj_pbr_code 192 ⟨by omega, by omega⟩)
  -- Step 16: i3e (movdqu %xmm0, 0xc8(%rdi))
  have hf16 : e.fetch s16 = some i3e := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s16 62 i3e hload16 hrip16' rfl (by decide)
  have hs16_rdi : s16.regs.get .rdi = addr a.store := by change (X86.step _ s15).regs.get .rdi = _; rw [hreg16, hs15_rdi]
  have hx0_16 : s16.getXmm .x0 = 0#128 := by
    change Cpu.getXmm (X86.step _ s15) .x0 = _
    simp only [Cpu.getXmm, hxmm16]; exact hx0_15
  let s17 := X86.step i3e s16
  obtain ⟨hlive17, hreg17, hfl17, hxmm17, hrip17, hmem17⟩ := step_vstore_zero 0xc8#64 8 s16 hlive16 hx0_16
  have hrip17' : s17.rip = e.base + BitVec.ofNat 64 70 := by
    change (X86.step _ s16).rip = _; rw [hrip17, hrip16', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem17_eq : s17.mem = (((s7.mem.writeN (addr (a.store + 184)) 0#64 8).writeN (addr (a.store + 192)) 0#64 8).writeN
      (addr (a.store + 200)) 0#64 8).writeN (addr (a.store + 208)) 0#64 8 := by
    change (X86.step _ s16).mem = _
    have hadd208 : addr (a.store + 200) + 8 = addr (a.store + 208) := addr_add_nat (a.store + 200) 8 (by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega)
    rw [hmem17, hs16_rdi, hadd200, hadd208, hmem16_eq]
  have hload17 : bytesLoaded (linkedBytes a.preset disp) e.base s17.mem := by
    rw [hmem17_eq]
    have hL1 := writeN_zero_bytesLoaded (bs := linkedBytes a.preset disp) (by rw [linkedBytes_size]; decide)
      hload7 (a.store + 184) hFit184 (hdisj_pbr_code 184 ⟨by omega, by omega⟩)
    have hL2 := writeN_zero_bytesLoaded (bs := linkedBytes a.preset disp) (by rw [linkedBytes_size]; decide)
      hL1 (a.store + 192) hFit192 (hdisj_pbr_code 192 ⟨by omega, by omega⟩)
    have hL3 := writeN_zero_bytesLoaded (bs := linkedBytes a.preset disp) (by rw [linkedBytes_size]; decide)
      hL2 (a.store + 200) hFit200 (hdisj_pbr_code 200 ⟨by omega, by omega⟩)
    exact writeN_zero_bytesLoaded (bs := linkedBytes a.preset disp) (by rw [linkedBytes_size]; decide)
      hL3 (a.store + 208) hFit208 (hdisj_pbr_code 208 ⟨by omega, by omega⟩)
  have hload17C : bytesLoaded ucBytes calleeBase s17.mem := by
    rw [hmem17_eq]
    have hL1 := writeN_zero_bytesLoaded (bs := ucBytes) (by rw [ucBytes_size]; decide)
      hload7C (a.store + 184) hFit184 (hdisj_pbr_callee 184 ⟨by omega, by omega⟩)
    have hL2 := writeN_zero_bytesLoaded (bs := ucBytes) (by rw [ucBytes_size]; decide)
      hL1 (a.store + 192) hFit192 (hdisj_pbr_callee 192 ⟨by omega, by omega⟩)
    have hL3 := writeN_zero_bytesLoaded (bs := ucBytes) (by rw [ucBytes_size]; decide)
      hL2 (a.store + 200) hFit200 (hdisj_pbr_callee 200 ⟨by omega, by omega⟩)
    exact writeN_zero_bytesLoaded (bs := ucBytes) (by rw [ucBytes_size]; decide)
      hL3 (a.store + 208) hFit208 (hdisj_pbr_callee 208 ⟨by omega, by omega⟩)
  -- Step 17: i46 (testq mask, %rax)
  have hf17 : e.fetch s17 = some (i46 a.preset) := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s17 70 (i46 a.preset) hload17 hrip17'
      (by simp [instrAt]) (by cases a.preset <;> decide)
  have hs17_rax : s17.regs.get .rax = BitVec.ofNat 64 (currSlot m a) := by
    change (X86.step _ s16).regs.get .rax = _
    rw [hreg17, hreg16, hreg15, hreg14]
    change (X86.step _ s12).regs.get .rax = _; rw [hreg13, hs12_rax]
  let s18 := X86.step (i46 a.preset) s17
  obtain ⟨hlive18, hmem18, hrip18, hdf18, hzf18, hreg18⟩ :=
    step_test_imm .rax (if a.preset = .mainnet then 0x1f#64 else 0x07#64) 6 s17 hlive17
  have hrip18' : s18.rip = e.base + BitVec.ofNat 64 76 := by
    change (X86.step _ s17).rip = _; rw [hrip18, hrip17', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem18_eq : s18.mem = s17.mem := by change (X86.step _ s17).mem = _; rw [hmem18]
  have hload18 : bytesLoaded (linkedBytes a.preset disp) e.base s18.mem := by rw [hmem18_eq]; exact hload17
  have hzf18_eq : s18.flags.zf = decide (currSlot m a % slotsPerEpoch a.preset = 0) := by
    change (X86.step _ s17).flags.zf = _
    rw [hzf18, hs17_rax, decide_eq_decide, test_mask_mod_iff,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (currSlot_lt m a htimeLt)]
  -- Step 18: i4c (jne 0x10)
  have hf18 : e.fetch s18 = some i4c := by
    rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s18 76 i4c hload18 hrip18' rfl (by decide)
  have hs17_time_ok : HoldsU64 s17.mem.read (a.store + 8) (UInt64.ofNat a.timeMs).toNat := by
    rw [hmem17_eq]
    have hpt : ∀ j < 8, ((((s7.mem.writeN (addr (a.store + 184)) 0#64 8).writeN (addr (a.store + 192)) 0#64 8).writeN
        (addr (a.store + 200)) 0#64 8).writeN (addr (a.store + 208)) 0#64 8).read (addr (a.store + 8 + j)) =
        s7.mem.read (addr (a.store + 8 + j)) := by
      intro j hj
      have hlt64 : a.store + 8 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
      have hw_not : ∀ off, 184 ≤ off → ¬Within (a.store + off) 8 (addr (a.store + 8 + j)) := by
        intro off hoff hw; unfold Within at hw
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega
      rw [writeN_read_outside_within _ _ 8 (a.store + 208) hFit208 _ (hw_not 208 (by omega)),
          writeN_read_outside_within _ _ 8 (a.store + 200) hFit200 _ (hw_not 200 (by omega)),
          writeN_read_outside_within _ _ 8 (a.store + 192) hFit192 _ (hw_not 192 (by omega)),
          writeN_read_outside_within _ _ 8 (a.store + 184) hFit184 _ (hw_not 184 (by omega))]
    refine ⟨by rw [UInt64.toNat_ofNat_of_lt' htimeLt]; exact htimeLt, ?_⟩
    unfold u64At
    rw [readLE_eq_of_pointwise _ s7.mem.read 8 (a.store + 8) hpt, hmem7_eq, UInt64.toNat_ofNat_of_lt' htimeLt]
    have hu := (holdsU64_of_writeSize_q e.cpu.mem (a.store + 8) (addr a.timeMs) hFit8).2
    unfold u64At at hu
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htimeLt] using hu
  have hs17_pbr_zero : HoldsRoot s17.mem.read (a.store + 184) (Vector.replicate 32 0) := by
    rw [holdsRoot_zero_iff]; intro i hi
    rw [hmem17_eq]
    have hlt64 : a.store + 184 + i < 2 ^ 64 := by unfold Fits at hstoreFit; rw [store_fixed_eq] at hstoreFit; omega
    by_cases h1 : i < 8
    · rw [writeN_read_outside_within _ _ 8 (a.store + 208) hFit208 _ (fun hw => by unfold Within at hw; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega),
          writeN_read_outside_within _ _ 8 (a.store + 200) hFit200 _ (fun hw => by unfold Within at hw; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega),
          writeN_read_outside_within _ _ 8 (a.store + 192) hFit192 _ (fun hw => by unfold Within at hw; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega)]
      exact writeN_zero_mem_agrees (a.store + 184) hFit184 i h1
    · by_cases h2 : i < 16
      · rw [writeN_read_outside_within _ _ 8 (a.store + 208) hFit208 _ (fun hw => by unfold Within at hw; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega),
            writeN_read_outside_within _ _ 8 (a.store + 200) hFit200 _ (fun hw => by unfold Within at hw; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega),
            show addr (a.store + 184 + i) = addr (a.store + 192 + (i - 8)) from congrArg addr (by omega)]
        exact writeN_zero_mem_agrees (a.store + 192) hFit192 (i - 8) (by omega)
      · by_cases h3 : i < 24
        · rw [writeN_read_outside_within _ _ 8 (a.store + 208) hFit208 _ (fun hw => by unfold Within at hw; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega),
              show addr (a.store + 184 + i) = addr (a.store + 200 + (i - 16)) from congrArg addr (by omega)]
          exact writeN_zero_mem_agrees (a.store + 200) hFit200 (i - 16) (by omega)
        · rw [show addr (a.store + 184 + i) = addr (a.store + 208 + (i - 24)) from congrArg addr (by omega)]
          exact writeN_zero_mem_agrees (a.store + 208) hFit208 (i - 24) (by omega)
  have hs17_unch : ∀ p, ¬Within (a.store + 8) 8 p → ¬Within (a.store + 184) 32 p → s17.mem.read p = m p := by
    intro p hn8 hn32
    rw [hmem17_eq]
    have hn184 : ¬Within (a.store + 184) 8 p := fun h => hn32 ⟨h.1, by unfold Within at h; omega⟩
    have hn192 : ¬Within (a.store + 192) 8 p := fun h => hn32 ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
    have hn200 : ¬Within (a.store + 200) 8 p := fun h => hn32 ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
    have hn208 : ¬Within (a.store + 208) 8 p := fun h => hn32 ⟨by unfold Within at h; omega, by unfold Within at h; omega⟩
    rw [writeN_read_outside_within _ _ 8 (a.store + 208) hFit208 p hn208,
        writeN_read_outside_within _ _ 8 (a.store + 200) hFit200 p hn200,
        writeN_read_outside_within _ _ 8 (a.store + 192) hFit192 p hn192,
        writeN_read_outside_within _ _ 8 (a.store + 184) hFit184 p hn184]
    exact hs7_unch_not8 p hn8
  have hs18_rsp : s18.regs.get .rsp = e.cpu.regs.get .rsp := by
    change (X86.step _ s17).regs.get .rsp = _
    rw [hreg18, hreg17, hreg16, hreg15, hreg14, hs13_rsp]
  have hs18_rdi : s18.regs.get .rdi = addr a.store := by
    change (X86.step _ s17).regs.get .rdi = _; rw [hreg18, hreg17, hs16_rdi]
  have hs18_saved : ∀ g ∈ sysvCalleeSaved, s18.regs.get g = e.cpu.regs.get g := by
    intro g hg; change (X86.step _ s17).regs.get g = _
    rw [hreg18, hreg17, hreg16, hreg15, hreg14, hs13_saved g hg]
  have hs18_df : s18.flags.df = false := by
    change (X86.step _ s17).flags.df = false
    rw [hdf18, hfl17, hfl16, hfl15, hdf14, hs13_df]
  have hs18_canRet : canonical (s18.mem.readSize .q (s18.regs.get .rsp)) = true := by
    rw [hs18_rsp]
    have hmem_rsp : s18.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      apply readSize_q_eq_of_pointwise; intro j hj
      have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        unfold stack stackLow; rw [hbound_eq]
        have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by bv_omega
        rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hj
      have hn8 : ¬Within (a.store + 8) 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun hw =>
        hstack_ne_store _ ⟨by unfold Within at hw; omega, by unfold Within at hw; rw [store_fixed_eq]; omega⟩ hstk
      have hn32 : ¬Within (a.store + 184) 32 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun hw =>
        hstack_ne_store _ ⟨by unfold Within at hw; omega, by unfold Within at hw; rw [store_fixed_eq]; omega⟩ hstk
      rw [hmem18_eq, hs17_unch _ hn8 hn32, hmem0_read]
    rw [hmem_rsp]; exact hBaseAdm.returnCanonical
  have hs18_obs_reads : fnDataBytes e false
      [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0a), (s4, i0c),
       (s5, i13), (s6, i16), (s7, i1a), (s8, i1e), (s9, i22),
       (s10, i24), (s11, i26), (s12, i2d), (s13, i30), (s14, i32),
       (s15, i36), (s16, i3e), (s17, i46 a.preset), (s18, i4c)] =
      ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 416 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 16 + j)) ++
       (List.range 8).map (fun j => addr (a.store + 416 + j))).filter (ucPubFilter e) := by
    have h1418 : fnDataBytes e false [(s14, i32), (s15, i36), (s16, i3e), (s17, i46 a.preset), (s18, i4c)] = [] := by
      simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes]
    change fnDataBytes e false ([(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0a), (s4, i0c), (s5, i13), (s6, i16), (s7, i1a), (s8, i1e), (s9, i22), (s10, i24), (s11, i26), (s12, i2d), (s13, i30)] ++ [(s14, i32), (s15, i36), (s16, i3e), (s17, i46 a.preset), (s18, i4c)]) = _
    rw [fnDataBytes_append, h1418, List.append_nil, hs13_acc_reads]
  have hs18_obs_writes : fnDataBytes e true
      [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0a), (s4, i0c),
       (s5, i13), (s6, i16), (s7, i1a), (s8, i1e), (s9, i22),
       (s10, i24), (s11, i26), (s12, i2d), (s13, i30), (s14, i32),
       (s15, i36), (s16, i3e), (s17, i46 a.preset), (s18, i4c)] =
      ((List.range 8).map (fun j => addr (a.store + 8 + j)) ++
       (List.range 16).map (fun j => addr (a.store + 184 + j)) ++
       (List.range 16).map (fun j => addr (a.store + 200 + j))).filter (ucPubFilter e) := by
    have hacc15 : fnAccessOf i36 s15 = [⟨true, addr (a.store + 184), 16⟩] := by
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hs15_rdi, hadd184]
    have hacc16 : fnAccessOf i3e s16 = [⟨true, addr (a.store + 200), 16⟩] := by
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hs16_rdi, hadd200]
    have hacc14 : fnAccessOf i32 s14 = [] := rfl
    have hacc17 : fnAccessOf (i46 a.preset) s17 = [] := by cases a.preset <;> rfl
    have hacc18 : fnAccessOf i4c s18 = [] := rfl
    have h1418 : fnDataBytes e true [(s14, i32), (s15, i36), (s16, i3e), (s17, i46 a.preset), (s18, i4c)] =
        ((List.range 16).map (fun j => addr (a.store + 184 + j)) ++
         (List.range 16).map (fun j => addr (a.store + 200 + j))).filter (ucPubFilter e) := by
      simp [fnDataBytes, fnAccessList, hacc14, hacc15, hacc16, hacc17, hacc18,
        DataAccess.addresses, haddr_184, haddr_200]; rfl
    change fnDataBytes e true ([(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0a), (s4, i0c), (s5, i13), (s6, i16), (s7, i1a), (s8, i1e), (s9, i22), (s10, i24), (s11, i26), (s12, i2d), (s13, i30)] ++ [(s14, i32), (s15, i36), (s16, i3e), (s17, i46 a.preset), (s18, i4c)]) = _
    rw [fnDataBytes_append, h1418, hs13_acc_writes, ← List.filter_append, List.append_assoc]
  have hs18_rsp_all : ∀ x ∈ [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0a), (s4, i0c),
      (s5, i13), (s6, i16), (s7, i1a), (s8, i1e), (s9, i22),
      (s10, i24), (s11, i26), (s12, i2d), (s13, i30), (s14, i32),
      (s15, i36), (s16, i3e), (s17, i46 a.preset), (s18, i4c)],
      x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx; · exact hs6_obs_prefix _ (by simp)
    rcases List.mem_cons.mp hx with rfl | hx; · exact hs6_obs_prefix _ (by simp)
    rcases List.mem_cons.mp hx with rfl | hx; · exact hs6_obs_prefix _ (by simp)
    rcases List.mem_cons.mp hx with rfl | hx; · exact hs6_obs_prefix _ (by simp)
    rcases List.mem_cons.mp hx with rfl | hx; · exact hs6_obs_prefix _ (by simp)
    rcases List.mem_cons.mp hx with rfl | hx; · exact hs6_obs_prefix _ (by simp)
    rcases List.mem_cons.mp hx with rfl | hx; · exact hs6_obs_prefix _ (by simp)
    rcases List.mem_cons.mp hx with rfl | hx; · exact hs6_obs_prefix _ (by simp)
    rcases List.mem_cons.mp hx with rfl | hx; · exact hs6_obs_prefix _ (by simp)
    rcases List.mem_cons.mp hx with rfl | hx; · exact hs6_obs_prefix _ (by simp)
    rcases List.mem_cons.mp hx with rfl | hx; · exact hs6_obs_prefix _ (by simp)
    rcases List.mem_cons.mp hx with rfl | hx; · exact hs6_obs_prefix _ (by simp)
    rcases List.mem_cons.mp hx with rfl | hx; · exact hs6_obs_prefix _ (by simp)
    rcases List.mem_cons.mp hx with rfl | hx; · exact hs6_obs_prefix _ (by simp)
    rcases List.mem_cons.mp hx with rfl | hx; · change (X86.step _ s13).regs.get .rsp = _; rw [hreg14, hs13_rsp]
    rcases List.mem_cons.mp hx with rfl | hx; · change (X86.step _ s14).regs.get .rsp = _; rw [hreg15, hreg14, hs13_rsp]
    rcases List.mem_cons.mp hx with rfl | hx; · change (X86.step _ s15).regs.get .rsp = _; rw [hreg16, hreg15, hreg14, hs13_rsp]
    rcases List.mem_cons.mp hx with rfl | hx; · change (X86.step _ s16).regs.get .rsp = _; rw [hreg17, hreg16, hreg15, hreg14, hs13_rsp]
    rcases List.mem_cons.mp hx with rfl | hx; · exact hs18_rsp
    cases hx
  -- Case split 3: currSlot m a % slotsPerEpoch a.preset ≠ 0
  by_cases hmod0 : currSlot m a % slotsPerEpoch a.preset = 0
  · -- Tail-jump path: i4e, i52, i59 -> lantern_update_checkpoints
    have hev18_f : Cc.ne.eval s18.flags = false := by
      change (!s18.flags.zf) = false; rw [hzf18_eq, decide_eq_true hmod0]; rfl
    let s19 := X86.step i4c s18
    obtain ⟨hlive19, hmem19, hrip19, hdf19, hreg19⟩ := step_jcc_not .ne 0x10#64 2 s18 hlive18 hev18_f
    have hrip19' : s19.rip = e.base + BitVec.ofNat 64 78 := by
      change (X86.step _ s18).rip = _; rw [hrip19, hrip18', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmem19_eq : s19.mem = s17.mem := by change (X86.step _ s18).mem = _; rw [hmem19, hmem18_eq]
    have hload19 : bytesLoaded (linkedBytes a.preset disp) e.base s19.mem := by rw [hmem19_eq]; exact hload17
    have hs19_rsp : s19.regs.get .rsp = e.cpu.regs.get .rsp := by
      change (X86.step _ s18).regs.get .rsp = _; rw [hreg19, hs18_rsp]
    have hs19_rdi : s19.regs.get .rdi = addr a.store := by
      change (X86.step _ s18).regs.get .rdi = _; rw [hreg19, hs18_rdi]
    have hs19_saved : ∀ g ∈ sysvCalleeSaved, s19.regs.get g = e.cpu.regs.get g := by
      intro g hg; change (X86.step _ s18).regs.get g = _; rw [hreg19, hs18_saved g hg]
    have hs19_df : s19.flags.df = false := by
      change (X86.step _ s18).flags.df = false; rw [hdf19, hs18_df]
    let pref19 : List (Val × Instr) :=
      [(e.cpu.rip, i00), (s1.rip, i04), (s2.rip, i08), (s3.rip, i0a), (s4.rip, i0c),
       (s5.rip, i13), (s6.rip, i16), (s7.rip, i1a), (s8.rip, i1e), (s9.rip, i22),
       (s10.rip, i24), (s11.rip, i26), (s12.rip, i2d), (s13.rip, i30), (s14.rip, i32),
       (s15.rip, i36), (s16.rip, i3e), (s17.rip, i46 a.preset), (s18.rip, i4c)]
    have hrun19 : X64Run e.fetch e.cpu pref19 s19 :=
      .step hBaseAdm.live hf0 (.step hlive1 hf1 (.step hlive2 hf2 (.step hlive3 hf3
        (.step hlive4 hf4 (.step hlive5 hf5 (.step hlive6 hf6 (.step hlive7 hf7
          (.step hlive8 hf8 (.step hlive9 hf9 (.step hlive10 hf10 (.step hlive11 hf11
            (.step hlive12 hf12 (.step hlive13 hf13 (.step hlive14 hf14 (.step hlive15 hf15
              (.step hlive16 hf16 (.step hlive17 hf17 (.step hlive18 hf18 (.nil s19)))))))))))))))))))
    have hcl19_nr : ∀ x ∈ pref19, isReturn x.2 = false ∧ isCall x.2 = false := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · cases a.preset <;> exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      cases hx
    obtain ⟨fc, tr, hrun, hcl, hG, hret, hR, hW, hC, hS⟩ :=
      eval_fn_mod0 e m a calleeBase hBaseAdm hbound_eq htext hCalleeCanon hCalleeAuth hCalleeDisj hfetch
        hstore8 hstoreFit htimeLt hprev_le hcurrLe hdurNz hunder hnew_slot hmod0 hadd104 hadd144 hmem0_read
        hstack_ne_store s17 s18 s19 pref19
        [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0a), (s4, i0c),
         (s5, i13), (s6, i16), (s7, i1a), (s8, i1e), (s9, i22),
         (s10, i24), (s11, i26), (s12, i2d), (s13, i30), (s14, i32),
         (s15, i36), (s16, i3e), (s17, i46 a.preset), (s18, i4c)]
        hrun19 rfl rfl hcl19_nr hlive19 hrip19' hmem19_eq hload19 hs19_rdi hs19_rsp hs19_saved hs19_df
        hload17 hload17C hmem18_eq hs18_rsp hs18_canRet hs17_unch hs17_time_ok hs17_pbr_zero
        hs18_obs_reads hs18_obs_writes hs18_rsp_all rfl
    refine ⟨fc, tr, hrun, hcl, hG, hret, ?_, ?_, hC, ?_⟩
    · rw [hR]; simp [hunder, hnew_slot, hmod0, List.filter_append, List.append_assoc]
    · rw [hW]; simp [hunder, hnew_slot, hmod0, List.filter_append, List.append_assoc]
    · rw [hS]; simp [hunder, show ¬(currSlot m a ≤ prevSlot m a) by omega, hmod0]
  · -- currSlot % SPE ≠ 0: i4c taken -> ret
    have hev18_t : Cc.ne.eval s18.flags = true := by
      change (!s18.flags.zf) = true; rw [hzf18_eq, decide_eq_false hmod0]; rfl
    have hcan18 : canonical (s18.rip + 2#64 + 0x10#64) = true := by
      rw [hrip18', BitVec.add_assoc, BitVec.add_assoc, show (2#64 : Val) + 0x10#64 = BitVec.ofNat 64 (2 + 0x10) from rfl, ← BitVec.ofNat_add]
      simpa using hcanon_94
    let s19 := X86.step i4c s18
    obtain ⟨hlive19, hmem19, hrip19, hdf19, hreg19⟩ := step_jcc_taken .ne 0x10#64 2 s18 hlive18 hev18_t hcan18
    have hrip19' : s19.rip = e.base + BitVec.ofNat 64 94 := by
      change (X86.step _ s18).rip = _; rw [hrip19, hrip18', BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hmem19_eq : s19.mem = s17.mem := by change (X86.step _ s18).mem = _; rw [hmem19, hmem18_eq]
    have hload19 : bytesLoaded (linkedBytes a.preset disp) e.base s19.mem := by rw [hmem19_eq]; exact hload17
    have hs19_rsp : s19.regs.get .rsp = e.cpu.regs.get .rsp := by change (X86.step _ s18).regs.get .rsp = _; rw [hreg19, hs18_rsp]
    have hf19 : e.fetch s19 = some i5e := by
      rw [hfetch]; exact fetchAt_caller a.preset disp e.base calleeBase s19 94 i5e hload19 hrip19' rfl (by decide)
    let pref19 : List (Val × Instr) :=
      [(e.cpu.rip, i00), (s1.rip, i04), (s2.rip, i08), (s3.rip, i0a), (s4.rip, i0c),
       (s5.rip, i13), (s6.rip, i16), (s7.rip, i1a), (s8.rip, i1e), (s9.rip, i22),
       (s10.rip, i24), (s11.rip, i26), (s12.rip, i2d), (s13.rip, i30), (s14.rip, i32),
       (s15.rip, i36), (s16.rip, i3e), (s17.rip, i46 a.preset), (s18.rip, i4c)]
    have hrun19 : X64Run e.fetch e.cpu pref19 s19 :=
      .step hBaseAdm.live hf0 (.step hlive1 hf1 (.step hlive2 hf2 (.step hlive3 hf3
        (.step hlive4 hf4 (.step hlive5 hf5 (.step hlive6 hf6 (.step hlive7 hf7
          (.step hlive8 hf8 (.step hlive9 hf9 (.step hlive10 hf10 (.step hlive11 hf11
            (.step hlive12 hf12 (.step hlive13 hf13 (.step hlive14 hf14 (.step hlive15 hf15
              (.step hlive16 hf16 (.step hlive17 hf17 (.step hlive18 hf18 (.nil s19)))))))))))))))))))
    have hcl19_nr : ∀ x ∈ pref19, isReturn x.2 = false ∧ isCall x.2 = false := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · cases a.preset <;> exact ⟨rfl, rfl⟩
      rcases List.mem_cons.mp hx with rfl | hx; · exact ⟨rfl, rfl⟩
      cases hx
    obtain ⟨fc, tr, hrun, hcl, hG, hret, hR, hW, hC, hS⟩ :=
      eval_fn_nomod e m a hBaseAdm hbound_eq hstoreFit htimeLt hprev_le hcurrLe hdurNz hnew_slot hmod0
        hmem0_read hstack_ne_store s17 s18 s19 pref19
        [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0a), (s4, i0c),
         (s5, i13), (s6, i16), (s7, i1a), (s8, i1e), (s9, i22),
         (s10, i24), (s11, i26), (s12, i2d), (s13, i30), (s14, i32),
         (s15, i36), (s16, i3e), (s17, i46 a.preset), (s18, i4c)]
        hrun19 rfl rfl hcl19_nr hlive19 hf19 hmem19_eq hs19_rsp
        (by change (X86.step _ s18).regs = _; rw [hreg19])
        (by change (X86.step _ s18).flags.df = _; rw [hdf19])
        hs18_saved hs18_df hs17_unch hs17_time_ok hs17_pbr_zero
        hs18_obs_reads hs18_obs_writes hs18_rsp_all rfl
    refine ⟨fc, tr, hrun, hcl, hG, hret, ?_, ?_, hC, ?_⟩
    · rw [hR]; simp [hunder, hnew_slot, hmod0, List.filter_append, List.append_assoc]
    · rw [hW]; simp [hunder, hnew_slot, hmod0, List.filter_append, List.append_assoc]
    · rw [hS]; simp [hunder, show ¬(currSlot m a ≤ prevSlot m a) by omega, hmod0]
theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hCP, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _, _, _, _⟩ := eval_fn e m a hCP hadm hbound hent
  refine ⟨⟨f, fnProject e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨trace', hrun', hcl', hproj'⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrun' hcl'
  rw [hproj']
  exact ⟨hguar, hret⟩

private theorem ucPubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    ucPubFilter e₁ = ucPubFilter e₂ := by
  rcases hpub with ⟨hbase, hts, _, hbound, _, hrsp, _⟩
  funext p
  simp [ucPubFilter, Lantern.Proofs.X86_64.Contract.stack, stackLow,
    Lantern.Proofs.X86_64.Contract.code, hbase, hts, hbound, hrsp]

private theorem u64At_congr_mem (m₁ m₂ : Memory) (a : Nat)
    (h : ∀ j < 8, m₁ (addr (a + j)) = m₂ (addr (a + j))) :
    u64At m₁ a = u64At m₂ a :=
  readLE_eq_of_pointwise m₁ m₂ 8 a h

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hCP1, hadm1, hb1⟩ ⟨hCP2, hadm2, hb2⟩ hpub hagree hex1 hex2
  obtain ⟨f1', tr1, hr1, hc1, _, _, hR1, hW1, hC1, hS1⟩ := eval_fn e₁ m₁ a hCP1 hadm1 hb1 hent1
  obtain ⟨f2', tr2, hr2, hc2, _, _, hR2, hW2, hC2, hS2⟩ := eval_fn e₂ m₂ a hCP2 hadm2 hb2 hent2
  rcases hex1 with ⟨tr1', hr1', hc1', hp1'⟩
  rcases hex2 with ⟨tr2', hr2', hc2', hp2'⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr1 hc1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hr2 hc2 hr2' hc2'
  have hstoreFit := hent1.2.1
  have hmem_off : ∀ off (hoff : off + 8 ≤ STORE_FIXED), u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
    intro off hoff
    apply u64At_congr_mem; intro j hj
    have hlt64 : a.store + off + j < 2 ^ 64 := by unfold Fits at hstoreFit; omega
    exact hagree _ ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega,
                    by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega⟩ fun h => h
  have ht12 : storeTimeMs m₁ a = storeTimeMs m₂ a :=
    hmem_off 8 (by rw [store_fixed_eq]; omega)
  have hg12 : genesisTimeMs m₁ a = genesisTimeMs m₂ a :=
    hmem_off 16 (by rw [store_fixed_eq]; omega)
  have hd12 : slotDurationMs m₁ a = slotDurationMs m₂ a :=
    hmem_off 416 (by rw [store_fixed_eq]; omega)
  have hprev12 : prevSlot m₁ a = prevSlot m₂ a := by simp only [prevSlot, ht12, hg12, hd12]
  have hcurr12 : currSlot m₁ a = currSlot m₂ a := by simp only [currSlot, hg12, hd12]
  have h24 : u64At m₁ (a.store + 24) = u64At m₂ (a.store + 24) :=
    hmem_off 24 (by rw [store_fixed_eq]; omega)
  have h64 : u64At m₁ (a.store + 64) = u64At m₂ (a.store + 64) :=
    hmem_off 64 (by rw [store_fixed_eq]; omega)
  have h104 : u64At m₁ (a.store + 104) = u64At m₂ (a.store + 104) :=
    hmem_off 104 (by rw [store_fixed_eq]; omega)
  have h144 : u64At m₁ (a.store + 144) = u64At m₂ (a.store + 144) :=
    hmem_off 144 (by rw [store_fixed_eq]; omega)
  rw [hp1', hp2', hR1, hR2, hW1, hW2, hC1, hC2, hS1, hS2, ucPubFilter_eq hpub,
    ht12, hg12, hprev12, hcurr12, h24, h64, h104, h144]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Non-vacuity Witness -/

section Witness

private def wBase : Val := 0x10000#64
private def wCalleeBase : Val := 0x10100#64
private def wDisp : Val := wCalleeBase - (wBase + 94#64)
private def wRsp : Val := 0x20008#64
private def wArgs : Args := ⟨.mainnet, 0x30000, 12000⟩

private def wBytes : ByteArray := linkedBytes .mainnet wDisp

private def wCodeMem : Mem :=
  { bytes := (mkCodeMem wBase wBytes).bytes ++ (mkCodeMem wCalleeBase ucBytes).bytes }

private def wMem : Mem :=
  wCodeMem.writeN (addr (wArgs.store + 416)) 1#64 8

private theorem wDisp_eq : wDisp = (wDisp.setWidth 32).signExtend 64 := by decide

private def wCpu : Cpu :=
  { (default : Cpu) with
    rip := wBase
    regs := ((Regs.set default .rdi (addr wArgs.store)).set .rsi (addr wArgs.timeMs)).set .rsp wRsp
    mem := wMem }

private def wAuth : Authority :=
  { readable := fun _ => true
    writable := fun p =>
      Within (wArgs.store + 8) 8 p ∨
      Within (wArgs.store + 24) 80 p ∨
      Within (wArgs.store + 184) 32 p ∨
      (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8
    executable := fun p => (p - wBase).toNat < 95 ∨ (p - wCalleeBase).toNat < 77 }

private def wEnv : Env :=
  { base := wBase
    textSize := (presetBytes .mainnet).size
    fetch := combinedFetch .mainnet wDisp wBase wCalleeBase
    loaded := fun mem => bytesLoaded (linkedBytes .mainnet wDisp) wBase mem ∧
      bytesLoaded ucBytes wCalleeBase mem
    valid := True
    calleeName := fun _ => "lantern_update_checkpoints"
    cpu := wCpu
    authority := wAuth
    bound := 8
    entryOffset := 0 }

private theorem canon_of_lt47 {v : Val} (h : v.toNat < 2 ^ 47) : canonical v = true := by
  have hsh : v >>> 47 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
    rfl
  simp [canonical, hsh]

private theorem find?_finRange_bytes_w {bytes : ByteArray} {base : Val}
    (hfit : base.toNat + bytes.size ≤ 2 ^ 64)
    (l : List (Fin bytes.size)) (k : Fin bytes.size) (hk : k ∈ l) :
    (l.map fun i => (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes[i.val].toNat)).find?
      (fun p => p.1 == base + BitVec.ofNat 64 k.val) =
      some (base + BitVec.ofNat 64 k.val, BitVec.ofNat 8 bytes[k.val].toNat) := by
  induction l with
  | nil => simp at hk
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases heq : x = k
    · subst heq; simp
    · have hne : (base + BitVec.ofNat 64 x.val == base + BitVec.ofNat 64 k.val) = false := by
        rw [beq_eq_false_iff_ne]
        intro hbv
        apply heq; apply Fin.ext
        have h1 : x.val < 2 ^ 64 := by have := x.isLt; omega
        have h2 : k.val < 2 ^ 64 := by have := k.isLt; omega
        have hsub : BitVec.ofNat 64 x.val = BitVec.ofNat 64 k.val := by
          have := congrArg (fun z => z - base) hbv
          simpa [BitVec.add_comm, BitVec.add_sub_cancel] using this
        have hnat := congrArg BitVec.toNat hsub
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hnat
      rw [hne]
      exact ih (by rcases List.mem_cons.mp hk with rfl | hmem; exact absurd rfl heq; exact hmem)

private theorem wLoaded : bytesLoaded wBytes wBase wMem ∧ bytesLoaded ucBytes wCalleeBase wMem := by
  have hwSz : wBytes.size = 95 := linkedBytes_size .mainnet wDisp
  have hfit1 : wBase.toNat + wBytes.size ≤ 2 ^ 64 := by rw [hwSz]; decide
  have hfit2 : wCalleeBase.toNat + ucBytes.size ≤ 2 ^ 64 := by rw [ucBytes_size]; decide
  have hc1 : bytesLoaded wBytes wBase wCodeMem := by
    refine ⟨hfit1, fun k => ⟨?_, ?_⟩⟩
    · apply canon_of_lt47
      have hkb : k.val < 95 := by rw [← hwSz]; exact k.isLt
      have hb0 : wBase.toNat = 0x10000 := rfl
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [Mem.read, wCodeMem, mkCodeMem, List.find?_append]
      rw [find?_finRange_bytes_w hfit1 _ k (List.mem_finRange k)]
      simp
  have hc2 : bytesLoaded ucBytes wCalleeBase wCodeMem := by
    refine ⟨hfit2, fun k => ⟨?_, ?_⟩⟩
    · apply canon_of_lt47
      have hkc : k.val < 77 := by rw [← ucBytes_size]; exact k.isLt
      have hc0 : wCalleeBase.toNat = 0x10100 := rfl
      rw [BitVec.toNat_add, hc0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [Mem.read, wCodeMem, mkCodeMem, List.find?_append]
      have hnone : ((List.finRange wBytes.size).map fun j =>
          (wBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 wBytes[j.val].toNat)).find?
          (fun p => p.1 == wCalleeBase + BitVec.ofNat 64 k.val) = none := by
        rw [List.find?_eq_none]
        rintro ⟨a, v⟩ hm hbeq
        simp only [List.mem_map, List.mem_finRange, true_and] at hm
        rcases hm with ⟨j, hj⟩
        have ha : a = wBase + BitVec.ofNat 64 j.val := congrArg Prod.fst hj.symm
        rw [beq_iff_eq] at hbeq; rw [ha] at hbeq
        have hj95 : j.val < 95 := by rw [← hwSz]; exact j.isLt
        have hk77 : k.val < 77 := by rw [← ucBytes_size]; exact k.isLt
        have hb0 : wBase.toNat = 0x10000 := rfl
        have hc0 : wCalleeBase.toNat = 0x10100 := rfl
        have heq := congrArg BitVec.toNat hbeq
        rw [BitVec.toNat_add, BitVec.toNat_add, hb0, hc0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
        omega
      rw [hnone, find?_finRange_bytes_w hfit2 _ k (List.mem_finRange k)]
      simp
  have hFit416 : wArgs.store + 416 + 8 ≤ 2 ^ 64 := by dsimp [wArgs]; decide
  refine ⟨⟨hc1.1, fun k => ⟨(hc1.2 k).1, ?_⟩⟩, ⟨hc2.1, fun k => ⟨(hc2.2 k).1, ?_⟩⟩⟩
  · rw [wMem, writeN_read_outside_within wCodeMem 1#64 8 (wArgs.store + 416) hFit416 _ (by
      intro hw; dsimp [Within, wArgs] at hw
      have hkb : k.val < 95 := by rw [← hwSz]; exact k.isLt
      have hb0 : wBase.toNat = 0x10000 := rfl
      rw [hb0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
      omega)]
    exact (hc1.2 k).2
  · rw [wMem, writeN_read_outside_within wCodeMem 1#64 8 (wArgs.store + 416) hFit416 _ (by
      intro hw; dsimp [Within, wArgs] at hw
      have hkc : k.val < 77 := by rw [← ucBytes_size]; exact k.isLt
      have hc0 : wCalleeBase.toNat = 0x10100 := rfl
      rw [hc0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
      omega)]
    exact (hc2.2 k).2

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMem.read, wArgs, ?_, ?_, ?_, rfl⟩
  · show entry wMem.read wArgs
    have h416 : slotDurationMs wMem.read wArgs = 1 := by
      unfold slotDurationMs u64At wMem
      rw [show STORE_SLOT_DURATION_MS_OFFSET = 416 from rfl]
      rw [readLE_write8 wCodeMem (wArgs.store + 416) 1#64 (by unfold Fits wArgs; decide)]
      decide
    have h16 : genesisTimeMs wMem.read wArgs ≤ wArgs.timeMs := by
      have hfit416 : wArgs.store + 416 + 8 ≤ 2 ^ 64 := by dsimp [wArgs]; decide
      have hzero : u64At wMem.read (wArgs.store + 16) = 0 := by
        have hpt : ∀ j < 8, wMem.read (addr (wArgs.store + 16 + j)) = 0#8 := by
          intro j hj
          have hnot : ¬Within (wArgs.store + 416) 8 (addr (wArgs.store + 16 + j)) := by
            unfold Within wArgs
            simp [addr, BitVec.toNat_ofNat]; omega
          rw [wMem, writeN_read_outside_within wCodeMem 1#64 8 (wArgs.store + 416) hfit416 _ hnot]
          simp only [Mem.read, wCodeMem, mkCodeMem, List.find?_append]
          have hnone1 : ((List.finRange wBytes.size).map fun i =>
              (wBase + BitVec.ofNat 64 i.val, BitVec.ofNat 8 wBytes[i.val].toNat)).find?
              (fun p => p.1 == addr (wArgs.store + 16 + j)) = none := by
            rw [List.find?_eq_none]
            rintro ⟨a, v⟩ hm hbeq
            simp only [List.mem_map, List.mem_finRange, true_and] at hm
            rcases hm with ⟨i, hi⟩
            have ha : a = wBase + BitVec.ofNat 64 i.val := congrArg Prod.fst hi.symm
            rw [beq_iff_eq] at hbeq; rw [ha] at hbeq
            have hi95 : i.val < 95 := by rw [← linkedBytes_size .mainnet wDisp]; exact i.isLt
            have heq := congrArg BitVec.toNat hbeq
            simp only [wBase, wArgs, addr, BitVec.toNat_add, BitVec.toNat_ofNat] at heq
            omega
          have hnone2 : ((List.finRange ucBytes.size).map fun i =>
              (wCalleeBase + BitVec.ofNat 64 i.val, BitVec.ofNat 8 ucBytes[i.val].toNat)).find?
              (fun p => p.1 == addr (wArgs.store + 16 + j)) = none := by
            rw [List.find?_eq_none]
            rintro ⟨a, v⟩ hm hbeq
            simp only [List.mem_map, List.mem_finRange, true_and] at hm
            rcases hm with ⟨i, hi⟩
            have ha : a = wCalleeBase + BitVec.ofNat 64 i.val := congrArg Prod.fst hi.symm
            rw [beq_iff_eq] at hbeq; rw [ha] at hbeq
            have hi77 : i.val < 77 := by rw [← ucBytes_size]; exact i.isLt
            have heq := congrArg BitVec.toNat hbeq
            simp only [wCalleeBase, wArgs, addr, BitVec.toNat_add, BitVec.toNat_ofNat] at heq
            omega
          rw [hnone1, hnone2]; rfl
        have hzero_le : ∀ w a, (∀ j < w, wMem.read (addr (a + j)) = 0#8) → readLE wMem.read a w = 0 := by
          intro w
          induction w with
          | zero => intro _ _; rfl
          | succ w ih =>
            intro a ha
            have h0 : (byteAt wMem.read a).toNat = 0 := by
              have hb := ha 0 (by omega)
              simp only [Nat.add_zero] at hb
              change (⟨wMem.read (addr a)⟩ : UInt8).toNat = 0
              rw [hb]; rfl
            have htl := ih (a + 1) fun j hj => by
              have h1 := ha (j + 1) (by omega)
              rwa [show a + (j + 1) = a + 1 + j by omega] at h1
            simp [readLE, h0, htl]
        exact hzero_le 8 (wArgs.store + 16) hpt
      unfold genesisTimeMs; rw [show STORE_GENESIS_TIME_MS_OFFSET = 16 from rfl, hzero]; exact Nat.zero_le _
    refine ⟨by decide, by unfold Fits; rw [store_fixed_eq]; decide, by decide, h16, ?_⟩
    rw [h416]; decide
  · refine ⟨rfl, rfl, rfl, wCalleeBase, wDisp_eq, by decide, ?_, ?_, rfl, rfl⟩
    · intro q hq
      rw [ucBytes_size] at hq
      refine ⟨rfl, Or.inr hq, ?_⟩
      change ¬(Within (wArgs.store + 8) 8 q ∨ Within (wArgs.store + 24) 80 q ∨
        Within (wArgs.store + 184) 32 q ∨ (q - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8)
      dsimp only [Within, wArgs, wCalleeBase, wBase, wRsp] at *
      intro hbad
      rcases hbad with hw | hw | hw | hst <;> bv_omega
    · intro q hq
      unfold code at hq; dsimp only [wEnv, wBase] at hq
      rw [presetBytes_size] at hq; rw [ucBytes_size]
      dsimp only [wCalleeBase, wBase] at *
      bv_omega
  · refine
      { valid := trivial
        loaded := wLoaded
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := fun x hx => by
          simp only [argsList, OnTickPerSlot.argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> decide
        argValues := fun i hi => by
          match i with
          | 0 => rfl
          | 1 => rfl
          | _ + 2 => simp [argsList, OnTickPerSlot.argsList] at hi; omega
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by
          have hret_r : wMem.readSize .q wRsp = 0#64 := by
            have hpt : ∀ j < 8, wMem.read (wRsp + BitVec.ofNat 64 j) = 0#8 := by
              intro j hj
              have hnot : ¬Within (wArgs.store + 416) 8 (wRsp + BitVec.ofNat 64 j) := by
                unfold Within
                have hsum : (wRsp + BitVec.ofNat 64 j).toNat = 0x20008 + j := by
                  simp only [wRsp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                rw [hsum]; dsimp only [wArgs]; omega
              rw [wMem, writeN_read_outside_within wCodeMem 1#64 8 (wArgs.store + 416) (by dsimp [wArgs]; decide) _ hnot]
              simp only [Mem.read, wCodeMem, mkCodeMem, List.find?_append]
              have hnone1 : ((List.finRange wBytes.size).map fun i =>
                  (wBase + BitVec.ofNat 64 i.val, BitVec.ofNat 8 wBytes[i.val].toNat)).find?
                  (fun p => p.1 == wRsp + BitVec.ofNat 64 j) = none := by
                rw [List.find?_eq_none]
                rintro ⟨a, v⟩ hm hbeq
                simp only [List.mem_map, List.mem_finRange, true_and] at hm
                rcases hm with ⟨i, hi⟩
                have ha : a = wBase + BitVec.ofNat 64 i.val := congrArg Prod.fst hi.symm
                rw [beq_iff_eq] at hbeq; rw [ha] at hbeq
                have hi95 : i.val < 95 := by rw [← linkedBytes_size .mainnet wDisp]; exact i.isLt
                have heq := congrArg BitVec.toNat hbeq
                simp only [wBase, wRsp, BitVec.toNat_add, BitVec.toNat_ofNat] at heq
                omega
              have hnone2 : ((List.finRange ucBytes.size).map fun i =>
                  (wCalleeBase + BitVec.ofNat 64 i.val, BitVec.ofNat 8 ucBytes[i.val].toNat)).find?
                  (fun p => p.1 == wRsp + BitVec.ofNat 64 j) = none := by
                rw [List.find?_eq_none]
                rintro ⟨a, v⟩ hm hbeq
                simp only [List.mem_map, List.mem_finRange, true_and] at hm
                rcases hm with ⟨i, hi⟩
                have ha : a = wCalleeBase + BitVec.ofNat 64 i.val := congrArg Prod.fst hi.symm
                rw [beq_iff_eq] at hbeq; rw [ha] at hbeq
                have hi77 : i.val < 77 := by rw [← ucBytes_size]; exact i.isLt
                have heq := congrArg BitVec.toNat hbeq
                simp only [wCalleeBase, wRsp, BitVec.toNat_add, BitVec.toNat_ofNat] at heq
                omega
              rw [hnone1, hnone2]; rfl
            have hzero_rn : ∀ n a, (∀ j < n, wMem.read (a + BitVec.ofNat 64 j) = 0#8) → wMem.readN a n = 0#64 := by
              intro n
              induction n with
              | zero => intro _ _; rfl
              | succ n ih =>
                intro a ha
                have h0 : wMem.read a = 0#8 := by simpa using ha 0 (by omega)
                have htl := ih (a + 1) fun j hj => by
                  have h1 := ha (j + 1) (by omega)
                  rwa [show a + BitVec.ofNat 64 (j + 1) = a + 1 + BitVec.ofNat 64 j by
                    rw [BitVec.add_assoc]; congr 1; rw [show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]; congr 1; omega] at h1
                rw [Mem.readN, h0, htl]; decide
            exact hzero_rn 8 wRsp hpt
          change canonical (wMem.readSize .q wRsp) = true
          rw [hret_r]; decide
        stackApart := fun p hstk => by
          change (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hstk
          dsimp only [wRsp] at hstk
          refine ⟨?_, ?_, ?_⟩
          · intro hcode; unfold code at hcode; dsimp only [wEnv, wBase] at hcode; rw [presetBytes_size] at hcode; bv_omega
          · change ¬Within wArgs.store STORE_FIXED p
            rw [store_fixed_eq]; dsimp only [Within, wArgs]; bv_omega
          · intro hw
            rcases hw with hw | hw | hw <;> (dsimp only [Within, wArgs, PROPOSER_BOOST_ROOT_BYTES, CHECKPOINT_BYTES, UpdateCheckpoints.CHECKPOINT_BYTES] at hw; bv_omega)
        dataApart := fun p hw hc => by
          unfold code at hc; dsimp only [wEnv, wBase] at hc; rw [presetBytes_size] at hc
          rcases hw with hw | hw | hw <;> (dsimp only [Within, wArgs, PROPOSER_BOOST_ROOT_BYTES, CHECKPOINT_BYTES, UpdateCheckpoints.CHECKPOINT_BYTES] at hw; bv_omega)
        codePerm := fun p hc => ⟨rfl, Or.inl (by unfold code at hc; dsimp only [wEnv, wBase] at hc; rw [presetBytes_size] at hc; exact hc)⟩
        stackPerm := fun p hst => ⟨rfl, Or.inr (Or.inr (Or.inr hst))⟩
        readPerm := fun _ _ => rfl
        writePerm := fun p hw => ⟨rfl, by
          rcases hw with hw | hw | hw
          · exact Or.inl hw
          · exact Or.inr (Or.inl hw)
          · exact Or.inr (Or.inr (Or.inl hw))⟩ }

end Lantern.X86_64.lantern_on_tick_per_slot
