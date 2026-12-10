import LanternReference.IsCompoundingWithdrawalCredential
import LanternReference.HasCompoundingWithdrawalCredential
import LanternModels.X86_64.lantern_is_compounding_withdrawal_credentialImage
import LanternModels.X86_64.lantern_has_compounding_withdrawal_credentialImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_is_compounding_withdrawal_credential.Equal

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_has_compounding_withdrawal_credential`.

Covers both built-code variants:
- `bytes0` (6B, Linux ELF): `add $48, %rdi` followed by `jmp -22` (`0xeb 0xea`)
- `bytes1` (9B, Windows PE / macOS Mach-O): `add $48, %rdi` followed by `jmp rel32` (`0xe9 <disp32>`)
and composes the pre-verified `Lantern.X86_64.lantern_is_compounding_withdrawal_credential`
contract across the tail jump.
-/
namespace Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_has_compounding_withdrawal_credential
open Lantern.Reference
open Lantern.Reference.HasCompoundingWithdrawalCredential
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers

def stepBound : Memory → Args → Nat := fun _ _ => 8

private def i0 : Instr := ⟨.bin .add .q (.reg .rdi false) (.imm 48#64), 4⟩
private def i4_short : Instr := ⟨.jmp (.rel (-22#64)), 2⟩
private def i4_near (disp : Val) : Instr := ⟨.jmp (.rel disp), 5⟩

def instrAt0 : Nat → Option Instr
  | 0 => some i0
  | 4 => some i4_short
  | _ => none

def instrAt1 (disp : Val) : Nat → Option Instr
  | 0 => some i0
  | 4 => some (i4_near disp)
  | _ => none

def linkedBytes1 (disp : Val) : ByteArray :=
  ByteArray.mk #[
    0x48, 0x83, 0xc7, 0x30,
    0xe9,
    UInt8.ofNat disp.toNat,
    UInt8.ofNat (disp.toNat >>> 8),
    UInt8.ofNat (disp.toNat >>> 16),
    UInt8.ofNat (disp.toNat >>> 24)
  ]

def combinedFetch (callerBytes : ByteArray) (callerInstrAt : Nat → Option Instr)
    (callerBase calleeBase : Val) (s : Cpu) : Option Instr :=
  match fetchAt callerBytes callerInstrAt callerBase s with
  | some i => some i
  | none => fetchAt
      Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0
      Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt
      calleeBase s

def fixEnv (e : Contract.Env) : Prop :=
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ calleeBase : Val,
    (∀ p, (p - calleeBase).toNat <
        Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
    (∀ p, code e p →
      ¬((p - calleeBase).toNat <
        Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0.size)) ∧
    ((e.textSize = bytes0.size ∧
      calleeBase = e.base + 6#64 - 22#64 ∧
      e.fetch = combinedFetch bytes0 instrAt0 e.base calleeBase ∧
      e.loaded = (fun mem => bytesLoaded bytes0 e.base mem ∧
        bytesLoaded Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0
          calleeBase mem)) ∨
     (e.textSize = bytes1.size ∧
      let disp := calleeBase - (e.base + 9#64)
      disp = (disp.setWidth 32).signExtend 64 ∧
      e.fetch = combinedFetch (linkedBytes1 disp) (instrAt1 disp) e.base calleeBase ∧
      e.loaded = (fun mem => bytesLoaded (linkedBytes1 disp) e.base mem ∧
        bytesLoaded Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0
          calleeBase mem)))

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem bytes0_size : bytes0.size = 6 := rfl
private theorem bytes1_size : bytes1.size = 9 := rfl
private theorem linkedBytes1_size (disp : Val) : (linkedBytes1 disp).size = 9 := rfl
private theorem calleeBytes_size :
    Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0.size = 14 := rfl

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem callee_instrAt_lt {n : Nat} {i : Instr}
    (h : Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt n = some i) :
    n < Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0.size := by
  by_cases hlt : n < 14
  · rw [calleeBytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt] at h

private theorem instrAt0_lt {n : Nat} {i : Instr} (h : instrAt0 n = some i) : n < bytes0.size := by
  by_cases hlt : n < 6
  · rw [bytes0_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt0] at h

private theorem instrAt1_lt {disp : Val} {n : Nat} {i : Instr} (h : instrAt1 disp n = some i) :
    n < bytes1.size := by
  by_cases hlt : n < 9
  · rw [bytes1_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt1] at h

private theorem fetchAt_callee_none_caller0
    (base calleeBase : Val)
    (hdisj : ∀ p, (p - base).toNat < bytes0.size →
      ¬((p - calleeBase).toNat <
        Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0.size))
    (s : Cpu) (i : Instr)
    (hf : fetchAt
      Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0
      Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt
      calleeBase s = some i) :
    combinedFetch bytes0 instrAt0 base calleeBase s = some i := by
  have hmemC : (s.rip - calleeBase).toNat <
      Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0.size := by
    unfold fetchAt at hf; dsimp only at hf
    cases hi : Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt
        (s.rip - calleeBase).toNat with
    | none => rw [hi] at hf; cases hf
    | some ins => exact callee_instrAt_lt hi
  have hncode : ¬((s.rip - base).toNat < bytes0.size) := fun hc => hdisj s.rip hc hmemC
  have hcallerNone : fetchAt bytes0 instrAt0 base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt0 (s.rip - base).toNat with
    | none => rfl
    | some ins => exact absurd (instrAt0_lt hi) hncode
  simp [combinedFetch, hcallerNone, hf]

private theorem fetchAt_callee_none_caller1
    (base calleeBase disp : Val)
    (hdisj : ∀ p, (p - base).toNat < bytes1.size →
      ¬((p - calleeBase).toNat <
        Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0.size))
    (s : Cpu) (i : Instr)
    (hf : fetchAt
      Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0
      Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt
      calleeBase s = some i) :
    combinedFetch (linkedBytes1 disp) (instrAt1 disp) base calleeBase s = some i := by
  have hmemC : (s.rip - calleeBase).toNat <
      Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0.size := by
    unfold fetchAt at hf; dsimp only at hf
    cases hi : Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt
        (s.rip - calleeBase).toNat with
    | none => rw [hi] at hf; cases hf
    | some ins => exact callee_instrAt_lt hi
  have hncode : ¬((s.rip - base).toNat < bytes1.size) := fun hc => hdisj s.rip hc hmemC
  have hcallerNone : fetchAt (linkedBytes1 disp) (instrAt1 disp) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt1 disp (s.rip - base).toNat with
    | none => rfl
    | some ins => exact absurd (instrAt1_lt hi) hncode
  simp [combinedFetch, hcallerNone, hf]

private theorem closes_prefix_noncall_nonret {p : Val × Instr} {tr : List (Val × Instr)}
    (hnc : isCall p.2 = false) (hnr : isReturn p.2 = false) :
    closes 0 (p :: tr) = closes 0 tr := by
  simp [closes, hnr, hnc]

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rdi = s.regs.get .rdi + 48#64 ∧
    (∀ g, g ≠ .rdi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 48#64 = 48#64 := by decide
  have heq : X86.step i0 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rdi) 48#64 s.flags)).setReg .q .rdi
        (Value.trunc .q (s.getReg .q .rdi + 48#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
    rw [getReg_q]
    exact trunc_q _
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_jmp_rel (s : Cpu) (disp : Val) (len : Nat) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    let s' := X86.step ⟨.jmp (.rel disp), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + disp ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.jmp (.rel disp), len⟩ s =
      { s with rip := s.rip + BitVec.ofNat 64 len + disp } := by
    simp [X86.step, hstop, Cpu.setRipChecked, hcanon]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

/-! ### Callee trace shape for `PublicTrace` and `stackUse`/`calls`/`steps` -/

private def c0 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private def c2 : Instr := ⟨.bin .cmp .b (.mem { base := some .rdi }) (.imm 2#64), 3⟩
private def c5 : Instr := ⟨.setcc .e (.reg .rax false), 3⟩
private def c8 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax false), 3⟩
private def c11 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private def c13 : Instr := ⟨.ret, 1⟩

private theorem c_step_xor (s : Cpu) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), len⟩ s =
      let res := Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)
      ((s.undefBit.2.setFlags (Flags.logic .d res s.undefBit.1 s.flags)).setReg .d .rax res).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs]; change Value.trunc .d _ = 0#64; simp [Value.trunc]
  · intro g hg; rw [Cpu.setRip_regs]; simp [Cpu.setReg]; exact Regs.get_set_ne s.regs .rax g _ hg.symm

private theorem c_step_cmp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step c2 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step c2 s =
      (s.setFlags (Flags.sub .b (s.mem.readSize .b (s.regs.get .rdi)) (Value.trunc .b 2#64) s.flags)).setRip
        (s.rip + 3#64) := by
    simp [X86.step, hstop, c2, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl⟩

private theorem c_step_setcc (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step c5 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step c5 s =
      (s.setReg .b .rax (if s.flags.zf then 1#64 else 0#64)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, c5, Op.lockIllegal, Cpu.writeOperand, Cc.eval]
    by_cases hzf : s.flags.zf <;> simp [hzf]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_⟩
  intro g hg; rw [Cpu.setRip_regs]; simp [Cpu.setReg]; exact Regs.get_set_ne s.regs .rax g _ hg.symm

private theorem c_step_mov (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step c8 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsi) (s.regs.get .rax) 8 ∧
    s'.rip = s.rip + 3#64 ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step c8 s =
      (s.writeMem .q (s.regs.get .rsi) (s.regs.get .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, c8, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl⟩

private theorem c_step_ret (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step c13 s
    s'.ms = none ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step c13 s =
      ((s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip
        (s.mem.readSize .q (s.regs.get .rsp))) := by
    simp [X86.step, hstop, c13, hcanon, Cpu.readMem, Cpu.setRip]
  rw [heq]
  exact ⟨hlive, rfl⟩

private theorem addr_add_one (a : Nat) : addr a + 1 = addr (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem writeN_read_outside (mem : Mem) (v : Val) :
    ∀ (n a : Nat) (_h : a + n ≤ 2 ^ 64) (p : Lantern.Reference.Address),
      ¬Within a n p → (mem.writeN (addr a) v n).read p = mem.read p
  | 0, _, _, _, _ => rfl
  | n + 1, a, h, p, hp => by
    have hAdd : addr a + 1 = addr (a + 1) := addr_add_one a
    have hp1 : ¬Within (a + 1) n p := by
      intro hIn; apply hp; unfold Within at hIn ⊢; omega
    have hne : p ≠ addr a := by
      intro heq; subst heq; apply hp; unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    simp only [Mem.writeN]
    rw [hAdd, writeN_read_outside (mem.write (addr a) _) (v >>> 8) n (a + 1) (by omega) p hp1,
      Mem.read_write_ne mem (addr a) p _ hne]

private theorem callee_trace_info {calleeBase : Val} {outAddr : Nat}
    {s f : Cpu} {tr : List (Val × Instr)}
    (hload : bytesLoaded Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0 calleeBase s.mem)
    (hlive : s.ms = none)
    (hpc : s.rip = calleeBase)
    (hrsi : s.regs.get .rsi = addr outAddr)
    (hfitOut : Fits outAddr 8)
    (hdisjOut : ∀ k < 14, ¬Within outAddr 8 (calleeBase + BitVec.ofNat 64 k))
    (hdisjStack : ∀ j < 8, ¬Within outAddr 8 (s.regs.get .rsp + BitVec.ofNat 64 j))
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hrun : Run (fetchAt
      Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0
      Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt
      calleeBase) s tr f)
    (hcl : closes 0 tr = true) :
    tr.length = 6 ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
      [⟨false, s.regs.get .rdi, 1⟩, ⟨false, s.regs.get .rsp, 8⟩] ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == true) =
      [⟨true, s.regs.get .rsi, 8⟩] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
  let cbytes := Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0
  let cinstr := Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt
  have hpc0 : s.rip = calleeBase + BitVec.ofNat 64 0 := by simpa using hpc
  have hf0 : fetchAt cbytes cinstr calleeBase s = some c0 :=
    fetchAt_of_loaded cbytes cinstr calleeBase s 0 c0 hload hpc0 rfl (by decide)
  rcases hrun with _ | ⟨_, hf0', hrun1⟩
  · simp [closes] at hcl
  · rw [hf0] at hf0'; cases hf0'
    let s1 := X86.step c0 s
    obtain ⟨hlive1, hmem1, hrip1, _, hother1⟩ := c_step_xor s 2 hlive
    have hpc1 : s1.rip = calleeBase + BitVec.ofNat 64 2 := by
      change (X86.step c0 s).rip = _
      dsimp only [c0] at hrip1 ⊢; rw [hrip1, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hload1 : bytesLoaded cbytes calleeBase s1.mem := by
      change bytesLoaded cbytes calleeBase (X86.step c0 s).mem
      dsimp only [c0] at hmem1 ⊢; rw [hmem1]; exact hload
    have hf1 : fetchAt cbytes cinstr calleeBase s1 = some c2 :=
      fetchAt_of_loaded cbytes cinstr calleeBase s1 2 c2 hload1 hpc1 rfl (by decide)
    rcases hrun1 with _ | ⟨_, hf1', hrun2⟩
    · simp [closes, c0, isReturn, isCall] at hcl
    · rw [hf1] at hf1'; cases hf1'
      let s2 := X86.step c2 s1
      obtain ⟨hlive2, hmem2, hrip2, hregs2⟩ := c_step_cmp s1 hlive1
      have hpc2 : s2.rip = calleeBase + BitVec.ofNat 64 5 := by
        change (X86.step c2 s1).rip = _
        rw [hrip2, hpc1, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hload2 : bytesLoaded cbytes calleeBase s2.mem := by
        change bytesLoaded cbytes calleeBase (X86.step c2 s1).mem; rw [hmem2]; exact hload1
      have hf2 : fetchAt cbytes cinstr calleeBase s2 = some c5 :=
        fetchAt_of_loaded cbytes cinstr calleeBase s2 5 c5 hload2 hpc2 rfl (by decide)
      rcases hrun2 with _ | ⟨_, hf2', hrun3⟩
      · simp [closes, c0, c2, isReturn, isCall] at hcl
      · rw [hf2] at hf2'; cases hf2'
        let s3 := X86.step c5 s2
        obtain ⟨hlive3, hmem3, hrip3, hother3⟩ := c_step_setcc s2 hlive2
        have hpc3 : s3.rip = calleeBase + BitVec.ofNat 64 8 := by
          change (X86.step c5 s2).rip = _
          rw [hrip3, hpc2, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hload3 : bytesLoaded cbytes calleeBase s3.mem := by
          change bytesLoaded cbytes calleeBase (X86.step c5 s2).mem; rw [hmem3]; exact hload2
        have hf3 : fetchAt cbytes cinstr calleeBase s3 = some c8 :=
          fetchAt_of_loaded cbytes cinstr calleeBase s3 8 c8 hload3 hpc3 rfl (by decide)
        have hrsi1 : s1.regs.get .rsi = addr outAddr := by
          change (X86.step c0 s).regs.get .rsi = _
          dsimp only [c0]; rw [hother1 .rsi (by decide), hrsi]
        have hrsp1 : s1.regs.get .rsp = s.regs.get .rsp := by
          change (X86.step c0 s).regs.get .rsp = _
          dsimp only [c0]; exact hother1 .rsp (by decide)
        have hrsi3 : s3.regs.get .rsi = addr outAddr := by
          change (X86.step c5 s2).regs.get .rsi = _
          rw [hother3 .rsi (by decide), hregs2, hrsi1]
        have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp := by
          change (X86.step c5 s2).regs.get .rsp = _
          rw [hother3 .rsp (by decide), hregs2, hrsp1]
        rcases hrun3 with _ | ⟨_, hf3', hrun4⟩
        · simp [closes, c0, c2, c5, isReturn, isCall] at hcl
        · rw [hf3] at hf3'; cases hf3'
          let s4 := X86.step c8 s3
          obtain ⟨hlive4, hmem4, hrip4, hregs4⟩ := c_step_mov s3 hlive3
          have hpc4 : s4.rip = calleeBase + BitVec.ofNat 64 11 := by
            change (X86.step c8 s3).rip = _
            rw [hrip4, hpc3, BitVec.add_assoc, ← BitVec.ofNat_add]
          have hmem4_eq : s4.mem = s.mem.writeN (addr outAddr) (s3.regs.get .rax) 8 := by
            change (X86.step c8 s3).mem = _
            rw [hmem4, hmem3, hmem2, show s1.mem = s.mem from hmem1, hrsi3]
          have hload4 : bytesLoaded cbytes calleeBase s4.mem := by
            refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
            rw [hmem4_eq, writeN_read_outside _ _ 8 outAddr hfitOut _ (hdisjOut k.val k.isLt)]
            exact (hload.2 k).2
          have hf4 : fetchAt cbytes cinstr calleeBase s4 = some c11 :=
            fetchAt_of_loaded cbytes cinstr calleeBase s4 11 c11 hload4 hpc4 rfl (by decide)
          have hrsp4 : s4.regs.get .rsp = s.regs.get .rsp := by
            change (X86.step c8 s3).regs.get .rsp = _
            rw [hregs4, hrsp3]
          rcases hrun4 with _ | ⟨_, hf4', hrun5⟩
          · simp [closes, c0, c2, c5, c8, isReturn, isCall] at hcl
          · rw [hf4] at hf4'; cases hf4'
            let s5 := X86.step c11 s4
            obtain ⟨hlive5, hmem5, hrip5, _, hother5⟩ := c_step_xor s4 2 hlive4
            have hpc5 : s5.rip = calleeBase + BitVec.ofNat 64 13 := by
              have h5 : s5.rip = s4.rip + 2#64 := hrip5
              rw [h5, hpc4, BitVec.add_assoc, ← BitVec.ofNat_add]
            have hload5 : bytesLoaded cbytes calleeBase s5.mem := by
              rw [show s5.mem = s4.mem from hmem5]; exact hload4
            have hf5 : fetchAt cbytes cinstr calleeBase s5 = some c13 :=
              fetchAt_of_loaded cbytes cinstr calleeBase s5 13 c13 hload5 hpc5 rfl (by decide)
            have hrsp5 : s5.regs.get .rsp = s.regs.get .rsp := by
              change (X86.step c11 s4).regs.get .rsp = _
              dsimp only [c11]; rw [hother5 .rsp (by decide), hrsp4]
            have hcanon5 : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
              have hm5 : s5.mem = s.mem.writeN (addr outAddr) (s3.regs.get .rax) 8 := by
                rw [show s5.mem = s4.mem from hmem5, hmem4_eq]
              have hread_eq : s5.mem.readSize .q (s5.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
                rw [hm5, hrsp5]
                have hreadN_eq : ∀ n (hn : n ≤ 8) (off : Nat) (hoff : off + n ≤ 8),
                    (s.mem.writeN (addr outAddr) (s3.regs.get .rax) 8).readN
                      (s.regs.get .rsp + BitVec.ofNat 64 off) n =
                    s.mem.readN (s.regs.get .rsp + BitVec.ofNat 64 off) n := by
                  intro n
                  induction n with
                  | zero => intro _ _ _; simp [Mem.readN]
                  | succ n ih =>
                    intro hn off hoff
                    simp only [Mem.readN]
                    have h1 := writeN_read_outside s.mem (s3.regs.get .rax) 8 outAddr hfitOut _
                      (hdisjStack off (by omega))
                    have h2 := ih (by omega) (off + 1) (by omega)
                    have hadd : s.regs.get .rsp + BitVec.ofNat 64 off + 1 =
                        s.regs.get .rsp + BitVec.ofNat 64 (off + 1) := by
                      rw [BitVec.add_assoc]; congr 1
                      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
                    rw [h1, hadd, h2]
                simp only [Mem.readSize]
                have h8 := hreadN_eq 8 (Nat.le_refl _) 0 (by omega)
                rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h8
                exact h8
              rw [hread_eq]; exact hcanonRet
            rcases hrun5 with _ | ⟨_, hf5', hrun6⟩
            · simp [closes, c0, c2, c5, c8, c11, isReturn, isCall] at hcl
            · rw [hf5] at hf5'; cases hf5'
              rcases hrun6 with _ | ⟨_, _, hrun7⟩
              · have hrdi1 : s1.regs.get .rdi = s.regs.get .rdi := by
                  change (X86.step c0 s).regs.get .rdi = _; dsimp only [c0]; exact hother1 .rdi (by decide)
                have hrsp2 : s2.regs.get .rsp = s.regs.get .rsp := by
                  change (X86.step c2 s1).regs.get .rsp = _
                  rw [hregs2, hrsp1]
                have hobs_eq : observe s [c0, c2, c5, c8, c11, c13] =
                    [(s, c0), (s1, c2), (s2, c5), (s3, c8), (s4, c11), (s5, c13)] := rfl
                refine ⟨rfl, ?_, ?_, ?_, ?_⟩
                · simp only [List.map_cons, List.map_nil, hobs_eq, accessList, List.flatMap_cons,
                    List.flatMap_nil, List.append_nil]
                  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
                    c0, c2, c5, c8, c11, c13, hrdi1, hrsp5, BitVec.add_zero]
                · simp only [List.map_cons, List.map_nil, hobs_eq, accessList, List.flatMap_cons,
                    List.flatMap_nil, List.append_nil]
                  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
                    c0, c2, c5, c8, c11, c13, hrsi3, hrsi, BitVec.add_zero]
                · intro x hx
                  simp only [List.map_cons, List.map_nil, hobs_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
                · intro x hx
                  simp only [List.map_cons, List.map_nil, hobs_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
                  · rfl
                  · exact hrsp1
                  · exact hrsp2
                  · exact hrsp3
                  · exact hrsp4
                  · exact hrsp5
              · simp [closes, c0, c2, c5, c8, c11, c13, isReturn, isCall] at hcl

private theorem eval_fn (e : Contract.Env) (m : Memory) (a : Args)
    (hfix : fixEnv e) (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) (hentry : spec.entry m a) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      trace.length = 8 ∧
      HoldsU64 f.mem.read a.out (if hasCompoundingBool m a then 1 else 0) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p) ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      Returned e f ∧
      dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        [e.cpu.regs.get .rdi + 48#64].filter (fun p => !decide (stack e p) && !decide (code e p)) ∧
      dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      calls e (observe e.cpu (trace.map Prod.snd)) = [] ∧
      stackUse e (observe e.cpu (trace.map Prod.snd)) = 8 := by
  rcases hfix with ⟨hentryOff, _, calleeBase, hCalleeAuth, hCalleeDisj, hVar⟩
  have hfit_out : Fits a.out 8 := hentry.2.2.2.1
  have hrdi : e.cpu.regs.get .rdi = addr a.validator := by
    have h := hadm.argValues 0 (by simp [argsList])
    simpa [argsList, sysvArgRegs] using h
  have hrsi : e.cpu.regs.get .rsi = addr a.out := by
    have h := hadm.argValues 1 (by simp [argsList])
    simpa [argsList, sysvArgRegs] using h
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by
    rw [hadm.pc, hentryOff]
  -- Extract variant-uniform step 0 + step 1 + fetch lifting
  have hPre : ∃ (jmpI : Instr) (s1 s2 : Cpu),
      e.fetch e.cpu = some i0 ∧
      s1 = X86.step i0 e.cpu ∧
      e.fetch s1 = some jmpI ∧
      s2 = X86.step jmpI s1 ∧
      isCall jmpI = false ∧ isReturn jmpI = false ∧ accessOf jmpI s1 = [] ∧
      s1.ms = none ∧ s1.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s2.ms = none ∧ s2.mem = e.cpu.mem ∧ s2.rip = calleeBase ∧
      s2.flags.df = e.cpu.flags.df ∧
      s2.regs.get .rdi = addr (a.validator + 48) ∧
      s2.regs.get .rsi = addr a.out ∧
      s2.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g) ∧
      bytesLoaded Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0
        calleeBase s2.mem ∧
      (∀ s i, fetchAt
          Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0
          Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt
          calleeBase s = some i → e.fetch s = some i) := by
    rcases hVar with ⟨htext0, hcb0, hfetch0, hload0⟩ | ⟨htext1, hdisp32, hfetch1, hload1⟩
    ·
      have hloadPair : bytesLoaded bytes0 e.base e.cpu.mem ∧
          bytesLoaded Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0
            calleeBase e.cpu.mem := by simpa [hload0] using hadm.loaded
      have hdisjCode : ∀ p, (p - e.base).toNat < bytes0.size →
          ¬((p - calleeBase).toNat <
            Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0.size) :=
        fun p hp => hCalleeDisj p (by simpa [code, htext0] using hp)
      have hf0 : e.fetch e.cpu = some i0 := by
        rw [hfetch0]; simp only [combinedFetch]
        rw [fetchAt_of_loaded bytes0 instrAt0 e.base e.cpu 0 i0 hloadPair.1 hpc0 rfl (by decide)]
      let s1 := X86.step i0 e.cpu
      obtain ⟨hlive1, hmem1, hrip1, hdf1, hrdi1, hother1⟩ := step_i0 e.cpu hadm.live
      have hpc1 : s1.rip = e.base + BitVec.ofNat 64 4 := by
        change (X86.step i0 e.cpu).rip = _
        rw [hrip1, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hload1' : bytesLoaded bytes0 e.base s1.mem := by
        change bytesLoaded bytes0 e.base (X86.step i0 e.cpu).mem; rw [hmem1]; exact hloadPair.1
      have hf1 : e.fetch s1 = some i4_short := by
        rw [hfetch0]; simp only [combinedFetch]
        rw [fetchAt_of_loaded bytes0 instrAt0 e.base s1 4 i4_short hload1' hpc1 rfl (by decide)]
      have hrip_cb : s1.rip + 2#64 + (-22#64) = calleeBase := by
        rw [hpc1, hcb0]; bv_omega
      have hcanon_cb : canonical (s1.rip + 2#64 + (-22#64)) = true := by
        rw [hrip_cb]
        have hc := (hloadPair.2.2 ⟨0, by decide⟩).1
        simpa using hc
      let s2 := X86.step i4_short s1
      obtain ⟨hlive2, hmem2, hrip2, hdf2, hregs2⟩ := step_jmp_rel s1 (-22#64) 2 hlive1 hcanon_cb
      refine ⟨i4_short, s1, s2, hf0, rfl, hf1, rfl, rfl, rfl, rfl, hlive1, hother1 .rsp (by decide), hlive2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hmem2.trans hmem1
      · exact hrip2.trans hrip_cb
      · exact hdf2.trans hdf1
      · rw [show s2.regs.get .rdi = s1.regs.get .rdi from by dsimp only [s2, i4_short]; rw [hregs2], hrdi1, hrdi]
        apply BitVec.eq_of_toNat_eq
        have hfitV := hentry.2.1; unfold Fits at hfitV
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.validator + 48 < 2 ^ 64)]
      · rw [show s2.regs.get .rsi = s1.regs.get .rsi from by dsimp only [s2, i4_short]; rw [hregs2],
          hother1 .rsi (by decide), hrsi]
      · rw [show s2.regs.get .rsp = s1.regs.get .rsp from by dsimp only [s2, i4_short]; rw [hregs2],
          hother1 .rsp (by decide)]
      · intro g hg
        have hne : g ≠ .rdi := by
          intro heq; subst heq; simp [sysvCalleeSaved] at hg
        rw [show s2.regs.get g = s1.regs.get g from by dsimp only [s2, i4_short]; rw [hregs2], hother1 g hne]
      · dsimp only [s2, i4_short]; rw [hmem2, hmem1]; exact hloadPair.2
      · intro s i hf
        rw [hfetch0]
        exact fetchAt_callee_none_caller0 e.base calleeBase hdisjCode s i hf
    ·
      let disp := calleeBase - (e.base + 9#64)
      have hloadPair : bytesLoaded (linkedBytes1 disp) e.base e.cpu.mem ∧
          bytesLoaded Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0
            calleeBase e.cpu.mem := by simpa [hload1] using hadm.loaded
      have hdisjCode : ∀ p, (p - e.base).toNat < bytes1.size →
          ¬((p - calleeBase).toNat <
            Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0.size) :=
        fun p hp => hCalleeDisj p (by simpa [code, htext1] using hp)
      have hf0 : e.fetch e.cpu = some i0 := by
        rw [hfetch1]; simp only [combinedFetch]
        rw [fetchAt_of_loaded (linkedBytes1 disp) (instrAt1 disp) e.base e.cpu 0 i0 hloadPair.1 hpc0 rfl (by rw [linkedBytes1_size]; dsimp only [i0]; omega)]
      let s1 := X86.step i0 e.cpu
      obtain ⟨hlive1, hmem1, hrip1, hdf1, hrdi1, hother1⟩ := step_i0 e.cpu hadm.live
      have hpc1 : s1.rip = e.base + BitVec.ofNat 64 4 := by
        change (X86.step i0 e.cpu).rip = _
        rw [hrip1, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hload1' : bytesLoaded (linkedBytes1 disp) e.base s1.mem := by
        change bytesLoaded (linkedBytes1 disp) e.base (X86.step i0 e.cpu).mem; rw [hmem1]; exact hloadPair.1
      have hf1 : e.fetch s1 = some (i4_near disp) := by
        rw [hfetch1]; simp only [combinedFetch]
        rw [fetchAt_of_loaded (linkedBytes1 disp) (instrAt1 disp) e.base s1 4 (i4_near disp) hload1' hpc1 rfl (by rw [linkedBytes1_size]; dsimp only [i4_near]; omega)]
      have hrip_cb : s1.rip + 5#64 + disp = calleeBase := by
        rw [hpc1]; change e.base + BitVec.ofNat 64 4 + 5#64 + (calleeBase - (e.base + 9#64)) = calleeBase
        bv_omega
      have hcanon_cb : canonical (s1.rip + 5#64 + disp) = true := by
        rw [hrip_cb]
        have hc := (hloadPair.2.2 ⟨0, by decide⟩).1
        simpa using hc
      let s2 := X86.step (i4_near disp) s1
      obtain ⟨hlive2, hmem2, hrip2, hdf2, hregs2⟩ := step_jmp_rel s1 disp 5 hlive1 hcanon_cb
      refine ⟨i4_near disp, s1, s2, hf0, rfl, hf1, rfl, rfl, rfl, rfl, hlive1, hother1 .rsp (by decide), hlive2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hmem2.trans hmem1
      · exact hrip2.trans hrip_cb
      · exact hdf2.trans hdf1
      · rw [show s2.regs.get .rdi = s1.regs.get .rdi from by dsimp only [s2, i4_near]; rw [hregs2], hrdi1, hrdi]
        apply BitVec.eq_of_toNat_eq
        have hfitV := hentry.2.1; unfold Fits at hfitV
        simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.validator + 48 < 2 ^ 64)]
      · rw [show s2.regs.get .rsi = s1.regs.get .rsi from by dsimp only [s2, i4_near]; rw [hregs2],
          hother1 .rsi (by decide), hrsi]
      · rw [show s2.regs.get .rsp = s1.regs.get .rsp from by dsimp only [s2, i4_near]; rw [hregs2],
          hother1 .rsp (by decide)]
      · intro g hg
        have hne : g ≠ .rdi := by
          intro heq; subst heq; simp [sysvCalleeSaved] at hg
        rw [show s2.regs.get g = s1.regs.get g from by dsimp only [s2, i4_near]; rw [hregs2], hother1 g hne]
      · dsimp only [s2, i4_near]; rw [hmem2, hmem1]; exact hloadPair.2
      · intro s i hf
        rw [hfetch1]
        exact fetchAt_callee_none_caller1 e.base calleeBase disp hdisjCode s i hf
  obtain ⟨jmpI, s1, s2, hf0, hs1_eq, hf1, hs2_eq, hjmp_nc, hjmp_nr, hjmp_acc,
    hlive1, hs1_rsp, hlive2, hmem2, hrip2, hdf2, hs2_rdi, hs2_rsi, hs2_rsp, hs2_saved, hloadC, hAgree⟩ := hPre
  -- Callee invocation
  let cArgs : Lantern.Reference.IsCompoundingWithdrawalCredential.Args := ⟨a.validator + 48, a.out⟩
  have hcEnt : Lantern.Reference.IsCompoundingWithdrawalCredential.spec.entry s2.mem.read cArgs := by
    change Lantern.Reference.IsCompoundingWithdrawalCredential.entry s2.mem.read cArgs
    rcases hentry with ⟨hv8, hvFit, ho8, hoFit, hApart⟩
    unfold Fits at hvFit hoFit
    unfold Apart at hApart
    dsimp only [Lantern.Reference.IsCompoundingWithdrawalCredential.entry, Fits, Apart, cArgs]
    refine ⟨by omega, by omega, ho8, hoFit, ?_⟩
    rcases hApart with h1 | h2
    · first | (left; omega) | (right; omega)
    · first | (left; omega) | (right; omega)
  let eC : Contract.Env :=
    { base := calleeBase
      textSize := Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0.size
      fetch := fetchAt
        Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0
        Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.instrAt
        calleeBase
      loaded := bytesLoaded Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0 calleeBase
      valid := True
      calleeName := e.calleeName
      cpu := s2
      authority := e.authority
      bound := 8
      entryOffset := 0 }
  have hdisjOut : ∀ k < 14, ¬Within a.out 8 (calleeBase + BitVec.ofNat 64 k) := by
    intro k hk hwin
    have hnw := (hCalleeAuth (calleeBase + BitVec.ofNat 64 k) (by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      exact hk)).2.2
    exact hnw (hadm.writePerm _ hwin).2
  have hdisjStack : ∀ j < 8, ¬Within a.out 8 (s2.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    apply (hadm.stackApart (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) ?_).2.2 (by rwa [← hs2_rsp])
    unfold stack stackLow
    have hb8 : e.bound = 8 := by rw [hbound]; rfl
    rw [hb8]
    have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by bv_omega
    rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    exact hj
  have hcanon2 : canonical (s2.mem.readSize .q (s2.regs.get .rsp)) = true := by
    rw [hmem2, hs2_rsp]; exact hadm.returnCanonical
  have hcAdm : Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.machine.admissible
      eC s2.mem.read cArgs := by
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
    refine
      { valid := trivial
        loaded := hloadC
        live := hlive2
        pc := by simpa [eC] using hrip2
        memory := fun _ => rfl
        argCount := by simp [Lantern.Reference.IsCompoundingWithdrawalCredential.argsList]
        argFit := by
          intro x hx
          dsimp only [cArgs, Lantern.Reference.IsCompoundingWithdrawalCredential.argsList] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · have := hentry.2.1; unfold Fits at this; omega
          · have := hentry.2.2.2.1; unfold Fits at this; omega
        argValues := by
          intro i hi
          match i with
          | 0 => simpa [eC, cArgs, Lantern.Reference.IsCompoundingWithdrawalCredential.argsList, sysvArgRegs, addr] using hs2_rdi
          | 1 => simpa [eC, cArgs, Lantern.Reference.IsCompoundingWithdrawalCredential.argsList, sysvArgRegs, addr] using hs2_rsi
          | _ + 2 => change _ < 2 at hi; omega
        direction := by rw [hdf2]; exact hadm.direction
        aligned := by rw [hs2_rsp]; exact hadm.aligned
        stackFits := by rw [hs2_rsp]; simpa [eC, hbound, spec, Lantern.Contract.Spec.stackBound] using hadm.stackFits
        returnCanonical := hcanon2
        stackApart := fun p hp => by
          have hp' : stack e p := by
            unfold stack stackLow at hp ⊢
            have hb8 : e.bound = 8 := by rw [hbound]; rfl
            rw [hb8]; simpa [eC, hs2_rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · intro hc
            exact (hCalleeAuth p hc).2.2 (hadm.stackPerm p hp').2
          · change ¬Within (a.validator + 48) 32 p
            have hr := (hadm.stackApart p hp').2.1
            change ¬Within a.validator 128 p at hr
            unfold Within at hr ⊢; omega
          · exact (hadm.stackApart p hp').2.2
        dataApart := fun p hp hc => (hCalleeAuth p hc).2.2 (hadm.writePerm p hp).2
        codePerm := fun p hc => ⟨(hCalleeAuth p hc).1, (hCalleeAuth p hc).2.1⟩
        stackPerm := fun p hp => by
          have hp' : stack e p := by
            unfold stack stackLow at hp ⊢
            have hb8 : e.bound = 8 := by rw [hbound]; rfl
            rw [hb8]; simpa [eC, hs2_rsp] using hp
          exact hadm.stackPerm p hp'
        readPerm := fun p hp => by
          apply hadm.readPerm p
          change Within a.validator 128 p
          change Within (a.validator + 48) 32 p at hp
          unfold Within at hp ⊢; omega
        writePerm := fun p hp => hadm.writePerm p hp }
  obtain ⟨⟨fc, runC, trC, hrunC, hclC, rfl⟩, hForallC⟩ :=
    Lantern.X86_64.lantern_is_compounding_withdrawal_credential.equal eC s2.mem.read cArgs hcEnt hcAdm
  obtain ⟨hGC, hRetC⟩ := hForallC fc (project eC fc trC) ⟨trC, hrunC, hclC, rfl⟩
  obtain ⟨hlenC, hreadsC, hwritesC, hnocallC, hrspC⟩ :=
    callee_trace_info hloadC hlive2 hrip2 hs2_rsi hfit_out hdisjOut hdisjStack hcanon2 hrunC hclC
  -- Lift Run to caller fetch & prepend (s0, i0), (s1, jmpI)
  have hrunC_lifted : Run e.fetch s2 trC fc := run_mono hAgree hrunC
  let trace : List (Val × Instr) := (e.cpu.rip, i0) :: (s1.rip, jmpI) :: trC
  have hrun2 : Run e.fetch s2 trC fc := hrunC_lifted
  have hrun1 : Run e.fetch s1 ((s1.rip, jmpI) :: trC) fc :=
    .step hlive1 hf1 (hs2_eq ▸ hrun2)
  have hrun : Run e.fetch e.cpu trace fc :=
    .step hadm.live hf0 (hs1_eq ▸ hrun1)
  have hcl : closes 0 trace = true := by
    dsimp only [trace]
    rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
      closes_prefix_noncall_nonret hjmp_nc hjmp_nr, hclC]
  have hlen : trace.length = 8 := by
    simp [trace, hlenC]
  have hs0_s2_addr : s2.mem.read (addr (a.validator + 48)) = m (addr (a.validator + 48)) := by
    rw [hmem2, hadm.memory]
  have hcomp_eq : hasCompoundingBool m a =
      Lantern.Reference.IsCompoundingWithdrawalCredential.isCompoundingBool s2.mem.read cArgs := by
    rw [hasCompoundingBool_eq, Lantern.Reference.IsCompoundingWithdrawalCredential.isCompoundingBool_eq]
    simp [cArgs, hs0_s2_addr]
  have hOut : HoldsU64 fc.mem.read a.out (if hasCompoundingBool m a then 1 else 0) := by
    rw [hcomp_eq]; exact hGC.result.2
  have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → fc.mem.read p = m p := by
    intro p hnw hnst
    have h1 := hGC.unchanged p hnw (fun h => h) (fun hst => by
      change Contract.stack eC p at hst
      have hp' : stack e p := by
        unfold stack stackLow at hst ⊢
        have hb8 : e.bound = 8 := by rw [hbound]; rfl
        rw [hb8]; simpa [eC, hs2_rsp] using hst
      exact hnst hp')
    dsimp only [project] at h1
    rw [h1, hmem2, hadm.memory]
  have hOk : (fc.regs.get .rax).toNat = Status.OK := by
    simpa [project] using hGC.result.1
  have hret : Returned e fc := by
    rcases hRetC with ⟨hripC, hrspC', hsavedC, hdfC⟩
    refine ⟨?_, ?_, ?_, hdfC⟩
    · rw [hripC, hmem2, hs2_rsp]
    · rw [hrspC', hs2_rsp]
    · intro g hg
      exact (hsavedC g hg).trans (hs2_saved g hg)
  have hobs : observe e.cpu (trace.map Prod.snd) =
      [(e.cpu, i0), (s1, jmpI)] ++ observe s2 (trC.map Prod.snd) := by
    simp only [trace, List.map_cons, observe, hs1_eq, hs2_eq, List.cons_append, List.nil_append]
  have ha0 : accessOf i0 e.cpu = [] := rfl
  have hs2_rdi' : s2.regs.get .rdi = e.cpu.regs.get .rdi + 48#64 := by
    rw [hs2_rdi, hrdi]
    apply BitVec.eq_of_toNat_eq
    have hfitV := hentry.2.1; unfold Fits at hfitV
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.validator < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.validator + 48 < 2 ^ 64)]
  have hs2_rsi' : s2.regs.get .rsi = e.cpu.regs.get .rsi := by
    rw [hs2_rsi, hrsi]
  have haccPre : accessList [(e.cpu, i0), (s1, jmpI)] = [] := by
    simp [accessList, ha0, hjmp_acc]
  have hb8 : e.bound = 8 := by rw [hbound]; rfl
  have hretFilt := ret_accesses_filtered e s2 c13 rfl (by rw [hb8]; omega) (by rw [hb8]; omega) hs2_rsp
  have hretAcc : accessOf c13 s2 = [⟨false, s2.regs.get .rsp, 8⟩] := rfl
  have hdbPreR : dataBytes e false [(e.cpu, i0), (s1, jmpI)] = [] := by
    simp [dataBytes, haccPre]
  have hdbPreW : dataBytes e true [(e.cpu, i0), (s1, jmpI)] = [] := by
    simp [dataBytes, haccPre]
  have hreads : dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
      [e.cpu.regs.get .rdi + 48#64].filter (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hobs, dataBytes_append, hdbPreR, List.nil_append]
    unfold dataBytes
    rw [hreadsC]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    have hret_empty : (((⟨false, s2.regs.get .rsp, 8⟩ : DataAccess).addresses).filter
        fun p => !decide (stack e p) && !decide (code e p)) = [] := by
      have h1 := hretFilt.1
      rw [hretAcc] at h1
      simpa using h1
    rw [hret_empty, List.append_nil]
    simp [DataAccess.addresses, hs2_rdi']
  have hwrites : dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
      ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hobs, dataBytes_append, hdbPreW, List.nil_append]
    unfold dataBytes
    rw [hwritesC]
    simp [DataAccess.addresses, hs2_rsi']
  have hcalls : calls e (observe e.cpu (trace.map Prod.snd)) = [] := by
    rw [hobs, calls_append]
    have h1 : calls e [(e.cpu, i0), (s1, jmpI)] = [] :=
      calls_eq_nil_of_no_call e _ fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · rfl
        · exact hjmp_nc
    have h2 : calls e (observe s2 (trC.map Prod.snd)) = [] :=
      calls_eq_nil_of_no_call e _ hnocallC
    rw [h1, h2, List.nil_append]
  have hstack : stackUse e (observe e.cpu (trace.map Prod.snd)) = 8 := by
    rw [hobs]
    apply stackUse_eq_of_const
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl) | hxC
      · change (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8; bv_omega
      · change (e.cpu.regs.get .rsp + 8 - s1.regs.get .rsp).toNat = 8; rw [hs1_rsp]; bv_omega
      · rw [hrspC x hxC, hs2_rsp]; bv_omega
    · simp
  exact ⟨fc, trace, hrun, hcl, hlen, hOut, hUnch, hOk, hret, hreads, hwrites, hcalls, hstack⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hentry hadm
  rcases hadm with ⟨hfix, hadm_base, hbound⟩
  obtain ⟨f, trace, hrun, hcloses, hlen, hOut, hUnch, hOk, hret, hreads, hwrites, hcalls, hstack⟩ :=
    eval_fn e m a hfix hadm_base hbound hentry
  refine ⟨⟨f, project e f trace, trace, hrun, hcloses, rfl⟩, ?_⟩
  intro f' run' hexec'
  rcases hexec' with ⟨trace', hrun', hcloses', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun' hcloses' hrun hcloses
  refine ⟨?_, hret⟩
  refine
    { result := ⟨by simp [project, hOk], by simp only [project]; exact hOut⟩
      writes := ?_
      reads := ?_
      unchanged := fun p hnw _ hnst => by simp only [project]; exact hUnch p hnw hnst
      rollback := fun h => absurd hOk h
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by simp only [project, hcalls] at hc; cases hc
      stack := by simp only [project, hstack]; exact Nat.le_refl _
      steps := by simp only [project, hlen, stepBound]; exact Nat.le_refl _
      effects := by simp only [project]; trivial }
  · intro p hp
    simp only [project, hwrites, List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
    have hrsi : e.cpu.regs.get .rsi = addr a.out := by
      have h := hadm_base.argValues 1 (by simp [argsList])
      simpa [argsList, sysvArgRegs] using h
    rw [hrsi]
    left
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 k)
    unfold Within
    have hfit : Fits a.out 8 := hentry.2.2.2.1
    have hout64 : a.out < 2 ^ 64 := by unfold Fits at hfit; omega
    have hk64 : k < 2 ^ 64 := by omega
    have hsum64 : a.out + k < 2 ^ 64 := by unfold Fits at hfit; omega
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hout64, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hsum64]
    omega
  · intro p hp
    simp only [project, hreads, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨rfl, _⟩
    have hrdi : e.cpu.regs.get .rdi = addr a.validator := by
      have h := hadm_base.argValues 0 (by simp [argsList])
      simpa [argsList, sysvArgRegs] using h
    rw [hrdi]
    left
    show Within a.validator 128 (addr a.validator + 48#64)
    unfold Within
    have hfit : Fits a.validator 128 := hentry.2.1
    have hv64 : a.validator < 2 ^ 64 := by unfold Fits at hfit; omega
    have hv48 : a.validator + 48 < 2 ^ 64 := by unfold Fits at hfit; omega
    simp only [addr, BitVec.toNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64, Nat.mod_eq_of_lt (by omega : 48 < 2 ^ 64),
      Nat.mod_eq_of_lt hv48]
    omega

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he1 he2 hadm1 hadm2 hpub _ hex1 hex2
  change Lantern.Proofs.X86_64.Contract.Env at e₁ e₂
  rcases hadm1 with ⟨hfix1, hadm1_base, hbound1⟩
  rcases hadm2 with ⟨hfix2, hadm2_base, hbound2⟩
  obtain ⟨f1', tr1, hrun1, hcl1, hlen1, _, _, _, _, hreads1, hwrites1, hcalls1, _⟩ :=
    eval_fn e₁ m₁ a hfix1 hadm1_base hbound1 he1
  obtain ⟨f2', tr2, hrun2, hcl2, hlen2, _, _, _, _, hreads2, hwrites2, hcalls2, _⟩ :=
    eval_fn e₂ m₂ a hfix2 hadm2_base hbound2 he2
  rcases hex1 with ⟨tr1', hrun1', hcl1', rfl⟩
  rcases hex2 with ⟨tr2', hrun2', hcl2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1' hcl1' hrun1 hcl1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2' hcl2' hrun2 hcl2
  rcases hpub with ⟨hbase, htext, _, hbd, _, hrsp, _, hargs⟩
  have hrdi : e₁.cpu.regs.get .rdi = e₂.cpu.regs.get .rdi := hargs .rdi (by simp [sysvArgRegs])
  have hrsi : e₁.cpu.regs.get .rsi = e₂.cpu.regs.get .rsi := hargs .rsi (by simp [sysvArgRegs])
  have hfilt_eq : ∀ (xs : List Lantern.Reference.Address),
      xs.filter (fun p => !decide (stack e₁ p) && !decide (code e₁ p)) =
      xs.filter (fun p => !decide (stack e₂ p) && !decide (code e₂ p)) := by
    intro xs
    congr 1
    funext p
    have hs : decide (stack e₁ p) = decide (stack e₂ p) := by
      rw [decide_eq_decide]; simp [stack, stackLow, hrsp, hbd]
    have hc : decide (code e₁ p) = decide (code e₂ p) := by
      rw [decide_eq_decide]; simp [code, hbase, htext]
    rw [hs, hc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [project, hreads1, hreads2, hrdi]; exact hfilt_eq _
  · simp only [project, hwrites1, hwrites2, hrsi]; exact hfilt_eq _
  · simp [project, hcalls1, hcalls2]
  · rfl
  · simp [project, hlen1, hlen2]

section Witness

private def wBase : Val := 0x100000#64
private def wCalleeBase : Val := wBase + 6#64 - 22#64
private def wRsp  : Val := 0x300008#64
private def wArgs : Args := ⟨0x200000, 0x200100⟩

private def wMem : Mem :=
  { bytes :=
      ((List.range bytes0.size).map fun i => (wBase + BitVec.ofNat 64 i, bytes0[i]!.toBitVec)) ++
      ((List.range Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0.size).map fun i =>
        (wCalleeBase + BitVec.ofNat 64 i,
          Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0[i]!.toBitVec)) }

private def wM : Memory := wMem.read

private def wCpu : Cpu :=
  { regs := { rdi := addr wArgs.validator, rsi := addr wArgs.out, rsp := wRsp }
    rip := wBase
    mem := wMem }

private def wEnv : Contract.Env where
  base := wBase
  textSize := bytes0.size
  fetch := combinedFetch bytes0 instrAt0 wBase wCalleeBase
  loaded := fun mem => bytesLoaded bytes0 wBase mem ∧
    bytesLoaded Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0 wCalleeBase mem
  valid := True
  calleeName := fun _ => ""
  cpu := wCpu
  authority :=
    { readable := fun _ => True
      writable := fun p => Within wArgs.out 8 p ∨
        (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - wBase).toNat < bytes0.size ∨
        (p - wCalleeBase).toNat <
          Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0.size }
  bound := 8
  entryOffset := 0

private theorem wLoaded : bytesLoaded bytes0 wBase wMem ∧
    bytesLoaded Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0 wCalleeBase wMem := by
  refine ⟨⟨by decide, fun k => ⟨?_, ?_⟩⟩, ⟨by decide, fun k => ⟨?_, ?_⟩⟩⟩
  · have hDec : ∀ j : Fin bytes0.size, canonical (wBase + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin bytes0.size, wMem.read (wBase + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (bytes0[j.val]).toNat := by decide
    exact hDec k
  · have hDec : ∀ j : Fin Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0.size,
        canonical (wCalleeBase + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0.size,
        wMem.read (wCalleeBase + BitVec.ofNat 64 j.val) =
          BitVec.ofNat 8 (Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential.bytes0[j.val]).toNat := by decide
    exact hDec k

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wM, wArgs, ?_, ?_, ?_, rfl⟩
  · show entry wM wArgs
    unfold entry Fits Apart wArgs
    decide
  · refine ⟨rfl, rfl, wCalleeBase, ?_, ?_, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · intro p hp
      rw [calleeBytes_size] at hp
      refine ⟨trivial, Or.inr (by rw [calleeBytes_size]; exact hp), ?_⟩
      change ¬(Within wArgs.out 8 p ∨ (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8)
      unfold Within wArgs wCalleeBase wBase wRsp at *; dsimp only at *
      intro hbad
      rcases hbad with hw | hst <;> bv_omega
    · intro p hc
      unfold code wEnv wBase at hc
      dsimp only at hc
      rw [bytes0_size] at hc
      rw [calleeBytes_size]
      unfold wCalleeBase wBase
      bv_omega
  · refine
      { valid := trivial
        loaded := wLoaded
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        argValues := by
          intro i hi
          match i with
          | 0 => decide +revert
          | 1 => decide +revert
          | _ + 2 => change _ < 2 at hi; omega
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by decide
        stackApart := ?_
        dataApart := ?_
        codePerm := fun p hc => ⟨trivial, Or.inl hc⟩
        stackPerm := fun p hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun p hw => ⟨trivial, Or.inl hw⟩ }
    · intro p hstk
      change (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hstk
      unfold wRsp at hstk
      refine ⟨?_, ?_, ?_⟩
      · intro hcode; unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode; bv_omega
      · change ¬Within wArgs.validator 128 p
        unfold Within wArgs; dsimp only; bv_omega
      · change ¬Within wArgs.out 8 p
        unfold Within wArgs; dsimp only; bv_omega
    · intro p hw hcode
      change Within wArgs.out 8 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode; bv_omega

end Witness

end Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential

namespace Lantern.X86_64.lantern_has_compounding_withdrawal_credential

abbrev machine : Lantern.Contract.Machine Lantern.Reference.HasCompoundingWithdrawalCredential.Args :=
  Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.HasCompoundingWithdrawalCredential.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.stepBound

abbrev equal :
    Lantern.Reference.HasCompoundingWithdrawalCredential.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.equal

abbrev publicTrace :
    Lantern.Reference.HasCompoundingWithdrawalCredential.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.HasCompoundingWithdrawalCredential.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_has_compounding_withdrawal_credential.nonVacuity

end Lantern.X86_64.lantern_has_compounding_withdrawal_credential

