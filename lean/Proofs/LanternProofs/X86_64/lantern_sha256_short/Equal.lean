import LanternReference.Sha256Short
import LanternModels.X86_64.lantern_sha256_shortImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.CryptoCall
import Proofs.X86_64.TraceSafety
import Proofs.X86_64.TraceLength
import Proofs.X86_64.Digest

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal equivalence (`equal`),
public-trace non-interference (`publicTrace`), and non-vacuity (`nonVacuity`) proofs for
`lantern_sha256_short` (`phase0..gloas` × `mainnet`/`minimal`, 69 bytes), composing
with `Lantern.Proofs.X86_64.CryptoCall.sha256_call` (`crypto_sha256`).
-/
namespace Lantern.Proofs.X86_64.lantern_sha256_short

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_sha256_short
open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Reference.Sha256Short
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.CryptoCall

abbrev spec := Lantern.Reference.Sha256Short.spec

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  (a.byteCount m) + 17 + Crypto.X86_64.callSteps (a.byteCount m)

private theorem bytes0_size : bytes0.size = 69 := by decide
private theorem shaImage_size : Crypto.X86_64.image.size = 1200 := by decide +kernel

attribute [local irreducible] Crypto.X86_64.image

private theorem bytesAt_getElem (m : Lantern.Reference.Memory) (a n i : Nat) (hi : i < n) :
    (bytesAt m a n)[i]'(by rw [bytesAt_size]; exact hi) = byteAt m (a + i) := by
  change (List.map (fun i => byteAt m (a + i)) (List.range n)).toArray[i]'(by simp [hi]) = byteAt m (a + i)
  simp

private theorem bytesAt_get! (m : Lantern.Reference.Memory) (a n k : Nat) (hk : k < n) :
    (bytesAt m a n).get! k = byteAt m (a + k) := by
  have hsz : k < (bytesAt m a n).data.size := by
    change k < (bytesAt m a n).size; rw [bytesAt_size]; exact hk
  change (bytesAt m a n).data[k]! = byteAt m (a + k)
  rw [getElem!_pos (bytesAt m a n).data k hsz]
  exact bytesAt_getElem m a n k hk

private theorem addr_add_any (a b : Nat) : addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem readSize_q_writeSize_q (mem : Mem) (a v : Val) (hfit : Fits a.toNat 8) :
    (mem.writeSize .q a v).readSize .q a = v := by
  apply BitVec.eq_of_toNat_eq
  have ha : addr a.toNat = a := by
    apply BitVec.eq_of_toNat_eq
    simp [addr]
  have h1 := readSize_q_u64At (mem.writeN (addr a.toNat) v 8)
    (mem.writeN (addr a.toNat) v 8).read a.toNat (fun _ => rfl) hfit
  have h2 : u64At (mem.writeN (addr a.toNat) v 8).read a.toNat = v.toNat :=
    readLE_write8 mem a.toNat v hfit
  have h3 : (mem.writeSize .q a v).readSize .q a = (mem.writeN (addr a.toNat) v 8).readSize .q (addr a.toNat) := by
    change (mem.writeN a v 8).readSize .q a = (mem.writeN (addr a.toNat) v 8).readSize .q (addr a.toNat)
    rw [ha]
  rw [h3]
  exact h1.trans h2

private abbrev i0  : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 136#64), 7⟩
private abbrev iLength : Instr :=
  ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsi }), 3⟩
private abbrev i7  : Instr := ⟨.lea .q .rax { base := some .rsi, disp := 24#64 }, 4⟩
private abbrev i11 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rax false), 4⟩
private abbrev i15 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.imm 24#64), 9⟩
private abbrev i24 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 16#64 }) (.reg .rsi false), 5⟩
private abbrev i29 : Instr := ⟨.mov .q (.reg .r8 false) (.reg .rdx false), 3⟩
private abbrev i32 : Instr := ⟨.mov .q (.reg .rcx false) (.reg .rsi false), 3⟩
private abbrev i35 : Instr := ⟨.mov .q (.reg .rsi false) (.reg .rdi false), 3⟩
private abbrev i38 : Instr := ⟨.lea .q .rdi { base := some .rsp, disp := 24#64 }, 5⟩
private abbrev i43 : Instr := ⟨.repstrop .rep .movs .b, 2⟩
private abbrev i45 : Instr := ⟨.mov .q (.reg .rdi false) (.reg .rsp false), 3⟩
private abbrev i48 : Instr := ⟨.mov .q (.reg .rsi false) (.reg .r8 false), 3⟩
private def i51 (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev i56 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev i58 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 136#64), 7⟩
private abbrev i65 : Instr := ⟨.ret, 1⟩

def instrAt (disp : Val) : Nat → Option Instr
  | 0  => some i0
  | 7  => some iLength
  | 10 => some i7
  | 14 => some i11
  | 18 => some i15
  | 27 => some i24
  | 32 => some i29
  | 35 => some i32
  | 38 => some i35
  | 41 => some i38
  | 46 => some i43
  | 48 => some i45
  | 51 => some i48
  | 54 => some (i51 disp)
  | 59 => some i56
  | 61 => some i58
  | 68 => some i65
  | _  => none

/-- Patched caller image bytes with `rel32` displacement `disp` at `+0x37`. -/
def linkedBytes (disp : Val) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 69) fun k : Fin 69 =>
    if k.val = 55 then UInt8.ofNat disp.toNat
    else if k.val = 56 then UInt8.ofNat (disp.toNat >>> 8)
    else if k.val = 57 then UInt8.ofNat (disp.toNat >>> 16)
    else if k.val = 58 then UInt8.ofNat (disp.toNat >>> 24)
    else bytes0[k.val]!)

private theorem linkedBytes_size (disp : Val) : (linkedBytes disp).size = 69 :=
  Array.size_ofFn

private theorem bv_add_sub_cancel (a b : Val) : a + (b - a) = b := by bv_omega

private theorem instrAt_lt {disp : Val} {n : Nat} {i : Instr} (h : instrAt disp n = some i) :
    69 ≤ n → False := by
  intro hge
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
  simp [instrAt] at h

private theorem fetchAt_localOnly (disp : Val) (base : Val) (s : Cpu)
    (h : 69 ≤ (s.rip - base).toNat) :
    fetchAt (linkedBytes disp) (instrAt disp) base s = none := by
  unfold fetchAt
  dsimp only
  cases hi : instrAt disp (s.rip - base).toNat with
  | none => rfl
  | some ins => exact absurd hi (fun h' => instrAt_lt h' h)

def HasImage (e : Env) : Prop :=
  e.entryOffset = 0 ∧
  e.valid = True ∧
  e.base.toNat + e.textSize ≤ 2 ^ 64 ∧
  ∃ shaBase : Val,
    e.calleeName shaBase = "crypto_sha256" ∧
    e.base.toNat + 69 ≤ shaBase.toNat ∧
    shaBase.toNat + Crypto.X86_64.image.size ≤ e.base.toNat + e.textSize ∧
    (∀ p, (Crypto.X86_64.imageRegion shaBase).Contains p → canonical p = true) ∧
    let disp := shaBase - (e.base + 59#64)
    disp = (disp.setWidth 32).signExtend 64 ∧
    e.fetch = fetchWithSha (fetchAt (linkedBytes disp) (instrAt disp) e.base) shaBase ∧
    e.loaded = (fun mem => bytesLoaded (linkedBytes disp) e.base mem ∧
      Crypto.X86_64.ImageLoaded shaBase mem)

def ImageAt (e : Env) (shaBase : Val) : Prop :=
  e.entryOffset = 0 ∧
  e.valid = True ∧
  e.base.toNat + e.textSize ≤ 2 ^ 64 ∧
    e.calleeName shaBase = "crypto_sha256" ∧
    e.base.toNat + 69 ≤ shaBase.toNat ∧
    shaBase.toNat + Crypto.X86_64.image.size ≤ e.base.toNat + e.textSize ∧
    (∀ p, (Crypto.X86_64.imageRegion shaBase).Contains p → canonical p = true) ∧
    let disp := shaBase - (e.base + 59#64)
    disp = (disp.setWidth 32).signExtend 64 ∧
    e.fetch = fetchWithSha (fetchAt (linkedBytes disp) (instrAt disp) e.base) shaBase ∧
    e.loaded = (fun mem => bytesLoaded (linkedBytes disp) e.base mem ∧
      Crypto.X86_64.ImageLoaded shaBase mem)

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

/-! ## Address, Stack & Memory Helpers -/

private theorem addr_sub_eq (a : Val) (k : Nat) (hk : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have ha := a.isLt
  have hk64 : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  have h1 : 2 ^ 64 - k + a.toNat = 2 ^ 64 + (a.toNat - k) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem stack_low_eq (rsp : Val) (hrsp : 656 ≤ rsp.toNat + 8 ∧ rsp.toNat + 8 ≤ 2 ^ 64) :
    (rsp + 8 - 656#64).toNat = rsp.toNat + 8 - 656 := by
  have hrsp_ge : 648 ≤ rsp.toNat := by omega
  have h8 : rsp + 8 - 656#64 = rsp - 648#64 := by bv_omega
  rw [h8, addr_sub_eq rsp 648 hrsp_ge]
  omega

private theorem stack_iff (e : Env) (hb : e.bound = 656)
    (hrsp : 656 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (p : Val) :
    stack e p ↔
      (e.cpu.regs.get .rsp).toNat + 8 - 656 ≤ p.toNat ∧
      p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  unfold stack stackLow
  rw [hb]
  let lo := e.cpu.regs.get .rsp + 8 - 656#64
  have hlo : lo.toNat = (e.cpu.regs.get .rsp).toNat + 8 - 656 :=
    stack_low_eq (e.cpu.regs.get .rsp) hrsp
  have hfit : lo.toNat + 656 ≤ 2 ^ 64 := by rw [hlo]; omega
  have hle := lo.isLt
  have hp := p.isLt
  constructor
  · intro h
    by_cases hge : lo.toNat ≤ p.toNat
    · have hsub : (p - lo).toNat = p.toNat - lo.toNat := by
        rw [BitVec.toNat_sub]
        have : 2 ^ 64 - lo.toNat + p.toNat = 2 ^ 64 + (p.toNat - lo.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h
      omega
    · exfalso
      have hsub : (p - lo).toNat = 2 ^ 64 + p.toNat - lo.toNat := by
        rw [BitVec.toNat_sub]
        have : 2 ^ 64 - lo.toNat + p.toNat = 2 ^ 64 + p.toNat - lo.toNat := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h
      omega
  · intro ⟨h1, h2⟩
    have hsub : (p - lo).toNat = p.toNat - lo.toNat := by
      rw [BitVec.toNat_sub]
      have : 2 ^ 64 - lo.toNat + p.toNat = 2 ^ 64 + (p.toNat - lo.toNat) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    omega

private theorem code_iff (e : Env) (hfit : e.base.toNat + e.textSize ≤ 2 ^ 64) (p : Val) :
    Contract.code e p ↔ e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + e.textSize := by
  unfold Contract.code
  have hb := e.base.isLt
  have hp := p.isLt
  constructor
  · intro h
    by_cases hge : e.base.toNat ≤ p.toNat
    · have hsub : (p - e.base).toNat = p.toNat - e.base.toNat := by
        rw [BitVec.toNat_sub]
        have : 2 ^ 64 - e.base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e.base.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h; omega
    · exfalso
      have hsub : (p - e.base).toNat = 2 ^ 64 + p.toNat - e.base.toNat := by
        rw [BitVec.toNat_sub]
        have : 2 ^ 64 - e.base.toNat + p.toNat = 2 ^ 64 + p.toNat - e.base.toNat := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h; omega
  · intro ⟨h1, h2⟩
    have hsub : (p - e.base).toNat = p.toNat - e.base.toNat := by
      rw [BitVec.toNat_sub]
      have : 2 ^ 64 - e.base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e.base.toNat) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; omega

private theorem bytesLoaded_preserved (bytes : ByteArray) (base : Val) (mem mem' : Mem)
    (hload : bytesLoaded bytes base mem)
    (hpres : ∀ p, (p - base).toNat < bytes.size → mem'.read p = mem.read p) :
    bytesLoaded bytes base mem' := by
  refine ⟨hload.1, fun k => ?_⟩
  have h1 := hload.2 k
  have hdelta : ((base + BitVec.ofNat 64 k.val) - base).toNat = k.val := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hload.1; have := k.isLt; omega)]
  exact ⟨h1.1, (hpres _ (by rw [hdelta]; exact k.isLt)).trans h1.2⟩

private theorem imageLoaded_preserved (shaBase : Val) (mem mem' : Mem)
    (hv : shaBase.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64)
    (hload : Crypto.X86_64.ImageLoaded shaBase mem)
    (hpres : ∀ p, (Crypto.X86_64.imageRegion shaBase).Contains p → mem'.read p = mem.read p) :
    Crypto.X86_64.ImageLoaded shaBase mem' := by
  intro i hi
  have hin := Crypto.ARM64.Imported.caller_region_contains_offset (Crypto.X86_64.imageRegion shaBase) hv i hi
  exact (hpres _ hin).trans (hload i hi)

private theorem caller_fetch_of_loaded (disp base shaBase : Val) (s : Cpu) (off : Nat) (i : Instr)
    (hload : bytesLoaded (linkedBytes disp) base s.mem)
    (hrip : s.rip = base + BitVec.ofNat 64 off)
    (hinstr : instrAt disp off = some i)
    (hfit : off + i.len ≤ 69) :
    fetchWithSha (fetchAt (linkedBytes disp) (instrAt disp) base) shaBase s = some i := by
  have hf : fetchAt (linkedBytes disp) (instrAt disp) base s = some i :=
    fetchAt_of_loaded (linkedBytes disp) (instrAt disp) base s off i hload hrip hinstr
      (by rw [linkedBytes_size]; exact hfit) (by have := hload.1; rw [linkedBytes_size] at this; omega)
  simp [fetchWithSha, hf]

/-! ## Step Lemmas for Caller Instructions -/

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i0 s
    s1.ms = none ∧ s1.rip = s.rip + 7#64 ∧
    s1.regs.get .rsp = s.regs.get .rsp - 136#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.flags.df = s.flags.df ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hres : Flags.subResult .q (s.getReg .q .rsp) 136#64 = s.regs.get .rsp - 136#64 := by
    simp [Flags.subResult, getReg_q]
  have heq : X86.step i0 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) 136#64 s.flags)).setReg .q .rsp
        (s.regs.get .rsp - 136#64)).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hres]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, ?_, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.sub, Flags.fromResult]

private theorem step_length (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step iLength s
    s'.ms = none ∧ s'.rip = s.rip + 3#64 ∧
    s'.regs.get .rsi = s.mem.readSize .q (s.regs.get .rsi) ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) ∧
    s'.flags.df = s.flags.df ∧ s'.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step iLength s =
      (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, Cpu.readMem]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i7 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i7 s
    s1.ms = none ∧ s1.rip = s.rip + 4#64 ∧
    s1.regs.get .rax = s.regs.get .rsi + 24#64 ∧
    (∀ g, g ≠ .rax → s1.regs.get g = s.regs.get g) ∧
    s1.flags.df = s.flags.df ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i7 s =
      (s.setReg .q .rax (s.regs.get .rsi + 24#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i11 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i11 s
    s1.ms = none ∧ s1.rip = s.rip + 4#64 ∧
    s1.regs = s.regs ∧ s1.flags = s.flags ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rsp) (s.regs.get .rax) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i11 s =
      (s.writeMem .q (s.regs.get .rsp) (s.regs.get .rax)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, getReg_q, Ea.addr, Ea.offset]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i15 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i15 s
    s1.ms = none ∧ s1.rip = s.rip + 9#64 ∧
    s1.regs = s.regs ∧ s1.flags = s.flags ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rsp + 8#64) 24#64 := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i15 s =
      (s.writeMem .q (s.regs.get .rsp + 8#64) 24#64).setRip (s.rip + 9#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i24 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i24 s
    s1.ms = none ∧ s1.rip = s.rip + 5#64 ∧
    s1.regs = s.regs ∧ s1.flags = s.flags ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .rsi) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i24 s =
      (s.writeMem .q (s.regs.get .rsp + 16#64) (s.regs.get .rsi)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, getReg_q, Ea.addr, Ea.offset]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_mov_rr (d r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let ins : Instr := ⟨.mov .q (.reg d false) (.reg r false), len⟩
    let s1 := X86.step ins s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get d = s.regs.get r ∧
    (∀ g, g ≠ d → s1.regs.get g = s.regs.get g) ∧
    s1.flags = s.flags ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg d false) (.reg r false), len⟩ s =
      (s.setReg .q d (s.regs.get r)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, getReg_q]
  dsimp only
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i38 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i38 s
    s1.ms = none ∧ s1.rip = s.rip + 5#64 ∧
    s1.regs.get .rdi = s.regs.get .rsp + 24#64 ∧
    (∀ g, g ≠ .rdi → s1.regs.get g = s.regs.get g) ∧
    s1.flags = s.flags ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i38 s =
      (s.setReg .q .rdi (s.regs.get .rsp + 24#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_rep_zero (s : Cpu) (hlive : s.ms = none) (hcx : s.regs.get .rcx = 0#64) :
    X86.step i43 s = s.setRip (s.rip + 2#64) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hrep : (!repApplies .rep .movs) = false := rfl
  simp [X86.step, hstop, Op.lockIllegal, hrep, hcx]

private theorem step_rep_succ (s : Cpu) (hlive : s.ms = none) (hcx : s.regs.get .rcx ≠ 0#64)
    (hdf : s.flags.df = false) :
    let s1 := X86.step i43 s
    Crypto.X86_64.platformState s1 = Crypto.X86_64.platformState s ∧ s1.ms = none ∧ s1.rip = s.rip ∧
    s1.regs.get .rcx = s.regs.get .rcx - 1#64 ∧
    s1.regs.get .rsi = s.regs.get .rsi + 1#64 ∧
    s1.regs.get .rdi = s.regs.get .rdi + 1#64 ∧
    (∀ g, g ≠ .rcx → g ≠ .rsi → g ≠ .rdi → s1.regs.get g = s.regs.get g) ∧
    s1.flags.df = false ∧
    s1.mem = s.mem.write (s.regs.get .rdi) (s.mem.read (s.regs.get .rsi)) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hrep : (!repApplies .rep .movs) = false := rfl
  have hcx_beq : (s.regs.get .rcx == 0#64) = false := beq_false_of_ne hcx
  have heq : X86.step i43 s =
      ((((s.writeMem .b (s.regs.get .rdi) (s.readMem .b (s.regs.get .rsi))).setReg .q .rsi
        (s.regs.get .rsi + 1#64)).setReg .q .rdi (s.regs.get .rdi + 1#64)).setReg .q .rcx
        (s.regs.get .rcx - 1#64)).setRip s.rip := by
    simp [X86.step, hstop, Op.lockIllegal, hrep, hcx_beq, stringIter, hdf,
      RepPrefix.terminates, Size.bytes]
  rw [heq]
  refine ⟨rfl, hlive, rfl, ?_, ?_, ?_, ?_, hdf, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide), setReg_q_ne _ _ _ _ (by decide), setReg_q_same]
  · rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide), setReg_q_same]
  · intro g h1 h2 h3
    rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ h1, setReg_q_ne _ _ _ _ h3, setReg_q_ne _ _ _ _ h2]
    rfl
  · simp [Cpu.setRip, Cpu.setReg, Cpu.writeMem, Mem.writeSize, Mem.writeN, Size.bytes,
      Cpu.readMem, Mem.readSize, Mem.readN, BitVec.setWidth_eq]

private theorem step_i51 (disp : Val) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.rip + 5#64 + disp) = true) :
    let s1 := X86.step (i51 disp) s
    s1.ms = none ∧ s1.rip = s.rip + 5#64 + disp ∧
    s1.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.flags = s.flags ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i51 disp) s =
      (((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + disp)) := by
    simp [i51, X86.step, hstop, Op.lockIllegal, Cpu.push, hcan, Cpu.setRip,
      Cpu.writeMem, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i56 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i56 s
    s1.ms = none ∧ s1.rip = s.rip + 2#64 ∧
    s1.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s1.regs.get g = s.regs.get g) ∧
    s1.flags.df = s.flags.df ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hxor : s.getReg .d .rax ^^^ s.getReg .d .rax = 0#64 := by simp
  have htr : Value.trunc .d 0#64 = 0#64 := rfl
  have heq : X86.step i56 s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags)).setReg
        .d .rax 0#64).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hxor, htr]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, ?_, rfl⟩
  · rw [Cpu.setRip_regs]; simp [Cpu.setReg, Value.writeView, htr]
  · intro g hg; rw [Cpu.setRip_regs]; simp [Cpu.setReg, regs_set_ne _ _ _ hg.symm]
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.logic, Flags.fromResult]

private theorem step_i58 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i58 s
    s1.ms = none ∧ s1.rip = s.rip + 7#64 ∧
    s1.regs.get .rsp = s.regs.get .rsp + 136#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.flags.df = s.flags.df ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hres : Flags.addResult .q (s.getReg .q .rsp) 136#64 = s.regs.get .rsp + 136#64 := by
    simp [Flags.addResult, getReg_q]
  have heq : X86.step i58 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 136#64 s.flags)).setReg .q .rsp
        (s.regs.get .rsp + 136#64)).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hres]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, ?_, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.add, Flags.fromResult]

private theorem step_i65 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s1 := X86.step i65 s
    s1.ms = none ∧ s1.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s1.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.flags = s.flags ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i65 s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

/-! ## `rep movsb` Loop Lemma -/

private theorem mk_step (i : Instr) (s : Cpu) : ∃ s' : Cpu, X86.step i s = s' := ⟨_, rfl⟩

private theorem run_cons_step {fetch : Cpu → Option Instr} {s s' f : Cpu} {i : Instr}
    {tr : List (Val × Instr)} (hl : s.ms = none) (hf : fetch s = some i)
    (hs : X86.step i s = s') (hr : Run fetch s' tr f) :
    Run fetch s ((s.rip, i) :: tr) f :=
  .step hl hf (hs.symm ▸ hr)





def repAccess (src dst : Nat) : Nat → List DataAccess
  | 0 => []
  | n+1 => ⟨false,addr src,1⟩ :: ⟨true,addr dst,1⟩ :: repAccess (src+1) (dst+1) n

private theorem rep_movsb_run
    (disp base shaBase : Val) (e : Env)
    (hfetch : e.fetch = fetchWithSha (fetchAt (linkedBytes disp) (instrAt disp) base) shaBase)
    (hShaV : shaBase.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64)
    (k : Nat) (hk : k ≤ 96)
    (src dst : Nat) (hsrcF : src + k ≤ 2 ^ 64) (hdstF : dst + k ≤ 2 ^ 64)
    (hdisjSrcDst : Apart src k dst k)
    (hdstStack : ∀ j < k, stack e (addr (dst + j)))
    (hdstNotCode : ∀ j < k, ¬((addr (dst + j) - base).toNat < 69))
    (hdstNotSha : ∀ j < k, ¬(Crypto.X86_64.imageRegion shaBase).Contains (addr (dst + j)))
    (s : Cpu)
    (hlive : s.ms = none)
    (hrip : s.rip = base + 46#64)
    (hdf : s.flags.df = false)
    (hcx : s.regs.get .rcx = BitVec.ofNat 64 k)
    (hsi : s.regs.get .rsi = addr src)
    (hdi : s.regs.get .rdi = addr dst)
    (hload : bytesLoaded (linkedBytes disp) base s.mem)
    (hshaLoad : Crypto.X86_64.ImageLoaded shaBase s.mem) :
    ∃ tr f,
      Run e.fetch s tr f ∧
      Crypto.X86_64.platformState f = Crypto.X86_64.platformState s ∧
      tr.map Prod.fst = List.replicate (k+1) (base+46#64) ∧
      accessList (observe s (tr.map Prod.snd)) = repAccess src dst k ∧
      tr.length = k + 1 ∧
      (∀ p ∈ tr, isReturn p.2 = false ∧ isCall p.2 = false) ∧
      f.ms = none ∧
      f.rip = base + 48#64 ∧
      f.regs.get .rsp = s.regs.get .rsp ∧
      f.regs.get .r8 = s.regs.get .r8 ∧
      (∀ g ∈ sysvCalleeSaved, f.regs.get g = s.regs.get g) ∧
      f.flags.df = false ∧
      bytesLoaded (linkedBytes disp) base f.mem ∧
      Crypto.X86_64.ImageLoaded shaBase f.mem ∧
      (∀ p, ¬Within dst k p → f.mem.read p = s.mem.read p) ∧
      (∀ j < k, f.mem.read (addr (dst + j)) = s.mem.read (addr (src + j))) ∧
      dataBytes e false (observe s (tr.map Prod.snd)) =
        ((List.range k).map (fun j => addr (src + j))).filter
          (fun p => !decide (stack e p) && !decide (Contract.code e p)) ∧
      dataBytes e true (observe s (tr.map Prod.snd)) = [] ∧
      (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
  induction k generalizing s src dst with
  | zero =>
    have hf0 : e.fetch s = some i43 := by
      rw [hfetch]
      exact caller_fetch_of_loaded disp base shaBase s 46 i43 hload hrip rfl (by decide)
    have hs1 := step_rep_zero s hlive hcx
    refine ⟨[(s.rip, i43)], X86.step i43 s, .step hlive hf0 (.nil _), by rw [hs1];rfl, by rw [hrip];rfl, by simp [observe, accessList,accessOf,dataAccesses,hcx,repAccess], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨rfl, rfl⟩
    · simp [hs1, Cpu.setRip, hlive]
    · simp [hs1, hrip, BitVec.add_assoc]
    · simp [hs1]
    · simp [hs1]
    · intro g _; simp [hs1]
    · simp [hs1, hdf]
    · simp [hs1, hload]
    · simp [hs1, hshaLoad]
    · intro p _; simp [hs1]
    · intro j hj; omega
    · simp [observe, dataBytes, accessList, accessOf, dataAccesses, hcx]
    · simp [observe, dataBytes, accessList, accessOf, dataAccesses, hcx]
    · intro x hx; simp [observe] at hx; subst hx; rfl
  | succ k ih =>
    have hf0 : e.fetch s = some i43 := by
      rw [hfetch]
      exact caller_fetch_of_loaded disp base shaBase s 46 i43 hload hrip rfl (by decide)
    have hcx_ne : s.regs.get .rcx ≠ 0#64 := by
      rw [hcx]
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at this
      omega
    obtain ⟨s1, hs1⟩ := mk_step i43 s
    obtain ⟨plat1, hlive1, hrip1, hcx1, hsi1, hdi1, hregs1, hdf1, hmem1⟩ := by
      have h := step_rep_succ s hlive hcx_ne hdf; rwa [hs1] at h
    have hcx1' : s1.regs.get .rcx = BitVec.ofNat 64 k := by
      rw [hcx1, hcx]
      apply BitVec.eq_of_toNat_eq
      rw [addr_sub_eq _ 1 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      omega
    have hsi1' : s1.regs.get .rsi = addr (src + 1) := by
      rw [hsi1, hsi]; exact addr_add_any src 1
    have hdi1' : s1.regs.get .rdi = addr (dst + 1) := by
      rw [hdi1, hdi]; exact addr_add_any dst 1
    have hload1 : bytesLoaded (linkedBytes disp) base s1.mem := by
      apply bytesLoaded_preserved _ _ _ _ hload
      intro p hp
      rw [hmem1]
      apply Mem.read_write_ne
      intro heq
      rw [heq, hdi, linkedBytes_size] at hp
      exact hdstNotCode 0 (by omega) hp
    have hshaLoad1 : Crypto.X86_64.ImageLoaded shaBase s1.mem := by
      apply imageLoaded_preserved _ _ _ hShaV hshaLoad
      intro p hp
      rw [hmem1]
      apply Mem.read_write_ne
      intro heq
      rw [heq, hdi] at hp
      exact hdstNotSha 0 (by omega) hp
    have hdisj1 : Apart (src + 1) k (dst + 1) k := by
      rcases hdisjSrcDst with h | h
      · left; omega
      · right; omega
    obtain ⟨tr, f, hrun, hplat, pcs, acc, hlen, hnc, hfl, hfrip, hfrsp, hfr8, hfcs, hfdf, hfload, hfsha, hfpres, hfcopied, hfrd, hfwr, hfsp⟩ :=
      ih (by omega) (src + 1) (dst + 1) (by omega) (by omega) hdisj1
        (fun j hj => by rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hdstStack (j + 1) (by omega))
        (fun j hj => by rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hdstNotCode (j + 1) (by omega))
        (fun j hj => by rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hdstNotSha (j + 1) (by omega))
        s1 hlive1 (by rw [hrip1, hrip]) hdf1 hcx1' hsi1' hdi1' hload1 hshaLoad1
    refine ⟨(s.rip, i43) :: tr, f, run_cons_step hlive hf0 hs1 hrun, hplat.trans plat1,
      by rw [List.map_cons,pcs,hrip];rfl, ?_, by simp [hlen], ?_,
      hfl, hfrip, ?_, ?_, ?_, hfdf, hfload, hfsha, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons,observe,hs1]
      change accessOf i43 s ++ accessList (observe s1 (tr.map Prod.snd)) = _
      rw [acc,repAccess]
      simp [accessOf,dataAccesses,hcx_ne,hsi,hdi,Size.bytes]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨rfl, rfl⟩
      · exact hnc p hp'
    · rw [hfrsp]; exact hregs1 .rsp (by decide) (by decide) (by decide)
    · rw [hfr8]; exact hregs1 .r8 (by decide) (by decide) (by decide)
    · intro g hg
      rw [hfcs g hg]
      apply hregs1 g <;> (simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    · intro p hp
      have hp1 : ¬Within (dst + 1) k p := fun ⟨h1, h2⟩ => hp ⟨by omega, by omega⟩
      have hne : p ≠ addr dst := by
        intro heq; apply hp; rw [heq]; unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hfpres p hp1, hmem1, hdi, Mem.read_write_ne _ _ _ _ hne]
    · intro j hj
      cases j with
      | zero =>
        have hnw : ¬Within (dst + 1) k (addr (dst + 0)) := by
          intro ⟨h1, _⟩; unfold addr at h1
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; omega
        rw [hfpres _ hnw, hmem1, hdi, hsi]
        simp only [Nat.add_zero]
        exact Mem.read_write_same _ _ _
      | succ j' =>
        have hstep := hfcopied j' (by omega)
        have hne : addr (src + 1 + j') ≠ addr dst := by
          intro heq
          have hto := congrArg BitVec.toNat heq
          simp only [addr, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : src + 1 + j' < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : dst < 2 ^ 64)] at hto
          rcases hdisjSrcDst with h | h <;> omega
        rw [show dst + (j' + 1) = (dst + 1) + j' by omega,
            show src + (j' + 1) = (src + 1) + j' by omega, hstep, hmem1, hdi, Mem.read_write_ne _ _ _ _ hne]
    · have hstep_obs : observe s (i43 :: tr.map Prod.snd) = (s, i43) :: observe s1 (tr.map Prod.snd) := by
        simp [observe, hs1]
      rw [List.map_cons, hstep_obs]
      change dataBytes e false ([(s, i43)] ++ observe s1 (tr.map Prod.snd)) = _
      rw [dataBytes_append, hfrd]
      have hhead : dataBytes e false [(s, i43)] =
          [addr src].filter (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
        simp [dataBytes, accessList, accessOf, dataAccesses, hcx_ne, hsi, DataAccess.addresses, Size.bytes]
      rw [hhead, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, List.filter_cons]
      have hmap : List.map ((fun j => addr (src + j)) ∘ Nat.succ) (List.range k) =
          List.map (fun j => addr (src + 1 + j)) (List.range k) := by
        apply List.map_congr_left
        intro j _
        simp [Nat.add_assoc, Nat.add_comm j 1]
      rw [hmap]
      by_cases hpred : (!decide (stack e (addr src)) && !decide (Contract.code e (addr src))) = true
      · simp [hpred]
      · simp [hpred]
    · rw [List.map_cons]
      have hso : observe s (i43 :: tr.map Prod.snd) = [(s, i43)] ++ observe s1 (tr.map Prod.snd) := by
        simp [observe, hs1]
      rw [hso, dataBytes_append, hfwr, List.append_nil]
      have hdst0 : stack e (addr dst) := by simpa using hdstStack 0 (by omega)
      simp [dataBytes, accessList, accessOf, dataAccesses, hcx_ne, hdi, DataAccess.addresses, Size.bytes, hdst0]
    · intro x hx
      simp only [observe, List.map_cons, hs1, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · rfl
      · exact (hfsp x hx').trans (hregs1 .rsp (by decide) (by decide) (by decide))

/-! ## Bridging `Crypto.X86_64.ObservedExecution` into `Contract` -/

private def toLanternDA (a : Crypto.ARM64.Imported.DataAccess) : Lantern.Models.X86_64.DataAccess :=
  ⟨a.write, a.address, a.bytes⟩

private theorem map_toLanternDA_operandAccess (s : Cpu) (nr : Val) (write : Bool) (sz : Size)
    (o : Operand) :
    (Crypto.X86_64.operandAccess s nr write sz o).map toLanternDA =
      Lantern.Models.X86_64.operandAccess s nr write sz o := by
  cases o <;> rfl

private theorem crypto_dataAccesses_eq (i : Instr) (s : Cpu) (hleaf : Crypto.X86_64.ScalarLeaf i) :
    Lantern.Models.X86_64.dataAccesses i s =
      (Crypto.X86_64.dataAccesses i s).map (List.map toLanternDA) := by
  rcases i with ⟨op, len⟩
  obtain ⟨form, hf⟩ := hleaf
  change op = form.op at hf
  subst op
  cases form
  all_goals try cases ‹BinKind›
  all_goals try cases ‹Bool›
  all_goals simp [Crypto.X86_64.ScalarForm.op, Lantern.Models.X86_64.dataAccesses,
    Crypto.X86_64.dataAccesses, toLanternDA, List.map_append,
    map_toLanternDA_operandAccess]

private theorem observed_accessList {shaBase : Val} {s out : Cpu}
    {events : List Crypto.X86_64.Event}
    (hobs : Crypto.X86_64.ObservedExecution shaBase s events out) :
    accessList (observe s (events.map (fun ev => ev.2.1))) =
      events.flatMap (fun ev => ev.2.2.map toLanternDA) := by
  induction hobs with
  | nil => rfl
  | @cons s next out i acc tail hfet hexec hda hrest ih =>
    have hlive : s.ms = none := by
      cases h : s.ms with
      | none => rfl
      | some e => simp [Crypto.X86_64.stepLoaded, Cpu.stopped, h, guard, failure] at hexec
    have heq : X86.step i s = next := by
      simpa [Crypto.X86_64.stepLoaded, Cpu.stopped, hlive, guard, hfet] using hexec
    have hleaf : Crypto.X86_64.ScalarLeaf i := Crypto.X86_64.fetched_scalar hfet
    have hacc : accessOf i s = acc.map toLanternDA := by
      unfold accessOf
      rw [crypto_dataAccesses_eq i s hleaf, hda]
      rfl
    simp only [List.map_cons, observe]
    change accessOf i s ++ accessList (observe (X86.step i s) (tail.map (fun ev => ev.2.1))) =
      acc.map toLanternDA ++ tail.flatMap (fun ev => ev.2.2.map toLanternDA)
    rw [hacc, heq, ih]

private theorem observed_to_execution {shaBase : Val} {s out : Cpu}
    {events : List Crypto.X86_64.Event}
    (hobs : Crypto.X86_64.ObservedExecution shaBase s events out) :
    Crypto.X86_64.Execution shaBase s (events.map (fun ev => (ev.1, ev.2.1))) out := by
  induction hobs with
  | nil => exact .nil _
  | @cons s next out i _ _ hfet hexec _ _ ih =>
    exact .cons hfet hexec ih

private theorem execution_unique_of_len {shaBase : Val} {s out1 out2 : Cpu}
    {tr1 tr2 : List (Val × Instr)}
    (h1 : Crypto.X86_64.Execution shaBase s tr1 out1)
    (h2 : Crypto.X86_64.Execution shaBase s tr2 out2)
    (hlen : tr1.length = tr2.length) :
    tr1 = tr2 ∧ out1 = out2 := by
  induction h1 generalizing tr2 out2 with
  | nil =>
    cases h2 with
    | nil => exact ⟨rfl, rfl⟩
    | cons => simp at hlen
  | @cons s next out1 i t1 hfet1 hexec1 _ ih =>
    cases h2 with
    | nil => simp at hlen
    | cons hfet2 hexec2 hrest2 =>
      obtain rfl := Option.some.inj (hfet1.symm.trans hfet2)
      obtain rfl := Option.some.inj (hexec1.symm.trans hexec2)
      obtain ⟨rfl, rfl⟩ := ih hrest2 (by simpa using hlen)
      exact ⟨rfl, rfl⟩

private theorem stackTrace_eq_observe_rsp :
    ∀ (instrs : List Instr) (s : Cpu),
      Crypto.X86_64.stackTrace instrs s = (observe s instrs).map (fun x => x.1.regs.get .rsp)
  | [], _ => rfl
  | i :: rest, s => by
    exact congrArg (s.regs.get .rsp :: ·) (stackTrace_eq_observe_rsp rest (X86.step i s))

private theorem flatMap_filter_dataBytes (e : Env) (write : Bool)
    (events : List Crypto.X86_64.Event) :
    ((((events.flatMap (fun ev => ev.2.2.map toLanternDA)).filter (·.write == write)).flatMap
      DataAccess.addresses).filter fun p => !decide (stack e p) && !decide (Contract.code e p)) =
    events.flatMap (fun ev =>
      (((ev.2.2.filter (·.write == write)).flatMap (fun a => (toLanternDA a).addresses)).filter
        fun p => !decide (stack e p) && !decide (Contract.code e p))) := by
  induction events with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.flatMap_cons, List.filter_append, List.flatMap_append]
    rw [ih]
    congr 1
    clear ih
    induction ev.2.2 with
    | nil => rfl
    | cons a as iha =>
      rw [List.map_cons, List.filter_cons, List.filter_cons]
      have hweq : (toLanternDA a).write = a.write := rfl
      rw [hweq]
      cases h : (a.write == write)
      · simp only [Bool.false_eq_true, ↓reduceIte, iha]
      · simp only [↓reduceIte, List.flatMap_cons, List.filter_append, iha]

private theorem dataWithin_events_filter_nil (e : Env) (write : Bool)
    (readPred writePred : Val → Prop) (events : List Crypto.X86_64.Event)
    (hdw : Crypto.X86_64.DataWithin readPred writePred events)
    (hsub : ∀ p, (if write then writePred p else readPred p) → stack e p ∨ Contract.code e p) :
    events.flatMap (fun ev =>
      (((ev.2.2.filter (·.write == write)).flatMap (fun a => (toLanternDA a).addresses)).filter
        fun p => !decide (stack e p) && !decide (Contract.code e p))) = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro ev hev
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp
  rcases hp with ⟨a, ⟨ha, hw⟩, hp'⟩
  have hp_db : Crypto.X86_64.DataByte a p := by
    simp only [toLanternDA, DataAccess.addresses, List.mem_map, List.mem_range] at hp'
    rcases hp' with ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  have hres := hdw ev hev a ha p hp_db
  rw [hw] at hres
  have hor : stack e p ∨ Contract.code e p := hsub p (by cases write <;> simpa using hres)
  rcases hor with hs | hc
  · simp [hs]
  · simp [hc]

private theorem dataWithin_write_mem (e : Env) (readPred writePred : Val → Prop)
    (events : List Crypto.X86_64.Event)
    (hdw : Crypto.X86_64.DataWithin readPred writePred events)
    {p : Val}
    (hp : p ∈ events.flatMap (fun ev =>
      (((ev.2.2.filter (·.write == true)).flatMap (fun a => (toLanternDA a).addresses)).filter
        fun q => !decide (stack e q) && !decide (Contract.code e q)))) :
    writePred p := by
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at hp
  rcases hp with ⟨ev, hev, ⟨a, ⟨ha, hw⟩, haddr⟩, _⟩
  have hp_db : Crypto.X86_64.DataByte a p := by
    simp only [toLanternDA, DataAccess.addresses, List.mem_map, List.mem_range] at haddr
    rcases haddr with ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  have hres := hdw ev hev a ha p hp_db
  simpa [hw] using hres

/-! ## Base-independence of `writeAccesses` in `callEvents` -/

private def writeAccesses (evs : List Crypto.X86_64.Event) :
    List Crypto.ARM64.Imported.DataAccess :=
  evs.flatMap (fun ev => ev.2.2.filter (·.write == true))

private theorem writeAccesses_append (x y : List Crypto.X86_64.Event) :
    writeAccesses (x ++ y) = writeAccesses x ++ writeAccesses y := by
  simp [writeAccesses]

private theorem writeAccesses_frameEvents (sp pc1 pc2 : Val) (code : List Instr) :
    writeAccesses (Crypto.X86_64.frameEvents sp pc1 code) =
      writeAccesses (Crypto.X86_64.frameEvents sp pc2 code) := by
  induction code generalizing pc1 pc2 with
  | nil => rfl
  | cons i rest ih =>
    simp only [Crypto.X86_64.frameEvents, writeAccesses, List.flatMap_cons]
    congr 1
    exact ih (pc1 + BitVec.ofNat 64 i.len) (pc2 + BitVec.ofNat 64 i.len)

private theorem writeAccesses_frameFragment (b1 b2 sp : Val) (off count : Nat) :
    writeAccesses (Crypto.X86_64.frameFragment b1 sp off count) =
      writeAccesses (Crypto.X86_64.frameFragment b2 sp off count) :=
  writeAccesses_frameEvents sp _ _ _

private def safeFrameMove : Crypto.X86_64.FrameMove → Bool
  | .load dst _ _ | .lea dst _ _ | .relative dst _ => decide (dst ≠ .rsp)
  | .store _ _ | .constant _ _ => true

private theorem writeAccesses_moveEvents (code : Crypto.X86_64.FrameCode)
    (hok : code.all (fun p => safeFrameMove p.1) = true)
    (s1 s2 : Cpu) (hrsp : s1.regs.get .rsp = s2.regs.get .rsp) :
    writeAccesses (Crypto.X86_64.moveEvents code s1) =
      writeAccesses (Crypto.X86_64.moveEvents code s2) := by
  induction code generalizing s1 s2 with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨m, len⟩
    simp only [List.all_cons, Bool.and_eq_true] at hok
    rcases hok with ⟨hm, hrest⟩
    simp only [Crypto.X86_64.moveEvents, writeAccesses, List.flatMap_cons]
    have hhead :
        ((match m with
          | .load _ src disp => ([⟨false, s1.regs.get src + disp, 8⟩] : List Crypto.ARM64.Imported.DataAccess)
          | .store disp _ | .constant disp _ => [⟨true, s1.regs.get .rsp + BitVec.ofNat 64 disp, 8⟩]
          | .lea .. | .relative .. => []).filter (fun x : Crypto.ARM64.Imported.DataAccess => x.write == true)) =
        ((match m with
          | .load _ src disp => ([⟨false, s2.regs.get src + disp, 8⟩] : List Crypto.ARM64.Imported.DataAccess)
          | .store disp _ | .constant disp _ => [⟨true, s2.regs.get .rsp + BitVec.ofNat 64 disp, 8⟩]
          | .lea .. | .relative .. => []).filter (fun x : Crypto.ARM64.Imported.DataAccess => x.write == true)) := by
      cases m <;> simp [hrsp]
    have hrsp_next : (m.eval len s1).regs.get .rsp = (m.eval len s2).regs.get .rsp := by
      cases m with
      | load dst src disp =>
        simp only [safeFrameMove, decide_eq_true_eq] at hm
        simp [Crypto.X86_64.FrameMove.eval, regs_set_ne _ _ _ hm, hrsp]
      | lea dst src disp =>
        simp only [safeFrameMove, decide_eq_true_eq] at hm
        simp [Crypto.X86_64.FrameMove.eval, regs_set_ne _ _ _ hm, hrsp]
      | relative dst disp =>
        simp only [safeFrameMove, decide_eq_true_eq] at hm
        simp [Crypto.X86_64.FrameMove.eval, regs_set_ne _ _ _ hm, hrsp]
      | store _ _ | constant _ _ =>
        simp [Crypto.X86_64.FrameMove.eval, hrsp]
    exact congrArg₂ (· ++ ·) hhead (ih hrest _ _ hrsp_next)

private def safeWordInst : Crypto.X86_64.WordInst → Bool
  | .rr _ dst _ | .ror dst _ | .shr dst _ | .bswap dst | .loadStack dst _ =>
      !(decide (dst = .rsp ∨ dst = .rbp ∨ dst = .rdi ∨ dst = .rbx))
  | .rm _ dst _ =>
      !(decide (dst = .rsp ∨ dst = .rbp ∨ dst = .rdi ∨ dst = .rbx))
  | .store dst _ =>
      decide (dst.base = .rsp)

private theorem safeWordInst_step (i : Crypto.X86_64.WordInst) (len : Nat) (s : Cpu)
    (hl : s.ms = none) (hok : safeWordInst i = true) :
    (X86.step ⟨i.op, len⟩ s).ms = none ∧
    (X86.step ⟨i.op, len⟩ s).regs.get .rsp = s.regs.get .rsp ∧
    (X86.step ⟨i.op, len⟩ s).regs.get .rbx = s.regs.get .rbx := by
  have ⟨hproj, hms, _⟩ := Crypto.X86_64.word_step i s len hl
  refine ⟨hms, ?_, ?_⟩
  · have h : (X86.step ⟨i.op, len⟩ s).regs.get .rsp = (i.eval (Crypto.X86_64.project s)).regs.get .rsp :=
      congrArg (fun d => d.regs.get .rsp) hproj
    rw [h]
    cases i <;> simp [safeWordInst] at hok
    all_goals simp_all [Crypto.X86_64.WordInst.eval, Crypto.X86_64.DataState.put,
      Crypto.X86_64.project, Regs.get_set_ne]
  · have h : (X86.step ⟨i.op, len⟩ s).regs.get .rbx = (i.eval (Crypto.X86_64.project s)).regs.get .rbx :=
      congrArg (fun d => d.regs.get .rbx) hproj
    rw [h]
    cases i <;> simp [safeWordInst] at hok
    all_goals simp_all [Crypto.X86_64.WordInst.eval, Crypto.X86_64.DataState.put,
      Crypto.X86_64.project, Regs.get_set_ne]

private theorem writeAccesses_wordBlock (block : Crypto.X86_64.WordBlock)
    (hok : block.all (fun p => safeWordInst p.1) = true)
    (s1 s2 : Cpu) (hl1 : s1.ms = none) (hl2 : s2.ms = none)
    (hrsp : s1.regs.get .rsp = s2.regs.get .rsp)
    (hrbx : s1.regs.get .rbx = s2.regs.get .rbx) :
    writeAccesses (Crypto.X86_64.observeCode (Crypto.X86_64.instructions block) s1) =
      writeAccesses (Crypto.X86_64.observeCode (Crypto.X86_64.instructions block) s2) := by
  induction block generalizing s1 s2 with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨i, len⟩
    simp only [List.all_cons, Bool.and_eq_true] at hok
    rcases hok with ⟨hi, hrest⟩
    simp only [Crypto.X86_64.instructions, List.map_cons, Crypto.X86_64.observeCode,
      writeAccesses, List.flatMap_cons]
    have hhead :
        ((Crypto.X86_64.dataAccesses ⟨i.op, len⟩ s1).getD []).filter (·.write == true) =
        ((Crypto.X86_64.dataAccesses ⟨i.op, len⟩ s2).getD []).filter (·.write == true) := by
      cases i with
      | rr op dst src => cases op <;> simp [Crypto.X86_64.WordInst.op, Crypto.X86_64.WordOp.opcode, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
      | rm op dst src => cases op <;> simp [Crypto.X86_64.WordInst.op, Crypto.X86_64.WordOp.opcode, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
      | ror dst _ | shr dst _ | bswap dst =>
        simp [Crypto.X86_64.WordInst.op, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
      | loadStack dst disp =>
        simp [Crypto.X86_64.WordInst.op, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
      | store dst src =>
        simp only [safeWordInst, decide_eq_true_eq] at hi
        simp [Crypto.X86_64.WordInst.op, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
          Crypto.X86_64.Indexed.ea, Ea.addr, Ea.offset, Scale.toVal, hi, hrsp, hrbx]
    obtain ⟨hl1', hrsp1', hrbx1'⟩ := safeWordInst_step i len s1 hl1 hi
    obtain ⟨hl2', hrsp2', hrbx2'⟩ := safeWordInst_step i len s2 hl2 hi
    exact congrArg₂ (· ++ ·) hhead (ih hrest _ _ hl1' hl2' (by rw [hrsp1', hrsp2', hrsp]) (by rw [hrbx1', hrbx2', hrbx]))

private theorem safeWordInst_bodies :
    Crypto.X86_64.inputBody.all (fun p => safeWordInst p.1) = true ∧
    Crypto.X86_64.expansionBody.all (fun p => safeWordInst p.1) = true ∧
    Crypto.X86_64.roundBody.all (fun p => safeWordInst p.1) = true := by
  decide +kernel

private theorem writeAccesses_wordLoop_prefix (loop : Crypto.X86_64.WordLoop)
    (b1 b2 sp ptr k1 k2 : Val) (n : Nat) :
    writeAccesses (loop.prefix b1 sp ptr k1 n) =
      writeAccesses (loop.prefix b2 sp ptr k2 n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Crypto.X86_64.WordLoop.prefix, writeAccesses_append]
    have hlatch : ∀ pc, writeAccesses (Crypto.X86_64.latchEvents pc loop.limit loop.displacement) = [] := by
      intro pc; simp [writeAccesses, Crypto.X86_64.latchEvents]
    have hbody : writeAccesses (Crypto.X86_64.observeCode (Crypto.X86_64.instructions loop.body)
          (loop.withInputs b1 sp ptr k1 (loop.initialIndex + n))) =
        writeAccesses (Crypto.X86_64.observeCode (Crypto.X86_64.instructions loop.body)
          (loop.withInputs b2 sp ptr k2 (loop.initialIndex + n))) := by
      apply writeAccesses_wordBlock
      · cases loop
        · exact safeWordInst_bodies.1
        · exact safeWordInst_bodies.2.1
        · exact safeWordInst_bodies.2.2
      · rfl
      · rfl
      · simp [Crypto.X86_64.WordLoop.withInputs, Regs.get_set_same, Regs.get_set_ne]
      · simp [Crypto.X86_64.WordLoop.withInputs, Regs.get_set_same]
    have hiter : writeAccesses (loop.iteration b1 sp ptr k1 (loop.initialIndex + n)) =
        writeAccesses (loop.iteration b2 sp ptr k2 (loop.initialIndex + n)) := by
      simp only [Crypto.X86_64.WordLoop.iteration, writeAccesses_append, hlatch, List.append_nil]
      exact hbody
    exact congrArg₂ (· ++ ·) ih hiter

private theorem safeFrameMove_header :
    Crypto.X86_64.header.all (fun p => safeFrameMove p.1) = true := by decide +kernel

private theorem safeFrameMove_ivPair (i : Fin 4) :
    (Crypto.X86_64.ivPair i).all (fun p => safeFrameMove p.1) = true := by
  revert i; decide +kernel

private theorem writeAccesses_callEvents_indep_base
    (b1 b2 : Val) (s1 s2 : Cpu) (m1 m2 : Crypto.Reference.ByteList)
    (hrsp : s1.regs.get .rsp = s2.regs.get .rsp)
    (hrdi : s1.regs.get .rdi = s2.regs.get .rdi)
    (hrsi : s1.regs.get .rsi = s2.regs.get .rsi)
    (hoff : m1.offset = m2.offset)
    (hsz : m1.bytes.size = m2.bytes.size) :
    writeAccesses (Crypto.X86_64.callEvents b1 s1 m1) =
      writeAccesses (Crypto.X86_64.callEvents b2 s2 m2) := by
  have hfb : Crypto.X86_64.frameBase s1 = Crypto.X86_64.frameBase s2 := by
    simp [Crypto.X86_64.frameBase, hrsp]
  have hpad : Crypto.ARM64.Imported.paddingBlockCount m1.bytes =
      Crypto.ARM64.Imported.paddingBlockCount m2.bytes := by
    simp [Crypto.ARM64.Imported.paddingBlockCount, hsz]
  have hentry :
      writeAccesses (Crypto.X86_64.entryEvents b1 (s2.regs.get .rsp)) =
      writeAccesses (Crypto.X86_64.entryEvents b2 (s2.regs.get .rsp)) := by
    simp [Crypto.X86_64.entryEvents, Crypto.X86_64.pushEvents, writeAccesses]
  have hheader :
      writeAccesses (Crypto.X86_64.headerEvents b1 (Crypto.X86_64.frameBase s2) (s2.regs.get .rdi)) =
      writeAccesses (Crypto.X86_64.headerEvents b2 (Crypto.X86_64.frameBase s2) (s2.regs.get .rdi)) := by
    simp only [Crypto.X86_64.headerEvents, writeAccesses_append]
    exact congrArg₂ (· ++ ·)
      (writeAccesses_moveEvents _ safeFrameMove_header _ _ (by simp [Regs.get_set_same, Regs.get_set_ne]))
      (by simp [writeAccesses])
  have hiv : ∀ n,
      writeAccesses (Crypto.X86_64.ivPrefixEvents b1 (Crypto.X86_64.frameBase s2) n) =
      writeAccesses (Crypto.X86_64.ivPrefixEvents b2 (Crypto.X86_64.frameBase s2) n) := by
    intro n
    induction n with
    | zero =>
      simp only [Crypto.X86_64.ivPrefixEvents]
      exact writeAccesses_frameFragment b1 b2 _ _ _
    | succ n ih =>
      simp only [Crypto.X86_64.ivPrefixEvents, writeAccesses_append]
      refine congrArg₂ (· ++ ·) ih ?_
      split
      · next h =>
        simp only [Crypto.X86_64.ivPairEvents]
        exact writeAccesses_moveEvents _ (safeFrameMove_ivPair ⟨n, h⟩) _ _
          (by simp [Regs.get_set_same, Regs.get_set_ne])
      · rfl
  have hprepare :
      writeAccesses (Crypto.X86_64.prepareEvents b1 (Crypto.X86_64.frameBase s2)
        (s2.regs.get .rdi + BitVec.ofNat 64 m2.offset) m2.bytes.size) =
      writeAccesses (Crypto.X86_64.prepareEvents b2 (Crypto.X86_64.frameBase s2)
        (s2.regs.get .rdi + BitVec.ofNat 64 m2.offset) m2.bytes.size) := by
    simp only [Crypto.X86_64.prepareEvents, Crypto.X86_64.prepareTailEvents,
      Crypto.X86_64.tailCopyEvents, Crypto.X86_64.suffixEvents,
      Crypto.X86_64.initialHashEvents, writeAccesses_append]
    have hcopy : ∀ r,
        writeAccesses (Crypto.X86_64.copyPrefixEvents b1 (Crypto.X86_64.frameBase s2)
          (s2.regs.get .rdi + BitVec.ofNat 64 m2.offset + BitVec.ofNat 64 (m2.bytes.size / 64 * 64)) r) =
        writeAccesses (Crypto.X86_64.copyPrefixEvents b2 (Crypto.X86_64.frameBase s2)
          (s2.regs.get .rdi + BitVec.ofNat 64 m2.offset + BitVec.ofNat 64 (m2.bytes.size / 64 * 64)) r) := by
      intro r
      induction r with
      | zero => rfl
      | succ k ih =>
        simp only [Crypto.X86_64.copyPrefixEvents, writeAccesses_append]
        have h1 : writeAccesses (Crypto.X86_64.copyTestEvents b1 (Crypto.X86_64.frameBase s2)) =
            writeAccesses (Crypto.X86_64.copyTestEvents b2 (Crypto.X86_64.frameBase s2)) := by
          simp only [Crypto.X86_64.copyTestEvents]
          exact writeAccesses_frameFragment b1 b2 _ _ _
        have h2 : writeAccesses (Crypto.X86_64.copyBodyEvents b1 (Crypto.X86_64.frameBase s2)
              (s2.regs.get .rdi + BitVec.ofNat 64 m2.offset + BitVec.ofNat 64 (m2.bytes.size / 64 * 64)) k) =
            writeAccesses (Crypto.X86_64.copyBodyEvents b2 (Crypto.X86_64.frameBase s2)
              (s2.regs.get .rdi + BitVec.ofNat 64 m2.offset + BitVec.ofNat 64 (m2.bytes.size / 64 * 64)) k) := by
          simp [Crypto.X86_64.copyBodyEvents, writeAccesses]
        exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ih h1) h2
    have hchoose :
        writeAccesses (Crypto.X86_64.choosePaddingEvents b1 (Crypto.X86_64.frameBase s2) (m2.bytes.size % 64)) =
        writeAccesses (Crypto.X86_64.choosePaddingEvents b2 (Crypto.X86_64.frameBase s2) (m2.bytes.size % 64)) := by
      simp only [Crypto.X86_64.choosePaddingEvents, writeAccesses_append]
      have h0 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0xe8 3
      split
      · rw [h0]
      · have h1 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0xf3 1
        rw [h0, h1]
    have hcopyTest :
        writeAccesses (Crypto.X86_64.copyTestEvents b1 (Crypto.X86_64.frameBase s2)) =
        writeAccesses (Crypto.X86_64.copyTestEvents b2 (Crypto.X86_64.frameBase s2)) := by
      simp only [Crypto.X86_64.copyTestEvents]
      exact writeAccesses_frameFragment b1 b2 _ _ _
    have hff1 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0x25 17
    have hff2 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0xa7 9
    have hff3 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0xf8 4
    have hff4 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 329 2
    rw [hff1, hff2, hcopy, hcopyTest, hchoose, hff3, hiv 4, hff4]
    simp only [writeAccesses, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hphase : ∀ n ptr,
      writeAccesses (Crypto.X86_64.phaseEvents b1 (Crypto.X86_64.frameBase s2) (b1 + 0x390) n ptr) =
      writeAccesses (Crypto.X86_64.phaseEvents b2 (Crypto.X86_64.frameBase s2) (b2 + 0x390) n ptr) := by
    intro n
    induction n with
    | zero =>
      intro ptr
      simp only [Crypto.X86_64.phaseEvents, Crypto.X86_64.blockGuardEvents]
      exact writeAccesses_frameFragment b1 b2 _ _ _
    | succ n ih =>
      intro ptr
      simp only [Crypto.X86_64.phaseEvents, writeAccesses_append]
      have hcycle :
          writeAccesses (Crypto.X86_64.cycleEvents b1 (Crypto.X86_64.frameBase s2) ptr (b1 + 0x390)) =
          writeAccesses (Crypto.X86_64.cycleEvents b2 (Crypto.X86_64.frameBase s2) ptr (b2 + 0x390)) := by
        simp only [Crypto.X86_64.cycleEvents, Crypto.X86_64.blockGuardEvents,
          Crypto.X86_64.blockEvents, writeAccesses_append]
        have hg := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0x15c 2
        have h1 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0x16b 1
        have hi := writeAccesses_wordLoop_prefix .input b1 b2 (Crypto.X86_64.frameBase s2) ptr (b1 + 0x390) (b2 + 0x390) 16
        have he := writeAccesses_wordLoop_prefix .expansion b1 b2 (Crypto.X86_64.frameBase s2) ptr (b1 + 0x390) (b2 + 0x390) 48
        have h2 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0x1c2 9
        have hr := writeAccesses_wordLoop_prefix .round b1 b2 (Crypto.X86_64.frameBase s2) ptr (b1 + 0x390) (b2 + 0x390) 64
        have h3 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0x282 8
        have h4 := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0x2c2 3
        rw [hg, h1, hi, he, h2, hr, h3, h4]
      exact congrArg₂ (· ++ ·) hcycle (ih (ptr + 64))
  have hphases :
      writeAccesses (Crypto.X86_64.hashPhasesEvents b1 (Crypto.X86_64.frameBase s2)
        (s2.regs.get .rdi + BitVec.ofNat 64 m2.offset)
        (m2.bytes.size / 64) (Crypto.ARM64.Imported.paddingBlockCount m2.bytes)) =
      writeAccesses (Crypto.X86_64.hashPhasesEvents b2 (Crypto.X86_64.frameBase s2)
        (s2.regs.get .rdi + BitVec.ofNat 64 m2.offset)
        (m2.bytes.size / 64) (Crypto.ARM64.Imported.paddingBlockCount m2.bytes)) := by
    simp only [Crypto.X86_64.hashPhasesEvents, Crypto.X86_64.phaseTestEvents, writeAccesses_append]
    have hpt := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0x2d3 2
    have hsw := writeAccesses_frameFragment b1 b2 (Crypto.X86_64.frameBase s2) 0x2de 5
    rw [hphase, hpt, hsw, hphase]
  have hdigest :
      writeAccesses (Crypto.X86_64.digestEvents b1 (Crypto.X86_64.frameBase s2) (s2.regs.get .rsi)) =
      writeAccesses (Crypto.X86_64.digestEvents b2 (Crypto.X86_64.frameBase s2) (s2.regs.get .rsi)) := by
    simp only [Crypto.X86_64.digestEvents, writeAccesses_append]
    have hpref : ∀ k,
        writeAccesses (Crypto.X86_64.digestPrefixEvents b1 (Crypto.X86_64.frameBase s2) (s2.regs.get .rsi) k) =
        writeAccesses (Crypto.X86_64.digestPrefixEvents b2 (Crypto.X86_64.frameBase s2) (s2.regs.get .rsi) k) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [Crypto.X86_64.digestPrefixEvents, writeAccesses_append]
        refine congrArg₂ (· ++ ·) ih ?_
        split
        · simp only [Crypto.X86_64.digestWordEvents, writeAccesses_append]
          rw [writeAccesses_frameFragment b1 b2]
          rfl
        · rfl
    exact congrArg₂ (· ++ ·) (writeAccesses_frameFragment b1 b2 _ _ _) (hpref 8)
  have hret :
      writeAccesses (Crypto.X86_64.returnEvents b1 (Crypto.X86_64.frameBase s2)) =
      writeAccesses (Crypto.X86_64.returnEvents b2 (Crypto.X86_64.frameBase s2)) := by
    simp [Crypto.X86_64.returnEvents, writeAccesses]
  simp only [Crypto.X86_64.callEvents, Crypto.X86_64.bodyEvents,
    Crypto.X86_64.preparedCallEvents, Crypto.X86_64.digestReturnEvents,
    writeAccesses_append, hrsp, hrdi, hrsi, hoff, hsz, hfb, hpad]
  rw [hentry, hheader, hprepare, hphases, hdigest, hret]

private theorem callEvents_eq_of_public (b : Val) (s1 s2 : Cpu) (m1 m2 : Crypto.Reference.ByteList)
    (hrsp : s1.regs.get .rsp = s2.regs.get .rsp)
    (hrdi : s1.regs.get .rdi = s2.regs.get .rdi)
    (hrsi : s1.regs.get .rsi = s2.regs.get .rsi)
    (hoff : m1.offset = m2.offset)
    (hsz : m1.bytes.size = m2.bytes.size) :
    Crypto.X86_64.callEvents b s1 m1 = Crypto.X86_64.callEvents b s2 m2 := by
  have hpad : Crypto.ARM64.Imported.paddingBlockCount m1.bytes =
      Crypto.ARM64.Imported.paddingBlockCount m2.bytes := by
    simp [Crypto.ARM64.Imported.paddingBlockCount, hsz]
  simp only [Crypto.X86_64.callEvents, Crypto.X86_64.frameBase, Crypto.X86_64.bodyEvents,
    Crypto.X86_64.preparedCallEvents, hrsp, hrdi, hrsi, hoff, hsz, hpad]

attribute [local irreducible] Crypto.X86_64.callEvents

private theorem dataBytes_true_eq_writeAccesses (e : Env) (events : List Crypto.X86_64.Event) :
    events.flatMap (fun ev =>
      (((ev.2.2.filter (·.write == true)).flatMap (fun a => (toLanternDA a).addresses)).filter
        fun p => !decide (stack e p) && !decide (Contract.code e p))) =
    ((writeAccesses events).flatMap (fun a => (toLanternDA a).addresses)).filter
      fun p => !decide (stack e p) && !decide (Contract.code e p) := by
  induction events with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.flatMap_cons, writeAccesses, List.flatMap_append, List.filter_append]
    rw [ih]
    rfl

/-! ## Full Caller Execution Theorem -/





private theorem closes_append_no_ret_call (l r : List (Val × Instr))
    (hl : ∀ p ∈ l, isReturn p.2 = false ∧ isCall p.2 = false) (hr : closes 0 r = true) :
    closes 0 (l ++ r) = true := by
  induction l with
  | nil => exact hr
  | cons hd tl ih =>
    have hhd := hl hd (by simp)
    simp [closes, hhd.1, hhd.2]
    exact ih (fun p hp => hl p (by simp [hp]))

private theorem stack_of_sub_range (e : Env) (hbd : e.bound = 656)
    (hf : 656 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (p : Val) (hlo : (e.cpu.regs.get .rsp).toNat - 648 ≤ p.toNat)
    (hhi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : stack e p := by
  rw [stack_iff e hbd hf]; omega

set_option maxHeartbeats 2000000 in
private theorem runPlatform {fetch : Cpu → Option Instr} {s f : Cpu} {tr : List (Val × Instr)}
    (run : Run fetch s tr f)
    (allowed : ∀ p ∈ tr, ∀ u : Cpu, u.ms = none →
      Crypto.X86_64.platformState (X86.step p.2 u) = Crypto.X86_64.platformState u) :
    Crypto.X86_64.platformState f = Crypto.X86_64.platformState s := by
  induction run with
  | nil => rfl
  | step live _ _ ih =>
    exact (ih (fun p hp => allowed p (List.mem_cons_of_mem _ hp))).trans
      (allowed _ (List.mem_cons_self ..) _ live)

private theorem directCallPlatform (s : Cpu) (d : Val) (live : s.ms = none) :
    Crypto.X86_64.platformState (X86.step (i51 d) s) = Crypto.X86_64.platformState s := by
  have active : s.stopped = false := by simp [Cpu.stopped, live]
  by_cases h : canonical (s.rip + 5#64 + d) = true
  · simp [i51, X86.step, active, Op.lockIllegal, Cpu.push, h, Cpu.setRip, Crypto.X86_64.platformState]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · simp [i51, X86.step, active, Op.lockIllegal, h, Cpu.halt, live, Crypto.X86_64.platformState]

private def publicEvents (base rsp : Val) (a : Args) (n : Nat) :=
  Crypto.X86_64.callEvents base
    { (default : Cpu) with
      regs := ((Regs.set default .rdi (rsp - 136#64)).set .rsi (addr a.digest)).set .rsp (rsp - 144#64) }
    ⟨24+n,24,ByteArray.mk (Array.replicate n 0)⟩

def shortPCs (base crypto rsp : Val) (a : Args) (n : Nat) :=
  [base,base+7,base+10,base+14,base+18,base+27,base+32,base+35,base+38,base+41] ++
  List.replicate (n+1) (base+46) ++ [base+48,base+51,base+54] ++
  (publicEvents crypto rsp a n).map Prod.fst ++ [base+59,base+61,base+68]

def shortAccess (crypto rsp : Val) (a : Args) (n : Nat) : List DataAccess :=
  let d := rsp - 136#64
  [⟨false,addr a.length,8⟩,⟨true,d,8⟩,⟨true,d+8,8⟩,⟨true,d+16,8⟩] ++
  repAccess a.bytes (d.toNat+24) n ++ [⟨true,d-8,8⟩] ++
  (publicEvents crypto rsp a n).flatMap (fun ev => ev.2.2.map toLanternDA) ++ [⟨false,rsp,8⟩]

set_option maxHeartbeats 4000000 in
theorem runPreserved (shaBase : Val) (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : ImageAt e shaBase)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 656) :
    ∃ tr f,
      Run e.fetch e.cpu tr f ∧
      closes 0 tr = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) ∧
      Returned e f ∧
      f.ms = none ∧ Crypto.X86_64.platformState f = Crypto.X86_64.platformState e.cpu ∧
      tr.map Prod.fst = shortPCs e.base shaBase (e.cpu.regs.get .rsp) a (a.byteCount m) ∧
      accessList (observe e.cpu (tr.map Prod.snd)) =
        shortAccess shaBase (e.cpu.regs.get .rsp) a (a.byteCount m) ∧
      (project e f tr).reads =
        (((List.range 8).map (fun j => addr (a.length + j))) ++
          ((List.range (a.byteCount m)).map (fun j => addr (a.bytes + j)))).filter
          (fun p => !decide (stack e p) && !decide (Contract.code e p)) ∧
      (project e f tr).writes =
        ((writeAccesses (Crypto.X86_64.callEvents 0#64
          { (default : Cpu) with
            regs := ((Regs.set default .rdi (e.cpu.regs.get .rsp - 136#64)).set .rsi (addr a.digest)).set .rsp (e.cpu.regs.get .rsp - 144#64) }
          ⟨24 + (a.byteCount m), 24, bytesAt m a.bytes (a.byteCount m)⟩)).flatMap (fun a => (toLanternDA a).addresses)).filter
          (fun p => !decide (stack e p) && !decide (Contract.code e p)) ∧
      (project e f tr).calls = ["crypto_sha256"] ∧
      (project e f tr).effects = [] ∧
      (project e f tr).steps = (a.byteCount m) + 17 + Crypto.X86_64.callSteps (a.byteCount m) := by
  rcases hfix with ⟨hentOff, _, hTextFit, hCalleeName, hBaseSha, hShaText, hShaCan, hDispEq, hFetchEq, hLoadEq⟩
  have hBytesFit : a.bytes < 2 ^ 64 := hent.1
  have hnLe96 : (a.byteCount m) ≤ 96 := hent.2.1
  have hBytesFits : Fits a.bytes (a.byteCount m) := hent.2.2.1
  have hBytesFitSum : a.bytes + (a.byteCount m) ≤ 2 ^ 64 := hBytesFits
  have hDigFits : Fits a.digest 32 := hent.2.2.2.2.1
  have hDigFitSum : a.digest + 32 ≤ 2 ^ 64 := hDigFits
  have hApartBytesDig : Apart a.bytes (a.byteCount m) a.digest 32 := hent.2.2.2.2.2.1
  have hLengthFits : Fits a.length 8 := hent.2.2.2.2.2.2.2.1
  have hLoadBoth := hadm.loaded
  rw [hLoadEq] at hLoadBoth
  rcases hLoadBoth with ⟨hLoadCaller, hLoadSha⟩
  have hBaseFit66 : e.base.toNat + 69 ≤ 2 ^ 64 := by omega
  have hShaFit : shaBase.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64 := by omega
  have hStackFits : 656 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound] using hadm.stackFits
  have hrspGe648 : 648 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  have hrsp0 : (e.cpu.regs.get .rsp).toNat % 16 = 8 := hadm.aligned
  have harg0 : e.cpu.regs.get .rdi = addr a.bytes := hadm.argValues 0 (by simp [argsList])
  have harg1 : e.cpu.regs.get .rsi = addr a.length := hadm.argValues 1 (by simp [argsList])
  have harg2 : e.cpu.regs.get .rdx = addr a.digest := hadm.argValues 2 (by simp [argsList])
  have hrip0 : e.cpu.rip = e.base := by simpa [hentOff] using hadm.pc
  let disp := shaBase - (e.base + 59#64)
  let s0 := e.cpu
  have hlive0 : s0.ms = none := hadm.live
  have hdf0 : s0.flags.df = false := hadm.direction
  have hs0_rsp : s0.regs.get .rsp = e.cpu.regs.get .rsp := rfl
  let rspFrame := e.cpu.regs.get .rsp - 136#64
  have hrspFrame_nat : rspFrame.toNat = (e.cpu.regs.get .rsp).toNat - 136 :=
    addr_sub_eq (e.cpu.regs.get .rsp) 136 (by omega)
  have haddr_rspFrame : addr rspFrame.toNat = rspFrame := by
    apply BitVec.eq_of_toNat_eq
    simp [addr]
  have hframeStack : ∀ j < 144, stack e (addr (rspFrame.toNat + j)) := by
    intro j hj
    rw [stack_iff e hbound hStackFits]
    have hlt : rspFrame.toNat + j < 2 ^ 64 := by rw [hrspFrame_nat]; omega
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  have hframeNotCode : ∀ j < 144, ¬((addr (rspFrame.toNat + j) - e.base).toNat < 69) := by
    intro j hj hcode
    have hs := hframeStack j hj
    have hc : Contract.code e (addr (rspFrame.toNat + j)) := by
      unfold Contract.code; omega
    exact (hadm.stackApart _ hs).1 hc
  have hframeNotSha : ∀ j < 144, ¬(Crypto.X86_64.imageRegion shaBase).Contains (addr (rspFrame.toNat + j)) := by
    intro j hj hsha
    have hs := hframeStack j hj
    have hsub : e.base.toNat ≤ (addr (rspFrame.toNat + j)).toNat ∧
        (addr (rspFrame.toNat + j)).toNat < e.base.toNat + e.textSize := by
      have hlt1 : shaBase.toNat ≤ (addr (rspFrame.toNat + j)).toNat := hsha.1
      have hlt2 : (addr (rspFrame.toNat + j)).toNat < shaBase.toNat + Crypto.X86_64.image.size := hsha.2
      omega
    have hc : Contract.code e (addr (rspFrame.toNat + j)) := (code_iff e hTextFit _).2 hsub
    exact (hadm.stackApart _ hs).1 hc
  have hframePres_mem : ∀ mem mem' (off len : Nat) (_hoff : off + len ≤ 144)
      (hpres : ∀ p, ¬Within (rspFrame.toNat + off) len p → mem'.read p = mem.read p),
      (bytesLoaded (linkedBytes disp) e.base mem → bytesLoaded (linkedBytes disp) e.base mem') ∧
      (Crypto.X86_64.ImageLoaded shaBase mem → Crypto.X86_64.ImageLoaded shaBase mem') := by
    intro mem mem' off len _ hpres
    constructor
    · intro hload
      apply bytesLoaded_preserved _ _ _ _ hload
      intro p hp
      apply hpres
      rintro ⟨h1, h2⟩
      have hlt : rspFrame.toNat + (p.toNat - rspFrame.toNat) < 2 ^ 64 := by rw [hrspFrame_nat]; omega
      have hsub : ∃ j < 144, p = addr (rspFrame.toNat + j) := by
        refine ⟨p.toNat - rspFrame.toNat, by omega, ?_⟩
        apply BitVec.eq_of_toNat_eq
        simp [addr, BitVec.toNat_ofNat]
        omega
      rcases hsub with ⟨j, hj, rfl⟩
      exact hframeNotCode j hj (by simpa [linkedBytes_size] using hp)
    · intro hsha
      apply imageLoaded_preserved _ _ _ hShaFit hsha
      intro p hp
      apply hpres
      rintro ⟨h1, h2⟩
      have hlt : rspFrame.toNat + (p.toNat - rspFrame.toNat) < 2 ^ 64 := by rw [hrspFrame_nat]; omega
      have hsub : ∃ j < 144, p = addr (rspFrame.toNat + j) := by
        refine ⟨p.toNat - rspFrame.toNat, by omega, ?_⟩
        apply BitVec.eq_of_toNat_eq
        simp [addr, BitVec.toNat_ofNat]
        omega
      rcases hsub with ⟨j, hj, rfl⟩
      exact hframeNotSha j hj hp
  -- Step i0: sub $136, %rsp
  have hf0 : e.fetch s0 = some i0 := by
    rw [hFetchEq]; exact caller_fetch_of_loaded disp e.base shaBase s0 0 i0 hLoadCaller (by simpa using hrip0) rfl (by decide)
  obtain ⟨s1, hs1⟩ := mk_step i0 s0
  obtain ⟨hl1, hrip1, hrsp1, hrg1, hdf1, hmem1⟩ := by have h := step_i0 s0 hlive0; rwa [hs1] at h
  have hrip1' : s1.rip = e.base + 7#64 := by rw [hrip1, hrip0]
  have hfLength : e.fetch s1 = some iLength := by
    rw [hFetchEq]
    exact caller_fetch_of_loaded disp e.base shaBase s1 7 iLength
      (hmem1 ▸ hLoadCaller) hrip1' rfl (by decide)
  obtain ⟨sLength, hsLength⟩ := mk_step iLength s1
  obtain ⟨hlLength, hripLength, hrsiLength, hrgLength, hdfLength, hmemLength⟩ := by
    have h := step_length s1 hl1
    rwa [hsLength] at h
  have hripLength' : sLength.rip = e.base + 10#64 := by
    rw [hripLength, hrip1', BitVec.add_assoc]
    rfl
  have hlengthArg : s1.regs.get .rsi = addr a.length := by
    rw [hrg1 .rsi (by decide), harg1]
  have hlengthValue : sLength.regs.get .rsi = addr (a.byteCount m) := by
    rw [hrsiLength, hlengthArg, hmem1]
    exact readSize_q_eq_ofNat_u64At s0.mem m a.length hadm.memory hLengthFits
  -- Step i7: lea 24(%rsi), %rax
  have hf1 : e.fetch sLength = some i7 := by
    rw [hFetchEq]; exact caller_fetch_of_loaded disp e.base shaBase sLength 10 i7 (hmemLength ▸ hmem1 ▸ hLoadCaller) hripLength' rfl (by decide)
  obtain ⟨s2, hs2⟩ := mk_step i7 sLength
  obtain ⟨hl2, hrip2, hrax2, hrg2, hdf2, hmem2⟩ := by have h := step_i7 sLength hlLength; rwa [hs2] at h
  have hrip2' : s2.rip = e.base + 14#64 := by rw [hrip2, hripLength', BitVec.add_assoc]; rfl
  -- Step i11: mov %rax, (%rsp)
  have hf2 : e.fetch s2 = some i11 := by
    rw [hFetchEq]; exact caller_fetch_of_loaded disp e.base shaBase s2 14 i11 (hmem2 ▸ hmemLength ▸ hmem1 ▸ hLoadCaller) hrip2' rfl (by decide)
  obtain ⟨s3, hs3⟩ := mk_step i11 s2
  obtain ⟨hl3, hrip3, hrg3, hfl3, hmem3⟩ := by have h := step_i11 s2 hl2; rwa [hs3] at h
  have hrip3' : s3.rip = e.base + 18#64 := by rw [hrip3, hrip2', BitVec.add_assoc]; rfl
  have hrsp2 : s2.regs.get .rsp = rspFrame := by rw [hrg2 .rsp (by decide), hrgLength .rsp (by decide), hrsp1, hs0_rsp]
  have hpres3 : ∀ p, ¬Within (rspFrame.toNat + 0) 8 p → s3.mem.read p = s2.mem.read p := by
    intro p hp; rw [hmem3, hrsp2, ← haddr_rspFrame]
    exact writeSize_q_unchanged s2.mem rspFrame.toNat _ (by unfold Fits; rw [hrspFrame_nat]; omega) p (by simpa using hp)
  obtain ⟨hload3, hsha3⟩ := hframePres_mem s2.mem s3.mem 0 8 (by omega) hpres3
  have hload3' := hload3 (hmem2 ▸ hmemLength ▸ hmem1 ▸ hLoadCaller)
  have hsha3' := hsha3 (hmem2 ▸ hmemLength ▸ hmem1 ▸ hLoadSha)
  -- Step i15: movq $24, 8(%rsp)
  have hf3 : e.fetch s3 = some i15 := by
    rw [hFetchEq]; exact caller_fetch_of_loaded disp e.base shaBase s3 18 i15 hload3' hrip3' rfl (by decide)
  obtain ⟨s4, hs4⟩ := mk_step i15 s3
  obtain ⟨hl4, hrip4, hrg4, hfl4, hmem4⟩ := by have h := step_i15 s3 hl3; rwa [hs4] at h
  have hrip4' : s4.rip = e.base + 27#64 := by rw [hrip4, hrip3', BitVec.add_assoc]; rfl
  have hrsp3 : s3.regs.get .rsp = rspFrame := by rw [hrg3, hrsp2]
  have hrsp3_8 : s3.regs.get .rsp + 8#64 = addr (rspFrame.toNat + 8) := by
    rw [hrsp3, ← haddr_rspFrame, addr_add_nat _ 8 (by rw [hrspFrame_nat]; omega)]
    rw [haddr_rspFrame]
  have hpres4 : ∀ p, ¬Within (rspFrame.toNat + 8) 8 p → s4.mem.read p = s3.mem.read p := by
    intro p hp; rw [hmem4, hrsp3_8]
    exact writeSize_q_unchanged s3.mem (rspFrame.toNat + 8) _ (by unfold Fits; rw [hrspFrame_nat]; omega) p hp
  obtain ⟨hload4, hsha4⟩ := hframePres_mem s3.mem s4.mem 8 8 (by omega) hpres4
  have hload4' := hload4 hload3'
  have hsha4' := hsha4 hsha3'
  -- Step i24: mov %rsi, 16(%rsp)
  have hf4 : e.fetch s4 = some i24 := by
    rw [hFetchEq]; exact caller_fetch_of_loaded disp e.base shaBase s4 27 i24 hload4' hrip4' rfl (by decide)
  obtain ⟨s5, hs5⟩ := mk_step i24 s4
  obtain ⟨hl5, hrip5, hrg5, hfl5, hmem5⟩ := by have h := step_i24 s4 hl4; rwa [hs5] at h
  have hrip5' : s5.rip = e.base + 32#64 := by rw [hrip5, hrip4', BitVec.add_assoc]; rfl
  have hrsp4 : s4.regs.get .rsp = rspFrame := by rw [hrg4, hrsp3]
  have hrsp4_16 : s4.regs.get .rsp + 16#64 = addr (rspFrame.toNat + 16) := by
    rw [hrsp4, ← haddr_rspFrame, addr_add_nat _ 16 (by rw [hrspFrame_nat]; omega)]
    rw [haddr_rspFrame]
  have hpres5 : ∀ p, ¬Within (rspFrame.toNat + 16) 8 p → s5.mem.read p = s4.mem.read p := by
    intro p hp; rw [hmem5, hrsp4_16]
    exact writeSize_q_unchanged s4.mem (rspFrame.toNat + 16) _ (by unfold Fits; rw [hrspFrame_nat]; omega) p hp
  obtain ⟨hload5, hsha5⟩ := hframePres_mem s4.mem s5.mem 16 8 (by omega) hpres5
  have hload5' := hload5 hload4'
  have hsha5' := hsha5 hsha4'
  -- Step i29: mov %rdx, %r8
  have hf5 : e.fetch s5 = some i29 := by
    rw [hFetchEq]; exact caller_fetch_of_loaded disp e.base shaBase s5 32 i29 hload5' hrip5' rfl (by decide)
  obtain ⟨s6, hs6⟩ := mk_step i29 s5
  obtain ⟨hl6, hrip6, hr8_6, hrg6, hfl6, hmem6⟩ := by have h := step_mov_rr .r8 .rdx 3 s5 hl5; simpa only [hs6] using h
  have hrip6' : s6.rip = e.base + 35#64 := by rw [hrip6, hrip5', BitVec.add_assoc]; rfl
  -- Step i32: mov %rsi, %rcx
  have hf6 : e.fetch s6 = some i32 := by
    rw [hFetchEq]; exact caller_fetch_of_loaded disp e.base shaBase s6 35 i32 (hmem6 ▸ hload5') hrip6' rfl (by decide)
  obtain ⟨s7, hs7⟩ := mk_step i32 s6
  obtain ⟨hl7, hrip7, hrcx7, hrg7, hfl7, hmem7⟩ := by have h := step_mov_rr .rcx .rsi 3 s6 hl6; simpa only [hs7] using h
  have hrip7' : s7.rip = e.base + 38#64 := by rw [hrip7, hrip6', BitVec.add_assoc]; rfl
  -- Step i35: mov %rdi, %rsi
  have hf7 : e.fetch s7 = some i35 := by
    rw [hFetchEq]; exact caller_fetch_of_loaded disp e.base shaBase s7 38 i35 (hmem7 ▸ hmem6 ▸ hload5') hrip7' rfl (by decide)
  obtain ⟨s8, hs8⟩ := mk_step i35 s7
  obtain ⟨hl8, hrip8, hrsi8, hrg8, hfl8, hmem8⟩ := by have h := step_mov_rr .rsi .rdi 3 s7 hl7; simpa only [hs8] using h
  have hrip8' : s8.rip = e.base + 41#64 := by rw [hrip8, hrip7', BitVec.add_assoc]; rfl
  -- Step i38: lea 24(%rsp), %rdi
  have hf8 : e.fetch s8 = some i38 := by
    rw [hFetchEq]; exact caller_fetch_of_loaded disp e.base shaBase s8 41 i38 (hmem8 ▸ hmem7 ▸ hmem6 ▸ hload5') hrip8' rfl (by decide)
  obtain ⟨s9, hs9⟩ := mk_step i38 s8
  obtain ⟨hl9, hrip9, hrdi9, hrg9, hfl9, hmem9⟩ := by have h := step_i38 s8 hl8; rwa [hs9] at h
  have hrip9' : s9.rip = e.base + 46#64 := by rw [hrip9, hrip8', BitVec.add_assoc]; rfl
  -- Check register values at s9
  have hrsp9 : s9.regs.get .rsp = rspFrame := by
    rw [hrg9 .rsp (by decide), hrg8 .rsp (by decide), hrg7 .rsp (by decide), hrg6 .rsp (by decide), hrg5, hrsp4]
  have hdf9 : s9.flags.df = false := by
    rw [hfl9, hfl8, hfl7, hfl6, hfl5, hfl4, hfl3, hdf2, hdfLength, hdf1, hdf0]
  have hcx9 : s9.regs.get .rcx = BitVec.ofNat 64 (a.byteCount m) := by
    rw [hrg9 .rcx (by decide), hrg8 .rcx (by decide), hrcx7, hrg6 .rsi (by decide),
      hrg5, hrg4, hrg3, hrg2 .rsi (by decide), hlengthValue]
  have hsi9 : s9.regs.get .rsi = addr a.bytes := by
    rw [hrg9 .rsi (by decide), hrsi8, hrg7 .rdi (by decide), hrg6 .rdi (by decide),
      hrg5, hrg4, hrg3, hrg2 .rdi (by decide), hrgLength .rdi (by decide), hrg1 .rdi (by decide), harg0]
  have hdi9 : s9.regs.get .rdi = addr (rspFrame.toNat + 24) := by
    rw [hrdi9, hrg8 .rsp (by decide), hrg7 .rsp (by decide), hrg6 .rsp (by decide),
      hrg5, hrsp4, ← haddr_rspFrame, addr_add_nat _ 24 (by rw [hrspFrame_nat]; omega), haddr_rspFrame]
  have hr8_9 : s9.regs.get .r8 = addr a.digest := by
    rw [hrg9 .r8 (by decide), hrg8 .r8 (by decide), hrg7 .r8 (by decide), hr8_6,
      hrg5, hrg4, hrg3, hrg2 .rdx (by decide), hrgLength .rdx (by decide), hrg1 .rdx (by decide), harg2]
  -- Disjointness between [a.bytes, a.bytes + (a.byteCount m)) and [rspFrame + 24, rspFrame + 24 + (a.byteCount m))
  have hdisjSrcDst : Apart a.bytes (a.byteCount m) (rspFrame.toNat + 24) (a.byteCount m) := by
    by_contra hnot
    unfold Apart at hnot
    have h1 : rspFrame.toNat + 24 < a.bytes + (a.byteCount m) := by omega
    have h2 : a.bytes < rspFrame.toNat + 24 + (a.byteCount m) := by omega
    rw [hrspFrame_nat] at h1 h2
    by_cases hle : a.bytes ≤ (e.cpu.regs.get .rsp).toNat - 136 + 24
    · have hst := hframeStack 24 (by omega)
      have hrd : spec.readable m a (addr (rspFrame.toNat + 24)) := by
        apply Or.inl
        unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega), hrspFrame_nat]
        omega
      exact (hadm.stackApart _ hst).2.1 hrd
    · have hst : stack e (addr a.bytes) := by
        rw [stack_iff e hbound hStackFits]
        simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBytesFit]
        omega
      have hrd : spec.readable m a (addr a.bytes) := by
        apply Or.inl
        unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBytesFit]; omega
      exact (hadm.stackApart _ hst).2.1 hrd
  have hdstStack9 : ∀ j < (a.byteCount m), stack e (addr (rspFrame.toNat + 24 + j)) := by
    intro j hj; simpa [Nat.add_assoc] using hframeStack (24 + j) (by omega)
  have hdstNotCode9 : ∀ j < (a.byteCount m), ¬((addr (rspFrame.toNat + 24 + j) - e.base).toNat < 69) := by
    intro j hj; simpa [Nat.add_assoc] using hframeNotCode (24 + j) (by omega)
  have hdstNotSha9 : ∀ j < (a.byteCount m), ¬(Crypto.X86_64.imageRegion shaBase).Contains (addr (rspFrame.toNat + 24 + j)) := by
    intro j hj; simpa [Nat.add_assoc] using hframeNotSha (24 + j) (by omega)
  have hload9 : bytesLoaded (linkedBytes disp) e.base s9.mem := by rw [hmem9, hmem8, hmem7, hmem6]; exact hload5'
  have hsha9 : Crypto.X86_64.ImageLoaded shaBase s9.mem := by rw [hmem9, hmem8, hmem7, hmem6]; exact hsha5'
  -- Run rep movsb
  obtain ⟨trRep, s10, hrunRep, platRep, pcsRep, accRep, hlenRep, hncRep, hl10, hrip10, hrsp10, hr8_10, hcs10, hdf10,
      hload10, hsha10, hpresRep, hcopiedRep, hreadsRep, hwritesRep, hspRep⟩ :=
    rep_movsb_run disp e.base shaBase e hFetchEq hShaFit (a.byteCount m) hnLe96 a.bytes (rspFrame.toNat + 24)
      hBytesFits (by rw [hrspFrame_nat]; omega) hdisjSrcDst hdstStack9 hdstNotCode9 hdstNotSha9
      s9 hl9 hrip9' hdf9 hcx9 hsi9 hdi9 hload9 hsha9
  -- Step i45: mov %rsp, %rdi
  have hf10 : e.fetch s10 = some i45 := by
    rw [hFetchEq]; exact caller_fetch_of_loaded disp e.base shaBase s10 48 i45 hload10 hrip10 rfl (by decide)
  obtain ⟨s11, hs11⟩ := mk_step i45 s10
  obtain ⟨hl11, hrip11, hrdi11, hrg11, hfl11, hmem11⟩ := by have h := step_mov_rr .rdi .rsp 3 s10 hl10; simpa only [hs11] using h
  have hrip11' : s11.rip = e.base + 51#64 := by rw [hrip11, hrip10, BitVec.add_assoc]; rfl
  -- Step i48: mov %r8, %rsi
  have hf11 : e.fetch s11 = some i48 := by
    rw [hFetchEq]; exact caller_fetch_of_loaded disp e.base shaBase s11 51 i48 (hmem11 ▸ hload10) hrip11' rfl (by decide)
  obtain ⟨s12, hs12⟩ := mk_step i48 s11
  obtain ⟨hl12, hrip12, hrsi12, hrg12, hfl12, hmem12⟩ := by have h := step_mov_rr .rsi .r8 3 s11 hl11; simpa only [hs12] using h
  have hrip12' : s12.rip = e.base + 54#64 := by rw [hrip12, hrip11', BitVec.add_assoc]; rfl
  -- Step i51: call disp
  have hf12 : e.fetch s12 = some (i51 disp) := by
    rw [hFetchEq]; exact caller_fetch_of_loaded disp e.base shaBase s12 54 (i51 disp) (hmem12 ▸ hmem11 ▸ hload10) hrip12' rfl (by simp [i51])
  have hshaCan0 : canonical shaBase = true := by
    apply hShaCan shaBase
    refine ⟨le_refl _, ?_⟩
    change shaBase.toNat < shaBase.toNat + Crypto.X86_64.image.size
    rw [shaImage_size]; omega
  have hcallTarget : s12.rip + 5#64 + disp = shaBase := by
    have h56 : e.base + 54#64 + 5#64 = e.base + 59#64 := by rw [BitVec.add_assoc]; rfl
    rw [hrip12', h56]
    exact bv_add_sub_cancel (e.base + 59#64) shaBase
  obtain ⟨sSha, hsSha⟩ := mk_step (i51 disp) s12
  obtain ⟨hlSha, hripSha, hrspSha, hrgSha, hflSha, hmemSha⟩ := by have h := step_i51 disp s12 hl12 (by rw [hcallTarget]; exact hshaCan0); rwa [hsSha] at h
  have hripSha' : sSha.rip = shaBase := by rw [hripSha, hcallTarget]
  have hrsp12 : s12.regs.get .rsp = rspFrame := by
    rw [hrg12 .rsp (by decide), hrg11 .rsp (by decide), hrsp10, hrsp9]
  have hrspSha' : sSha.regs.get .rsp = e.cpu.regs.get .rsp - 144#64 := by
    rw [hrspSha, hrsp12]; dsimp only [rspFrame]; rw [BitVec.sub_sub]; rfl
  have hrspSha_nat : (sSha.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 144 := by
    rw [hrspSha']; exact addr_sub_eq (e.cpu.regs.get .rsp) 144 (by omega)
  have hretSlot_nat : (s12.regs.get .rsp - 8#64).toNat = rspFrame.toNat - 8 := by
    rw [hrsp12]; exact addr_sub_eq rspFrame 8 (by rw [hrspFrame_nat]; omega)
  have hretSlot_eq : s12.regs.get .rsp - 8#64 = addr (rspFrame.toNat - 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [hretSlot_nat, addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega : rspFrame.toNat - 8 < 2 ^ 64)]
  have hpresSha : ∀ p, ¬Within (rspFrame.toNat - 8) 8 p → sSha.mem.read p = s12.mem.read p := by
    intro p hp; rw [hmemSha, hretSlot_eq]
    exact writeSize_q_unchanged s12.mem (rspFrame.toNat - 8) _ (by unfold Fits; rw [hrspFrame_nat]; omega) p hp
  have hloadSha_pre : bytesLoaded (linkedBytes disp) e.base sSha.mem := by
    apply bytesLoaded_preserved _ _ _ _ (hmem12 ▸ hmem11 ▸ hload10)
    intro p hp; apply hpresSha
    rintro ⟨h1, h2⟩
    have hst : stack e p := by
      rw [stack_iff e hbound hStackFits]; rw [hrspFrame_nat] at h1 h2; omega
    have hsub : (p - e.base).toNat < 69 := by simpa [linkedBytes_size] using hp
    have hc : Contract.code e p := by unfold Contract.code; omega
    exact (hadm.stackApart p hst).1 hc
  have hshaSha : Crypto.X86_64.ImageLoaded shaBase sSha.mem := by
    apply imageLoaded_preserved _ _ _ hShaFit (hmem12 ▸ hmem11 ▸ hsha10)
    intro p hp; apply hpresSha
    rintro ⟨h1, h2⟩
    have hst : stack e p := by
      rw [stack_iff e hbound hStackFits]; rw [hrspFrame_nat] at h1 h2; omega
    have h1 : shaBase.toNat ≤ p.toNat := hp.1
    have h2 : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := hp.2
    have hc : Contract.code e p := (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
    exact (hadm.stackApart p hst).1 hc
  -- Preserve input bytes at [a.bytes, a.bytes + (a.byteCount m))
  have hmemSha_pres_bytes : ∀ j < (a.byteCount m), sSha.mem.read (addr (a.bytes + j)) = m (addr (a.bytes + j)) := by
    intro j hj
    have hbj_nat : (addr (a.bytes + j)).toNat = a.bytes + j := by
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.bytes + j < 2 ^ 64)]
    have hbj_rd : spec.readable m a (addr (a.bytes + j)) := by
      apply Or.inl
      simpa [addr_add_nat a.bytes j (by omega)] using within_of_add hBytesFits hj
    have hnot1 : ¬Within (rspFrame.toNat - 8) 8 (addr (a.bytes + j)) := by
      rintro ⟨h1, h2⟩
      have hst : stack e (addr (a.bytes + j)) := by
        rw [stack_iff e hbound hStackFits, hbj_nat]; rw [hrspFrame_nat] at h1 h2; omega
      exact (hadm.stackApart _ hst).2.1 hbj_rd
    have hnot2 : ¬Within (rspFrame.toNat + 24) (a.byteCount m) (addr (a.bytes + j)) := by
      rintro ⟨h1, h2⟩
      rw [hbj_nat] at h1 h2
      rcases hdisjSrcDst with h | h <;> omega
    have hnot3 : ¬Within (rspFrame.toNat + 16) 8 (addr (a.bytes + j)) := by
      rintro ⟨h1, h2⟩
      have hst : stack e (addr (a.bytes + j)) := by
        rw [stack_iff e hbound hStackFits, hbj_nat]; rw [hrspFrame_nat] at h1 h2; omega
      exact (hadm.stackApart _ hst).2.1 hbj_rd
    have hnot4 : ¬Within (rspFrame.toNat + 8) 8 (addr (a.bytes + j)) := by
      rintro ⟨h1, h2⟩
      have hst : stack e (addr (a.bytes + j)) := by
        rw [stack_iff e hbound hStackFits, hbj_nat]; rw [hrspFrame_nat] at h1 h2; omega
      exact (hadm.stackApart _ hst).2.1 hbj_rd
    have hnot5 : ¬Within (rspFrame.toNat + 0) 8 (addr (a.bytes + j)) := by
      rintro ⟨h1, h2⟩
      have hst : stack e (addr (a.bytes + j)) := by
        rw [stack_iff e hbound hStackFits, hbj_nat]; rw [hrspFrame_nat] at h1 h2; omega
      exact (hadm.stackApart _ hst).2.1 hbj_rd
    rw [hpresSha _ hnot1, hmem12, hmem11, hpresRep _ hnot2, hmem9, hmem8, hmem7, hmem6,
      hpres5 _ hnot3, hpres4 _ hnot4, hpres3 _ hnot5, hmem2, hmemLength, hmem1, hadm.memory]
  -- Check ByteList header + bytes in sSha.mem at rspFrame
  have hShaRdi : sSha.regs.get .rdi = addr rspFrame.toNat := by
    rw [hrgSha .rdi (by decide), hrg12 .rdi (by decide), hrdi11, hrsp10, hrsp9, haddr_rspFrame]
  have hShaRsi : sSha.regs.get .rsi = addr a.digest := by
    rw [hrgSha .rsi (by decide), hrsi12, hrg11 .r8 (by decide), hr8_10, hr8_9]
  have hcongr_hdr : ∀ off len : Nat, off ≤ 16 → off + len ≤ 24 →
      ∀ k : Fin len, sSha.mem.read (addr (rspFrame.toNat + off) + BitVec.ofNat 64 k.val) =
        s5.mem.read (addr (rspFrame.toNat + off) + BitVec.ofNat 64 k.val) := by
    intro off len _ hle k
    have hk_lt : rspFrame.toNat + off + k.val < 2 ^ 64 := by rw [hrspFrame_nat]; omega
    have hadd : addr (rspFrame.toNat + off) + BitVec.ofNat 64 k.val = addr (rspFrame.toNat + (off + k.val)) := by
      rw [addr_add_nat _ k.val (by rw [hrspFrame_nat]; omega), Nat.add_assoc]
    rw [hadd]
    have hn1 : ¬Within (rspFrame.toNat - 8) 8 (addr (rspFrame.toNat + (off + k.val))) := by
      rintro ⟨h1, h2⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega : rspFrame.toNat + (off + k.val) < 2 ^ 64)] at h1 h2; omega
    have hn2 : ¬Within (rspFrame.toNat + 24) (a.byteCount m) (addr (rspFrame.toNat + (off + k.val))) := by
      rintro ⟨h1, h2⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega : rspFrame.toNat + (off + k.val) < 2 ^ 64)] at h1 h2; omega
    rw [hpresSha _ hn1, hmem12, hmem11, hpresRep _ hn2, hmem9, hmem8, hmem7, hmem6]
  have hhdr0 : sSha.mem.readSize .q rspFrame = BitVec.ofNat 64 (24 + (a.byteCount m)) := by
    have hrs : sSha.mem.readSize .q rspFrame = s3.mem.readSize .q rspFrame := by
      unfold Mem.readSize Size.bytes
      apply Mem.readN_congr _ _ _ 8
      intro k hk
      have hc := hcongr_hdr 0 8 (by omega) (by omega) ⟨k, hk⟩
      rw [Nat.add_zero, haddr_rspFrame] at hc
      have hn3 : ¬Within (rspFrame.toNat + 16) 8 (rspFrame + BitVec.ofNat 64 k) := by
        rw [← haddr_rspFrame, addr_add_nat _ k (by rw [hrspFrame_nat]; omega)]
        rintro ⟨h1, h2⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega : rspFrame.toNat + k < 2 ^ 64)] at h1 h2; omega
      have hn4 : ¬Within (rspFrame.toNat + 8) 8 (rspFrame + BitVec.ofNat 64 k) := by
        rw [← haddr_rspFrame, addr_add_nat _ k (by rw [hrspFrame_nat]; omega)]
        rintro ⟨h1, h2⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega : rspFrame.toNat + k < 2 ^ 64)] at h1 h2; omega
      rw [hc, hpres5 _ hn3, hpres4 _ hn4]
    rw [hrs, hmem3, hrsp2, readSize_q_writeSize_q _ _ _ (by unfold Fits; rw [hrspFrame_nat]; omega)]
    have hrax : s2.regs.get .rax = BitVec.ofNat 64 (24 + (a.byteCount m)) := by
      rw [hrax2, hlengthValue]
      apply BitVec.eq_of_toNat_eq
      simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hrax]
  have hhdr1 : sSha.mem.readSize .q (rspFrame + 8#64) = 24#64 := by
    have hrs : sSha.mem.readSize .q (rspFrame + 8#64) = s4.mem.readSize .q (rspFrame + 8#64) := by
      unfold Mem.readSize Size.bytes
      apply Mem.readN_congr _ _ _ 8
      intro k hk
      have hc := hcongr_hdr 8 8 (by omega) (by omega) ⟨k, hk⟩
      have h8 : addr (rspFrame.toNat + 8) = rspFrame + 8#64 := by
        rw [← haddr_rspFrame, addr_add_nat _ 8 (by rw [hrspFrame_nat]; omega), haddr_rspFrame]
      rw [h8] at hc
      have hn3 : ¬Within (rspFrame.toNat + 16) 8 (rspFrame + 8#64 + BitVec.ofNat 64 k) := by
        rw [← h8, addr_add_nat _ k (by rw [hrspFrame_nat]; omega)]
        rintro ⟨h1, h2⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega : rspFrame.toNat + 8 + k < 2 ^ 64)] at h1 h2; omega
      rw [hc, hpres5 _ hn3]
    rw [hrs, hmem4, hrsp3, readSize_q_writeSize_q _ _ _ (by
      unfold Fits; rw [← hrsp3, hrsp3_8]; simp [addr, BitVec.toNat_ofNat]; rw [hrspFrame_nat]; omega)]
  have hhdr2 : sSha.mem.readSize .q (rspFrame + 16#64) = BitVec.ofNat 64 (a.byteCount m) := by
    have hrs : sSha.mem.readSize .q (rspFrame + 16#64) = s5.mem.readSize .q (rspFrame + 16#64) := by
      unfold Mem.readSize Size.bytes
      apply Mem.readN_congr _ _ _ 8
      intro k hk
      have hc := hcongr_hdr 16 8 (by omega) (by omega) ⟨k, hk⟩
      have h16 : addr (rspFrame.toNat + 16) = rspFrame + 16#64 := by
        rw [← haddr_rspFrame, addr_add_nat _ 16 (by rw [hrspFrame_nat]; omega), haddr_rspFrame]
      rwa [h16] at hc
    rw [hrs, hmem5, hrsp4, readSize_q_writeSize_q _ _ _ (by
      unfold Fits; rw [← hrsp4, hrsp4_16]; simp [addr, BitVec.toNat_ofNat]; rw [hrspFrame_nat]; omega),
      hrg4, hrg3, hrg2 .rsi (by decide), hlengthValue]
  have hcopiedSha : ∀ j < (a.byteCount m), sSha.mem.read (addr (rspFrame.toNat + 24 + j)) = m (addr (a.bytes + j)) := by
    intro j hj
    have hbj_nat : (addr (a.bytes + j)).toNat = a.bytes + j := by
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.bytes + j < 2 ^ 64)]
    have hbj_rd : spec.readable m a (addr (a.bytes + j)) := by
      apply Or.inl
      simpa [addr_add_nat a.bytes j (by omega)] using within_of_add hBytesFits hj
    have hn1 : ¬Within (rspFrame.toNat - 8) 8 (addr (rspFrame.toNat + 24 + j)) := by
      rintro ⟨h1, h2⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega : rspFrame.toNat + 24 + j < 2 ^ 64)] at h1 h2; omega
    have hstep := hcopiedRep j hj
    have hn2 : ¬Within (rspFrame.toNat + 16) 8 (addr (a.bytes + j)) := by
      rintro ⟨h1, h2⟩
      have hst : stack e (addr (a.bytes + j)) := by
        rw [stack_iff e hbound hStackFits, hbj_nat]; rw [hrspFrame_nat] at h1 h2; omega
      exact (hadm.stackApart _ hst).2.1 hbj_rd
    have hn3 : ¬Within (rspFrame.toNat + 8) 8 (addr (a.bytes + j)) := by
      rintro ⟨h1, h2⟩
      have hst : stack e (addr (a.bytes + j)) := by
        rw [stack_iff e hbound hStackFits, hbj_nat]; rw [hrspFrame_nat] at h1 h2; omega
      exact (hadm.stackApart _ hst).2.1 hbj_rd
    have hn4 : ¬Within (rspFrame.toNat + 0) 8 (addr (a.bytes + j)) := by
      rintro ⟨h1, h2⟩
      have hst : stack e (addr (a.bytes + j)) := by
        rw [stack_iff e hbound hStackFits, hbj_nat]; rw [hrspFrame_nat] at h1 h2; omega
      exact (hadm.stackApart _ hst).2.1 hbj_rd
    rw [hpresSha _ hn1, hmem12, hmem11, hstep, hmem9, hmem8, hmem7, hmem6,
      hpres5 _ hn2, hpres4 _ hn3, hpres3 _ hn4, hmem2, hmemLength, hmem1, hadm.memory]
  -- Bridge stack ByteList to Reference.byteListAt
  obtain ⟨msg, hmsg_eq⟩ : ∃ msg, byteListAt sSha.mem.read rspFrame.toNat = msg := ⟨_, rfl⟩
  have hlistOff : listOffset sSha.mem.read rspFrame.toNat = 24 := by
    unfold listOffset
    have h1 := readSize_q_u64At sSha.mem sSha.mem.read (rspFrame.toNat + 8) (fun _ => rfl) (by unfold Fits; rw [hrspFrame_nat]; omega)
    rw [← addr_add_nat rspFrame.toNat 8 (by rw [hrspFrame_nat]; omega), haddr_rspFrame, hhdr1] at h1
    exact h1.symm
  have hlistCnt : listCount sSha.mem.read rspFrame.toNat = (a.byteCount m) := by
    unfold listCount
    have h1 := readSize_q_u64At sSha.mem sSha.mem.read (rspFrame.toNat + 16) (fun _ => rfl) (by unfold Fits; rw [hrspFrame_nat]; omega)
    rw [← addr_add_nat rspFrame.toNat 16 (by rw [hrspFrame_nat]; omega), haddr_rspFrame, hhdr2] at h1
    rw [← h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlistSz : listSize sSha.mem.read rspFrame.toNat = 24 + (a.byteCount m) := by
    unfold listSize
    have h1 := readSize_q_u64At sSha.mem sSha.mem.read rspFrame.toNat (fun _ => rfl) (by unfold Fits; rw [hrspFrame_nat]; omega)
    rw [haddr_rspFrame, hhdr0] at h1
    rw [← h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hblBytes : byteListBytes sSha.mem.read rspFrame.toNat = bytesAt m a.bytes (a.byteCount m) := by
    apply byteListBytes_eq_bytesAt m sSha.mem.read rspFrame.toNat a.bytes (a.byteCount m) hlistOff hlistCnt
    intro i hi
    simpa [Nat.add_assoc] using hcopiedSha i hi
  have hblHeader : ByteListHeader sSha.mem.read rspFrame.toNat := by
    refine ⟨by rw [hrspFrame_nat]; omega, by omega, by rw [hlistOff],
      by rw [hlistOff, hlistCnt, hlistSz], ?_⟩
    unfold Fits; rw [hlistSz, hrspFrame_nat]; omega
  have hmsgWF : msg.WellFormed := by rw [← hmsg_eq]; exact byteListAt_wellFormed sSha.mem.read rspFrame.toNat hblHeader
  have hmsgSz : msg.size = 24 + (a.byteCount m) := by rw [← hmsg_eq, byteListAt_size, hlistSz]
  have hmsgOff : msg.offset = 24 := by rw [← hmsg_eq, byteListAt_offset, hlistOff]
  have hmsgBytes : msg.bytes = bytesAt m a.bytes (a.byteCount m) := by rw [← hmsg_eq, byteListAt_bytes, hblBytes]
  have hmsgBytesSz : msg.bytes.size = (a.byteCount m) := by rw [hmsgBytes, bytesAt_size]
  have hShaRdi' : sSha.regs.get .rdi = rspFrame := by rw [hShaRdi, haddr_rspFrame]
  have hEntry : Crypto.X86_64.CallerEntry shaBase sSha msg 120 :=
    { live := hlSha
      pc := hripSha'
      loaded := hshaSha
      layout := hmsgWF
      size64 := by rw [hmsgSz]; omega
      accessible := by rw [hmsgSz]; omega
      bound := by rw [hmsgBytesSz]; omega
      stackAligned := by rw [hrspSha_nat]; omega
      inputAligned := by rw [hShaRdi', hrspFrame_nat]; omega
      inputValid := by unfold Crypto.X86_64.inputRegion Crypto.Baseline.Region.Valid; dsimp only; rw [hShaRdi', hrspFrame_nat]; omega
      outputValid := by unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Valid; dsimp only; rw [hShaRsi]; simp [addr]; omega
      stackValid := by
        unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Valid; dsimp only
        change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 512 ≤ 2 ^ 64
        rw [addr_sub_eq _ 504 (by rw [hrspSha_nat]; omega), hrspSha_nat]; omega
      imageValid := hShaFit
      inputStack := by
        intro p ⟨hp1, hp2⟩
        unfold Crypto.X86_64.inputRegion Crypto.Baseline.Region.Contains at hp1; dsimp only at hp1
        unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Contains at hp2; dsimp only at hp2
        change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat ≤ p.toNat ∧
          p.toNat < (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 512 at hp2
        rw [hShaRdi', hrspFrame_nat] at hp1
        rw [addr_sub_eq _ 504 (by rw [hrspSha_nat]; omega), hrspSha_nat] at hp2
        omega
      imageStack := by
        intro p ⟨hp1, hp2⟩
        unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Contains at hp2; dsimp only at hp2
        change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat ≤ p.toNat ∧
          p.toNat < (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 512 at hp2
        rw [addr_sub_eq _ 504 (by rw [hrspSha_nat]; omega), hrspSha_nat] at hp2
        have hst : stack e p := stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
        have h1 : shaBase.toNat ≤ p.toNat := hp1.1
        have h2 : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := hp1.2
        have hc : Contract.code e p := (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
        exact (hadm.stackApart p hst).1 hc
      stackOutput := by
        intro p ⟨hp1, hp2⟩
        unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Contains at hp1; dsimp only at hp1
        unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at hp2; dsimp only at hp2
        change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat ≤ p.toNat ∧
          p.toNat < (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 512 at hp1
        rw [addr_sub_eq _ 504 (by rw [hrspSha_nat]; omega), hrspSha_nat] at hp1
        rw [hShaRsi] at hp2
        have hst : stack e p := stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
        have hwr : spec.writable m a p := by
          change Within a.digest 32 p
          simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.digest < 2 ^ 64)] at hp2
          exact hp2
        exact (hadm.stackApart p hst).2.2 hwr
      imageOutput := by
        intro p ⟨hp1, hp2⟩
        unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at hp2; dsimp only at hp2
        rw [hShaRsi] at hp2
        have h1 : shaBase.toNat ≤ p.toNat := hp1.1
        have h2 : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := hp1.2
        have hc : Contract.code e p := (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
        have hwr : spec.writable m a p := by
          change Within a.digest 32 p
          simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.digest < 2 ^ 64)] at hp2
          exact hp2
        exact hadm.dataApart p hwr hc
      inputOutput := by
        intro p ⟨hp1, hp2⟩
        unfold Crypto.X86_64.inputRegion Crypto.Baseline.Region.Contains at hp1; dsimp only at hp1
        unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at hp2; dsimp only at hp2
        rw [hShaRdi', hrspFrame_nat] at hp1
        rw [hShaRsi] at hp2
        have hst : stack e p := by rw [stack_iff e hbound hStackFits]; omega
        have hwr : spec.writable m a p := by
          change Within a.digest 32 p
          simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.digest < 2 ^ 64)] at hp2
          exact hp2
        exact (hadm.stackApart p hst).2.2 hwr
      imageCanonical := hShaCan
      returnCanonical := by
        have hretCan : canonical (e.base + 59#64) = true :=
          bytesLoaded_canonical_at hloadSha_pre 59 (by rw [linkedBytes_size]; decide)
        have hretSlot_eq2 : rspFrame - 8#64 = addr (rspFrame.toNat - 8) := by
          have h := hretSlot_eq; rw [hrsp12] at h; exact h
        have hslotRead : sSha.mem.readSize .q (sSha.regs.get .rsp) = e.base + 59#64 := by
          rw [hmemSha, hrspSha, hrsp12, hretSlot_eq2,
            readSize_q_writeSize_q _ _ _ (by unfold Fits; simp [addr, BitVec.toNat_ofNat]; rw [hrspFrame_nat]; omega),
            hrip12', BitVec.add_assoc]
          rfl
        rw [hslotRead]; exact hretCan
      sizeWord := by rw [hShaRdi', hhdr0, hmsgSz]
      offsetWord := by
        change sSha.mem.readSize .q (sSha.regs.get .rdi + 8#64) = BitVec.ofNat 64 msg.offset
        rw [hShaRdi', hhdr1, hmsgOff]
      countWord := by
        change (sSha.mem.readSize .q (sSha.regs.get .rdi + 16#64)).toNat = msg.bytes.size
        rw [hShaRdi', hhdr2, hmsgBytesSz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      bytes := fun i => by
        have hi : i.val < (a.byteCount m) := by simpa [hmsgBytesSz] using i.isLt
        rw [hShaRdi', hmsgOff, ← haddr_rspFrame, addr_add_nat _ (24 + i.val) (by rw [hrspFrame_nat]; omega)]
        have hb := hcopiedSha i.val hi
        rw [show rspFrame.toNat + 24 + i.val = rspFrame.toNat + (24 + i.val) by omega] at hb
        rw [hb]
        generalize hk : i.val = k
        rw [hk] at hi hb
        have hget : msg.bytes.get! k = byteAt m (a.bytes + k) := by
          rw [hmsgBytes]; exact bytesAt_get! m a.bytes (a.byteCount m) k hi
        rw [hget]
        rfl }
  -- Invoke CryptoCall.sha256_call + sha256_observed + sha256_serial_contract
  have hfetchSub : ∀ u i, Crypto.X86_64.fetch shaBase u = some i → e.fetch u = some i := by
    intro u i hu
    rw [hFetchEq]
    exact fetchWithSha_sha (fetchAt_localOnly disp e.base) hBaseFit66 hShaFit (Or.inl hBaseSha) hu
  obtain ⟨outSha, trSha, resSha⟩ := sha256_call hfetchSub hShaRsi (by rw [hblBytes, bytesAt_size]; omega) (hmsg_eq ▸ hEntry)
  obtain ⟨outObs, hretObs, _, hObs⟩ := Crypto.X86_64.sha256_observed shaBase sSha msg 120 hEntry
  obtain ⟨outSc, trSc, obsSc, hSc⟩ := Crypto.X86_64.sha256_serial_contract hEntry
  -- Equate trSha = trSc = callEvents.map and outSha = outObs = outSc
  have hclSc : closes 0 trSc = true :=
    closes_sha hSc.last hSc.beforeReturn hSc.scalar
  have hrunSc : Run e.fetch sSha trSc outSc := lift_sha hfetchSub hSc.executed
  obtain ⟨htr_eq_sc, hout_eq_sc⟩ := closes_unique resSha.run resSha.closes hrunSc hclSc
  have hexecObs := observed_to_execution hObs
  have hlenObs : (Crypto.X86_64.callEvents shaBase sSha msg).length = Crypto.X86_64.callSteps msg.bytes.size :=
    Crypto.X86_64.callEvents_length shaBase sSha msg
  have hlenEq : ((Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => (ev.1, ev.2.1))).length = trSc.length := by
    rw [List.length_map, hlenObs, hSc.count]
  obtain ⟨htr_obs_sc, hout_obs_sc⟩ := execution_unique_of_len hexecObs hSc.executed hlenEq
  -- Post-call state at outSha
  have houtLive : outSha.ms = none := resSha.live
  have houtRip : outSha.rip = e.base + 59#64 := by
    have hslotRead : sSha.mem.readSize .q (sSha.regs.get .rsp) = e.base + 59#64 := by
      have hretSlot_eq2 : rspFrame - 8#64 = addr (rspFrame.toNat - 8) := by
        have h := hretSlot_eq; rw [hrsp12] at h; exact h
      rw [hmemSha, hrspSha, hrsp12, hretSlot_eq2,
        readSize_q_writeSize_q _ _ _ (by unfold Fits; simp [addr, BitVec.toNat_ofNat]; rw [hrspFrame_nat]; omega),
        hrip12', BitVec.add_assoc]
      rfl
    rw [resSha.pc, hslotRead]
  have houtRsp : outSha.regs.get .rsp = rspFrame := by
    rw [resSha.rsp, hrspSha, hrsp12]; bv_omega
  have houtDf : outSha.flags.df = false := by
    rw [resSha.df, hflSha, hfl12, hfl11, hdf10]
  have houtPres_outside : ∀ p, ¬Within a.digest 32 p →
      ¬Within (rspFrame.toNat - 512) 512 p →
      outSha.mem.read p = sSha.mem.read p := by
    intro p hno hns
    apply resSha.frame p
    · intro h
      apply hno
      unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at h
      rw [hShaRsi] at h
      unfold Within
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.digest < 2 ^ 64)] at h
      exact h
    · intro h
      apply hns
      unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Contains at h; dsimp only at h
      change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat ≤ p.toNat ∧
        p.toNat < (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 512 at h
      rw [addr_sub_eq _ 504 (by rw [hrspSha_nat]; omega), hrspSha_nat] at h
      unfold Within
      rw [hrspFrame_nat]
      have hsub_add : (e.cpu.regs.get .rsp).toNat - 136 - 512 + 512 = (e.cpu.regs.get .rsp).toNat - 136 :=
        Nat.sub_add_cancel (by omega)
      rw [hsub_add]
      exact ⟨by omega, by omega⟩
  have hloadOut : bytesLoaded (linkedBytes disp) e.base outSha.mem := by
    apply bytesLoaded_preserved _ _ _ _ hloadSha_pre
    intro p hp
    apply houtPres_outside
    · intro hw
      have hc : Contract.code e p := by unfold Contract.code; rw [linkedBytes_size] at hp; omega
      exact hadm.dataApart p hw hc
    · intro hst
      unfold Within at hst
      rw [hrspFrame_nat] at hst
      have hst' : stack e p := stack_of_sub_range e hbound hStackFits p
        (by omega) (by omega)
      have hc : Contract.code e p := by unfold Contract.code; rw [linkedBytes_size] at hp; omega
      exact (hadm.stackApart p hst').1 hc
  -- Step i56: xor %eax, %eax
  have hf56 : e.fetch outSha = some i56 := by
    rw [hFetchEq]; exact caller_fetch_of_loaded disp e.base shaBase outSha 59 i56 hloadOut houtRip rfl (by decide)
  obtain ⟨s13, hs13⟩ := mk_step i56 outSha
  obtain ⟨hl13, hrip13, hrax13, hrg13, hdf13, hmem13⟩ := by have h := step_i56 outSha houtLive; rwa [hs13] at h
  have hrip13' : s13.rip = e.base + 61#64 := by rw [hrip13, houtRip, BitVec.add_assoc]; rfl
  -- Step i58: add $136, %rsp
  have hf58 : e.fetch s13 = some i58 := by
    rw [hFetchEq]; exact caller_fetch_of_loaded disp e.base shaBase s13 61 i58 (hmem13 ▸ hloadOut) hrip13' rfl (by decide)
  obtain ⟨s14, hs14⟩ := mk_step i58 s13
  obtain ⟨hl14, hrip14, hrsp14, hrg14, hdf14, hmem14⟩ := by have h := step_i58 s13 hl13; rwa [hs14] at h
  have hrip14' : s14.rip = e.base + 68#64 := by rw [hrip14, hrip13', BitVec.add_assoc]; rfl
  have hrsp14' : s14.regs.get .rsp = s0.regs.get .rsp := by
    rw [hrsp14, hrg13 .rsp (by decide), houtRsp]; bv_omega
  -- Step i65: ret
  have hf65 : e.fetch s14 = some i65 := by
    rw [hFetchEq]; exact caller_fetch_of_loaded disp e.base shaBase s14 68 i65 (hmem14 ▸ hmem13 ▸ hloadOut) hrip14' rfl (by decide)
  have hretSlot_pres : s14.mem.readSize .q (s14.regs.get .rsp) = s0.mem.readSize .q (s0.regs.get .rsp) := by
    rw [hrsp14', hmem14, hmem13]
    unfold Mem.readSize Size.bytes
    apply Mem.readN_congr _ _ _ 8
    intro k hk
    let p := s0.regs.get .rsp + BitVec.ofNat 64 k
    have hlt : (e.cpu.regs.get .rsp).toNat + k < 2 ^ 64 := by
      have := hStackFits.2; omega
    have hk64 : k < 2 ^ 64 := by omega
    have hp_nat : p.toNat = (e.cpu.regs.get .rsp).toNat + k := by
      dsimp only [p]
      rw [hs0_rsp, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hlt]
    have hlo_p : (e.cpu.regs.get .rsp).toNat - 648 ≤ p.toNat := by rw [hp_nat]; omega
    have hhi_p : p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by rw [hp_nat]; omega
    have hp_stack : stack e p := stack_of_sub_range e hbound hStackFits p hlo_p hhi_p
    have hn_dig : ¬Within a.digest 32 p := fun hw => (hadm.stackApart p hp_stack).2.2 hw
    have hp_ge : (e.cpu.regs.get .rsp).toNat ≤ p.toNat := by rw [hp_nat]; omega
    have hn_shaStack : ¬Within (rspFrame.toNat - 512) 512 p := by
      intro ⟨_, h2⟩; rw [hrspFrame_nat] at h2; omega
    have hn1 : ¬Within (rspFrame.toNat - 8) 8 p := by
      intro ⟨_, h2⟩; rw [hrspFrame_nat] at h2; omega
    have hn2 : ¬Within (rspFrame.toNat + 24) (a.byteCount m) p := by
      intro ⟨_, h2⟩; rw [hrspFrame_nat] at h2; omega
    have hn3 : ¬Within (rspFrame.toNat + 16) 8 p := by
      intro ⟨_, h2⟩; rw [hrspFrame_nat] at h2; omega
    have hn4 : ¬Within (rspFrame.toNat + 8) 8 p := by
      intro ⟨_, h2⟩; rw [hrspFrame_nat] at h2; omega
    have hn5 : ¬Within (rspFrame.toNat + 0) 8 p := by
      intro ⟨_, h2⟩; rw [hrspFrame_nat] at h2; omega
    rw [houtPres_outside p hn_dig hn_shaStack, hpresSha p hn1, hmem12, hmem11, hpresRep p hn2,
      hmem9, hmem8, hmem7, hmem6, hpres5 p hn3, hpres4 p hn4, hpres3 p hn5, hmem2, hmemLength, hmem1]
  obtain ⟨f, hsf⟩ := mk_step i65 s14
  obtain ⟨hlf, hripf, hrspf, hrgf, hflf, hmemf⟩ := by have h := step_i65 s14 hl14 (by rw [hretSlot_pres]; exact hadm.returnCanonical); rwa [hsf] at h
  -- Assemble traces
  let trPre : List (Val × Instr) :=
    [(s0.rip, i0), (s1.rip, iLength), (sLength.rip, i7), (s2.rip, i11), (s3.rip, i15), (s4.rip, i24),
     (s5.rip, i29), (s6.rip, i32), (s7.rip, i35), (s8.rip, i38)]
  let trMid : List (Val × Instr) :=
    [(s10.rip, i45), (s11.rip, i48), (s12.rip, i51 disp)]
  let trPost : List (Val × Instr) :=
    [(outSha.rip, i56), (s13.rip, i58)]
  let tr := trPre ++ trRep ++ trMid ++ trSha ++ [(s14.rip, i65)]
  -- Wait: include trPost before i65!
  let trFull := trPre ++ trRep ++ trMid ++ trSha ++ (trPost ++ [(s14.rip, i65)])
  have hrunPre : Run e.fetch s0 trPre s9 :=
    run_cons_step hlive0 hf0 hs1 (run_cons_step hl1 hfLength hsLength (run_cons_step hlLength hf1 hs2 (run_cons_step hl2 hf2 hs3
      (run_cons_step hl3 hf3 hs4 (run_cons_step hl4 hf4 hs5 (run_cons_step hl5 hf5 hs6
        (run_cons_step hl6 hf6 hs7 (run_cons_step hl7 hf7 hs8 (run_cons_step hl8 hf8 hs9 (.nil _))))))))))
  have hrunMid : Run e.fetch s10 trMid sSha :=
    run_cons_step hl10 hf10 hs11 (run_cons_step hl11 hf11 hs12 (run_cons_step hl12 hf12 hsSha (.nil _)))
  have hrunPost : Run e.fetch outSha (trPost ++ [(s14.rip, i65)]) f :=
    run_cons_step houtLive hf56 hs13 (run_cons_step hl13 hf58 hs14 (run_cons_step hl14 hf65 hsf (.nil _)))
  have hrunFull : Run e.fetch s0 trFull f :=
    (((hrunPre.append hrunRep).append hrunMid).append resSha.run).append hrunPost
  -- Prove closes 0 trFull = true
  have hclFull : closes 0 trFull = true := by
    have hpre_nc : ∀ p ∈ trPre ++ trRep, isReturn p.2 = false ∧ isCall p.2 = false := by
      intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · simp only [trPre, List.mem_cons, List.not_mem_nil, or_false] at hp1
        rcases hp1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl, rfl⟩
      · exact hncRep p hp2
    have hcl_post : closes 0 (trPost ++ [(s14.rip, i65)]) = true := by
      simp [trPost, closes, isReturn, isCall]
    have hcl_sha_post : closes 1 (trSha ++ (trPost ++ [(s14.rip, i65)])) = true := by
      rw [resSha.closesAppend 0 (trPost ++ [(s14.rip, i65)])]
      exact hcl_post
    have hcl_mid : closes 0 (trMid ++ (trSha ++ (trPost ++ [(s14.rip, i65)]))) = true := by
      simp [trMid, closes, isReturn, isCall, i51]
      exact hcl_sha_post
    have hcl_assoc : trFull = (trPre ++ trRep) ++ (trMid ++ (trSha ++ (trPost ++ [(s14.rip, i65)]))) := by
      simp [trFull, List.append_assoc]
    rw [hcl_assoc]
    exact closes_append_no_ret_call (trPre ++ trRep) _ hpre_nc hcl_mid
  -- Prove observations split
  let obs := observe s0 (trFull.map Prod.snd)
  have hobs_split :
      obs = observe s0 (trPre.map Prod.snd) ++
            observe s9 (trRep.map Prod.snd) ++
            observe s10 (trMid.map Prod.snd) ++
            observe sSha (trSha.map Prod.snd) ++
            (observe outSha (trPost.map Prod.snd) ++ observe s14 [i65]) := by
    dsimp only [obs, trFull]
    rw [List.map_append, observe_append, run_foldl_eq (((hrunPre.append hrunRep).append hrunMid).append resSha.run)]
    rw [List.map_append, observe_append, run_foldl_eq ((hrunPre.append hrunRep).append hrunMid)]
    rw [List.map_append, observe_append, run_foldl_eq (hrunPre.append hrunRep)]
    rw [List.map_append, observe_append, run_foldl_eq hrunPre]
    rw [List.map_append, observe_append, run_foldl_eq (run_cons_step houtLive hf56 hs13 (run_cons_step hl13 hf58 hs14 (.nil _)))]
    rfl
  -- Reads and Writes
  have hreads_pre : dataBytes e false (observe s0 (trPre.map Prod.snd)) =
      ((List.range 8).map (fun j => addr (a.length + j))).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
    unfold dataBytes
    simp [trPre, observe, hs1, hsLength, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
      accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
      DataAccess.addresses, hlengthArg, addr_add_any]
  have hwrites_pre : dataBytes e true (observe s0 (trPre.map Prod.snd)) = [] := by
    have hacc_stack : ∀ x ∈ observe s0 (trPre.map Prod.snd), ∀ da ∈ accessOf x.2 x.1,
        da.write = true → ∀ p ∈ da.addresses, stack e p := by
      intro x hx da hda hw p hp
      simp only [trPre, List.map_cons, List.map_nil, observe, hs1, hsLength, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset] at hda
      · subst hda; simp at hw
      · subst hda
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        rw [hrsp2, ← haddr_rspFrame, addr_add_nat _ j (by rw [hrspFrame_nat]; omega)]
        exact hframeStack j (by omega)
      · subst hda
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        rw [hrsp3_8, addr_add_nat _ j (by rw [hrspFrame_nat]; omega)]
        rw [show rspFrame.toNat + 8 + j = rspFrame.toNat + (8 + j) by omega]
        exact hframeStack (8 + j) (by omega)
      · subst hda
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        rw [hrsp4_16, addr_add_nat _ j (by rw [hrspFrame_nat]; omega)]
        rw [show rspFrame.toNat + 16 + j = rspFrame.toNat + (16 + j) by omega]
        exact hframeStack (16 + j) (by omega)
    unfold dataBytes
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [accessList, List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp
    rcases hp with ⟨da, ⟨⟨x, hx, hda⟩, hw⟩, hp'⟩
    have hs := hacc_stack x hx da hda hw p hp'
    simp [hs]
  have hreads_mid : dataBytes e false (observe s10 (trMid.map Prod.snd)) = [] := by
    unfold dataBytes
    simp [trMid, observe, hs11, hs12, accessList, accessOf, dataAccesses, operandAccess, i51]
  have hwrites_mid : dataBytes e true (observe s10 (trMid.map Prod.snd)) = [] := by
    unfold dataBytes
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [accessList, List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp
    rcases hp with ⟨da, ⟨⟨x, hx, hda⟩, hw⟩, hp'⟩
    simp only [trMid, List.map_cons, List.map_nil, observe, hs11, hs12,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · simp [accessOf, dataAccesses, operandAccess] at hda
    · simp [accessOf, dataAccesses, operandAccess] at hda
    · simp [accessOf, dataAccesses, i51] at hda
      subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩
      rw [hrsp12]
      have hsub : rspFrame - 8#64 = addr (rspFrame.toNat - 8) := by
        apply BitVec.eq_of_toNat_eq
        rw [addr_sub_eq rspFrame 8 (by rw [hrspFrame_nat]; omega)]
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega : rspFrame.toNat - 8 < 2 ^ 64)]
      rw [hsub, addr_add_nat _ j (by rw [hrspFrame_nat]; omega)]
      have hst : stack e (addr (rspFrame.toNat - 8 + j)) := by
        apply stack_of_sub_range e hbound hStackFits
        · rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega : rspFrame.toNat - 8 + j < 2 ^ 64), hrspFrame_nat]; omega
        · rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hrspFrame_nat]; omega : rspFrame.toNat - 8 + j < 2 ^ 64), hrspFrame_nat]; omega
      simp [hst]
  have hreads_post : dataBytes e false (observe outSha (trPost.map Prod.snd) ++ observe s14 [i65]) = [] := by
    rw [dataBytes_append]
    have h1 : dataBytes e false (observe outSha (trPost.map Prod.snd)) = [] := by
      unfold dataBytes
      simp [trPost, observe, hs13, accessList, accessOf, dataAccesses, operandAccess]
    have h2 : dataBytes e false (observe s14 [i65]) = [] :=
      (ret_accesses_filtered e s14 i65 rfl (by rw [hbound]; decide) (by omega) hrsp14').1
    rw [h1, h2]; rfl
  have hwrites_post : dataBytes e true (observe outSha (trPost.map Prod.snd) ++ observe s14 [i65]) = [] := by
    rw [dataBytes_append]
    have h1 : dataBytes e true (observe outSha (trPost.map Prod.snd)) = [] := by
      unfold dataBytes
      simp [trPost, observe, hs13, accessList, accessOf, dataAccesses, operandAccess]
    have h2 : dataBytes e true (observe s14 [i65]) = [] := by
      unfold dataBytes
      simp [observe, accessList, accessOf, dataAccesses]
    rw [h1, h2]; rfl
  -- Sha reads/writes
  have hdwSha : Crypto.X86_64.DataWithin (Crypto.X86_64.callRead shaBase sSha msg 120)
      (Crypto.X86_64.callBorrow shaBase sSha 120).exclusive
      (Crypto.X86_64.callEvents shaBase sSha msg) :=
    Crypto.X86_64.sha256_data_within hEntry
  have htrSha_eq : trSha = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => (ev.1, ev.2.1)) := by
    rw [htr_eq_sc, ← htr_obs_sc]
  have hsha_reads_nil : dataBytes e false (observe sSha (trSha.map Prod.snd)) = [] := by
    have hmap : trSha.map Prod.snd = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => ev.2.1) := by
      rw [htrSha_eq, List.map_map]; rfl
    rw [hmap]
    unfold dataBytes
    rw [observed_accessList hObs, flatMap_filter_dataBytes]
    apply dataWithin_events_filter_nil e false _ _ _ hdwSha
    intro p hp
    rcases hp with ⟨hinput, _⟩ | himg | hret | hstk
    · left
      unfold Crypto.X86_64.inputRegion Crypto.Baseline.Region.Contains at hinput; dsimp only at hinput
      change (sSha.regs.get .rdi).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rdi).toNat + 120 at hinput
      rw [hShaRdi', hrspFrame_nat] at hinput
      exact stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
    · right
      unfold Crypto.X86_64.imageRegion Crypto.Baseline.Region.Contains at himg; dsimp only at himg
      rw [code_iff e hTextFit]
      exact ⟨by omega, by omega⟩
    · left
      unfold Crypto.Baseline.Region.Contains at hret; dsimp only at hret
      change (sSha.regs.get .rsp).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rsp).toNat + 8 at hret
      rw [hrspSha_nat] at hret
      exact stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
    · left
      unfold Crypto.Baseline.Region.Contains Crypto.X86_64.frameBase at hstk; dsimp only at hstk
      change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat ≤ p.toNat ∧
        p.toNat < (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 504 at hstk
      rw [addr_sub_eq _ 504 (by rw [hrspSha_nat]; omega), hrspSha_nat] at hstk
      exact stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
  have hsha_writes_eq : dataBytes e true (observe sSha (trSha.map Prod.snd)) =
      ((writeAccesses (Crypto.X86_64.callEvents shaBase sSha msg)).flatMap
        (fun a => (toLanternDA a).addresses)).filter
        fun p => !decide (stack e p) && !decide (Contract.code e p) := by
    have hmap : trSha.map Prod.snd = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => ev.2.1) := by
      rw [htrSha_eq, List.map_map]; rfl
    rw [hmap]
    unfold dataBytes
    rw [observed_accessList hObs, flatMap_filter_dataBytes, dataBytes_true_eq_writeAccesses]
  have hsha_writes_mem : ∀ p ∈ dataBytes e true (observe sSha (trSha.map Prod.snd)), spec.writable m a p := by
    intro p hp
    have hmap : trSha.map Prod.snd = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => ev.2.1) := by
      rw [htrSha_eq, List.map_map]; rfl
    rw [hmap] at hp
    unfold dataBytes at hp
    rw [observed_accessList hObs, flatMap_filter_dataBytes] at hp
    have hexcl := dataWithin_write_mem e _ _ _ hdwSha hp
    rcases hexcl with hout | hstk
    · unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at hout; dsimp only at hout
      rw [hShaRsi] at hout
      change Within a.digest 32 p
      unfold Within
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.digest < 2 ^ 64)] at hout
      exact hout
    · exfalso
      have hp' := hp
      simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at hp'
      rcases hp' with ⟨_, _, _, hnstk, _⟩
      apply hnstk
      unfold Crypto.Baseline.Region.Contains Crypto.X86_64.frameBase at hstk; dsimp only at hstk
      change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat ≤ p.toNat ∧
        p.toNat < (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 504 at hstk
      rw [addr_sub_eq _ 504 (by rw [hrspSha_nat]; omega), hrspSha_nat] at hstk
      exact stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
  -- Total reads and writes
  have hAllReads : dataBytes e false obs =
      (((List.range 8).map (fun j => addr (a.length + j))) ++
          ((List.range (a.byteCount m)).map (fun j => addr (a.bytes + j)))).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
    rw [hobs_split, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
      hreads_pre, hreadsRep, hreads_mid, hsha_reads_nil, hreads_post]
    simp [List.filter_append]
  let refCpu : Cpu := { (default : Cpu) with
    regs := ((Regs.set default .rdi (e.cpu.regs.get .rsp - 136#64)).set .rsi (addr a.digest)).set .rsp (e.cpu.regs.get .rsp - 144#64) }
  have hAllWrites : dataBytes e true obs =
      ((writeAccesses (Crypto.X86_64.callEvents 0#64 refCpu ⟨24 + (a.byteCount m), 24, bytesAt m a.bytes (a.byteCount m)⟩)).flatMap
        (fun a => (toLanternDA a).addresses)).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
    rw [hobs_split, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
      hwrites_pre, hwritesRep, hwrites_mid, hsha_writes_eq, hwrites_post]
    simp only [List.nil_append, List.append_nil]
    have hwa := writeAccesses_callEvents_indep_base shaBase 0#64 sSha refCpu msg ⟨24 + (a.byteCount m), 24, bytesAt m a.bytes (a.byteCount m)⟩
      hrspSha' (by rw [hShaRdi']; simp [refCpu, rspFrame])
      (by rw [hShaRsi]; simp [refCpu]) hmsgOff (by rw [hmsgBytesSz]; exact (bytesAt_size m a.bytes (a.byteCount m)).symm)
    rw [hwa]
  -- Calls
  have hcalls_pre : calls e (observe s0 (trPre.map Prod.snd)) = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [trPre, List.map_cons, List.map_nil, observe, hs1, hsLength, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hcalls_rep : calls e (observe s9 (trRep.map Prod.snd)) = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    have hsnd := observe_mem_snd hx
    rw [List.mem_map] at hsnd
    rcases hsnd with ⟨p, hp, hpeq⟩
    rw [← hpeq]; exact (hncRep p hp).2
  have hcalls_mid : calls e (observe s10 (trMid.map Prod.snd)) = ["crypto_sha256"] := by
    have hcallName : callName e s12 (i51 disp) = some "crypto_sha256" := by
      unfold callName
      dsimp [i51]
      rw [show s12.rip + BitVec.ofNat 64 5 + disp = shaBase from hcallTarget, hCalleeName]
    unfold calls
    simp [trMid, observe, hs11, hs12, hcallName, callName_none_of_not_call e s10 i45 rfl,
      callName_none_of_not_call e s11 i48 rfl]
  have hcalls_sha : calls e (observe sSha (trSha.map Prod.snd)) = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    have hsnd := observe_mem_snd hx
    rw [List.mem_map] at hsnd
    rcases hsnd with ⟨p, hp, hpeq⟩
    rw [← hpeq]; exact resSha.noCalls p hp
  have hcalls_post : calls e (observe outSha (trPost.map Prod.snd) ++ observe s14 [i65]) = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [trPost, List.map_cons, List.map_nil, observe, hs13, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl) | rfl <;> rfl
  have hAllCalls : calls e obs = ["crypto_sha256"] := by
    rw [hobs_split, calls_append, calls_append, calls_append, calls_append,
      hcalls_pre, hcalls_rep, hcalls_mid, hcalls_sha, hcalls_post]
    simp
  -- Stack bound
  have hstack_pre : ∀ x ∈ observe s0 (trPre.map Prod.snd), (s0.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 656 := by
    intro x hx
    simp only [trPre, List.map_cons, List.map_nil, observe, hs1, hsLength, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [hs0_rsp]; bv_omega
    all_goals first
      | (rw [hrsp1, hs0_rsp]; bv_omega)
      | (rw [hrgLength .rsp (by decide), hrsp1, hs0_rsp]; bv_omega)
      | (rw [hrg2 .rsp (by decide), hrgLength .rsp (by decide), hrsp1, hs0_rsp]; bv_omega)
      | (rw [hrsp3, hs0_rsp]; dsimp [rspFrame]; bv_omega)
      | (rw [hrsp4, hs0_rsp]; dsimp [rspFrame]; bv_omega)
      | (rw [hrg5, hrsp4, hs0_rsp]; dsimp [rspFrame]; bv_omega)
      | (rw [hrg6 .rsp (by decide), hrg5, hrsp4, hs0_rsp]; dsimp [rspFrame]; bv_omega)
      | (rw [hrg7 .rsp (by decide), hrg6 .rsp (by decide), hrg5, hrsp4, hs0_rsp]; dsimp [rspFrame]; bv_omega)
      | (rw [hrg8 .rsp (by decide), hrg7 .rsp (by decide), hrg6 .rsp (by decide), hrg5, hrsp4, hs0_rsp]; dsimp [rspFrame]; bv_omega)
  have hstack_rep : ∀ x ∈ observe s9 (trRep.map Prod.snd), (s0.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 656 := by
    intro x hx
    rw [hspRep x hx, hrsp9, hs0_rsp]
    dsimp [rspFrame]
    bv_omega
  have hstack_mid : ∀ x ∈ observe s10 (trMid.map Prod.snd), (s0.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 656 := by
    intro x hx
    simp only [trMid, List.map_cons, List.map_nil, observe, hs11, hs12,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl
    · rw [hrsp10, hrsp9, hs0_rsp]; dsimp [rspFrame]; bv_omega
    · rw [hrg11 .rsp (by decide), hrsp10, hrsp9, hs0_rsp]; dsimp [rspFrame]; bv_omega
    · rw [hrsp12, hs0_rsp]; dsimp [rspFrame]; bv_omega
  have hstack_sha : ∀ x ∈ observe sSha (trSha.map Prod.snd), (s0.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 656 := by
    intro x hx
    have hmem_sp : x.1.regs.get .rsp ∈ Crypto.X86_64.stackTrace (trSha.map Prod.snd) sSha := by
      rw [stackTrace_eq_observe_rsp]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [htr_eq_sc] at hmem_sp
    obtain ⟨used, hused, heq⟩ := hSc.stackBound _ hmem_sp
    rw [heq, hrspSha', hs0_rsp]
    bv_omega
  have hstack_post : ∀ x ∈ observe outSha (trPost.map Prod.snd) ++ observe s14 [i65],
      (s0.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 656 := by
    intro x hx
    simp only [trPost, List.map_cons, List.map_nil, observe, hs13, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl) | rfl
    · rw [houtRsp, hs0_rsp]; dsimp [rspFrame]; bv_omega
    · rw [hrg13 .rsp (by decide), houtRsp, hs0_rsp]; dsimp [rspFrame]; bv_omega
    · rw [hrsp14', hs0_rsp]; bv_omega
  have hAllStack : stackUse e obs ≤ 656 := by
    apply stackUse_le_of_all
    intro x hx
    rw [hobs_split] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact hstack_pre x hx
          · exact hstack_rep x hx
        · exact hstack_mid x hx
      · exact hstack_sha x hx
    · exact hstack_post x hx
  -- Steps
  have hAllSteps : trFull.length = (a.byteCount m) + 17 + Crypto.X86_64.callSteps (a.byteCount m) := by
    simp only [trFull, List.length_append, List.length_cons, List.length_nil]
    rw [hlenRep, resSha.steps, hblBytes, bytesAt_size]
    simp only [trPre, trMid, trPost, List.length_cons, List.length_nil]
    omega
  -- Guarantees
  have platPre : Crypto.X86_64.platformState s9 = Crypto.X86_64.platformState s0 := by
    apply runPlatform hrunPre
    intro p hp u live
    simp only [trPre, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.bin .sub .q (.reg .rsp false) (.imm 136#64), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsi }), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.lea .q .rax { base := some .rsi, disp := 24#64 }, rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.mem { base := some .rsp }) (.reg .rax false), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.imm 24#64), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.mem { base := some .rsp, disp := 16#64 }) (.reg .rsi false), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.reg .r8 false) (.reg .rdx false), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.reg .rcx false) (.reg .rsi false), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.reg .rsi false) (.reg .rdi false), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.lea .q .rdi { base := some .rsp, disp := 24#64 }, rfl⟩
  have platMid : Crypto.X86_64.platformState sSha = Crypto.X86_64.platformState s10 := by
    apply runPlatform hrunMid
    intro p hp u live
    simp only [trMid, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.reg .rdi false) (.reg .rsp false), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.reg .rsi false) (.reg .r8 false), rfl⟩
    · exact directCallPlatform u _ live
  have platPost : Crypto.X86_64.platformState f = Crypto.X86_64.platformState outSha := by
    apply runPlatform hrunPost
    intro p hp u live
    simp only [trPost, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.bin .add .q (.reg .rsp false) (.imm 136#64), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.ret, rfl⟩
  have platSha : Crypto.X86_64.platformState outSha = Crypto.X86_64.platformState sSha := hout_eq_sc.symm ▸ hSc.platform
  have plat : Crypto.X86_64.platformState f = Crypto.X86_64.platformState e.cpu :=
    platPost.trans (platSha.trans (platMid.trans (platRep.trans platPre)))
  have pubEv : Crypto.X86_64.callEvents shaBase sSha msg =
      publicEvents shaBase (e.cpu.regs.get .rsp) a (a.byteCount m) :=
    callEvents_eq_of_public _ _ _ _ _ hrspSha' hShaRdi' hShaRsi hmsgOff
      (by rw [hmsgBytesSz];simp [ByteArray.size])
  have pcList : trFull.map Prod.fst =
      shortPCs e.base shaBase (e.cpu.regs.get .rsp) a (a.byteCount m) := by
    simp only [trFull,List.map_append,pcsRep,htrSha_eq,pubEv,List.map_map,trPre,trMid,trPost,
      List.map_cons,List.map_nil,hrip0,hrip1',hripLength',hrip2',hrip3',hrip4',hrip5',hrip6',hrip7',
      hrip8',hrip10,hrip11',hrip12',houtRip,hrip13',hrip14',shortPCs,s0]
    rfl
  have accSha : accessList (observe sSha (trSha.map Prod.snd)) =
      (publicEvents shaBase (e.cpu.regs.get .rsp) a (a.byteCount m)).flatMap (fun ev => ev.2.2.map toLanternDA) := by
    have hmap : trSha.map Prod.snd = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => ev.2.1) := by
      rw [htrSha_eq,List.map_map];rfl
    rw [hmap,observed_accessList hObs,pubEv]
  have accPre : accessList (observe s0 (trPre.map Prod.snd)) =
      [⟨false,addr a.length,8⟩,⟨true,rspFrame,8⟩,⟨true,rspFrame+8,8⟩,⟨true,rspFrame+16,8⟩] := by
    simp [trPre,observe,hs1,hsLength,hs2,hs3,hs4,hs5,hs6,hs7,hs8,accessList,accessOf,dataAccesses,
      operandAccess,Ea.addr,Ea.offset,hlengthArg,hrsp2,hrsp3,hrsp4,Size.bytes]
  have accMid : accessList (observe s10 (trMid.map Prod.snd)) = [⟨true,rspFrame-8,8⟩] := by
    simp [trMid,observe,hs11,hs12,accessList,accessOf,dataAccesses,operandAccess,i51,hrsp12]
  have accList : accessList obs = shortAccess shaBase (e.cpu.regs.get .rsp) a (a.byteCount m) := by
    have app (l r : List (Cpu × Instr)) : accessList (l++r) = accessList l ++ accessList r := List.flatMap_append
    rw [hobs_split,app,app,app,app,accPre,accRep,accMid,accSha]
    simp [shortAccess,trPost,observe,accessList,accessOf,dataAccesses,operandAccess,hrsp14',rspFrame,hs0_rsp]
  refine ⟨trFull, f, hrunFull, hclFull, ?_, ?_, hlf, plat, pcList, accList, hAllReads, hAllWrites, hAllCalls, rfl, hAllSteps⟩
  · refine
      { result := ?_
        writes := ?_
        reads := ?_
        unchanged := ?_
        rollback := fun h _ _ => absurd (by simp [project, hrgf .rax (by decide), hrg14 .rax (by decide), hrax13]) h
        noFailedEffects := fun h => absurd (by simp [project, hrgf .rax (by decide), hrg14 .rax (by decide), hrax13]) h
        calls := ?_
        stack := ?_
        steps := ?_
        effects := rfl }
    · -- result
      refine ⟨?_, ?_⟩
      · simp [project, hrgf .rax (by decide), hrg14 .rax (by decide), hrax13]; rfl
      · change HoldsBytes f.mem.read a.digest (sha256Digest m a)
        have hmem_eq : f.mem.read = outSha.mem.read := by
          rw [hmemf, hmem14, hmem13]
        rw [hmem_eq]
        have hd := resSha.digest
        rwa [hblBytes] at hd
    · -- writes
      intro p hp
      dsimp only [project] at hp
      change p ∈ dataBytes e true obs at hp
      rw [hobs_split, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hwrites_pre, hwritesRep, hwrites_mid, hwrites_post] at hp
      simp only [List.nil_append, List.append_nil] at hp
      exact Or.inl (hsha_writes_mem p hp)
    · -- reads
      intro p hp
      dsimp only [project] at hp
      change p ∈ dataBytes e false obs at hp
      rw [hAllReads, List.mem_filter] at hp
      rcases hp with ⟨hp, _⟩
      rcases List.mem_append.mp hp with hp | hp
      · simp only [List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        rw [← addr_add_any a.length j]
        exact Or.inl (Or.inr (within_of_add hLengthFits hj))
      · simp only [List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        rw [← addr_add_any a.bytes j]
        exact Or.inl (Or.inl (within_of_add hBytesFits hj))
    · -- unchanged
      intro p hnw _ hns
      change f.mem.read p = m p
      have hnot_sub : ∀ (lo len : Nat), (e.cpu.regs.get .rsp).toNat - 648 ≤ lo →
          lo + len ≤ (e.cpu.regs.get .rsp).toNat + 8 → ¬Within lo len p := by
        intro lo len hlo hhi ⟨h1, h2⟩
        exact hns (stack_of_sub_range e hbound hStackFits p (by omega) (by omega))
      have hn_dig : ¬Within a.digest 32 p := hnw
      have hn_shaStack : ¬Within (rspFrame.toNat - 512) 512 p :=
        hnot_sub _ _ (by rw [hrspFrame_nat]; omega) (by rw [hrspFrame_nat]; omega)
      have hn1 : ¬Within (rspFrame.toNat - 8) 8 p :=
        hnot_sub _ _ (by rw [hrspFrame_nat]; omega) (by rw [hrspFrame_nat]; omega)
      have hn2 : ¬Within (rspFrame.toNat + 24) (a.byteCount m) p :=
        hnot_sub _ _ (by rw [hrspFrame_nat]; omega) (by rw [hrspFrame_nat]; omega)
      have hn3 : ¬Within (rspFrame.toNat + 16) 8 p :=
        hnot_sub _ _ (by rw [hrspFrame_nat]; omega) (by rw [hrspFrame_nat]; omega)
      have hn4 : ¬Within (rspFrame.toNat + 8) 8 p :=
        hnot_sub _ _ (by rw [hrspFrame_nat]; omega) (by rw [hrspFrame_nat]; omega)
      have hn5 : ¬Within (rspFrame.toNat + 0) 8 p :=
        hnot_sub _ _ (by rw [hrspFrame_nat]; omega) (by rw [hrspFrame_nat]; omega)
      rw [hmemf, hmem14, hmem13, houtPres_outside p hn_dig hn_shaStack,
        hpresSha p hn1, hmem12, hmem11, hpresRep p hn2,
        hmem9, hmem8, hmem7, hmem6, hpres5 p hn3, hpres4 p hn4, hpres3 p hn5,
        hmem2, hmemLength, hmem1, hadm.memory]
    · -- calls
      intro c hc
      dsimp only [project] at hc
      change c ∈ calls e obs at hc
      rw [hAllCalls] at hc
      simpa [spec, Sha256Short.spec] using hc
    · -- stack
      dsimp only [project, spec]
      exact hAllStack
    · -- steps
      dsimp only [project, stepBound]
      exact Nat.le_of_eq hAllSteps
  · -- Returned
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hripf, hretSlot_pres]
    · rw [hrspf, hrsp14']; rfl
    · intro g hg
      have hne_rsp : g ≠ .rsp := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne_rax : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne_r8 : g ≠ .r8 := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne_rcx : g ≠ .rcx := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne_rsi : g ≠ .rsi := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hne_rdi : g ≠ .rdi := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      rw [hrgf g hne_rsp, hrg14 g hne_rsp, hrg13 g hne_rax, resSha.calleeSaved g hg,
        hrgSha g hne_rsp, hrg12 g hne_rsi, hrg11 g hne_rdi, hcs10 g hg,
        hrg9 g hne_rdi, hrg8 g hne_rsi, hrg7 g hne_rcx, hrg6 g hne_r8,
        hrg5, hrg4, hrg3, hrg2 g hne_rax, hrgLength g hne_rsi, hrg1 g hne_rsp]
    · exact (congrArg Flags.df hflf).trans (hdf14.trans (hdf13.trans houtDf))

theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 656) :
    ∃ tr f,
      Run e.fetch e.cpu tr f ∧
      closes 0 tr = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) ∧
      Returned e f ∧
      (project e f tr).reads =
        (((List.range 8).map (fun j => addr (a.length + j))) ++
          ((List.range (a.byteCount m)).map (fun j => addr (a.bytes + j)))).filter
          (fun p => !decide (stack e p) && !decide (Contract.code e p)) ∧
      (project e f tr).writes =
        ((writeAccesses (Crypto.X86_64.callEvents 0#64
          { (default : Cpu) with
            regs := ((Regs.set default .rdi (e.cpu.regs.get .rsp - 136#64)).set .rsi (addr a.digest)).set .rsp (e.cpu.regs.get .rsp - 144#64) }
          ⟨24 + (a.byteCount m), 24, bytesAt m a.bytes (a.byteCount m)⟩)).flatMap (fun a => (toLanternDA a).addresses)).filter
          (fun p => !decide (stack e p) && !decide (Contract.code e p)) ∧
      (project e f tr).calls = ["crypto_sha256"] ∧
      (project e f tr).effects = [] ∧
      (project e f tr).steps = (a.byteCount m) + 17 + Crypto.X86_64.callSteps (a.byteCount m) := by
  rcases hfix with ⟨off,valid,fit,base,h⟩
  obtain ⟨tr,f,run,cl,g,ret,_,_,_,_,rest⟩ := runPreserved base e m a hent ⟨off,valid,fit,h⟩ hadm hbound
  exact ⟨tr,f,run,cl,g,ret,rest⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨tr, f, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f tr, tr, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩ hpub hmemPublic hex1 hex2
  have hcount := public_byteCount hent1.2.2.2.2.2.2.2.1 (fun p hp => hmemPublic p hp (by simp [spec, Sha256Short.spec]))
  obtain ⟨tr1, f1', hrun1, hcl1, _, _, hrd1, hwr1, hcalls1, heff1, hsteps1⟩ :=
    eval_fn e1 m1 a hent1 hfix1 hadm1 hb1
  obtain ⟨tr2, f2', hrun2, hcl2, _, _, hrd2, hwr2, hcalls2, heff2, hsteps2⟩ :=
    eval_fn e2 m2 a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨tr1', hr1', hc1', hp1⟩
  rcases hex2 with ⟨tr2', hr2', hc2', hp2⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr2' hc2'
  rcases hpub with ⟨hbase, htext, _, hbd, _, hrsp, _, _⟩
  have hst : ∀ p, stack e1 p ↔ stack e2 p := fun p => by simp only [stack, stackLow, hrsp, hbd]
  have hcd : ∀ p, Contract.code e1 p ↔ Contract.code e2 p := fun p => by simp only [Contract.code, hbase, htext]
  rw [hp1, hp2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrd1, hrd2, ← hcount]
    refine congrArg (fun f => List.filter f _) (funext fun p => ?_)
    by_cases hs : stack e1 p <;> by_cases hc : Contract.code e1 p
    · simp [hs, hc, (hst p).mp hs, (hcd p).mp hc]
    · simp [hs, hc, (hst p).mp hs, mt (hcd p).mpr hc]
    · simp [hs, hc, mt (hst p).mpr hs, (hcd p).mp hc]
    · simp [hs, hc, mt (hst p).mpr hs, mt (hcd p).mpr hc]
  · rw [hwr1, hwr2, ← hcount]
    have hwa :
        writeAccesses (Crypto.X86_64.callEvents 0#64
          { (default : Cpu) with
            regs := ((Regs.set default .rdi (e1.cpu.regs.get .rsp - 136#64)).set .rsi (addr a.digest)).set .rsp (e1.cpu.regs.get .rsp - 144#64) }
          ⟨24 + (a.byteCount m1), 24, bytesAt m1 a.bytes (a.byteCount m1)⟩) =
        writeAccesses (Crypto.X86_64.callEvents 0#64
          { (default : Cpu) with
            regs := ((Regs.set default .rdi (e2.cpu.regs.get .rsp - 136#64)).set .rsi (addr a.digest)).set .rsp (e2.cpu.regs.get .rsp - 144#64) }
          ⟨24 + (a.byteCount m1), 24, bytesAt m2 a.bytes (a.byteCount m1)⟩) :=
      writeAccesses_callEvents_indep_base 0#64 0#64 _ _ _ _
        (by simp [Regs.get_set_same, hrsp])
        (by simp [Regs.get_set_same, Regs.get_set_ne, hrsp])
        (by simp [Regs.get_set_same, Regs.get_set_ne])
        rfl (by simp [bytesAt_size])
    rw [hwa]
    refine congrArg (fun f => List.filter f _) (funext fun p => ?_)
    by_cases hs : stack e1 p <;> by_cases hc : Contract.code e1 p
    · simp [hs, hc, (hst p).mp hs, (hcd p).mp hc]
    · simp [hs, hc, (hst p).mp hs, mt (hcd p).mpr hc]
    · simp [hs, hc, mt (hst p).mpr hs, (hcd p).mp hc]
    · simp [hs, hc, mt (hst p).mpr hs, mt (hcd p).mpr hc]
  · rw [hcalls1, hcalls2]
  · rw [heff1, heff2]
  · rw [hsteps1, hsteps2, ← hcount]

section Witness

private def wBase : Val := 0x100000#64
private def wShaBase : Val := 0x101000#64
private def wDisp : Val := wShaBase - (wBase + 59#64)
private def wTextSize : Nat := 0x1000 + 1200
private def wRsp : Val := 0x300008#64
private def wRet : Val := 0x400000#64
private def wArgs : Args := ⟨0x200000, 0x200200, 0x200100⟩
private def wShaBytes : ByteArray := ByteArray.mk Crypto.X86_64.image

private theorem wShaBytes_size : wShaBytes.size = 1200 := by
  change Crypto.X86_64.image.size = 1200
  exact shaImage_size

private theorem wShaBytes_getElem (i : Nat) (hi : i < 1200) :
    wShaBytes[i]'(by rw [wShaBytes_size]; exact hi) = Crypto.X86_64.image[i]'(by rw [shaImage_size]; exact hi) :=
  rfl

private theorem canon_lt47 (x : Val) (hlt : x.toNat < 2 ^ 47) : canonical x = true := by
  have hsh : x >>> 47 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    rfl
  simp [canonical, hsh]

private def mkDualCodeMem (b1 : Val) (c1 : ByteArray) (b2 : Val) (c2 : ByteArray) : Mem :=
  { bytes :=
      (List.finRange c1.size).map (fun j => (b1 + BitVec.ofNat 64 j.val, BitVec.ofNat 8 c1[j.val].toNat)) ++
      (List.finRange c2.size).map (fun j => (b2 + BitVec.ofNat 64 j.val, BitVec.ofNat 8 c2[j.val].toNat)) }

private theorem find?_finRange_bytes_mem {c : ByteArray} {b : Val}
    (hfit : b.toNat + c.size ≤ 2 ^ 64)
    (l : List (Fin c.size)) (k : Fin c.size) (hk : k ∈ l) :
    (l.map fun i => (b + BitVec.ofNat 64 i.val, BitVec.ofNat 8 c[i.val].toNat)).find?
      (fun p => p.1 == b + BitVec.ofNat 64 k.val) =
      some (b + BitVec.ofNat 64 k.val, BitVec.ofNat 8 c[k.val].toNat) := by
  induction l with
  | nil => cases hk
  | cons a as ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases heq : a = k
    · subst heq; simp
    · have hne : (b + BitVec.ofNat 64 a.val == b + BitVec.ofNat 64 k.val) = false := by
        rw [beq_eq_false_iff_ne]
        intro haddr
        apply heq; apply Fin.ext
        have ht := congrArg BitVec.toNat ((BitVec.add_right_inj b).mp haddr)
        have ha : a.val < 2 ^ 64 := by have := a.isLt; omega
        have hk' : k.val < 2 ^ 64 := by have := k.isLt; omega
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk'] at ht
        exact ht
      rw [hne]
      exact ih (List.mem_of_ne_of_mem (Ne.symm heq) hk)

private theorem mkDualCodeMem_bytesLoaded :
    bytesLoaded (linkedBytes wDisp) wBase
      ((mkDualCodeMem wBase (linkedBytes wDisp) wShaBase wShaBytes).writeSize .q wRsp wRet) := by
  have hfit1 : wBase.toNat + (linkedBytes wDisp).size ≤ 2 ^ 64 := by
    rw [linkedBytes_size]; decide
  have hload0 : bytesLoaded (linkedBytes wDisp) wBase
      (mkDualCodeMem wBase (linkedBytes wDisp) wShaBase wShaBytes) := by
    refine ⟨hfit1, fun k => ⟨?_, ?_⟩⟩
    · have hk : k.val < 69 := by simpa [linkedBytes_size] using k.isLt
      have hk64 : k.val < 2 ^ 64 := by omega
      apply canon_lt47
      have h0 : (0x100000#64 : Val).toNat = 0x100000 := rfl
      change (0x100000#64 + BitVec.ofNat 64 k.val).toNat < 2 ^ 47
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [Mem.read, mkDualCodeMem, List.find?_append]
      rw [find?_finRange_bytes_mem hfit1 _ k (List.mem_finRange k)]
      simp
  apply bytesLoaded_preserved _ _ _ _ hload0
  intro p hp
  have hwr_eq : wRsp = addr wRsp.toNat := rfl
  rw [Mem.writeSize, Size.bytes, hwr_eq]
  apply writeSize_q_unchanged _ wRsp.toNat wRet (by unfold Fits; decide)
  rintro ⟨h1, h2⟩
  have hlt : (p - wBase).toNat < 69 := by simpa [linkedBytes_size] using hp
  change (p - 0x100000#64).toNat < 69 at hlt
  change (0x300008#64 : Val).toNat ≤ p.toNat at h1
  change p.toNat < (0x300008#64 : Val).toNat + 8 at h2
  bv_omega

private theorem mkDualCodeMem_imageLoaded :
    Crypto.X86_64.ImageLoaded wShaBase
      ((mkDualCodeMem wBase (linkedBytes wDisp) wShaBase wShaBytes).writeSize .q wRsp wRet) := by
  have hfit1 : wBase.toNat + (linkedBytes wDisp).size ≤ 2 ^ 64 := by
    rw [linkedBytes_size]; decide
  have hfit2 : wShaBase.toNat + wShaBytes.size ≤ 2 ^ 64 := by
    have hs0 : wShaBase.toNat = 0x101000 := rfl
    rw [hs0, wShaBytes_size]; decide
  have hload0 : Crypto.X86_64.ImageLoaded wShaBase
      (mkDualCodeMem wBase (linkedBytes wDisp) wShaBase wShaBytes) := by
    intro i hi
    have hi1200 : i < 1200 := by rw [← shaImage_size]; exact hi
    have hi' : i < wShaBytes.size := by rw [wShaBytes_size]; exact hi1200
    let k : Fin wShaBytes.size := ⟨i, hi'⟩
    simp only [Mem.read, mkDualCodeMem, List.find?_append]
    have hnone : ((List.finRange (linkedBytes wDisp).size).map
        (fun j => (wBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (linkedBytes wDisp)[j.val].toNat))).find?
        (fun p => p.1 == wShaBase + BitVec.ofNat 64 i) = none := by
      rw [List.find?_eq_none]
      rintro ⟨a, v⟩ hm hbeq
      simp only [List.mem_map, List.mem_finRange, true_and] at hm
      rcases hm with ⟨j, hj⟩
      have ha : a = wBase + BitVec.ofNat 64 j.val := congrArg Prod.fst hj.symm
      rw [beq_iff_eq] at hbeq
      rw [ha] at hbeq
      have hj66 : j.val < 69 := by simpa [linkedBytes_size] using j.isLt
      have hj64 : j.val < 2 ^ 64 := by omega
      have hi64 : i < 2 ^ 64 := by omega
      have hb0 : (wBase : Val).toNat = 0x100000 := rfl
      have hs0 : (wShaBase : Val).toNat = 0x101000 := rfl
      have heq := congrArg BitVec.toNat hbeq
      rw [BitVec.toNat_add, BitVec.toNat_add, hb0, hs0,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hj64, Nat.mod_eq_of_lt hi64,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
      omega
    rw [hnone]
    rw [find?_finRange_bytes_mem hfit2 (List.finRange wShaBytes.size) k (List.mem_finRange k)]
    have helem : (wShaBytes[k.val]).toNat = (Crypto.X86_64.image[i]!).toNat := by
      rw [getElem!_pos Crypto.X86_64.image i hi]
      exact congrArg UInt8.toNat (wShaBytes_getElem i hi1200)
    simp [helem]
  apply imageLoaded_preserved _ _ _ (by rw [shaImage_size]; decide) hload0
  intro p hp
  have hwr_eq : wRsp = addr wRsp.toNat := rfl
  rw [Mem.writeSize, Size.bytes, hwr_eq]
  apply writeSize_q_unchanged _ wRsp.toNat wRet (by unfold Fits; decide)
  rintro ⟨h1, h2⟩
  have hs0 : wShaBase.toNat = 0x101000 := rfl
  have hr0 : (0x300008#64 : Val).toNat = 0x300008 := rfl
  have hlt1 : 0x101000 ≤ p.toNat := by rw [← hs0]; exact hp.1
  have hlt2 : p.toNat < 0x101000 + 1200 := by
    have := hp.2; dsimp only [Crypto.X86_64.imageRegion] at this; rw [hs0, shaImage_size] at this; exact this
  have h1' : 0x300008 ≤ p.toNat := by rw [← hr0]; exact h1
  have h2' : p.toNat < 0x300008 + 8 := by rw [← hr0]; exact h2
  omega

private def wMem : Mem :=
  (mkDualCodeMem wBase (linkedBytes wDisp) wShaBase wShaBytes).writeSize .q wRsp wRet

private def wCpu : Cpu :=
  { rip := wBase
    regs := (((Regs.set default .rsp wRsp).set .rdi (addr wArgs.bytes)).set .rsi (addr wArgs.length)).set .rdx (addr wArgs.digest)
    mem := wMem
    flags := { df := false }
    ms := none }

private def wFetch : Cpu → Option Instr :=
  fetchWithSha (fetchAt (linkedBytes wDisp) (instrAt wDisp) wBase) wShaBase

private def wEnv : Env :=
  { base := wBase
    textSize := wTextSize
    fetch := wFetch
    loaded := fun mem => bytesLoaded (linkedBytes wDisp) wBase mem ∧ Crypto.X86_64.ImageLoaded wShaBase mem
    valid := True
    calleeName := fun p => if p = wShaBase then "crypto_sha256" else ""
    cpu := wCpu
    authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
    bound := 656
    entryOffset := 0 }

private def wMemory : Lantern.Reference.Memory := fun p => wMem.read p

private theorem wCount : wArgs.byteCount wMemory = 0 := by decide +kernel

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_⟩
  · change entry wMemory wArgs
    unfold entry
    rw [wCount]
    unfold Fits Apart wArgs
    decide
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨rfl, rfl, by decide, wShaBase, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
      · dsimp only [wEnv]
        have h2 : wBase.toNat = 0x100000 := rfl
        have h3 : wShaBase.toNat = 0x101000 := rfl
        omega
      · dsimp only [wEnv]
        have h3 : wBase.toNat = 0x100000 := rfl
        have h4 : wShaBase.toNat = 0x101000 := rfl
        have h5 : wTextSize = 0x1000 + 1200 := rfl
        rw [shaImage_size]; omega
      · intro p hp
        apply canon_lt47
        have hs0 : wShaBase.toNat = 0x101000 := rfl
        have h1 : 0x101000 ≤ p.toNat := by rw [← hs0]; exact hp.1
        have h2 : p.toNat < 0x101000 + 1200 := by
          have := hp.2; dsimp only [Crypto.X86_64.imageRegion] at this; rw [hs0, shaImage_size] at this; exact this
        omega
    · refine
        { valid := trivial
          loaded := ⟨mkDualCodeMem_bytesLoaded, mkDualCodeMem_imageLoaded⟩
          live := rfl
          pc := by change wBase = wBase + 0#64; simp
          memory := fun _ => rfl
          argCount := by simp [argsList]
          argFit := by simp [argsList, wArgs]
          argValues := ?_
          direction := rfl
          aligned := by decide
          stackFits := by decide
          returnCanonical := ?_
          stackApart := ?_
          dataApart := ?_
          codePerm := fun _ _ => ⟨trivial, trivial⟩
          stackPerm := fun _ _ => ⟨trivial, trivial⟩
          readPerm := fun _ _ => trivial
          writePerm := fun _ _ => ⟨trivial, trivial⟩ }
      · intro i hi
        simp only [argsList, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp [wEnv, wCpu, sysvArgRegs, argsList, Regs.get, Regs.set]
      · have hret_read : wMem.readSize .q wRsp = wRet := by
          apply BitVec.eq_of_toNat_eq
          have h1 : (wMem.readSize .q (addr wRsp.toNat)).toNat = u64At wMem.read wRsp.toNat :=
            readSize_q_u64At wMem wMem.read wRsp.toNat (fun _ => rfl) (by unfold Fits; decide)
          have h2 : u64At wMem.read wRsp.toNat = wRet.toNat := by
            unfold u64At wMem Mem.writeSize Size.bytes
            exact readLE_write8 _ wRsp.toNat wRet (by unfold Fits; decide)
          change (wMem.readSize .q (addr wRsp.toNat)).toNat = wRet.toNat
          exact h1.trans h2
        change canonical (wMem.readSize .q wRsp) = true
        rw [hret_read]
        decide
      · intro p hstk
        change (p - (wRsp + 8#64 - 656#64)).toNat < 656 at hstk
        have hp_range : 0x2ffd80 ≤ p.toNat ∧ p.toNat < 0x300010 := by
          change (p - (0x300008#64 + 8#64 - 656#64)).toNat < 656 at hstk
          bv_omega
        refine ⟨?_, ?_, ?_⟩
        · intro hcd
          change (p - wBase).toNat < wTextSize at hcd
          change (p - 0x100000#64).toNat < 0x1000 + 1200 at hcd
          bv_omega
        · change ¬(Within wArgs.bytes (wArgs.byteCount wMemory) p ∨ Within wArgs.length 8 p)
          rw [wCount]
          unfold Within wArgs
          dsimp only
          omega
        · change ¬Within wArgs.digest 32 p
          unfold Within wArgs; dsimp only; omega
      · intro p hw hcd
        change Within wArgs.digest 32 p at hw
        unfold Within wArgs at hw; dsimp only at hw
        change (p - wBase).toNat < wTextSize at hcd
        change (p - 0x100000#64).toNat < 0x1000 + 1200 at hcd
        bv_omega
    · rfl

end Lantern.Proofs.X86_64.lantern_sha256_short

namespace Lantern.X86_64.lantern_sha256_short

abbrev machine : Lantern.Contract.Machine Lantern.Reference.Sha256Short.Args :=
  Lantern.Proofs.X86_64.lantern_sha256_short.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.Sha256Short.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_sha256_short.stepBound

abbrev equal :
    Lantern.Reference.Sha256Short.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_sha256_short.equal

abbrev publicTrace :
    Lantern.Reference.Sha256Short.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_sha256_short.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.Sha256Short.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_sha256_short.nonVacuity

end Lantern.X86_64.lantern_sha256_short
