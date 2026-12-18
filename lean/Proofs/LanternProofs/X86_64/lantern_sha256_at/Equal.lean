import LanternProofs.X86_64.lantern_sha256_at.Guards
import LanternReference.Sha256At
import LanternModels.X86_64.lantern_sha256_atImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.CryptoCall
import Proofs.X86_64.TraceSafety
import Proofs.X86_64.TraceLength
import Proofs.X86_64.Digest

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal equivalence (`equal`),
public-trace non-interference (`publicTrace`), and non-vacuity (`nonVacuity`) proofs for
`lantern_sha256_at` (`gloas..gloas` × `mainnet`/`minimal`, 70 bytes), composing with
`Lantern.Proofs.X86_64.CryptoCall.sha256_call` (`crypto_sha256`).
-/
namespace Lantern.Proofs.X86_64.lantern_sha256_at

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_sha256_at
open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Reference.Sha256At
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.CryptoCall

abbrev spec := Lantern.Reference.Sha256At.spec

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  21 + Crypto.X86_64.callSteps a.length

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

private abbrev iLoad : Instr := ⟨.mov .q (.reg .rdx false) (.mem {base := some .rsi}), 3⟩
private abbrev iJump : Instr := ⟨.jmp (.rel 5#64), 2⟩

private abbrev i0  : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 8#64), 4⟩
private abbrev i4  : Instr := ⟨.mov .q (.reg .rax false) (.reg .rsi false), 3⟩
private abbrev i7  : Instr := ⟨.bin .sub .q (.reg .rax false) (.reg .rdi false), 3⟩
private abbrev i14 : Instr := ⟨.mov .q (.mem { base := some .rdi }) (.reg .r8 false), 3⟩
private abbrev i17 : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := 8#64 }) (.reg .rax false), 4⟩
private abbrev i21 : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := 16#64 }) (.reg .rdx false), 4⟩
private abbrev i25 : Instr := ⟨.mov .q (.reg .rsi false) (.reg .rcx false), 3⟩
private def i28 (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev i33 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 8#64), 4⟩
private abbrev i37 : Instr := ⟨.ret, 1⟩

abbrev instrAt := Linked.instrAt
abbrev linkedBytes := Linked.relocatedBytes

private theorem linkedBytes_size (disp : Val) : (linkedBytes disp).size = 70 :=
  Array.size_ofFn

private theorem instrAt_lt {disp : Val} {n : Nat} {i : Instr} (h : instrAt disp n = some i) :
    70 ≤ n → False := by
  intro hge
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
  simp [Linked.instrAt] at h

private theorem fetchAt_localOnly (disp : Val) (base : Val) (s : Cpu)
    (h : 70 ≤ (s.rip - base).toNat) :
    fetchAt (linkedBytes disp) (instrAt disp) base s = none := by
  unfold fetchAt
  dsimp only
  cases hi : instrAt disp (s.rip - base).toNat with
  | none => rfl
  | some ins => exact absurd hi (fun h' => instrAt_lt h' h)

def shaOffset (e : Env) : Nat := e.textSize - 1200

def shaAddress (e : Env) : Val := e.base + BitVec.ofNat 64 (shaOffset e)

def callDisp (e : Env) : Val := Linked.rel32 (shaAddress e) e.base

def HasImage (e : Env) : Prop :=
  e.entryOffset = 0 ∧
  e.valid = True ∧
  e.base.toNat + e.textSize ≤ 2 ^ 64 ∧
  70 ≤ shaOffset e ∧
  callDisp e = shaAddress e - (e.base + 58#64) ∧
  e.calleeName (shaAddress e) = "crypto_sha256" ∧
  (∀ p, (Crypto.X86_64.imageRegion (shaAddress e)).Contains p → canonical p = true) ∧
  e.fetch = fetchWithSha (fetchAt (linkedBytes (callDisp e)) (instrAt (callDisp e)) e.base) (shaAddress e) ∧
  e.loaded = (fun mem => bytesLoaded (linkedBytes (callDisp e)) e.base mem ∧
    Crypto.X86_64.ImageLoaded (shaAddress e) mem)

def fixEnv (e : Env) : Prop :=
  HasImage e

private def ReturnedWithPlatform (e : Env) (f : Cpu) : Prop :=
  Returned e f ∧ Crypto.X86_64.platformState f = Crypto.X86_64.platformState e.cpu

def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv with
    returned := ReturnedWithPlatform }

/-! ## Address, Stack & Memory Helpers -/

private theorem addr_sub_eq (a : Val) (k : Nat) (hk : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have ha := a.isLt
  have hk64 : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  have h1 : 2 ^ 64 - k + a.toNat = 2 ^ 64 + (a.toNat - k) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem stack_low_eq (rsp : Val) (hrsp : 528 ≤ rsp.toNat + 8 ∧ rsp.toNat + 8 ≤ 2 ^ 64) :
    (rsp + 8 - 528#64).toNat = rsp.toNat + 8 - 528 := by
  have hrsp_ge : 520 ≤ rsp.toNat := by omega
  have h8 : rsp + 8 - 528#64 = rsp - 520#64 := by bv_omega
  rw [h8, addr_sub_eq rsp 520 hrsp_ge]
  omega

private theorem stack_iff (e : Env) (hb : e.bound = 528)
    (hrsp : 528 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (p : Val) :
    stack e p ↔
      (e.cpu.regs.get .rsp).toNat + 8 - 528 ≤ p.toNat ∧
      p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  unfold stack stackLow
  rw [hb]
  let lo := e.cpu.regs.get .rsp + 8 - 528#64
  have hlo : lo.toNat = (e.cpu.regs.get .rsp).toNat + 8 - 528 :=
    stack_low_eq (e.cpu.regs.get .rsp) hrsp
  have hfit : lo.toNat + 528 ≤ 2 ^ 64 := by rw [hlo]; omega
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

private theorem stack_of_sub_range (e : Env) (hbd : e.bound = 528)
    (hf : 528 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (p : Val) (hlo : (e.cpu.regs.get .rsp).toNat - 520 ≤ p.toNat)
    (hhi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : stack e p := by
  rw [stack_iff e hbd hf]; omega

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

private theorem caller_fetch_of_loaded {disp : Val} (base shaBase : Val) (s : Cpu) (off : Nat) (i : Instr)
    (hload : bytesLoaded (linkedBytes disp) base s.mem)
    (hrip : s.rip = base + BitVec.ofNat 64 off)
    (hinstr : instrAt disp off = some i)
    (hfit : off + i.len ≤ 70) :
    fetchWithSha (fetchAt (linkedBytes disp) (instrAt disp) base) shaBase s = some i := by
  have hf : fetchAt (linkedBytes disp) (instrAt disp) base s = some i :=
    fetchAt_of_loaded (linkedBytes disp) (instrAt disp) base s off i hload hrip hinstr
      (by rw [linkedBytes_size]; exact hfit) (by have := hload.1; rw [linkedBytes_size] at this; omega)
  simp [fetchWithSha, hf]

/-! ## Exact Instruction Step Lemmas -/

private theorem mk_step (i : Instr) (s : Cpu) : ∃ s' : Cpu, X86.step i s = s' := ⟨_, rfl⟩

private theorem run_cons_step {fetch : Cpu → Option Instr} {s s' f : Cpu} {i : Instr}
    {tr : List (Val × Instr)} (hl : s.ms = none) (hf : fetch s = some i)
    (hs : X86.step i s = s') (hr : Run fetch s' tr f) :
    Run fetch s ((s.rip, i) :: tr) f :=
  .step hl hf (hs.symm ▸ hr)

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i0 s
    s1.ms = none ∧ s1.rip = s.rip + 4#64 ∧
    s1.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.flags.df = s.flags.df ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hres : Flags.subResult .q (s.getReg .q .rsp) 8#64 = s.regs.get .rsp - 8#64 := by
    simp [Flags.subResult, getReg_q]
  have heq : X86.step i0 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) 8#64 s.flags)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hres]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, ?_, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.sub, Flags.fromResult]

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

private theorem step_i7 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i7 s
    s1.ms = none ∧ s1.rip = s.rip + 3#64 ∧
    s1.regs.get .rax = s.regs.get .rax - s.regs.get .rdi ∧
    (∀ g, g ≠ .rax → s1.regs.get g = s.regs.get g) ∧
    s1.flags.df = s.flags.df ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hres : Flags.subResult .q (s.getReg .q .rax) (s.getReg .q .rdi) =
      s.regs.get .rax - s.regs.get .rdi := by
    simp [Flags.subResult, getReg_q]
  have heq : X86.step i7 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rax) (s.getReg .q .rdi) s.flags)).setReg .q .rax
        (s.regs.get .rax - s.regs.get .rdi)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hres]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, ?_, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.sub, Flags.fromResult]


private theorem step_loadLength (s : Cpu) (live : s.ms = none) :
    X86.step iLoad s =
      (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3#64) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

private theorem step_resume (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 2#64 + 5#64) = true) :
    X86.step iJump s = s.setRip (s.rip + 2#64 + 5#64) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, live]
  simp [X86.step, hstop, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, target]

private theorem step_i14 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i14 s
    s1.ms = none ∧ s1.rip = s.rip + 3#64 ∧
    s1.regs = s.regs ∧ s1.flags = s.flags ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rdi) (s.regs.get .r8) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i14 s =
      (s.writeMem .q (s.regs.get .rdi) (s.regs.get .r8)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, getReg_q, Ea.addr, Ea.offset]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i17 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i17 s
    s1.ms = none ∧ s1.rip = s.rip + 4#64 ∧
    s1.regs = s.regs ∧ s1.flags = s.flags ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rdi + 8#64) (s.regs.get .rax) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i17 s =
      (s.writeMem .q (s.regs.get .rdi + 8#64) (s.regs.get .rax)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, getReg_q, Ea.addr, Ea.offset]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i21 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i21 s
    s1.ms = none ∧ s1.rip = s.rip + 4#64 ∧
    s1.regs = s.regs ∧ s1.flags = s.flags ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rdi + 16#64) (s.regs.get .rdx) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i21 s =
      (s.writeMem .q (s.regs.get .rdi + 16#64) (s.regs.get .rdx)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, getReg_q, Ea.addr, Ea.offset]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i28 (disp : Val) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.rip + 5#64 + disp) = true) :
    let s1 := X86.step (i28 disp) s
    s1.ms = none ∧ s1.rip = s.rip + 5#64 + disp ∧
    s1.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.flags = s.flags ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i28 disp) s =
      (((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + disp)) := by
    simp [i28, X86.step, hstop, Op.lockIllegal, Cpu.push, hcan, Cpu.setRip,
      Cpu.writeMem, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i33 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i33 s
    s1.ms = none ∧ s1.rip = s.rip + 4#64 ∧
    s1.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.flags.df = s.flags.df ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hres : Flags.addResult .q (s.getReg .q .rsp) 8#64 = s.regs.get .rsp + 8#64 := by
    simp [Flags.addResult, getReg_q]
  have heq : X86.step i33 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 8#64 s.flags)).setReg .q .rsp
        (s.regs.get .rsp + 8#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, hres]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, ?_, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.add, Flags.fromResult]

private theorem step_i37 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s1 := X86.step i37 s
    s1.ms = none ∧ s1.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s1.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.flags = s.flags ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i37 s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

/-! ## Trace & DataWithin Bridges -/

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

private theorem dataWithin_read_mem (e : Env) (readPred writePred : Val → Prop)
    (events : List Crypto.X86_64.Event)
    (hdw : Crypto.X86_64.DataWithin readPred writePred events)
    {p : Val}
    (hp : p ∈ events.flatMap (fun ev =>
      (((ev.2.2.filter (·.write == false)).flatMap (fun a => (toLanternDA a).addresses)).filter
        fun q => !decide (stack e q) && !decide (Contract.code e q)))) :
    readPred p := by
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at hp
  rcases hp with ⟨ev, hev, ⟨a, ⟨ha, hw⟩, haddr⟩, _⟩
  have hp_db : Crypto.X86_64.DataByte a p := by
    simp only [toLanternDA, DataAccess.addresses, List.mem_map, List.mem_range] at haddr
    rcases haddr with ⟨j, hj, rfl⟩
    exact ⟨j, hj, rfl⟩
  have hres := hdw ev hev a ha p hp_db
  simpa [hw] using hres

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

private theorem dataBytes_eq_callEvents (e : Env) (w : Bool) (events : List Crypto.X86_64.Event) :
    events.flatMap (fun ev =>
      (((ev.2.2.filter (·.write == w)).flatMap (fun a => (toLanternDA a).addresses)).filter
        fun p => !decide (stack e p) && !decide (Contract.code e p))) =
    ((events.flatMap (fun ev => ev.2.2.filter (·.write == w))).flatMap
      (fun a => (toLanternDA a).addresses)).filter
      fun p => !decide (stack e p) && !decide (Contract.code e p) := by
  induction events with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.filter_append]
    rw [ih]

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

private def preTrace (e : Env) : List (Val × Instr) :=
  [(e.base + 0#64, i0), (e.base + 4#64, Linked.asmRR .r8 .rdi),
   (e.base + 7#64, Linked.asmRR .rdi .rdx), (e.base + 10#64, iLoad),
   (e.base + 13#64, Linked.asmRR .rsi .r8), (e.base + 16#64, Linked.asmRR .r8 .rdx),
   (e.base + 19#64, Guards.shiftLength), (e.base + 23#64, Guards.jumpLength),
   (e.base + 25#64, i4), (e.base + 28#64, i7),
   (e.base + 31#64, Linked.asmRR .r8 .rax), (e.base + 34#64, Guards.addSize),
   (e.base + 37#64, Guards.jumpSize)]

private def checkedTrace (e : Env) (a : Args) : List (Val × Instr) :=
  if a.length < 2 ^ 61 then preTrace e else (preTrace e).take 8

private def publicShaEventsAt (base rsp : Val) (a : Args) : List Crypto.X86_64.Event :=
  Crypto.X86_64.callEvents base
    { (default : Cpu) with
      regs := ((Regs.set default .rdi (addr a.header)).set .rsi (addr a.out)).set .rsp
        (rsp - 16#64) }
    ⟨byteListSize a, a.bytes - a.header, ByteArray.mk (Array.replicate a.length 0)⟩

private def publicShaEvents (e : Env) (a : Args) : List Crypto.X86_64.Event :=
  publicShaEventsAt (shaAddress e) (e.cpu.regs.get .rsp) a

private def successPCs (e : Env) (a : Args) : List Val :=
  (preTrace e).map Prod.fst ++ [e.base + 39#64, e.base + 42#64, e.base + 46#64,
    e.base + 50#64, e.base + 53#64] ++
  (publicShaEvents e a).map Prod.fst ++ [e.base + 58#64, e.base + 65#64, e.base + 69#64]

private def lengthAccess (a : Args) : DataAccess := ⟨false, addr a.lengthAddr, 8⟩

private def successAccesses (e : Env) (a : Args) : List DataAccess :=
  [lengthAccess a, ⟨true, addr a.header, 8⟩, ⟨true, addr (a.header + 8), 8⟩,
    ⟨true, addr (a.header + 16), 8⟩, ⟨true, e.cpu.regs.get .rsp - 16#64, 8⟩] ++
  (publicShaEvents e a).flatMap (fun ev => ev.2.2.map toLanternDA) ++
  [⟨false, e.cpu.regs.get .rsp, 8⟩]

private structure Prepared (e : Env) (a : Args) (s : Cpu) : Prop where
  run : Run e.fetch e.cpu (checkedTrace e a) s
  live : s.ms = none
  pc : s.rip = e.base + (if validSize a then 39#64 else 60#64)
  mem : s.mem = e.cpu.mem
  rsp : s.regs.get .rsp = e.cpu.regs.get .rsp - 8#64
  direction : s.flags.df = false
  preserve : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g
  header : validSize a → s.regs.get .rdi = addr a.header
  offset : validSize a → s.regs.get .rax = addr (a.bytes - a.header)
  count : validSize a → s.regs.get .rdx = addr a.length
  size : validSize a → s.regs.get .r8 = addr (byteListSize a)
  digest : validSize a → s.regs.get .rcx = addr a.out
  reads : dataBytes e false (observe e.cpu ((checkedTrace e a).map Prod.snd)) =
    (DataAccess.addresses ⟨false, addr a.lengthAddr, 8⟩).filter
      (fun p => !decide (stack e p) && !decide (Contract.code e p))
  writes : dataBytes e true (observe e.cpu ((checkedTrace e a).map Prod.snd)) = []
  raw : accessList (observe e.cpu ((checkedTrace e a).map Prod.snd)) = [lengthAccess a]
  calls : calls e (observe e.cpu ((checkedTrace e a).map Prod.snd)) = []
  stack : ∀ x ∈ observe e.cpu ((checkedTrace e a).map Prod.snd),
    (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 16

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
    Crypto.X86_64.platformState (X86.step (i28 d) s) = Crypto.X86_64.platformState s := by
  have active : s.stopped = false := by simp [Cpu.stopped, live]
  by_cases h : canonical (s.rip + 5#64 + d) = true
  · simp [i28, X86.step, active, Op.lockIllegal, Cpu.push, h, Cpu.setRip, Crypto.X86_64.platformState]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · simp [i28, X86.step, active, Op.lockIllegal, h, Cpu.halt, live, Crypto.X86_64.platformState]

private theorem preparedPlatform (e : Env) (a : Args) (s : Cpu) (h : Prepared e a s) :
    Crypto.X86_64.platformState s = Crypto.X86_64.platformState e.cpu := by
  apply runPlatform h.run
  intro p hp u _
  have hp' : p ∈ preTrace e := by
    unfold checkedTrace at hp
    split at hp
    · exact hp
    · exact List.mem_of_mem_take hp
  simp only [preTrace, List.mem_cons, List.not_mem_nil, or_false] at hp'
  rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.bin .sub .q (.reg .rsp false) (.imm 8#64), rfl⟩
  · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.reg .r8 false) (.reg .rdi false), rfl⟩
  · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.reg .rdi false) (.reg .rdx false), rfl⟩
  · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.reg .rdx false) (.mem {base := some .rsi}), rfl⟩
  · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.reg .rsi false) (.reg .r8 false), rfl⟩
  · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.reg .r8 false) (.reg .rdx false), rfl⟩
  · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.shr .q (.reg .r8 false) 61#8, rfl⟩
  · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.branch .ne 35#64, rfl⟩
  · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.reg .rax false) (.reg .rsi false), rfl⟩
  · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.bin .sub .q (.reg .rax false) (.reg .rdi false), rfl⟩
  · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.reg .r8 false) (.reg .rax false), rfl⟩
  · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.bin .add .q (.reg .r8 false) (.reg .rdx false), rfl⟩
  · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.branch .b 21#64, rfl⟩

private theorem stackBefore (p : Val) : (p + 8 - p).toNat ≤ 16 := by bv_omega

private theorem stackAfter (p : Val) : (p + 8 - (p - 8#64)).toNat ≤ 16 := by bv_omega

set_option maxHeartbeats 1000000 in
private theorem prepare (e : Env) (m : Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ s, Prepared e a s := by
  obtain ⟨_, _, hHdrLe, hBytesLt, _, _, _, hLenAFits, hLen, _, _, _, _⟩ := hent
  have hHdrLt : a.header < 2 ^ 64 := by omega
  have hLenLt64 := hLen.1
  let extent := byteListSize a
  rcases hfix with ⟨hEntryOff, _, _, _, _, _, _, hFetch, hLoaded⟩
  let shaBase := shaAddress e
  let s0 := e.cpu
  have hs0_live : s0.ms = none := hadm.live
  have hs0_rip : s0.rip = e.base + 0#64 := by simpa [s0, hEntryOff] using hadm.pc
  have hs0_rsp : s0.regs.get .rsp = e.cpu.regs.get .rsp := rfl
  have hs0_df : s0.flags.df = false := hadm.direction
  have hs0_rdi : s0.regs.get .rdi = addr a.bytes :=
    hadm.argValues 0 (by simp [argsList])
  have hs0_rsi : s0.regs.get .rsi = addr a.lengthAddr :=
    hadm.argValues 1 (by simp [argsList])
  have hs0_rdx : s0.regs.get .rdx = addr a.header :=
    hadm.argValues 2 (by simp [argsList])
  have hs0_rcx : s0.regs.get .rcx = addr a.out :=
    hadm.argValues 3 (by simp [argsList])
  have hLoad0 : bytesLoaded (linkedBytes (callDisp e)) e.base s0.mem ∧
      Crypto.X86_64.ImageLoaded shaBase s0.mem := by
    have hl := hadm.loaded; rw [hLoaded] at hl; exact hl
  have hLoadCaller0 := hLoad0.1
  have hmem_u0 : s0.mem = s0.mem := rfl
  have hBytesWord : (addr a.bytes).toNat = a.bytes := by simp [addr, Nat.mod_eq_of_lt hBytesLt]
  have hHdrWord : (addr a.header).toNat = a.header := Nat.mod_eq_of_lt hHdrLt
  have hLenWord : (addr a.length).toNat = a.length := Nat.mod_eq_of_lt hLenLt64
  have hOffsetWord : (addr a.bytes - addr a.header).toNat = a.bytes - a.header := by
    rw [BitVec.toNat_sub, hBytesWord, hHdrWord]
    have : 2 ^ 64 - a.header + a.bytes = 2 ^ 64 + (a.bytes - a.header) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hLoadVal : s0.mem.readSize .q (addr a.lengthAddr) = addr a.length := by
    apply BitVec.eq_of_toNat_eq
    rw [readSize_q_u64At s0.mem m a.lengthAddr hadm.memory hLenAFits, hLen.2, hLenWord]
  have hFailurePC : canonical (e.base + 60#64) = true :=
    bytesLoaded_canonical_at hLoadCaller0 60 (by rw [linkedBytes_size]; decide)
  have hfetch_u1 : e.fetch s0 = some i0 := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase s0 0 i0 (hmem_u0 ▸ hLoadCaller0) hs0_rip rfl (by decide)
  obtain ⟨u1, hstep_u1⟩ := mk_step i0 s0
  have hd_u1 := step_i0 s0 hs0_live
  rw [hstep_u1] at hd_u1
  have hlive_u1 : u1.ms = none := hd_u1.1
  have hpc_u1 : u1.rip = e.base + 4#64 := by rw [hd_u1.2.1, hs0_rip, BitVec.add_assoc]; rfl
  have hmem_u1 : u1.mem = s0.mem := hd_u1.2.2.2.2.2.trans hmem_u0
  have hdf_u1 : u1.flags.df = false := hd_u1.2.2.2.2.1.trans hs0_df
  have hregs_u1 := hd_u1.2.2.2.1
  have hval_u1 := hd_u1.2.2.1
  have hsp_u1 : u1.regs.get .rsp = s0.regs.get .rsp - 8#64 := hval_u1
  have hfetch_u2 : e.fetch u1 = some (Linked.asmRR .r8 .rdi) := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase u1 4 (Linked.asmRR .r8 .rdi) (hmem_u1 ▸ hLoadCaller0) hpc_u1 rfl (by decide)
  obtain ⟨u2, hstep_u2⟩ := mk_step (Linked.asmRR .r8 .rdi) u1
  have hd_u2 := step_mov_rr .r8 .rdi 3 u1 hlive_u1
  dsimp only at hd_u2
  rw [hstep_u2] at hd_u2
  have hlive_u2 : u2.ms = none := hd_u2.1
  have hpc_u2 : u2.rip = e.base + 7#64 := by rw [hd_u2.2.1, hpc_u1, BitVec.add_assoc]; rfl
  have hmem_u2 : u2.mem = s0.mem := hd_u2.2.2.2.2.2.trans hmem_u1
  have hdf_u2 : u2.flags.df = false := by rw [hd_u2.2.2.2.2.1, hdf_u1]
  have hregs_u2 := hd_u2.2.2.2.1
  have hval_u2 := hd_u2.2.2.1
  have hsp_u2 : u2.regs.get .rsp = s0.regs.get .rsp - 8#64 := by rw [hregs_u2 .rsp (by decide), hsp_u1]
  have hfetch_u3 : e.fetch u2 = some (Linked.asmRR .rdi .rdx) := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase u2 7 (Linked.asmRR .rdi .rdx) (hmem_u2 ▸ hLoadCaller0) hpc_u2 rfl (by decide)
  obtain ⟨u3, hstep_u3⟩ := mk_step (Linked.asmRR .rdi .rdx) u2
  have hd_u3 := step_mov_rr .rdi .rdx 3 u2 hlive_u2
  dsimp only at hd_u3
  rw [hstep_u3] at hd_u3
  have hlive_u3 : u3.ms = none := hd_u3.1
  have hpc_u3 : u3.rip = e.base + 10#64 := by rw [hd_u3.2.1, hpc_u2, BitVec.add_assoc]; rfl
  have hmem_u3 : u3.mem = s0.mem := hd_u3.2.2.2.2.2.trans hmem_u2
  have hdf_u3 : u3.flags.df = false := by rw [hd_u3.2.2.2.2.1, hdf_u2]
  have hregs_u3 := hd_u3.2.2.2.1
  have hval_u3 := hd_u3.2.2.1
  have hsp_u3 : u3.regs.get .rsp = s0.regs.get .rsp - 8#64 := by rw [hregs_u3 .rsp (by decide), hsp_u2]
  have hfetch_u4 : e.fetch u3 = some iLoad := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase u3 10 iLoad (hmem_u3 ▸ hLoadCaller0) hpc_u3 rfl (by decide)
  obtain ⟨u4, hstep_u4⟩ := mk_step iLoad u3
  have hd_u4 := step_loadLength u3 hlive_u3
  rw [hstep_u4] at hd_u4
  have hlive_u4 : u4.ms = none := hd_u4.symm ▸ hlive_u3
  have hpc_u4 : u4.rip = e.base + 13#64 := by
    rw [hd_u4]
    change u3.rip + 3#64 = e.base + 13#64
    rw [hpc_u3, BitVec.add_assoc]; rfl
  have hmem_u4 : u4.mem = s0.mem := hd_u4.symm ▸ hmem_u3
  have hdf_u4 : u4.flags.df = false := hd_u4.symm ▸ hdf_u3
  have hregs_u4 : ∀ g, g ≠ .rdx → u4.regs.get g = u3.regs.get g := by
    intro g hg; rw [hd_u4, Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]
  have hval_u4 : u4.regs.get .rdx = addr a.length := by
    rw [hd_u4, Cpu.setRip_regs, setReg_q_same, hmem_u3, hregs_u3 .rsi (by decide), hregs_u2 .rsi (by decide), hregs_u1 .rsi (by decide), hs0_rsi, hLoadVal]
  have hsp_u4 : u4.regs.get .rsp = s0.regs.get .rsp - 8#64 := by rw [hregs_u4 .rsp (by decide), hsp_u3]
  have hfetch_u5 : e.fetch u4 = some (Linked.asmRR .rsi .r8) := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase u4 13 (Linked.asmRR .rsi .r8) (hmem_u4 ▸ hLoadCaller0) hpc_u4 rfl (by decide)
  obtain ⟨u5, hstep_u5⟩ := mk_step (Linked.asmRR .rsi .r8) u4
  have hd_u5 := step_mov_rr .rsi .r8 3 u4 hlive_u4
  dsimp only at hd_u5
  rw [hstep_u5] at hd_u5
  have hlive_u5 : u5.ms = none := hd_u5.1
  have hpc_u5 : u5.rip = e.base + 16#64 := by rw [hd_u5.2.1, hpc_u4, BitVec.add_assoc]; rfl
  have hmem_u5 : u5.mem = s0.mem := hd_u5.2.2.2.2.2.trans hmem_u4
  have hdf_u5 : u5.flags.df = false := by rw [hd_u5.2.2.2.2.1, hdf_u4]
  have hregs_u5 := hd_u5.2.2.2.1
  have hval_u5 := hd_u5.2.2.1
  have hsp_u5 : u5.regs.get .rsp = s0.regs.get .rsp - 8#64 := by rw [hregs_u5 .rsp (by decide), hsp_u4]
  have hfetch_u6 : e.fetch u5 = some (Linked.asmRR .r8 .rdx) := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase u5 16 (Linked.asmRR .r8 .rdx) (hmem_u5 ▸ hLoadCaller0) hpc_u5 rfl (by decide)
  obtain ⟨u6, hstep_u6⟩ := mk_step (Linked.asmRR .r8 .rdx) u5
  have hd_u6 := step_mov_rr .r8 .rdx 3 u5 hlive_u5
  dsimp only at hd_u6
  rw [hstep_u6] at hd_u6
  have hlive_u6 : u6.ms = none := hd_u6.1
  have hpc_u6 : u6.rip = e.base + 19#64 := by rw [hd_u6.2.1, hpc_u5, BitVec.add_assoc]; rfl
  have hmem_u6 : u6.mem = s0.mem := hd_u6.2.2.2.2.2.trans hmem_u5
  have hdf_u6 : u6.flags.df = false := by rw [hd_u6.2.2.2.2.1, hdf_u5]
  have hregs_u6 := hd_u6.2.2.2.1
  have hval_u6 := hd_u6.2.2.1
  have hsp_u6 : u6.regs.get .rsp = s0.regs.get .rsp - 8#64 := by rw [hregs_u6 .rsp (by decide), hsp_u5]
  have hfetch_u7 : e.fetch u6 = some Guards.shiftLength := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase u6 19 Guards.shiftLength (hmem_u6 ▸ hLoadCaller0) hpc_u6 rfl (by decide)
  obtain ⟨u7, hstep_u7⟩ := mk_step Guards.shiftLength u6
  have hd_u7 := Guards.shiftLength_exec u6 hlive_u6
  rw [hstep_u7] at hd_u7
  have hlive_u7 : u7.ms = none := hd_u7.2.1
  have hpc_u7 : u7.rip = e.base + 23#64 := by rw [hd_u7.1, hpc_u6, BitVec.add_assoc]; rfl
  have hmem_u7 : u7.mem = s0.mem := hd_u7.2.2.1.trans hmem_u6
  have hdf_u7 : u7.flags.df = false := hd_u7.2.2.2.2.1.trans hdf_u6
  have hregs_u7 := hd_u7.2.2.2.2.2.1
  have hval_u7 := hd_u7.2.2.2.1
  have hsp_u7 : u7.regs.get .rsp = s0.regs.get .rsp - 8#64 := by rw [hregs_u7 .rsp (by decide), hsp_u6]
  have hfetch_u8 : e.fetch u7 = some Guards.jumpLength := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase u7 23 Guards.jumpLength (hmem_u7 ▸ hLoadCaller0) hpc_u7 rfl (by decide)
  obtain ⟨u8, hstep_u8⟩ := mk_step Guards.jumpLength u7
  have htarget_u8 : canonical (u7.rip + 2#64 + 35#64) = true := by
    rw [hpc_u7, BitVec.add_assoc, BitVec.add_assoc]; exact hFailurePC
  have hHigh : Cc.eval .ne u7.flags = decide (2 ^ 61 ≤ a.length) := by
    change (!u7.flags.zf) = _
    rw [hval_u7, hval_u6, hregs_u5 .rdx (by decide), hval_u4, hLenWord]
    by_cases h : a.length < 2 ^ 61
    · rw [decide_eq_true h, decide_eq_false (Nat.not_le.mpr h)]; rfl
    · rw [decide_eq_false h, decide_eq_true (Nat.le_of_not_gt h)]; rfl
  have hd_u8 := Guards.jump_exec u7 .ne 2 35#64 hlive_u7 htarget_u8
  rw [hstep_u8, hHigh] at hd_u8
  have hlive_u8 : u8.ms = none := by rw [hd_u8]; split <;> exact hlive_u7
  have hmem_u8 : u8.mem = s0.mem := by rw [hd_u8]; split <;> exact hmem_u7
  have hdf_u8 : u8.flags.df = false := by rw [hd_u8]; split <;> exact hdf_u7
  have hregs_u8 : u8.regs = u7.regs := by rw [hd_u8]; split <;> rfl
  have hsp_u8 : u8.regs.get .rsp = s0.regs.get .rsp - 8#64 := by rw [hregs_u8, hsp_u7]
  have hsave_u8 : ∀ g ∈ sysvCalleeSaved, u8.regs.get g = s0.regs.get g := by
    intro g hg
    have hrsp : g ≠ .rsp := by intro h; subst g; simp [sysvCalleeSaved] at hg
    have hrdi : g ≠ .rdi := by intro h; subst g; simp [sysvCalleeSaved] at hg
    have hrsi : g ≠ .rsi := by intro h; subst g; simp [sysvCalleeSaved] at hg
    have hrdx : g ≠ .rdx := by intro h; subst g; simp [sysvCalleeSaved] at hg
    have hr8 : g ≠ .r8 := by intro h; subst g; simp [sysvCalleeSaved] at hg
    rw [hregs_u8, hregs_u7 g hr8, hregs_u6 g hr8, hregs_u5 g hrsi,
      hregs_u4 g hrdx, hregs_u3 g hrdi, hregs_u2 g hr8, hregs_u1 g hrsp]
  have hLengthAddr : u3.regs.get .rsi = addr a.lengthAddr := by
    rw [hregs_u3 .rsi (by decide), hregs_u2 .rsi (by decide), hregs_u1 .rsi (by decide), hs0_rsi]
  by_cases hLenBound : a.length < 2 ^ 61
  swap
  · have bad : ¬validSize a := fun h => hLenBound h.1
    have hpc_u8 : u8.rip = e.base + 60#64 := by
      rw [hd_u8, decide_eq_true (Nat.le_of_not_gt hLenBound), ite_eq_left rfl,
        Cpu.setRip_rip, hpc_u7, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    refine ⟨u8, ?_, hlive_u8, by rwa [ite_eq_right bad], hmem_u8, hsp_u8,
      hdf_u8, hsave_u8, fun h => False.elim (bad h), fun h => False.elim (bad h),
      fun h => False.elim (bad h), fun h => False.elim (bad h),
      fun h => False.elim (bad h), ?_, ?_, ?_, ?_, ?_⟩
    · unfold checkedTrace
      rw [ite_eq_right hLenBound]
      dsimp [preTrace]
      rw [← hs0_rip, ← hpc_u1, ← hpc_u2, ← hpc_u3, ← hpc_u4, ← hpc_u5, ← hpc_u6, ← hpc_u7]
      exact run_cons_step hs0_live hfetch_u1 hstep_u1
        (run_cons_step hlive_u1 hfetch_u2 hstep_u2
        (run_cons_step hlive_u2 hfetch_u3 hstep_u3
        (run_cons_step hlive_u3 hfetch_u4 hstep_u4
        (run_cons_step hlive_u4 hfetch_u5 hstep_u5
        (run_cons_step hlive_u5 hfetch_u6 hstep_u6
        (run_cons_step hlive_u6 hfetch_u7 hstep_u7
        (run_cons_step hlive_u7 hfetch_u8 hstep_u8 (.nil _))))))))
    · change dataBytes e false (observe s0 ((checkedTrace e a).map Prod.snd)) = _
      rw [checkedTrace, ite_eq_right hLenBound]
      simp only [preTrace, List.take_succ_cons, List.take_zero]
      unfold dataBytes
      simp [observe, hstep_u1, hstep_u2, hstep_u3,
        hstep_u4, hstep_u5, hstep_u6, hstep_u7, accessList, accessOf, dataAccesses,
        operandAccess, hLengthAddr, Ea.addr, Ea.offset]
    · rw [checkedTrace, ite_eq_right hLenBound]
      simp only [preTrace, List.take_succ_cons, List.take_zero]
      unfold dataBytes
      simp [observe, accessList, accessOf, dataAccesses, operandAccess]
    · change accessList (observe s0 ((checkedTrace e a).map Prod.snd)) = _
      rw [checkedTrace, ite_eq_right hLenBound]
      simp only [preTrace, List.take_succ_cons, List.take_zero]
      simp [observe, hstep_u1, hstep_u2, hstep_u3, hstep_u4, hstep_u5, hstep_u6, hstep_u7,
        accessList, accessOf, dataAccesses, operandAccess, hLengthAddr, Ea.addr, Ea.offset,
        lengthAccess]
    · rw [checkedTrace, ite_eq_right hLenBound]
      simp only [preTrace, List.take_succ_cons, List.take_zero]
      unfold calls
      simp [observe, callName]
    · intro x hx
      change x ∈ observe s0 ((checkedTrace e a).map Prod.snd) at hx
      simp only [checkedTrace, ite_eq_right hLenBound, preTrace, List.take_succ_cons,
        List.take_zero, List.map_cons, List.map_nil, observe, hstep_u1, hstep_u2, hstep_u3,
        hstep_u4, hstep_u5, hstep_u6, hstep_u7, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact stackBefore _
      · rw [hsp_u1]; exact stackAfter _
      · rw [hsp_u2]; exact stackAfter _
      · rw [hsp_u3]; exact stackAfter _
      · rw [hsp_u4]; exact stackAfter _
      · rw [hsp_u5]; exact stackAfter _
      · rw [hsp_u6]; exact stackAfter _
      · rw [hsp_u7]; exact stackAfter _
  have hpc_u8 : u8.rip = e.base + 25#64 := by
    simp only [hd_u8, decide_eq_false (Nat.not_le.mpr hLenBound), Bool.false_eq_true,
      ↓reduceIte, Cpu.setRip_rip, hpc_u7, BitVec.add_assoc]
    rfl
  have hfetch_u9 : e.fetch u8 = some i4 := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase u8 25 i4 (hmem_u8 ▸ hLoadCaller0) hpc_u8 rfl (by decide)
  obtain ⟨u9, hstep_u9⟩ := mk_step i4 u8
  have hd_u9 := step_mov_rr .rax .rsi 3 u8 hlive_u8
  dsimp only at hd_u9
  rw [hstep_u9] at hd_u9
  have hlive_u9 : u9.ms = none := hd_u9.1
  have hpc_u9 : u9.rip = e.base + 28#64 := by rw [hd_u9.2.1, hpc_u8, BitVec.add_assoc]; rfl
  have hmem_u9 : u9.mem = s0.mem := hd_u9.2.2.2.2.2.trans hmem_u8
  have hdf_u9 : u9.flags.df = false := by rw [hd_u9.2.2.2.2.1, hdf_u8]
  have hregs_u9 := hd_u9.2.2.2.1
  have hval_u9 := hd_u9.2.2.1
  have hsp_u9 : u9.regs.get .rsp = s0.regs.get .rsp - 8#64 := by rw [hregs_u9 .rsp (by decide), hsp_u8]
  have hfetch_u10 : e.fetch u9 = some i7 := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase u9 28 i7 (hmem_u9 ▸ hLoadCaller0) hpc_u9 rfl (by decide)
  obtain ⟨u10, hstep_u10⟩ := mk_step i7 u9
  have hd_u10 := step_i7 u9 hlive_u9
  rw [hstep_u10] at hd_u10
  have hlive_u10 : u10.ms = none := hd_u10.1
  have hpc_u10 : u10.rip = e.base + 31#64 := by rw [hd_u10.2.1, hpc_u9, BitVec.add_assoc]; rfl
  have hmem_u10 : u10.mem = s0.mem := hd_u10.2.2.2.2.2.trans hmem_u9
  have hdf_u10 : u10.flags.df = false := hd_u10.2.2.2.2.1.trans hdf_u9
  have hregs_u10 := hd_u10.2.2.2.1
  have hval_u10 := hd_u10.2.2.1
  have hsp_u10 : u10.regs.get .rsp = s0.regs.get .rsp - 8#64 := by rw [hregs_u10 .rsp (by decide), hsp_u9]
  have hfetch_u11 : e.fetch u10 = some (Linked.asmRR .r8 .rax) := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase u10 31 (Linked.asmRR .r8 .rax) (hmem_u10 ▸ hLoadCaller0) hpc_u10 rfl (by decide)
  obtain ⟨u11, hstep_u11⟩ := mk_step (Linked.asmRR .r8 .rax) u10
  have hd_u11 := step_mov_rr .r8 .rax 3 u10 hlive_u10
  dsimp only at hd_u11
  rw [hstep_u11] at hd_u11
  have hlive_u11 : u11.ms = none := hd_u11.1
  have hpc_u11 : u11.rip = e.base + 34#64 := by rw [hd_u11.2.1, hpc_u10, BitVec.add_assoc]; rfl
  have hmem_u11 : u11.mem = s0.mem := hd_u11.2.2.2.2.2.trans hmem_u10
  have hdf_u11 : u11.flags.df = false := by rw [hd_u11.2.2.2.2.1, hdf_u10]
  have hregs_u11 := hd_u11.2.2.2.1
  have hval_u11 := hd_u11.2.2.1
  have hsp_u11 : u11.regs.get .rsp = s0.regs.get .rsp - 8#64 := by rw [hregs_u11 .rsp (by decide), hsp_u10]
  have hfetch_u12 : e.fetch u11 = some Guards.addSize := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase u11 34 Guards.addSize (hmem_u11 ▸ hLoadCaller0) hpc_u11 rfl (by decide)
  obtain ⟨u12, hstep_u12⟩ := mk_step Guards.addSize u11
  have hd_u12 := Guards.addSize_exec u11 hlive_u11
  rw [hstep_u12] at hd_u12
  have hlive_u12 : u12.ms = none := hd_u12.2.1
  have hpc_u12 : u12.rip = e.base + 37#64 := by rw [hd_u12.1, hpc_u11, BitVec.add_assoc]; rfl
  have hmem_u12 : u12.mem = s0.mem := hd_u12.2.2.1.trans hmem_u11
  have hdf_u12 : u12.flags.df = false := hd_u12.2.2.2.2.2.1.trans hdf_u11
  have hregs_u12 := hd_u12.2.2.2.2.2.2.1
  have hval_u12 := hd_u12.2.2.2.1
  have hcf_u12 := hd_u12.2.2.2.2.1
  have hsp_u12 : u12.regs.get .rsp = s0.regs.get .rsp - 8#64 := by rw [hregs_u12 .rsp (by decide), hsp_u11]
  have hfetch_u13 : e.fetch u12 = some Guards.jumpSize := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase u12 37 Guards.jumpSize (hmem_u12 ▸ hLoadCaller0) hpc_u12 rfl (by decide)
  obtain ⟨s4, hstep_u13⟩ := mk_step Guards.jumpSize u12
  have htarget_u13 : canonical (u12.rip + 2#64 + 21#64) = true := by
    rw [hpc_u12, BitVec.add_assoc, BitVec.add_assoc]; exact hFailurePC
  have hCarry : Cc.eval .b u12.flags = decide (2 ^ 64 ≤ byteListSize a) := by
    change u12.flags.cf = _
    rw [hcf_u12, hval_u11, hval_u10, hval_u9, hregs_u8, hregs_u7 .rsi (by decide), hregs_u6 .rsi (by decide), hval_u5, hregs_u4 .r8 (by decide), hregs_u3 .r8 (by decide), hval_u2, hregs_u1 .rdi (by decide), hs0_rdi, hregs_u9 .rdi (by decide), hregs_u8, hregs_u7 .rdi (by decide), hregs_u6 .rdi (by decide), hregs_u5 .rdi (by decide), hregs_u4 .rdi (by decide), hval_u3, hregs_u2 .rdx (by decide), hregs_u1 .rdx (by decide), hs0_rdx, hOffsetWord, hregs_u11 .rdx (by decide), hregs_u10 .rdx (by decide), hregs_u9 .rdx (by decide), hregs_u8, hregs_u7 .rdx (by decide), hregs_u6 .rdx (by decide), hregs_u5 .rdx (by decide), hval_u4, hLenWord]
    rfl
  have hd_u13 := Guards.jump_exec u12 .b 2 21#64 hlive_u12 htarget_u13
  rw [hstep_u13, hCarry] at hd_u13
  have hlive_u13 : s4.ms = none := by rw [hd_u13]; split <;> exact hlive_u12
  have hpc_u13 : s4.rip = e.base + (if validSize a then 39#64 else 60#64) := by
    by_cases hSize : byteListSize a < 2 ^ 64
    · have hgood : validSize a := ⟨hLenBound, hSize⟩
      simp only [hd_u13, decide_eq_false (Nat.not_le.mpr hSize), Bool.false_eq_true,
        ↓reduceIte, ite_eq_left hgood, Cpu.setRip_rip, hpc_u12, BitVec.add_assoc]
      rfl
    · have hbad : ¬validSize a := fun h => hSize h.2
      simp only [hd_u13, decide_eq_true (Nat.le_of_not_gt hSize), ↓reduceIte,
        ite_eq_right hbad, Cpu.setRip_rip, hpc_u12, BitVec.add_assoc]
      rfl
  have hmem_u13 : s4.mem = s0.mem := by rw [hd_u13]; split <;> exact hmem_u12
  have hdf_u13 : s4.flags.df = false := by rw [hd_u13]; split <;> exact hdf_u12
  have hregs_u13 : s4.regs = u12.regs := by rw [hd_u13]; split <;> rfl
  have hsp_u13 : s4.regs.get .rsp = s0.regs.get .rsp - 8#64 := by rw [hregs_u13, hsp_u12]
  have hmem4 := hmem_u13
  have hrg4 : ∀ g, g ∈ sysvCalleeSaved → s4.regs.get g = s0.regs.get g := by
    intro g hg
    have hr8 : g ≠ .r8 := by intro h; subst g; simp [sysvCalleeSaved] at hg
    have hrax : g ≠ .rax := by intro h; subst g; simp [sysvCalleeSaved] at hg
    rw [hregs_u13, hregs_u12 g hr8, hregs_u11 g hr8, hregs_u10 g hrax, hregs_u9 g hrax,
      hsave_u8 g hg]
  have hrdi4 : s4.regs.get .rdi = addr a.header := by
    rw [hregs_u13, hregs_u12 .rdi (by decide), hregs_u11 .rdi (by decide),
      hregs_u10 .rdi (by decide), hregs_u9 .rdi (by decide), hregs_u8, hregs_u7 .rdi (by decide),
      hregs_u6 .rdi (by decide), hregs_u5 .rdi (by decide), hregs_u4 .rdi (by decide),
      hval_u3, hregs_u2 .rdx (by decide), hregs_u1 .rdx (by decide), hs0_rdx]
  have hrax4 : s4.regs.get .rax = BitVec.ofNat 64 (a.bytes - a.header) := by
    rw [hregs_u13, hregs_u12 .rax (by decide), hregs_u11 .rax (by decide), hval_u10, hval_u9,
      hregs_u8, hregs_u7 .rsi (by decide), hregs_u6 .rsi (by decide), hval_u5,
      hregs_u4 .r8 (by decide), hregs_u3 .r8 (by decide), hval_u2, hregs_u1 .rdi (by decide),
      hs0_rdi, hregs_u9 .rdi (by decide), hregs_u8, hregs_u7 .rdi (by decide),
      hregs_u6 .rdi (by decide), hregs_u5 .rdi (by decide), hregs_u4 .rdi (by decide),
      hval_u3, hregs_u2 .rdx (by decide), hregs_u1 .rdx (by decide), hs0_rdx]
    apply BitVec.eq_of_toNat_eq
    rw [hOffsetWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrdx4 : s4.regs.get .rdx = addr a.length := by
    rw [hregs_u13, hregs_u12 .rdx (by decide), hregs_u11 .rdx (by decide),
      hregs_u10 .rdx (by decide), hregs_u9 .rdx (by decide), hregs_u8,
      hregs_u7 .rdx (by decide), hregs_u6 .rdx (by decide), hregs_u5 .rdx (by decide), hval_u4]
  have hr8_4 : s4.regs.get .r8 = BitVec.ofNat 64 extent := by
    rw [hregs_u13, hval_u12, hval_u11]
    have hrax11 : u10.regs.get .rax = s4.regs.get .rax := by
      rw [hregs_u13, hregs_u12 .rax (by decide), hregs_u11 .rax (by decide)]
    have hrdx12 : u11.regs.get .rdx = s4.regs.get .rdx := by
      rw [hregs_u13, hregs_u12 .rdx (by decide)]
    rw [hrax11, hrdx12, hrax4, hrdx4, ← BitVec.ofNat_add]
    rfl
  have hrcx4 : s4.regs.get .rcx = addr a.out := by
    rw [hregs_u13, hregs_u12 .rcx (by decide), hregs_u11 .rcx (by decide),
      hregs_u10 .rcx (by decide), hregs_u9 .rcx (by decide), hregs_u8,
      hregs_u7 .rcx (by decide), hregs_u6 .rcx (by decide), hregs_u5 .rcx (by decide),
      hregs_u4 .rcx (by decide), hregs_u3 .rcx (by decide), hregs_u2 .rcx (by decide),
      hregs_u1 .rcx (by decide), hs0_rcx]

  refine ⟨s4, ?_⟩
  refine ⟨?_, hlive_u13, hpc_u13, hmem4, hsp_u13, hdf_u13, hrg4, fun _ => hrdi4,
    fun _ => hrax4, fun _ => hrdx4, fun _ => hr8_4, fun _ => hrcx4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [checkedTrace, ite_eq_left hLenBound]
    unfold preTrace
    rw [← hs0_rip, ← hpc_u1, ← hpc_u2, ← hpc_u3, ← hpc_u4, ← hpc_u5, ← hpc_u6, ← hpc_u7, ← hpc_u8, ← hpc_u9, ← hpc_u10, ← hpc_u11, ← hpc_u12]
    exact run_cons_step hs0_live hfetch_u1 hstep_u1
      (run_cons_step hlive_u1 hfetch_u2 hstep_u2
      (run_cons_step hlive_u2 hfetch_u3 hstep_u3
      (run_cons_step hlive_u3 hfetch_u4 hstep_u4
      (run_cons_step hlive_u4 hfetch_u5 hstep_u5
      (run_cons_step hlive_u5 hfetch_u6 hstep_u6
      (run_cons_step hlive_u6 hfetch_u7 hstep_u7
      (run_cons_step hlive_u7 hfetch_u8 hstep_u8
      (run_cons_step hlive_u8 hfetch_u9 hstep_u9
      (run_cons_step hlive_u9 hfetch_u10 hstep_u10
      (run_cons_step hlive_u10 hfetch_u11 hstep_u11
      (run_cons_step hlive_u11 hfetch_u12 hstep_u12
      (run_cons_step hlive_u12 hfetch_u13 hstep_u13
      (.nil _)))))))))))))
  · rw [checkedTrace, ite_eq_left hLenBound]
    change dataBytes e false (observe s0 ((preTrace e).map Prod.snd)) = _
    unfold dataBytes
    simp [preTrace, observe, hstep_u1, hstep_u2, hstep_u3, hstep_u4, hstep_u5, hstep_u6, hstep_u7, hstep_u8, hstep_u9, hstep_u10, hstep_u11, hstep_u12,
      accessList, accessOf, dataAccesses, operandAccess, hLengthAddr, Ea.addr, Ea.offset]
  · rw [checkedTrace, ite_eq_left hLenBound]
    unfold dataBytes
    simp [preTrace, observe, accessList, accessOf, dataAccesses, operandAccess]
  · rw [checkedTrace, ite_eq_left hLenBound]
    change accessList (observe s0 ((preTrace e).map Prod.snd)) = _
    simp [preTrace, observe, hstep_u1, hstep_u2, hstep_u3, hstep_u4, hstep_u5,
      hstep_u6, hstep_u7, hstep_u8, hstep_u9, hstep_u10, hstep_u11, hstep_u12,
      accessList, accessOf, dataAccesses, operandAccess, hLengthAddr, Ea.addr, Ea.offset,
      lengthAccess]
  · rw [checkedTrace, ite_eq_left hLenBound]
    unfold calls
    simp [preTrace, observe, callName]
  · intro x hx
    rw [checkedTrace, ite_eq_left hLenBound] at hx
    change x ∈ observe s0 ((preTrace e).map Prod.snd) at hx
    simp only [preTrace, List.map_cons, List.map_nil, observe, hstep_u1, hstep_u2, hstep_u3, hstep_u4, hstep_u5, hstep_u6, hstep_u7, hstep_u8, hstep_u9, hstep_u10, hstep_u11, hstep_u12,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact stackBefore _
    · rw [hsp_u1]; exact stackAfter _
    · rw [hsp_u2]; exact stackAfter _
    · rw [hsp_u3]; exact stackAfter _
    · rw [hsp_u4]; exact stackAfter _
    · rw [hsp_u5]; exact stackAfter _
    · rw [hsp_u6]; exact stackAfter _
    · rw [hsp_u7]; exact stackAfter _
    · rw [hsp_u8]; exact stackAfter _
    · rw [hsp_u9]; exact stackAfter _
    · rw [hsp_u10]; exact stackAfter _
    · rw [hsp_u11]; exact stackAfter _
    · rw [hsp_u12]; exact stackAfter _

private theorem withinHeader (base off : Nat) (p : Val) (ho : off + 8 ≤ 24)
    (h : Within (base + off) 8 p) : Within base 24 p := by
  unfold Within at h ⊢
  omega

set_option maxHeartbeats 2000000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 528) (good : validSize a) :
    ∃ tr f,
      Run e.fetch e.cpu tr f ∧
      closes 0 tr = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) ∧
      ReturnedWithPlatform e f ∧
      dataBytes e false (observe e.cpu (tr.map Prod.snd)) =
        ((DataAccess.addresses ⟨false, addr a.lengthAddr, 8⟩ ++ ((Crypto.X86_64.callEvents (shaAddress e)
          { (default : Cpu) with
            regs := ((Regs.set default .rdi (addr a.header)).set .rsi (addr a.out)).set .rsp
              (e.cpu.regs.get .rsp - 16#64) }
          ⟨(a.bytes - a.header) + a.length, a.bytes - a.header,
            ByteArray.mk (Array.replicate a.length 0)⟩).flatMap
          (fun x => x.2.2.filter (·.write == false))).flatMap
          (fun a => (toLanternDA a).addresses))).filter
          (fun p => !decide (stack e p) && !decide (Contract.code e p)) ∧
      dataBytes e true (observe e.cpu (tr.map Prod.snd)) =
        (((DataAccess.addresses ⟨true, addr a.header, 8⟩ ++
          DataAccess.addresses ⟨true, addr (a.header + 8), 8⟩ ++
          DataAccess.addresses ⟨true, addr (a.header + 16), 8⟩) ++
          ((Crypto.X86_64.callEvents (shaAddress e)
            { (default : Cpu) with
              regs := ((Regs.set default .rdi (addr a.header)).set .rsi (addr a.out)).set .rsp
                (e.cpu.regs.get .rsp - 16#64) }
            ⟨(a.bytes - a.header) + a.length, a.bytes - a.header,
              ByteArray.mk (Array.replicate a.length 0)⟩).flatMap
            (fun x => x.2.2.filter (·.write == true))).flatMap
            (fun a => (toLanternDA a).addresses))).filter
          (fun p => !decide (stack e p) && !decide (Contract.code e p)) ∧
      calls e (observe e.cpu (tr.map Prod.snd)) = ["crypto_sha256"] ∧
      (project e f tr).effects = [] ∧
      tr.length = 21 + Crypto.X86_64.callSteps a.length ∧
      tr.map Prod.fst = successPCs e a ∧
      accessList (observe e.cpu (tr.map Prod.snd)) = successAccesses e a := by
  have hent' := hent
  have hfix' := hfix
  rcases hent with ⟨hHdr8, hBytes8, hHdrLe, hBytesLt, hOut8, hOutFits, hLenA8,
    hLenAFits, hLen, hHdrLenApart, hOutLenApart, hHdrOutApart, hSuccess⟩
  have hLenBound := good.1
  have hSizeLt : (a.bytes - a.header) + a.length < 2 ^ 64 := good.2
  obtain ⟨hBytesFits, hApart⟩ := hSuccess good
  change a.header + ((a.bytes - a.header) + a.length) ≤ a.out ∨ a.out + 32 ≤ a.header at hApart
  rcases hfix with ⟨hEntryOff, _, hTextFit, hOffset, hDisp, hCalleeName, hShaCan, hFetch, hLoaded⟩
  let shaBase := shaAddress e
  have hImgPos : 0 < Crypto.X86_64.image.size := by decide +kernel
  have hOffsetEnd : shaOffset e + 1200 = e.textSize := by
    unfold shaOffset at hOffset ⊢
    omega
  have hShaBaseNat : shaBase.toNat = e.base.toNat + shaOffset e := by
    unfold shaBase shaAddress
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : shaOffset e < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hShaFit : shaBase.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64 := by
    rw [hShaBaseNat, shaImage_size]; omega
  have hHdrLt : a.header < 2 ^ 64 := by omega
  have hOutLt : a.out < 2 ^ 64 := by unfold Fits at hOutFits; omega
  have hLenLt64 : a.length < 2 ^ 64 := by omega
  have hHdrFits : Fits a.header 24 := by unfold Fits; omega
  have hHdrFits0 : Fits a.header 8 := by unfold Fits; omega
  have hHdrFits8 : Fits (a.header + 8) 8 := by unfold Fits; omega
  have hHdrFits16 : Fits (a.header + 16) 8 := by unfold Fits; omega
  have hHdrFits_all : Fits a.header ((a.bytes - a.header) + a.length) := by
    unfold Fits at hBytesFits ⊢; omega
  let extent : Nat := (a.bytes - a.header) + a.length
  let s0 := e.cpu
  have hs0_live : s0.ms = none := hadm.live
  have hs0_rip : s0.rip = e.base + 0#64 := by simpa [s0, hEntryOff] using hadm.pc
  have hs0_rsp : s0.regs.get .rsp = e.cpu.regs.get .rsp := rfl
  have hs0_df : s0.flags.df = false := hadm.direction
  have hs0_rdi : s0.regs.get .rdi = addr a.bytes :=
    hadm.argValues 0 (by simp [argsList])
  have hs0_rsi : s0.regs.get .rsi = addr a.lengthAddr :=
    hadm.argValues 1 (by simp [argsList])
  have hs0_rdx : s0.regs.get .rdx = addr a.header :=
    hadm.argValues 2 (by simp [argsList])
  have hs0_rcx : s0.regs.get .rcx = addr a.out :=
    hadm.argValues 3 (by simp [argsList])
  have hLoad0 : bytesLoaded (linkedBytes (callDisp e)) e.base s0.mem ∧
      Crypto.X86_64.ImageLoaded shaBase s0.mem := by
    have hl := hadm.loaded; rw [hLoaded] at hl; exact hl
  have hLoadCaller0 := hLoad0.1
  have hLoadSha0 := hLoad0.2
  have hStackFits : 528 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧
      (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
    have := hadm.stackFits; rw [hbound] at this; exact this
  have hRetCanon0 : canonical (s0.mem.readSize .q (e.cpu.regs.get .rsp)) = true :=
    hadm.returnCanonical
  have hHdrNotCode : ∀ p, Within a.header 24 p → ¬Contract.code e p := fun p hp =>
    hadm.dataApart p (Or.inl hp)
  have hHdrNotCaller : ∀ p, Within a.header 24 p → ¬((p - e.base).toNat < 70) := by
    intro p hp hlt
    apply hHdrNotCode p hp
    unfold Contract.code; omega
  have hHdrNotSha : ∀ p, Within a.header 24 p → ¬(Crypto.X86_64.imageRegion shaBase).Contains p := by
    intro p hp hcon
    apply hHdrNotCode p hp
    rw [code_iff e hTextFit]
    have h1 : shaBase.toNat ≤ p.toNat := hcon.1
    have h2 : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := hcon.2
    rw [hShaBaseNat] at h1 h2
    rw [shaImage_size] at h2
    omega
  have hStkNotCode : ∀ p, stack e p → ¬Contract.code e p := fun p hp => (hadm.stackApart p hp).1
  have hStkNotCaller : ∀ p, stack e p → ¬((p - e.base).toNat < 70) := by
    intro p hp hlt
    apply hStkNotCode p hp
    unfold Contract.code; omega
  have hStkNotSha : ∀ p, stack e p → ¬(Crypto.X86_64.imageRegion shaBase).Contains p := by
    intro p hp hcon
    apply hStkNotCode p hp
    rw [code_iff e hTextFit]
    have h1 : shaBase.toNat ≤ p.toNat := hcon.1
    have h2 : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := hcon.2
    rw [hShaBaseNat] at h1 h2
    rw [shaImage_size] at h2
    omega
  have hRetSlotFits : Fits ((e.cpu.regs.get .rsp).toNat - 16) 8 := by
    unfold Fits; omega
  have hRetSlotInStack : ∀ p, Within ((e.cpu.regs.get .rsp).toNat - 16) 8 p → stack e p := by
    intro p hp
    unfold Within at hp
    exact stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
  -- Step 0: i0 (sub rsp, 8) at +0 -> +4
  obtain ⟨s4, prepared⟩ := prepare e m a hent' hfix' hadm
  have hPlatPrefix := preparedPlatform e a s4 prepared
  rcases prepared with ⟨hRunPre, hlive_u13, hpc_u13, hmem4, hsp_u13, hdf_u13, hrg4,
    hHdr, hOff, hCnt, hSize, hOut, hPreReads, hPreWrites, hPreRaw, hPreCalls, hPreStack⟩
  rw [ite_eq_left good] at hpc_u13
  rw [checkedTrace, ite_eq_left good.1] at hRunPre hPreReads hPreWrites hPreRaw hPreCalls hPreStack
  have hrdi4 := hHdr good
  have hrax4 := hOff good
  have hrdx4 := hCnt good
  have hr8_4 := hSize good
  have hrcx4 := hOut good
  have hf4 : e.fetch s4 = some i14 := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase s4 39 i14 (hmem4 ▸ hLoadCaller0) hpc_u13 rfl (by decide)
  obtain ⟨s5, hs5_eq⟩ := mk_step i14 s4
  have hs5 := step_i14 s4 hlive_u13
  rw [hs5_eq] at hs5
  have hrip5 : s5.rip = e.base + 42#64 := by rw [hs5.2.1, hpc_u13]; rw [BitVec.add_assoc]; rfl
  have hmem5 : s5.mem = s0.mem.writeSize .q (addr a.header) (BitVec.ofNat 64 extent) := by
    rw [hs5.2.2.2.2, hrdi4, hr8_4, hmem4]
    rfl
  have hpres5 : ∀ p, ¬Within a.header 8 p → s5.mem.read p = s0.mem.read p := by
    intro p hp; rw [hmem5]; exact writeSize_q_unchanged _ a.header _ hHdrFits0 p hp
  have hLoadC5 : bytesLoaded (linkedBytes (callDisp e)) e.base s5.mem := by
    refine bytesLoaded_preserved (linkedBytes (callDisp e)) e.base s0.mem s5.mem hLoadCaller0 ?_
    intro p hp
    rw [linkedBytes_size] at hp
    exact hpres5 p (fun hw => hHdrNotCaller p (withinHeader a.header 0 p (by decide) hw) hp)
  have hLoadS5 : Crypto.X86_64.ImageLoaded shaBase s5.mem := by
    apply imageLoaded_preserved _ _ _ hShaFit hLoadSha0
    intro p hp
    exact hpres5 p (fun hw => hHdrNotSha p (withinHeader a.header 0 p (by decide) hw) hp)
  -- Step 5: i17 (mov [rdi + 8], rax) at +17 -> +21
  have hf5 : e.fetch s5 = some i17 := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase s5 42 i17 hLoadC5 hrip5 rfl (by decide)
  obtain ⟨s6, hs6_eq⟩ := mk_step i17 s5
  have hs6 := step_i17 s5 hs5.1
  rw [hs6_eq] at hs6
  have hrip6 : s6.rip = e.base + 46#64 := by rw [hs6.2.1, hrip5]; rw [BitVec.add_assoc]; rfl
  have hreg5 : s5.regs = s4.regs := hs5.2.2.1
  have hrdi5 : s5.regs.get .rdi = addr a.header := by rw [hreg5]; exact hrdi4
  have hrax5 : s5.regs.get .rax = BitVec.ofNat 64 (a.bytes - a.header) := by
    rw [hreg5, hrax4]
  have hmem6 : s6.mem = s5.mem.writeSize .q (addr (a.header + 8)) (BitVec.ofNat 64 (a.bytes - a.header)) := by
    rw [hs6.2.2.2.2, hrdi5, hrax5, addr_add_any]
  have hpres6 : ∀ p, ¬Within (a.header + 8) 8 p → s6.mem.read p = s5.mem.read p := by
    intro p hp; rw [hmem6]; exact writeSize_q_unchanged _ (a.header + 8) _ hHdrFits8 p hp
  have hLoadC6 : bytesLoaded (linkedBytes (callDisp e)) e.base s6.mem := by
    refine bytesLoaded_preserved (linkedBytes (callDisp e)) e.base s5.mem s6.mem hLoadC5 ?_
    intro p hp
    rw [linkedBytes_size] at hp
    exact hpres6 p (fun hw => hHdrNotCaller p (withinHeader a.header 8 p (by decide) hw) hp)
  have hLoadS6 : Crypto.X86_64.ImageLoaded shaBase s6.mem := by
    apply imageLoaded_preserved _ _ _ hShaFit hLoadS5
    intro p hp
    exact hpres6 p (fun hw => hHdrNotSha p (withinHeader a.header 8 p (by decide) hw) hp)
  -- Step 6: i21 (mov [rdi + 16], rdx) at +21 -> +25
  have hf6 : e.fetch s6 = some i21 := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase s6 46 i21 hLoadC6 hrip6 rfl (by decide)
  obtain ⟨s7, hs7_eq⟩ := mk_step i21 s6
  have hs7 := step_i21 s6 hs6.1
  rw [hs7_eq] at hs7
  have hrip7 : s7.rip = e.base + 50#64 := by rw [hs7.2.1, hrip6]; rw [BitVec.add_assoc]; rfl
  have hreg6 : s6.regs = s4.regs := hs6.2.2.1.trans hreg5
  have hrdi6 : s6.regs.get .rdi = addr a.header := by rw [hreg6]; exact hrdi4
  have hrdx6 : s6.regs.get .rdx = addr a.length := by
    rw [hreg6, hrdx4]
  have hmem7 : s7.mem = s6.mem.writeSize .q (addr (a.header + 16)) (addr a.length) := by
    rw [hs7.2.2.2.2, hrdi6, hrdx6, addr_add_any]
  have hpres7 : ∀ p, ¬Within (a.header + 16) 8 p → s7.mem.read p = s6.mem.read p := by
    intro p hp; rw [hmem7]; exact writeSize_q_unchanged _ (a.header + 16) _ hHdrFits16 p hp
  have hLoadC7 : bytesLoaded (linkedBytes (callDisp e)) e.base s7.mem := by
    refine bytesLoaded_preserved (linkedBytes (callDisp e)) e.base s6.mem s7.mem hLoadC6 ?_
    intro p hp
    rw [linkedBytes_size] at hp
    exact hpres7 p (fun hw => hHdrNotCaller p (withinHeader a.header 16 p (by decide) hw) hp)
  have hLoadS7 : Crypto.X86_64.ImageLoaded shaBase s7.mem := by
    apply imageLoaded_preserved _ _ _ hShaFit hLoadS6
    intro p hp
    exact hpres7 p (fun hw => hHdrNotSha p (withinHeader a.header 16 p (by decide) hw) hp)
  -- Step 7: i25 (mov rsi, rcx) at +25 -> +28
  have hf7 : e.fetch s7 = some i25 := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase s7 50 i25 hLoadC7 hrip7 rfl (by decide)
  obtain ⟨s8, hs8_eq⟩ := mk_step i25 s7
  have hs8 := step_mov_rr .rsi .rcx 3 s7 hs7.1
  dsimp only at hs8
  rw [hs8_eq] at hs8
  have hrip8 : s8.rip = e.base + 53#64 := by rw [hs8.2.1, hrip7]; rw [BitVec.add_assoc]; rfl
  have hreg7 : s7.regs = s4.regs := hs7.2.2.1.trans hreg6
  have hrcx7 : s7.regs.get .rcx = addr a.out := by
    rw [hreg7, hrcx4]
  have hrsi8 : s8.regs.get .rsi = addr a.out := by rw [hs8.2.2.1, hrcx7]
  have hrg8 : ∀ g, g ≠ .rsi → s8.regs.get g = s7.regs.get g := hs8.2.2.2.1
  have hmem8 : s8.mem = s7.mem := hs8.2.2.2.2.2
  -- Step 8: i28 (call crypto_sha256) at +28 -> shaBase
  have hf8 : e.fetch s8 = some (i28 (callDisp e)) := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase s8 53 (i28 (callDisp e)) (hmem8 ▸ hLoadC7) hrip8 rfl (by change 53 + 5 ≤ 70; decide)
  have hcallTarget : s8.rip + 5#64 + (callDisp e) = shaBase := by
    rw [hrip8, hDisp]
    change e.base + 53#64 + 5#64 + (shaAddress e - (e.base + 58#64)) = shaAddress e
    bv_omega
  have hcallCan : canonical (s8.rip + 5#64 + (callDisp e)) = true := by
    rw [hcallTarget]
    apply hShaCan
    change shaBase.toNat ≤ shaBase.toNat ∧ shaBase.toNat < shaBase.toNat + Crypto.X86_64.image.size
    rw [shaImage_size]
    exact ⟨le_rfl, by omega⟩
  obtain ⟨sSha, hsSha_eq⟩ := mk_step (i28 (callDisp e)) s8
  have hsSha := step_i28 (callDisp e) s8 hs8.1 hcallCan
  rw [hsSha_eq] at hsSha
  have hliveSha : sSha.ms = none := hsSha.1
  have hripSha : sSha.rip = shaBase := hsSha.2.1.trans hcallTarget
  have hrsp8 : s8.regs.get .rsp = e.cpu.regs.get .rsp - 8#64 := by
    rw [hrg8 .rsp (by decide), hreg7, hsp_u13, hs0_rsp]
  have hrspSha : sSha.regs.get .rsp = e.cpu.regs.get .rsp - 16#64 := by
    rw [hsSha.2.2.1, hrsp8]; bv_omega
  have hrspSha_nat : (sSha.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 16 := by
    rw [hrspSha, addr_sub_eq _ 16 (by omega)]
  have hrgSha : ∀ g, g ≠ .rsp → sSha.regs.get g = s8.regs.get g := hsSha.2.2.2.1
  have hrdiSha : sSha.regs.get .rdi = addr a.header := by
    rw [hrgSha .rdi (by decide), hrg8 .rdi (by decide), hreg7]; exact hrdi4
  have hrsiSha : sSha.regs.get .rsi = addr a.out := by
    rw [hrgSha .rsi (by decide), hrsi8]
  have hdfSha : sSha.flags.df = false := by
    rw [hsSha.2.2.2.2.1, hs8.2.2.2.2.1, hs7.2.2.2.1, hs6.2.2.2.1, hs5.2.2.2.1,
      hdf_u13]
  have hmemSha : sSha.mem = s7.mem.writeSize .q (s8.regs.get .rsp - 8#64) (s8.rip + 5#64) := by
    rw [hsSha.2.2.2.2.2, hmem8]
  have hretAddrEq : s8.rip + 5#64 = e.base + 58#64 := by rw [hrip8, BitVec.add_assoc]; rfl
  have hretSlotAddr : s8.regs.get .rsp - 8#64 = addr ((e.cpu.regs.get .rsp).toNat - 16) := by
    rw [hrsp8]
    apply BitVec.eq_of_toNat_eq
    rw [addr_sub_eq _ 8 (by rw [addr_sub_eq _ 8 (by omega)]; omega),
      addr_sub_eq _ 8 (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hpresSha : ∀ p, ¬Within ((e.cpu.regs.get .rsp).toNat - 16) 8 p →
      sSha.mem.read p = s7.mem.read p := by
    intro p hp
    rw [hmemSha, hretSlotAddr]
    exact writeSize_q_unchanged _ _ _ hRetSlotFits p hp
  have hLoadCSha : bytesLoaded (linkedBytes (callDisp e)) e.base sSha.mem := by
    refine bytesLoaded_preserved (linkedBytes (callDisp e)) e.base s7.mem sSha.mem hLoadC7 ?_
    intro p hp
    rw [linkedBytes_size] at hp
    apply hpresSha p
    intro hw
    exact hStkNotCaller p (hRetSlotInStack p hw) hp
  have hLoadSSha : Crypto.X86_64.ImageLoaded shaBase sSha.mem := by
    apply imageLoaded_preserved _ _ _ hShaFit hLoadS7
    intro p hp
    apply hpresSha p
    intro hw
    exact hStkNotSha p (hRetSlotInStack p hw) hp
  have hretSlotVal : sSha.mem.readSize .q (sSha.regs.get .rsp) = e.base + 58#64 := by
    have hsp_eq : sSha.regs.get .rsp = s8.regs.get .rsp - 8#64 := hsSha.2.2.1
    rw [hsp_eq, hmemSha, hretAddrEq, hretSlotAddr]
    apply BitVec.eq_of_toNat_eq
    have h1 : ((s7.mem.writeSize .q (addr ((e.cpu.regs.get .rsp).toNat - 16)) (e.base + 58#64)).readSize .q
        (addr ((e.cpu.regs.get .rsp).toNat - 16))).toNat =
        u64At (s7.mem.writeSize .q (addr ((e.cpu.regs.get .rsp).toNat - 16)) (e.base + 58#64)).read
          ((e.cpu.regs.get .rsp).toNat - 16) :=
      readSize_q_u64At _ _ _ (fun _ => rfl) hRetSlotFits
    have h2 : u64At (s7.mem.writeSize .q (addr ((e.cpu.regs.get .rsp).toNat - 16)) (e.base + 58#64)).read
        ((e.cpu.regs.get .rsp).toNat - 16) = (e.base + 58#64).toNat := by
      unfold u64At Mem.writeSize Size.bytes
      exact readLE_write8 s7.mem ((e.cpu.regs.get .rsp).toNat - 16) (e.base + 58#64) hRetSlotFits
    exact h1.trans h2
  -- Verify header bytes & payload bytes at sSha
  have hmemSha_outside_hdr : ∀ p, ¬Within a.header 24 p → ¬Within ((e.cpu.regs.get .rsp).toNat - 16) 8 p →
      sSha.mem.read p = m p := by
    intro p hnh hns
    rw [hpresSha p hns, hpres7 p (by unfold Within at hnh ⊢; omega),
      hpres6 p (by unfold Within at hnh ⊢; omega),
      hpres5 p (by unfold Within at hnh ⊢; omega),
      hadm.memory p]
  have hhdr_sizeWord : sSha.mem.readSize .q (sSha.regs.get .rdi) = BitVec.ofNat 64 extent := by
    rw [hrdiSha]
    have hpres_0 : ∀ i, i < 8 →
        sSha.mem.read (addr (a.header + i)) = s5.mem.read (addr (a.header + i)) := by
      intro i hi
      have hnw_s : ¬Within ((e.cpu.regs.get .rsp).toNat - 16) 8 (addr (a.header + i)) := by
        intro hw
        have hst := hRetSlotInStack _ hw
        have h1 := addr_add_any a.header i ▸ within_of_add hHdrFits0 hi
        exact (hadm.stackApart _ hst).2.2 (Or.inl (by unfold Within at h1 ⊢; omega))
      have hnw_7 : ¬Within (a.header + 16) 8 (addr (a.header + i)) := by
        intro hw
        have h1 := addr_add_any a.header i ▸ within_of_add hHdrFits0 hi
        unfold Within at h1 hw; omega
      have hnw_6 : ¬Within (a.header + 8) 8 (addr (a.header + i)) := by
        intro hw
        have h1 := addr_add_any a.header i ▸ within_of_add hHdrFits0 hi
        unfold Within at h1 hw; omega
      rw [hpresSha _ hnw_s, hpres7 _ hnw_7, hpres6 _ hnw_6]
    have hcongr := Mem.readN_congr sSha.mem s5.mem (addr a.header) 8 (fun i hi => by
      have ha : addr a.header + BitVec.ofNat 64 i = addr (a.header + i) := addr_add_any a.header i
      rw [ha]; exact hpres_0 i hi)
    change sSha.mem.readN (addr a.header) 8 = BitVec.ofNat 64 extent
    rw [hcongr]
    apply BitVec.eq_of_toNat_eq
    have h1 := readSize_q_u64At s5.mem s5.mem.read a.header (fun _ => rfl) hHdrFits0
    have h2 : u64At s5.mem.read a.header = extent := by
      rw [hmem5]; unfold u64At Mem.writeSize Size.bytes
      rw [readLE_write8 _ a.header _ hHdrFits0]
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    change (s5.mem.readSize .q (addr a.header)).toNat = (BitVec.ofNat 64 extent).toNat
    rw [h1, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : extent < 2 ^ 64)]
  have hhdr_offsetWord : Crypto.X86_64.headerOffset sSha = BitVec.ofNat 64 (a.bytes - a.header) := by
    change sSha.mem.readSize .q (sSha.regs.get .rdi + 8#64) = BitVec.ofNat 64 (a.bytes - a.header)
    rw [hrdiSha, addr_add_any]
    have hpres_8 : ∀ i, i < 8 →
        sSha.mem.read (addr (a.header + 8 + i)) = s6.mem.read (addr (a.header + 8 + i)) := by
      intro i hi
      have hnw_s : ¬Within ((e.cpu.regs.get .rsp).toNat - 16) 8 (addr (a.header + 8 + i)) := by
        intro hw
        have hst := hRetSlotInStack _ hw
        have h1 := addr_add_any (a.header + 8) i ▸ within_of_add hHdrFits8 hi
        exact (hadm.stackApart _ hst).2.2 (Or.inl (by unfold Within at h1 ⊢; omega))
      have hnw_7 : ¬Within (a.header + 16) 8 (addr (a.header + 8 + i)) := by
        intro hw
        have h1 := addr_add_any (a.header + 8) i ▸ within_of_add hHdrFits8 hi
        unfold Within at h1 hw; omega
      rw [hpresSha _ hnw_s, hpres7 _ hnw_7]
    have hcongr := Mem.readN_congr sSha.mem s6.mem (addr (a.header + 8)) 8 (fun i hi => by
      have ha : addr (a.header + 8) + BitVec.ofNat 64 i = addr (a.header + 8 + i) := addr_add_any _ i
      rw [ha]; exact hpres_8 i hi)
    change sSha.mem.readN (addr (a.header + 8)) 8 = BitVec.ofNat 64 (a.bytes - a.header)
    rw [hcongr]
    apply BitVec.eq_of_toNat_eq
    have h1 := readSize_q_u64At s6.mem s6.mem.read (a.header + 8) (fun _ => rfl) hHdrFits8
    have h2 : u64At s6.mem.read (a.header + 8) = a.bytes - a.header := by
      rw [hmem6]; unfold u64At Mem.writeSize Size.bytes
      rw [readLE_write8 _ (a.header + 8) _ hHdrFits8]
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    change (s6.mem.readSize .q (addr (a.header + 8))).toNat = (BitVec.ofNat 64 (a.bytes - a.header)).toNat
    rw [h1, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.bytes - a.header < 2 ^ 64)]
  have hhdr_countWord : sSha.mem.readSize .q (sSha.regs.get .rdi + 16#64) = BitVec.ofNat 64 a.length := by
    rw [hrdiSha, addr_add_any]
    have hpres_16 : ∀ i, i < 8 →
        sSha.mem.read (addr (a.header + 16 + i)) = s7.mem.read (addr (a.header + 16 + i)) := by
      intro i hi
      have hnw_s : ¬Within ((e.cpu.regs.get .rsp).toNat - 16) 8 (addr (a.header + 16 + i)) := by
        intro hw
        have hst := hRetSlotInStack _ hw
        have h1 := addr_add_any (a.header + 16) i ▸ within_of_add hHdrFits16 hi
        exact (hadm.stackApart _ hst).2.2 (Or.inl (by unfold Within at h1 ⊢; omega))
      rw [hpresSha _ hnw_s]
    have hcongr := Mem.readN_congr sSha.mem s7.mem (addr (a.header + 16)) 8 (fun i hi => by
      have ha : addr (a.header + 16) + BitVec.ofNat 64 i = addr (a.header + 16 + i) := addr_add_any _ i
      rw [ha]; exact hpres_16 i hi)
    change sSha.mem.readN (addr (a.header + 16)) 8 = BitVec.ofNat 64 a.length
    rw [hcongr]
    apply BitVec.eq_of_toNat_eq
    have h1 := readSize_q_u64At s7.mem s7.mem.read (a.header + 16) (fun _ => rfl) hHdrFits16
    have h2 : u64At s7.mem.read (a.header + 16) = a.length := by
      rw [hmem7]; unfold u64At Mem.writeSize Size.bytes
      rw [readLE_write8 _ (a.header + 16) _ hHdrFits16]
      simp only [addr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    change (s7.mem.readSize .q (addr (a.header + 16))).toNat = (BitVec.ofNat 64 a.length).toNat
    rw [h1, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.length < 2 ^ 64)]
  have hListSize : listSize sSha.mem.read a.header = extent := by
    change u64At sSha.mem.read a.header = extent
    rw [← readSize_q_u64At sSha.mem sSha.mem.read a.header (fun _ => rfl) hHdrFits0,
      show addr a.header = sSha.regs.get .rdi from hrdiSha.symm, hhdr_sizeWord,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSizeLt]
  have hListOff : listOffset sSha.mem.read a.header = a.bytes - a.header := by
    change u64At sSha.mem.read (a.header + 8) = a.bytes - a.header
    rw [← readSize_q_u64At sSha.mem sSha.mem.read (a.header + 8) (fun _ => rfl) hHdrFits8,
      ← addr_add_any, show addr a.header = sSha.regs.get .rdi from hrdiSha.symm]
    change (Crypto.X86_64.headerOffset sSha).toNat = a.bytes - a.header
    rw [hhdr_offsetWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hListCnt : listCount sSha.mem.read a.header = a.length := by
    change u64At sSha.mem.read (a.header + 16) = a.length
    rw [← readSize_q_u64At sSha.mem sSha.mem.read (a.header + 16) (fun _ => rfl) hHdrFits16,
      ← addr_add_any, show addr a.header = sSha.regs.get .rdi from hrdiSha.symm,
      hhdr_countWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt64]
  have hPayloadSame : ∀ i, i < a.length →
      sSha.mem.read (addr (a.bytes + i)) = m (addr (a.bytes + i)) := by
    intro i hi
    have hw_in : Within (a.bytes) a.length (addr (a.bytes + i)) := addr_add_any a.bytes i ▸ within_of_add hBytesFits hi
    have hnh : ¬Within a.header 24 (addr (a.bytes + i)) := by
      unfold Within at hw_in ⊢; omega
    have hns : ¬Within ((e.cpu.regs.get .rsp).toNat - 16) 8 (addr (a.bytes + i)) := by
      intro hw
      have hst := hRetSlotInStack _ hw
      apply (hadm.stackApart _ hst).2.1
      apply Or.inr
      refine ⟨good, ?_⟩
      change Within a.header ((a.bytes - a.header) + a.length) (addr (a.bytes + i))
      unfold Within at hw_in ⊢; omega
    exact hmemSha_outside_hdr _ hnh hns
  have hblBytes : byteListBytes sSha.mem.read a.header = bytesAt m a.bytes a.length :=
    byteListBytes_eq_bytesAt m sSha.mem.read a.header a.bytes a.length (by omega) hListOff hListCnt hPayloadSame
  let msg := byteListAt sSha.mem.read a.header
  have hmsgSz : msg.size = extent := by dsimp [msg, byteListAt]; exact hListSize
  have hmsgOff : msg.offset = a.bytes - a.header := by dsimp [msg, byteListAt]; exact hListOff
  have hmsgBytesSz : msg.bytes.size = a.length := by
    dsimp [msg, byteListAt]; rw [hblBytes, bytesAt_size]
  have hblHeader : ByteListHeader sSha.mem.read a.header := by
    refine ⟨hHdr8, by rw [hListOff]; omega, ?_, ?_, ?_⟩
    · rw [hListOff]; omega
    · rw [hListOff, hListCnt, hListSize]
    · unfold Fits at hBytesFits ⊢; rw [hListSize]; omega
  have hmsgWf : msg.WellFormed := byteListAt_wellFormed sSha.mem.read a.header hblHeader
  -- Establish CallerEntry for crypto_sha256 at sSha
  have hEntry : Crypto.X86_64.CallerEntry shaBase sSha msg extent := by
    have hbl_eq : a.header = (sSha.regs.get .rdi).toNat := by
      rw [hrdiSha, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hHdrLt]
    have hrsp_mod : (sSha.regs.get .rsp).toNat % 16 = 8 := by
      have := hadm.aligned; rw [hrspSha_nat]; omega
    have hsp_ge504 : 504 ≤ (sSha.regs.get .rsp).toNat := by
      rw [hrspSha_nat]; omega
    have hinValid : (Crypto.X86_64.inputRegion sSha extent).Valid := by
      change (sSha.regs.get .rdi).toNat + extent ≤ 2 ^ 64
      unfold Fits at hBytesFits
      rw [← hbl_eq]; dsimp [extent]; omega
    have houtValid : (Crypto.X86_64.outputRegion sSha).Valid := by
      change (sSha.regs.get .rsi).toNat + 32 ≤ 2 ^ 64
      rw [hrsiSha, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOutLt]
      unfold Fits at hOutFits; exact hOutFits
    have hstkValid : (Crypto.X86_64.stackRegion sSha).Valid := by
      unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Valid; dsimp only
      change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 512 ≤ 2 ^ 64
      rw [addr_sub_eq _ 504 hsp_ge504, hrspSha_nat]; omega
    have himgValid : (Crypto.X86_64.imageRegion shaBase).Valid := hShaFit
    have hretCanon : canonical (sSha.mem.readSize .q (sSha.regs.get .rsp)) = true := by
      rw [hretSlotVal]
      exact bytesLoaded_canonical_at hLoadCaller0 58 (by rw [linkedBytes_size]; decide)
    refine
      { live := hliveSha
        pc := hripSha
        loaded := hLoadSSha
        layout := hmsgWf
        size64 := by rw [hmsgSz]; exact hSizeLt
        accessible := by rw [hmsgSz]
        bound := by rw [hmsgBytesSz]; exact hLenBound
        stackAligned := hrsp_mod
        inputAligned := by rw [← hbl_eq]; exact hHdr8
        inputValid := hinValid
        outputValid := houtValid
        stackValid := hstkValid
        imageValid := himgValid
        inputStack := ?_
        imageStack := ?_
        stackOutput := ?_
        imageOutput := ?_
        inputOutput := ?_
        imageCanonical := hShaCan
        returnCanonical := hretCanon
        sizeWord := by rw [hmsgSz]; exact hhdr_sizeWord
        offsetWord := by rw [hmsgOff]; exact hhdr_offsetWord
        countWord := ?_
        bytes := ?_ }
    · intro p ⟨h1, h2⟩
      unfold Crypto.X86_64.inputRegion Crypto.Baseline.Region.Contains at h1; dsimp only at h1
      unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Contains at h2; dsimp only at h2
      change (sSha.regs.get .rdi).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rdi).toNat + extent at h1
      change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat ≤ p.toNat ∧
        p.toNat < (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 512 at h2
      rw [← hbl_eq] at h1
      rw [addr_sub_eq _ 504 hsp_ge504, hrspSha_nat] at h2
      have hst : stack e p := stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
      exact (hadm.stackApart p hst).2.1 (Or.inr ⟨good, h1⟩)
    · intro p ⟨h1, h2⟩
      unfold Crypto.X86_64.imageRegion Crypto.Baseline.Region.Contains at h1; dsimp only at h1
      unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Contains at h2; dsimp only at h2
      change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat ≤ p.toNat ∧
        p.toNat < (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 512 at h2
      rw [addr_sub_eq _ 504 hsp_ge504, hrspSha_nat] at h2
      have hst : stack e p := stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
      have h1' : shaBase.toNat ≤ p.toNat := h1.1
      have h2' : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := h1.2
      rw [hShaBaseNat] at h1' h2'
      rw [shaImage_size] at h2'
      have hc : Contract.code e p := (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
      exact (hadm.stackApart p hst).1 hc
    · intro p ⟨h1, h2⟩
      unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Contains at h1; dsimp only at h1
      unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at h2; dsimp only at h2
      change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat ≤ p.toNat ∧
        p.toNat < (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 512 at h1
      rw [addr_sub_eq _ 504 hsp_ge504, hrspSha_nat] at h1
      rw [hrsiSha, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOutLt] at h2
      have hst : stack e p := stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
      exact (hadm.stackApart p hst).2.2 (Or.inr h2)
    · intro p ⟨h1, h2⟩
      unfold Crypto.X86_64.imageRegion Crypto.Baseline.Region.Contains at h1; dsimp only at h1
      unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at h2; dsimp only at h2
      rw [hrsiSha, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOutLt] at h2
      have h1' : shaBase.toNat ≤ p.toNat := h1.1
      have h2' : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := h1.2
      rw [hShaBaseNat] at h1' h2'
      rw [shaImage_size] at h2'
      have hc : Contract.code e p := (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
      exact hadm.dataApart p (Or.inr h2) hc
    · intro p ⟨h1, h2⟩
      unfold Crypto.X86_64.inputRegion Crypto.Baseline.Region.Contains at h1; dsimp only at h1
      unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at h2; dsimp only at h2
      change (sSha.regs.get .rdi).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rdi).toNat + extent at h1
      rw [← hbl_eq] at h1
      rw [hrsiSha, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOutLt] at h2
      dsimp only [extent] at h1
      rcases hApart with hA | hA <;> omega
    · unfold Crypto.X86_64.headerLength
      rw [show (16 : Val) = 16#64 from rfl, hhdr_countWord, hmsgBytesSz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt64]
    · intro i
      have hi : i.val < a.length := by simpa [hmsgBytesSz] using i.isLt
      have h1 : sSha.mem.read (sSha.regs.get .rdi + BitVec.ofNat 64 (msg.offset + i.val)) =
          sSha.mem.read (addr (a.bytes + i.val)) := by
        have hadd : sSha.regs.get .rdi + BitVec.ofNat 64 (msg.offset + i.val) = addr (a.bytes + i.val) := by
          rw [hrdiSha, hmsgOff, addr_add_any, ← Nat.add_assoc, Nat.add_sub_cancel' (by omega)]
        rw [hadd]
      have h2 : msg.bytes.get! i.val = byteAt m (a.bytes + i.val) :=
        (congrArg (fun b : ByteArray => b.get! i.val) (byteListAt_bytes sSha.mem.read a.header ▸ hblBytes)).trans
          (bytesAt_get! m a.bytes a.length i.val hi)
      rw [h1, h2, hPayloadSame i.val hi]
      rfl
  -- Helper: ObservedExecution -> Execution
  have observed_to_execution : ∀ {shaBase : Val} {s out : Cpu} {events : List Crypto.X86_64.Event},
      Crypto.X86_64.ObservedExecution shaBase s events out →
      Crypto.X86_64.Execution shaBase s (events.map (fun ev => (ev.1, ev.2.1))) out := by
    intro shaBase s out events hobs
    induction hobs with
    | nil => exact .nil _
    | @cons s next out i _ _ hfet hexec _ _ ih => exact .cons hfet hexec ih
  -- Run crypto_sha256 via CryptoCall.sha256_call
  have hfetchSha : ∀ u i, Crypto.X86_64.fetch shaBase u = some i → e.fetch u = some i := by
    intro u i hf
    rw [hFetch]
    exact fetchWithSha_sha (fetchAt_localOnly (callDisp e) e.base) (by omega) hShaFit
      (Or.inl (by omega)) hf
  have hShaBound : (byteListBytes sSha.mem.read a.header).size < 2 ^ 61 := by
    rw [hblBytes, bytesAt_size]; exact hLenBound
  obtain ⟨outSha, trSha, resSha⟩ := sha256_call hfetchSha hrsiSha hShaBound hEntry
  obtain ⟨outObs, _, _, hObs⟩ := Crypto.X86_64.sha256_observed shaBase sSha msg extent hEntry
  obtain ⟨outSc, trSc, obsSc, hSc⟩ := Crypto.X86_64.sha256_serial_contract hEntry
  have hrunSc := lift_sha hfetchSha hSc.executed
  have hclSc : closes 0 trSc = true := closes_sha hSc.last hSc.beforeReturn hSc.scalar
  obtain ⟨htr_eq_sc, hout_eq_sc⟩ := closes_unique resSha.run resSha.closes hrunSc hclSc
  have hexecObs := observed_to_execution hObs
  have hlenObs : (Crypto.X86_64.callEvents shaBase sSha msg).length = Crypto.X86_64.callSteps msg.bytes.size :=
    Crypto.X86_64.callEvents_length shaBase sSha msg
  have hlenEq : ((Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => (ev.1, ev.2.1))).length = trSc.length := by
    rw [List.length_map, hlenObs, hSc.count]
  obtain ⟨htr_obs_sc_sym, _⟩ := execution_unique_of_len hexecObs hSc.executed hlenEq
  have htr_obs_sc : trSc = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => (ev.1, ev.2.1)) :=
    htr_obs_sc_sym.symm
  have houtLive : outSha.ms = none := resSha.live
  have houtRip : outSha.rip = e.base + 58#64 := resSha.pc.trans hretSlotVal
  have houtRsp : outSha.regs.get .rsp = e.cpu.regs.get .rsp - 8#64 := by
    rw [resSha.rsp, hrspSha]
    bv_omega
  have houtDf : outSha.flags.df = false := resSha.df.trans hdfSha
  have houtPres_outside : ∀ p, ¬Within a.out 32 p → ¬Within ((e.cpu.regs.get .rsp).toNat - 520) 512 p →
      outSha.mem.read p = sSha.mem.read p := by
    intro p hnw hns
    apply resSha.frame p
    · intro h
      apply hnw
      unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at h; dsimp only at h
      rw [hrsiSha, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOutLt] at h
      exact h
    · intro h
      apply hns
      unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Contains at h; dsimp only at h
      change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat ≤ p.toNat ∧
        p.toNat < (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 512 at h
      have h504 : (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat = (e.cpu.regs.get .rsp).toNat - 520 := by
        rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; rw [hrspSha_nat]; omega), hrspSha_nat]
        simp; omega
      rw [h504] at h
      exact h
  have hLoadC_out : bytesLoaded (linkedBytes (callDisp e)) e.base outSha.mem := by
    refine bytesLoaded_preserved (linkedBytes (callDisp e)) e.base sSha.mem outSha.mem hLoadCSha ?_
    intro p hp
    rw [linkedBytes_size] at hp
    have hp_lt : (p - e.base).toNat < 70 := by simpa [linkedBytes_size] using hp
    have hle : e.base.toNat ≤ p.toNat := by
      by_contra h
      have h1 : (p - e.base).toNat = (2 ^ 64 + p.toNat - e.base.toNat) % 2 ^ 64 := by
        rw [BitVec.toNat_sub]; omega
      have hlt : 2 ^ 64 + p.toNat - e.base.toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt] at h1
      omega
    have hsub : (p - e.base).toNat = p.toNat - e.base.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]
    apply houtPres_outside p
    · intro hw; exact hadm.dataApart p (Or.inr hw) ((code_iff e hTextFit p).2 ⟨hle, by omega⟩)
    · intro hw; unfold Within at hw
      exact hStkNotCaller p (stack_of_sub_range e hbound hStackFits p (by omega) (by omega)) hp_lt
  -- Step 9: i33 (add rsp, 8) at +33 -> +37
  have hfResume : e.fetch outSha = some iJump := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase outSha 58 iJump hLoadC_out houtRip rfl (by decide)
  have hResumeTarget : outSha.rip + 2#64 + 5#64 = e.base + 65#64 := by
    rw [houtRip, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hResumeCan : canonical (outSha.rip + 2#64 + 5#64) = true := by
    rw [hResumeTarget]
    exact bytesLoaded_canonical_at hLoadCaller0 65 (by rw [linkedBytes_size]; decide)
  obtain ⟨s9, hs9_eq⟩ := mk_step iJump outSha
  have hs9 := step_resume outSha houtLive hResumeCan
  rw [hs9_eq] at hs9
  have hrip9 : s9.rip = e.base + 65#64 := by rw [hs9]; exact hResumeTarget
  have hmem9 : s9.mem = outSha.mem := by rw [hs9]; rfl
  have hreg9 : s9.regs = outSha.regs := by rw [hs9]; rfl
  have hdf9 : s9.flags.df = false := hs9.symm ▸ houtDf
  have hlive9 : s9.ms = none := hs9.symm ▸ houtLive
  have hf9 : e.fetch s9 = some i33 := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase s9 65 i33 (hmem9 ▸ hLoadC_out) hrip9 rfl (by decide)
  obtain ⟨s10, hs10_eq⟩ := mk_step i33 s9
  have hs10 := step_i33 s9 hlive9
  rw [hs10_eq] at hs10
  have hrip10 : s10.rip = e.base + 69#64 := by rw [hs10.2.1, hrip9, BitVec.add_assoc]; rfl
  have hrsp10 : s10.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs10.2.2.1, hreg9, houtRsp]; bv_omega
  have hrg10 : ∀ g, g ≠ .rsp → s10.regs.get g = outSha.regs.get g := by
    intro g hg; rw [hs10.2.2.2.1 g hg, hreg9]
  have hmem10 : s10.mem = outSha.mem := hs10.2.2.2.2.2.trans hmem9

  have hf10 : e.fetch s10 = some i37 := by
    rw [hFetch]; exact caller_fetch_of_loaded e.base shaBase s10 69 i37 (hmem10 ▸ hLoadC_out) hrip10 rfl (by decide)
  have hretSlot_pres : s10.mem.readSize .q (s10.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hmem10, hrsp10]
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    have hadd : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hstk_j : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
      stack_of_sub_range e hbound hStackFits _ (by omega) (by omega)
    have hnw_out : ¬Within a.out 32 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun hw =>
      (hadm.stackApart _ hstk_j).2.2 (Or.inr hw)
    have hnw_hdr : ¬Within a.header 24 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun hw =>
      (hadm.stackApart _ hstk_j).2.2 (Or.inl hw)
    have hnw_stk512 : ¬Within ((e.cpu.regs.get .rsp).toNat - 520) 512 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro hw; unfold Within at hw; omega
    have hnw_retSlot : ¬Within ((e.cpu.regs.get .rsp).toNat - 16) 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro hw; unfold Within at hw; omega
    rw [houtPres_outside _ hnw_out hnw_stk512, hmemSha_outside_hdr _ hnw_hdr hnw_retSlot]
    exact (hadm.memory _).symm
  have hretCan_f : canonical (s10.mem.readSize .q (s10.regs.get .rsp)) = true := by
    rw [hretSlot_pres]; exact hRetCanon0
  obtain ⟨f, hf_eq⟩ := mk_step i37 s10
  have hsf := step_i37 s10 hs10.1 hretCan_f
  rw [hf_eq] at hsf
  have hripf : f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) :=
    hsf.2.1.trans hretSlot_pres
  have hrspf : f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 := by
    rw [hsf.2.2.1, hrsp10]
  have hrgf : ∀ g, g ≠ .rsp → f.regs.get g = s10.regs.get g := hsf.2.2.2.1
  have hmemf : f.mem = outSha.mem := hsf.2.2.2.2.2.trans hmem10
  -- Assemble full trace
  let trStores : List (Val × Instr) :=
    [(s4.rip, i14), (s5.rip, i17), (s6.rip, i21), (s7.rip, i25)]
  let trLocal := preTrace e ++ trStores
  let trTail := trStores ++ [(s8.rip, i28 (callDisp e))]
  let trPre := preTrace e ++ trTail
  let trPost : List (Val × Instr) := [(outSha.rip, iJump), (s9.rip, i33)]
  let trFull : List (Val × Instr) := trPre ++ trSha ++ trPost ++ [(s10.rip, i37)]
  have hrunTail : Run e.fetch s4 trTail sSha :=
    run_cons_step hlive_u13 hf4 hs5_eq
      (run_cons_step hs5.1 hf5 hs6_eq
      (run_cons_step hs6.1 hf6 hs7_eq
      (run_cons_step hs7.1 hf7 hs8_eq
      (run_cons_step hs8.1 hf8 hsSha_eq
      (.nil _)))))
  have hrunPre : Run e.fetch s0 trPre sSha := hRunPre.append hrunTail
  have hPreSplit : observe s0 (trPre.map Prod.snd) =
      observe s0 ((preTrace e).map Prod.snd) ++ observe s4 (trTail.map Prod.snd) := by
    have hFold : ((preTrace e).map Prod.snd).foldl (fun st i => X86.step i st) s0 = s4 :=
      run_foldl_eq hRunPre
    simp only [trPre, List.map_append, observe_append, hFold]
  have hrunPostPrefix : Run e.fetch outSha trPost s10 := run_cons_step houtLive hfResume hs9_eq (run_cons_step hlive9 hf9 hs10_eq (.nil _))
  have hrunPost : Run e.fetch outSha (trPost ++ [(s10.rip, i37)]) f :=
    hrunPostPrefix.append (run_cons_step hs10.1 hf10 hf_eq (.nil _))
  have hrunFull : Run e.fetch s0 trFull f := by
    simpa [trFull, List.append_assoc] using hrunPre.append (resSha.run.append hrunPost)
  have hclPost : closes 0 (trPost ++ [(s10.rip, i37)]) = true :=
    closes_append_ret (by simp [trPost, isReturn, isCall]) rfl
  have hclShaPost : closes 1 (trSha ++ (trPost ++ [(s10.rip, i37)])) = true :=
    resSha.closesAppend 0 _ ▸ hclPost
  have hclFull : closes 0 trFull = true := by
    have hpre : ∀ p ∈ trLocal, isReturn p.2 = false ∧ isCall p.2 = false := by
      intro p hp
      simp only [trLocal, preTrace, trStores, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl, rfl⟩
    have hcall : closes 0 ((s8.rip, i28 (callDisp e)) :: (trSha ++ (trPost ++ [(s10.rip, i37)]))) = true :=
      hclShaPost
    simpa [trFull, trPre, trLocal, trStores, trTail, List.append_assoc] using
      closes_append_no_ret_call trLocal _ hpre hcall
  let obs := observe s0 (trFull.map Prod.snd)
  have hobs_split : obs =
      observe s0 (trPre.map Prod.snd) ++
      observe sSha (trSha.map Prod.snd) ++
      observe outSha (trPost.map Prod.snd) ++
      observe s10 [i37] := by
    have h1 := run_foldl_eq hrunPre
    have h2 := run_foldl_eq resSha.run
    have h3 := run_foldl_eq hrunPostPrefix
    dsimp [obs, trFull]
    simp only [List.map_append, List.map_cons, List.map_nil, observe_append, List.append_assoc]
    rw [h1, h2, h3]
  have hreads_pre : dataBytes e false (observe s0 (trPre.map Prod.snd)) =
      (DataAccess.addresses ⟨false, addr a.lengthAddr, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
    rw [hPreSplit, dataBytes_append, hPreReads]
    unfold dataBytes
    simp [trTail, trStores, i28, observe, hs5_eq, hs6_eq, hs7_eq, hs8_eq, accessList, accessOf,
      dataAccesses, operandAccess]
  have hwrites_pre : dataBytes e true (observe s0 (trPre.map Prod.snd)) =
      (DataAccess.addresses ⟨true, addr a.header, 8⟩ ++
       DataAccess.addresses ⟨true, addr (a.header + 8), 8⟩ ++
       DataAccess.addresses ⟨true, addr (a.header + 16), 8⟩).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
    rw [hPreSplit, dataBytes_append, hPreWrites, List.nil_append]
    have hret_stk : ∀ p ∈ DataAccess.addresses ⟨true, s8.regs.get .rsp - 8#64, 8⟩, stack e p := by
      intro p hp
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      rw [hretSlotAddr]
      exact hRetSlotInStack _ (within_of_add hRetSlotFits hj)
    have hpre_eq : dataBytes e true (observe s4 (trTail.map Prod.snd)) =
        ((DataAccess.addresses ⟨true, addr a.header, 8⟩ ++
          DataAccess.addresses ⟨true, addr (a.header + 8), 8⟩ ++
          DataAccess.addresses ⟨true, addr (a.header + 16), 8⟩) ++
         DataAccess.addresses ⟨true, s8.regs.get .rsp - 8#64, 8⟩).filter
          (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
      unfold dataBytes
      simp [trTail, trStores, i28, observe, hs5_eq, hs6_eq, hs7_eq, hs8_eq,
        accessList, accessOf, dataAccesses, operandAccess, Ea.offset, Ea.addr,
        hrdi4, hrdi5, hrdi6, addr_add_any, List.append_assoc]
    rw [hpre_eq, List.filter_append]
    have hnil : (DataAccess.addresses ⟨true, s8.regs.get .rsp - 8#64, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp; simp [hret_stk p hp]
    rw [hnil, List.append_nil]
  have hreads_post : dataBytes e false (observe outSha (trPost.map Prod.snd) ++ observe s10 [i37]) = [] := by
    rw [dataBytes_append]
    have h1 : dataBytes e false (observe outSha (trPost.map Prod.snd)) = [] := by
      unfold dataBytes; simp [trPost, observe, hs9_eq, accessList, accessOf, dataAccesses, operandAccess]
    have h2 : dataBytes e false (observe s10 [i37]) = [] := by
      have hr := (ret_accesses_filtered e s10 i37 rfl (by rw [hbound]; decide) (by rw [hbound]; decide) hrsp10).1
      exact hr
    rw [h1, h2]; rfl
  have hwrites_post : dataBytes e true (observe outSha (trPost.map Prod.snd) ++ observe s10 [i37]) = [] := by
    rw [dataBytes_append]
    have h1 : dataBytes e true (observe outSha (trPost.map Prod.snd)) = [] := by
      unfold dataBytes; simp [trPost, observe, hs9_eq, accessList, accessOf, dataAccesses, operandAccess]
    have h2 : dataBytes e true (observe s10 [i37]) = [] := by
      unfold dataBytes; simp [observe, accessList, accessOf, dataAccesses]
    rw [h1, h2]; rfl
  -- Sha reads/writes
  have hdwSha : Crypto.X86_64.DataWithin (Crypto.X86_64.callRead shaBase sSha msg extent)
      (Crypto.X86_64.callBorrow shaBase sSha extent).exclusive
      (Crypto.X86_64.callEvents shaBase sSha msg) :=
    Crypto.X86_64.sha256_data_within hEntry
  have htrSha_eq : trSha = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => (ev.1, ev.2.1)) := by
    rw [htr_eq_sc, ← htr_obs_sc]
  have hsha_reads_mem : ∀ p ∈ dataBytes e false (observe sSha (trSha.map Prod.snd)), spec.readable m a p := by
    intro p hp
    have hmap : trSha.map Prod.snd = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => ev.2.1) := by
      rw [htrSha_eq, List.map_map]; rfl
    rw [hmap] at hp
    unfold dataBytes at hp
    rw [observed_accessList hObs, flatMap_filter_dataBytes] at hp
    have hexcl := dataWithin_read_mem e _ _ _ hdwSha hp
    rcases hexcl with ⟨hinput, _⟩ | himg | hret | hstk
    · unfold Crypto.X86_64.inputRegion Crypto.Baseline.Region.Contains at hinput; dsimp only at hinput
      change (sSha.regs.get .rdi).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rdi).toNat + extent at hinput
      rw [hrdiSha, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hHdrLt] at hinput
      exact Or.inr ⟨good, hinput⟩
    · exfalso
      simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at hp
      rcases hp with ⟨_, _, _, _, hnc⟩
      apply hnc
      unfold Crypto.X86_64.imageRegion Crypto.Baseline.Region.Contains at himg; dsimp only at himg
      rw [code_iff e hTextFit]
      have h1 : shaBase.toNat ≤ p.toNat := himg.1
      have h2 : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := himg.2
      rw [hShaBaseNat] at h1 h2
      rw [shaImage_size] at h2
      omega
    · exfalso
      simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at hp
      rcases hp with ⟨_, _, _, hns, _⟩
      apply hns
      unfold Crypto.Baseline.Region.Contains at hret; dsimp only at hret
      change (sSha.regs.get .rsp).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rsp).toNat + 8 at hret
      rw [hrspSha_nat] at hret
      exact stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
    · exfalso
      simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at hp
      rcases hp with ⟨_, _, _, hns, _⟩
      apply hns
      unfold Crypto.Baseline.Region.Contains Crypto.X86_64.frameBase at hstk; dsimp only at hstk
      change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat ≤ p.toNat ∧
        p.toNat < (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 504 at hstk
      rw [addr_sub_eq _ 504 (by rw [hrspSha_nat]; omega), hrspSha_nat] at hstk
      exact stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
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
      rw [hrsiSha, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOutLt] at hout
      exact Or.inr hout
    · exfalso
      simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at hp
      rcases hp with ⟨_, _, _, hnstk, _⟩
      apply hnstk
      unfold Crypto.Baseline.Region.Contains Crypto.X86_64.frameBase at hstk; dsimp only at hstk
      change (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat ≤ p.toNat ∧
        p.toNat < (sSha.regs.get .rsp - BitVec.ofNat 64 504).toNat + 504 at hstk
      rw [addr_sub_eq _ 504 (by rw [hrspSha_nat]; omega), hrspSha_nat] at hstk
      exact stack_of_sub_range e hbound hStackFits p (by omega) (by omega)
  -- Canonical callEvents for PublicTrace
  let refCpu : Cpu := { (default : Cpu) with
    regs := ((Regs.set default .rdi (addr a.header)).set .rsi (addr a.out)).set .rsp
      (e.cpu.regs.get .rsp - 16#64) }
  let refMsg : Crypto.Reference.ByteList :=
    ⟨extent, a.bytes - a.header, ByteArray.mk (Array.replicate a.length 0)⟩
  have hCallEventsEq : Crypto.X86_64.callEvents shaBase sSha msg =
      Crypto.X86_64.callEvents shaBase refCpu refMsg :=
    callEvents_eq_of_public shaBase sSha refCpu msg refMsg
      (by rw [hrspSha]; simp [refCpu, Regs.get_set_same])
      (by rw [hrdiSha]; simp [refCpu, Regs.get_set_same, Regs.get_set_ne])
      (by rw [hrsiSha]; simp [refCpu, Regs.get_set_same, Regs.get_set_ne])
      hmsgOff (by rw [hmsgBytesSz]; simp [refMsg, ByteArray.size, Array.size_replicate])
  have hsha_reads_eq : dataBytes e false (observe sSha (trSha.map Prod.snd)) =
      (((Crypto.X86_64.callEvents shaBase refCpu refMsg).flatMap
        (fun x => x.2.2.filter (·.write == false))).flatMap
        (fun a => (toLanternDA a).addresses)).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
    have hmap : trSha.map Prod.snd = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => ev.2.1) := by
      rw [htrSha_eq, List.map_map]; rfl
    rw [hmap]
    unfold dataBytes
    rw [observed_accessList hObs, flatMap_filter_dataBytes, dataBytes_eq_callEvents, hCallEventsEq]
  have hsha_writes_eq : dataBytes e true (observe sSha (trSha.map Prod.snd)) =
      (((Crypto.X86_64.callEvents shaBase refCpu refMsg).flatMap
        (fun x => x.2.2.filter (·.write == true))).flatMap
        (fun a => (toLanternDA a).addresses)).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
    have hmap : trSha.map Prod.snd = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => ev.2.1) := by
      rw [htrSha_eq, List.map_map]; rfl
    rw [hmap]
    unfold dataBytes
    rw [observed_accessList hObs, flatMap_filter_dataBytes, dataBytes_eq_callEvents, hCallEventsEq]
  have hAllReads : dataBytes e false obs =
      ((DataAccess.addresses ⟨false, addr a.lengthAddr, 8⟩ ++ ((Crypto.X86_64.callEvents shaBase refCpu refMsg).flatMap
        (fun x => x.2.2.filter (·.write == false))).flatMap
        (fun a => (toLanternDA a).addresses))).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
    rw [hobs_split, dataBytes_append, dataBytes_append, dataBytes_append, List.append_assoc,
      ← dataBytes_append e false (observe outSha (trPost.map Prod.snd)) (observe s10 [i37]),
      hreads_pre, hsha_reads_eq, hreads_post]
    rw [List.append_nil, ← List.filter_append]
  have hAllWrites : dataBytes e true obs =
      (((DataAccess.addresses ⟨true, addr a.header, 8⟩ ++
        DataAccess.addresses ⟨true, addr (a.header + 8), 8⟩ ++
        DataAccess.addresses ⟨true, addr (a.header + 16), 8⟩) ++
        ((Crypto.X86_64.callEvents shaBase refCpu refMsg).flatMap
          (fun x => x.2.2.filter (·.write == true))).flatMap
          (fun a => (toLanternDA a).addresses))).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
    rw [hobs_split, dataBytes_append, dataBytes_append, dataBytes_append, List.append_assoc,
      ← dataBytes_append e true (observe outSha (trPost.map Prod.snd)) (observe s10 [i37]),
      hwrites_pre, hsha_writes_eq, hwrites_post, List.append_nil, ← List.filter_append]
  -- Calls
  have hcalls_pre : calls e (observe s0 (trPre.map Prod.snd)) = ["crypto_sha256"] := by
    have hcallName : callName e s8 (i28 (callDisp e)) = some "crypto_sha256" := by
      unfold callName
      dsimp [i28]
      rw [hcallTarget, hCalleeName]
    rw [hPreSplit, calls_append, hPreCalls, List.nil_append]
    unfold calls
    simp [trTail, trStores, observe, hs5_eq, hs6_eq, hs7_eq, hs8_eq, hcallName,
      callName_none_of_not_call e s4 i14 rfl, callName_none_of_not_call e s5 i17 rfl,
      callName_none_of_not_call e s6 i21 rfl, callName_none_of_not_call e s7 i25 rfl]
  have hcalls_sha : calls e (observe sSha (trSha.map Prod.snd)) = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    have hsnd := observe_mem_snd hx
    rw [List.mem_map] at hsnd
    rcases hsnd with ⟨p, hp, hpeq⟩
    rw [← hpeq]; exact resSha.noCalls p hp
  have hcalls_post : calls e (observe outSha (trPost.map Prod.snd) ++ observe s10 [i37]) = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [trPost, List.map_cons, List.map_nil, observe, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl) | rfl <;> rfl
  have hAllCalls : calls e obs = ["crypto_sha256"] := by
    rw [hobs_split, calls_append, calls_append, calls_append, List.append_assoc,
      ← calls_append e (observe outSha (trPost.map Prod.snd)) (observe s10 [i37]),
      hcalls_pre, hcalls_sha, hcalls_post]
    simp
  -- Stack bound
  have hstack_pre : ∀ x ∈ observe s0 (trPre.map Prod.snd), (s0.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 528 := by
    intro x hx
    rw [hPreSplit] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Nat.le_trans (hPreStack x hx) (by decide)
    · simp only [trTail, trStores, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        observe, hs5_eq, hs6_eq, hs7_eq, hs8_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl
      · rw [hsp_u13]; bv_omega
      · rw [hreg5, hsp_u13]; bv_omega
      · rw [hreg6, hsp_u13]; bv_omega
      · rw [hreg7, hsp_u13]; bv_omega
      · rw [hrsp8, ← hs0_rsp]; bv_omega
  have hstack_sha : ∀ x ∈ observe sSha (trSha.map Prod.snd), (s0.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 528 := by
    intro x hx
    have hmem_sp : x.1.regs.get .rsp ∈ Crypto.X86_64.stackTrace (trSha.map Prod.snd) sSha := by
      rw [stackTrace_eq_observe_rsp]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [htr_eq_sc] at hmem_sp
    obtain ⟨used, hused, heq⟩ := hSc.stackBound _ hmem_sp
    rw [heq, hrspSha, hs0_rsp]
    bv_omega
  have hstack_post : ∀ x ∈ observe outSha (trPost.map Prod.snd) ++ observe s10 [i37],
      (s0.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 528 := by
    intro x hx
    simp only [trPost, List.map_cons, List.map_nil, observe, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl) | rfl
    · rw [houtRsp, hs0_rsp]; bv_omega
    · rw [hs9_eq, hreg9, houtRsp, hs0_rsp]; bv_omega
    · rw [hrsp10, hs0_rsp]; bv_omega
  have hAllStack : stackUse e obs ≤ 528 := by
    apply stackUse_le_of_all
    intro x hx
    rw [hobs_split] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact hstack_pre x hx
        · exact hstack_sha x hx
      · exact hstack_post x (List.mem_append_left _ hx)
    · exact hstack_post x (List.mem_append_right _ hx)
  -- Steps
  have hAllSteps : trFull.length = 21 + Crypto.X86_64.callSteps a.length := by
    simp only [trFull, trPre, preTrace, trStores, trTail, trPost, List.length_append, List.length_cons, List.length_nil]
    rw [resSha.steps, hblBytes, bytesAt_size]
    omega
  -- Returned rax = 0
  have hrax_f : f.regs.get .rax = 0#64 := by
    rw [hrgf .rax (by decide), hrg10 .rax (by decide)]
    exact resSha.status
  -- Header preserved in f.mem
  have hf_hdr_pres : ∀ p, Within a.header 24 p → f.mem.read p = sSha.mem.read p := by
    intro p hp
    have hnw_out : ¬Within a.out 32 p := by
      intro ho
      unfold Apart at hHdrOutApart
      rcases hHdrOutApart with hA | hA <;> (unfold Within at hp ho; omega)
    have hnw_stk512 : ¬Within ((e.cpu.regs.get .rsp).toNat - 520) 512 p := by
      intro hs
      have hst := stack_of_sub_range e hbound hStackFits p (by unfold Within at hs; omega) (by unfold Within at hs; omega)
      exact (hadm.stackApart p hst).2.2 (Or.inl hp)
    rw [hmemf, houtPres_outside p hnw_out hnw_stk512]
  have publicCall := hCallEventsEq
  change Crypto.X86_64.callEvents shaBase sSha msg = publicShaEvents e a at publicCall
  have hPCs : trFull.map Prod.fst = successPCs e a := by
    dsimp only [trFull, trPre, trTail]
    rw [htrSha_eq, publicCall]
    simp [successPCs, trStores, trPost, hpc_u13, hrip5, hrip6, hrip7, hrip8, houtRip,
      hrip9, hrip10, List.map_append, List.map_map, List.append_assoc]
  have hAccSha : accessList (observe sSha (trSha.map Prod.snd)) =
      (publicShaEvents e a).flatMap (fun ev => ev.2.2.map toLanternDA) := by
    have hmap : trSha.map Prod.snd = (Crypto.X86_64.callEvents shaBase sSha msg).map
        (fun ev => ev.2.1) := by rw [htrSha_eq, List.map_map]; rfl
    rw [hmap, observed_accessList hObs, publicCall]
  have hAccTail : accessList (observe s4 (trTail.map Prod.snd)) =
      [⟨true, addr a.header, 8⟩, ⟨true, addr (a.header + 8), 8⟩,
        ⟨true, addr (a.header + 16), 8⟩, ⟨true, e.cpu.regs.get .rsp - 16#64, 8⟩] := by
    have hCallSP : s8.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 16#64 := by
      rw [hrsp8]; bv_omega
    simp [trTail, trStores, i28, observe, hs5_eq, hs6_eq, hs7_eq, hs8_eq, accessList,
      accessOf, dataAccesses, operandAccess, Ea.offset, Ea.addr, hrdi4, hrdi5, hrdi6,
      addr_add_any, hCallSP]
  have hAcc : accessList obs = successAccesses e a := by
    have hAppend (l r : List (Cpu × Instr)) : accessList (l ++ r) = accessList l ++ accessList r :=
      List.flatMap_append
    rw [hobs_split, hPreSplit, hAppend, hAppend, hAppend, hAppend, hPreRaw, hAccTail, hAccSha]
    simp [successAccesses, trPost, observe, accessList, accessOf,
      dataAccesses, operandAccess, hrsp10, List.append_assoc]
  have hPlatToSha : Crypto.X86_64.platformState sSha = Crypto.X86_64.platformState s4 := by
    apply runPlatform hrunTail
    intro p hp u live
    simp only [trTail, trStores, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.mem {base := some .rdi}) (.reg .r8), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u
        ⟨.mov .q (.mem {base := some .rdi, disp := 8#64}) (.reg .rax), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u
        ⟨.mov .q (.mem {base := some .rdi, disp := 16#64}) (.reg .rdx), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .q (.reg .rsi) (.reg .rcx), rfl⟩
    · exact directCallPlatform u _ live
  have hPlatSha : Crypto.X86_64.platformState outSha = Crypto.X86_64.platformState sSha :=
    hout_eq_sc.symm ▸ hSc.platform
  have hPlatAfter : Crypto.X86_64.platformState f = Crypto.X86_64.platformState outSha := by
    apply runPlatform hrunPost
    intro p hp u _
    simp only [trPost, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.jump 5#64, rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.bin .add .q (.reg .rsp) (.imm 8#64), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.ret, rfl⟩
  have hPlatform : Crypto.X86_64.platformState f = Crypto.X86_64.platformState e.cpu :=
    hPlatAfter.trans (hPlatSha.trans (hPlatToSha.trans hPlatPrefix))
  -- Guarantees
  refine ⟨trFull, f, hrunFull, hclFull, ?_, ?_, hAllReads, hAllWrites, hAllCalls, rfl, hAllSteps, hPCs, hAcc⟩
  · refine
      { result := ?_
        writes := ?_
        reads := ?_
        unchanged := ?_
        rollback := fun h _ _ => absurd (by simp [project, hrax_f]) h
        noFailedEffects := fun h => absurd (by simp [project, hrax_f]) h
        calls := ?_
        stack := ?_
        steps := ?_
        effects := rfl }
    · -- result
      change Sha256At.result m a (project e f trFull).status (project e f trFull).after
      unfold Sha256At.result
      rw [ite_eq_left good]
      refine ⟨by simp [project, hrax_f]; rfl, ?_, ?_, ?_, ?_⟩
      · refine ⟨hSizeLt, ?_⟩
        change u64At f.mem.read a.header = extent
        have hN := Mem.readN_congr f.mem sSha.mem (addr a.header) 8 (fun i hi => by
          rw [addr_add_any]
          have h1 := addr_add_any a.header i ▸ within_of_add hHdrFits0 hi
          exact hf_hdr_pres _ (by unfold Within at h1 ⊢; omega))
        have h1 := readSize_q_u64At f.mem f.mem.read a.header (fun _ => rfl) hHdrFits0
        have h2 := readSize_q_u64At sSha.mem sSha.mem.read a.header (fun _ => rfl) hHdrFits0
        have hcongr : u64At f.mem.read a.header = u64At sSha.mem.read a.header := by
          rw [← h1, ← h2]; change (f.mem.readN (addr a.header) 8).toNat = (sSha.mem.readN (addr a.header) 8).toNat; rw [hN]
        change readLE f.mem.read a.header 8 = readLE sSha.mem.read a.header 8 at hcongr
        exact hcongr.trans hListSize
      · refine ⟨by omega, ?_⟩
        change u64At f.mem.read (a.header + 8) = a.bytes - a.header
        have hN := Mem.readN_congr f.mem sSha.mem (addr (a.header + 8)) 8 (fun i hi => by
          rw [addr_add_any]
          have h1 := addr_add_any (a.header + 8) i ▸ within_of_add hHdrFits8 hi
          exact hf_hdr_pres _ (by unfold Within at h1 ⊢; omega))
        have h1 := readSize_q_u64At f.mem f.mem.read (a.header + 8) (fun _ => rfl) hHdrFits8
        have h2 := readSize_q_u64At sSha.mem sSha.mem.read (a.header + 8) (fun _ => rfl) hHdrFits8
        have hcongr : u64At f.mem.read (a.header + 8) = u64At sSha.mem.read (a.header + 8) := by
          rw [← h1, ← h2]; change (f.mem.readN (addr (a.header + 8)) 8).toNat = (sSha.mem.readN (addr (a.header + 8)) 8).toNat; rw [hN]
        change readLE f.mem.read (a.header + 8) 8 = readLE sSha.mem.read (a.header + 8) 8 at hcongr
        exact hcongr.trans hListOff
      · refine ⟨hLenLt64, ?_⟩
        change u64At f.mem.read (a.header + 16) = a.length
        have hN := Mem.readN_congr f.mem sSha.mem (addr (a.header + 16)) 8 (fun i hi => by
          rw [addr_add_any]
          have h1 := addr_add_any (a.header + 16) i ▸ within_of_add hHdrFits16 hi
          exact hf_hdr_pres _ (by unfold Within at h1 ⊢; omega))
        have h1 := readSize_q_u64At f.mem f.mem.read (a.header + 16) (fun _ => rfl) hHdrFits16
        have h2 := readSize_q_u64At sSha.mem sSha.mem.read (a.header + 16) (fun _ => rfl) hHdrFits16
        have hcongr : u64At f.mem.read (a.header + 16) = u64At sSha.mem.read (a.header + 16) := by
          rw [← h1, ← h2]; change (f.mem.readN (addr (a.header + 16)) 8).toNat = (sSha.mem.readN (addr (a.header + 16)) 8).toNat; rw [hN]
        change readLE f.mem.read (a.header + 16) 8 = readLE sSha.mem.read (a.header + 16) 8 at hcongr
        exact hcongr.trans hListCnt
      · change HoldsBytes f.mem.read a.out (sha256Digest m a)
        rw [hmemf]
        have hd := resSha.digest
        rwa [hblBytes] at hd
    · -- writes
      intro p hp
      dsimp only [project] at hp
      change p ∈ dataBytes e true obs at hp
      rw [hobs_split, dataBytes_append, dataBytes_append, dataBytes_append, List.append_assoc,
        ← dataBytes_append e true (observe outSha (trPost.map Prod.snd)) (observe s10 [i37]),
        hwrites_pre, hwrites_post] at hp
      simp only [List.append_nil, List.mem_append] at hp
      rcases hp with hp | hp
      · rw [List.mem_filter] at hp
        rcases hp with ⟨hp, _⟩
        simp only [List.mem_append, DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
        · exact Or.inl (Or.inl (by have h := within_of_add hHdrFits0 hj; unfold Within at h ⊢; omega))
        · exact Or.inl (Or.inl (by have h := within_of_add hHdrFits8 hj; unfold Within at h ⊢; omega))
        · exact Or.inl (Or.inl (by have h := within_of_add hHdrFits16 hj; unfold Within at h ⊢; omega))
      · exact Or.inl (hsha_writes_mem p hp)
    · -- reads
      intro p hp
      dsimp only [project] at hp
      change p ∈ dataBytes e false obs at hp
      rw [hobs_split, dataBytes_append, dataBytes_append, dataBytes_append, List.append_assoc,
        ← dataBytes_append e false (observe outSha (trPost.map Prod.snd)) (observe s10 [i37]),
        hreads_pre, hreads_post] at hp
      rcases List.mem_append.mp (List.append_nil _ ▸ hp) with hlen | hsha
      · apply Or.inl
        rcases List.mem_map.mp ((List.mem_filter.mp hlen).1) with ⟨i, hi, rfl⟩
        refine Or.inl ?_
        change Within a.lengthAddr 8 (addr a.lengthAddr + BitVec.ofNat 64 i)
        exact within_of_add hLenAFits (List.mem_range.mp hi)
      · exact Or.inl (hsha_reads_mem p hsha)
    · -- unchanged
      intro p hnw _ hns
      change f.mem.read p = m p
      have hnw_hdr : ¬Within a.header 24 p := fun h => hnw (Or.inl h)
      have hnw_out : ¬Within a.out 32 p := fun h => hnw (Or.inr h)
      have hnw_stk512 : ¬Within ((e.cpu.regs.get .rsp).toNat - 520) 512 p := fun hs =>
        hns (stack_of_sub_range e hbound hStackFits p (by unfold Within at hs; omega) (by unfold Within at hs; omega))
      have hnw_retSlot : ¬Within ((e.cpu.regs.get .rsp).toNat - 16) 8 p := fun hs =>
        hns (hRetSlotInStack p hs)
      rw [hmemf, houtPres_outside p hnw_out hnw_stk512, hmemSha_outside_hdr p hnw_hdr hnw_retSlot]
    · -- calls
      intro c hc
      dsimp only [project] at hc
      change c ∈ calls e obs at hc
      rw [hAllCalls] at hc
      simpa [spec, Sha256At.spec] using hc
    · -- stack
      dsimp only [project, spec]
      exact hAllStack
    · -- steps
      dsimp only [project, stepBound]
      exact Nat.le_of_eq hAllSteps
  · -- Returned
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hPlatform⟩
    · exact hripf
    · exact hrspf
    · intro g hg
      have hne_rsp : g ≠ .rsp := by
        intro h; subst h; simp [sysvCalleeSaved] at hg
      have hne_rsi : g ≠ .rsi := by
        intro h; subst h; simp [sysvCalleeSaved] at hg
      rw [hrgf g hne_rsp, hrg10 g hne_rsp, resSha.calleeSaved g hg,
        hrgSha g hne_rsp, hrg8 g hne_rsi, hreg7, hrg4 g hg]
    · rw [hsf.2.2.2.2.1, hs10.2.2.2.2.1, hdf9]

/-! Both error exits reach the same epilogue with untouched memory and no call. -/
private abbrev iFailure : Instr := ⟨.mov .d (.reg .rax false) (.imm 4#64), 5⟩

private theorem step_failure (s : Cpu) (live : s.ms = none) :
    X86.step iFailure s = (s.setReg .d .rax 4#64).setRip (s.rip + 5#64) := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand]
  rfl

private def failureTail (e : Env) : List (Val × Instr) :=
  [(e.base + 60#64, iFailure), (e.base + 65#64, i33), (e.base + 69#64, i37)]

set_option maxHeartbeats 1000000 in
private theorem eval_failure (e : Env) (m : Reference.Memory) (a : Args)
    (entry : spec.entry m a) (fix : fixEnv e)
    (adm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (bound : e.bound = 528) (bad : ¬validSize a) :
    ∃ f,
      let tr := checkedTrace e a ++ failureTail e
      Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) ∧ ReturnedWithPlatform e f ∧
      dataBytes e false (observe e.cpu (tr.map Prod.snd)) =
        (DataAccess.addresses ⟨false, addr a.lengthAddr, 8⟩).filter
          (fun p => !decide (stack e p) && !decide (Contract.code e p)) ∧
      dataBytes e true (observe e.cpu (tr.map Prod.snd)) = [] ∧
      calls e (observe e.cpu (tr.map Prod.snd)) = [] ∧
      accessList (observe e.cpu (tr.map Prod.snd)) =
        [lengthAccess a, ⟨false, e.cpu.regs.get .rsp, 8⟩] := by
  obtain ⟨s, h⟩ := prepare e m a entry fix adm
  rcases fix with ⟨_, _, _, _, _, _, _, hFetch, hLoaded⟩
  have loaded := adm.loaded
  rw [hLoaded] at loaded
  have fetchLocal (t : Cpu) (n : Nat) (i : Instr) (hm : t.mem = e.cpu.mem)
      (hp : t.rip = e.base + BitVec.ofNat 64 n) (hi : instrAt (callDisp e) n = some i)
      (hs : n + i.len ≤ 70) : e.fetch t = some i := by
    rw [hFetch]
    exact caller_fetch_of_loaded e.base (shaAddress e) t n i (hm ▸ loaded.1) hp hi hs
  have pc : s.rip = e.base + 60#64 := by simpa only [ite_eq_right bad] using h.pc
  have fetchS := fetchLocal s 60 iFailure h.mem pc rfl (by decide)
  obtain ⟨s1, hs1⟩ := mk_step iFailure s
  have eval1 := step_failure s h.live
  rw [hs1] at eval1
  have pc1 : s1.rip = e.base + 65#64 := by
    rw [eval1, Cpu.setRip_rip, pc, BitVec.add_assoc]; rfl
  have live1 : s1.ms = none := eval1.symm ▸ h.live
  have mem1 : s1.mem = e.cpu.mem := eval1.symm ▸ h.mem
  have r1 : ∀ g, g ≠ .rax → s1.regs.get g = s.regs.get g := by
    intro g hg
    rw [eval1, Cpu.setRip_regs]
    exact Regs.get_set_ne _ _ _ _ hg.symm
  have rsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp - 8#64 := by rw [r1 _ (by decide), h.rsp]
  have code1 : s1.regs.get .rax = 4#64 := by
    rw [eval1, Cpu.setRip_regs]; simp [Cpu.setReg, Regs.get_set_same, Value.writeView]
    rfl
  have fetch1 := fetchLocal s1 65 i33 mem1 pc1 rfl (by decide)
  obtain ⟨s2, hs2⟩ := mk_step i33 s1
  have eval2 := step_i33 s1 live1
  rw [hs2] at eval2
  obtain ⟨live2, pc2', rsp2', r2, df2, mem2'⟩ := eval2
  have pc2 : s2.rip = e.base + 69#64 := by rw [pc2', pc1, BitVec.add_assoc]; rfl
  have rsp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [rsp2', rsp1]; bv_omega
  have mem2 := mem2'.trans mem1
  have fetch2 := fetchLocal s2 69 i37 mem2 pc2 rfl (by decide)
  obtain ⟨f, hf⟩ := mk_step i37 s2
  have evalF := step_i37 s2 live2 (by rw [mem2, rsp2]; exact adm.returnCanonical)
  rw [hf] at evalF
  obtain ⟨_, pcF, rspF, rF, dfF, memF'⟩ := evalF
  have memF := memF'.trans mem2
  have statusF : f.regs.get .rax = 4#64 :=
    (rF _ (by decide)).trans ((r2 _ (by decide)).trans code1)
  have retF : Returned e f := by
    refine ⟨by rwa [mem2, rsp2] at pcF, by rwa [rsp2] at rspF, ?_, ?_⟩
    · intro g hg
      have noSP : g ≠ .rsp := by intro hd; subst g; simp [sysvCalleeSaved] at hg
      have noAX : g ≠ .rax := by intro hd; subst g; simp [sysvCalleeSaved] at hg
      rw [rF g noSP, r2 g noSP, r1 g noAX, h.preserve g hg]
    · rw [dfF, df2, eval1]
      exact h.direction
  let tr := checkedTrace e a ++ failureTail e
  have tailRun : Run e.fetch s (failureTail e) f := by
    unfold failureTail
    rw [← pc, ← pc1, ← pc2]
    exact run_cons_step h.live fetchS hs1
      (run_cons_step live1 fetch1 hs2 (run_cons_step live2 fetch2 hf (.nil _)))
  have hRun : Run e.fetch e.cpu tr f := h.run.append tailRun
  have hClose : closes 0 tr = true := by
    unfold tr failureTail
    rw [show [(e.base + 60#64, iFailure), (e.base + 65#64, i33), (e.base + 69#64, i37)] =
      [(e.base + 60#64, iFailure), (e.base + 65#64, i33)] ++ [(e.base + 69#64, i37)] from rfl,
      ← List.append_assoc]
    apply closes_append_ret _ rfl
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have inFull : x ∈ preTrace e := by
        unfold checkedTrace at hx
        split at hx
        · exact hx
        · exact List.mem_of_mem_take hx
      simp only [preTrace, List.mem_cons, List.not_mem_nil, or_false] at inFull
      rcases inFull with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨rfl, rfl⟩
  have obs : observe e.cpu (tr.map Prod.snd) =
      observe e.cpu ((checkedTrace e a).map Prod.snd) ++ [(s, iFailure), (s1, i33), (s2, i37)] := by
    simp only [tr, List.map_append, observe_append, run_foldl_eq h.run]
    simp only [failureTail, List.map_cons, List.map_nil, observe, hs1, hs2]
  have readTail : dataBytes e false [(s, iFailure), (s1, i33), (s2, i37)] = [] := by
    have hRet := (ret_accesses_filtered e s2 i37 rfl (by rw [bound]; decide)
      (by rw [bound]; decide) rsp2).1
    simpa [dataBytes, observe, accessList, accessOf, dataAccesses, operandAccess] using hRet
  have reads : dataBytes e false (observe e.cpu (tr.map Prod.snd)) =
      (DataAccess.addresses ⟨false, addr a.lengthAddr, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
    rw [obs, dataBytes_append, h.reads, readTail, List.append_nil]
  have writes : dataBytes e true (observe e.cpu (tr.map Prod.snd)) = [] := by
    rw [obs, dataBytes_append, h.writes]
    simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess]
  have hc : calls e (observe e.cpu (tr.map Prod.snd)) = [] := by
    rw [obs, calls_append, h.calls]
    rfl
  have spBound : stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ 528 := by
    apply stackUse_le_of_all
    intro x hx
    rw [obs] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Nat.le_trans (h.stack x hx) (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [h.rsp]; exact Nat.le_trans (stackAfter _) (by decide)
      · rw [rsp1]; exact Nat.le_trans (stackAfter _) (by decide)
      · rw [rsp2]; exact Nat.le_trans (stackBefore _) (by decide)
  have stepFit : tr.length ≤ stepBound m a := by
    have hLen : (checkedTrace e a).length ≤ 13 := by
      unfold checkedTrace
      split
      · exact Nat.le_refl 13
      · rw [List.length_take]; exact Nat.le_trans (Nat.min_le_left ..) (by decide)
    change (checkedTrace e a ++ failureTail e).length ≤ 21 + Crypto.X86_64.callSteps a.length
    rw [List.length_append, show (failureTail e).length = 3 from rfl]
    omega
  have unchanged : ∀ p, f.mem.read p = m p := fun p => memF.symm ▸ adm.memory p
  have raw : accessList (observe e.cpu (tr.map Prod.snd)) =
      [lengthAccess a, ⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    rw [obs, show ∀ (l r : List (Cpu × Instr)), accessList (l ++ r) = accessList l ++ accessList r
      from fun _ _ => List.flatMap_append, h.raw]
    simp [accessList, accessOf, dataAccesses, operandAccess, rsp2]
  have platAfter : Crypto.X86_64.platformState f = Crypto.X86_64.platformState s := by
    apply runPlatform tailRun
    intro p hp u _
    simp only [failureTail, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.mov .d (.reg .rax) (.imm 4#64), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.bin .add .q (.reg .rsp) (.imm 8#64), rfl⟩
    · exact Crypto.X86_64.scalar_platform_frame _ u ⟨.ret, rfl⟩
  refine ⟨f, hRun, hClose, ?_, ⟨retF, platAfter.trans (preparedPlatform e a s h)⟩, reads, writes, hc, raw⟩
  refine {
    result := ?_
    writes := by change ∀ p ∈ dataBytes e true (observe e.cpu (tr.map Prod.snd)), _; rw [writes]; simp
    reads := ?_
    unchanged := fun p _ _ _ => unchanged p
    rollback := fun _ p _ => unchanged p
    noFailedEffects := fun _ => rfl
    calls := by change ∀ c ∈ calls e (observe e.cpu (tr.map Prod.snd)), _; rw [hc]; simp
    stack := spBound
    steps := stepFit
    effects := rfl }
  · change Sha256At.result m a (f.regs.get .rax).toNat f.mem.read
    rw [Sha256At.result, ite_eq_right bad, statusF]
    exact ⟨rfl, fun i _ => unchanged _, fun i _ => unchanged _⟩
  · change ∀ p ∈ dataBytes e false (observe e.cpu (tr.map Prod.snd)), _
    rw [reads]
    intro p hp
    rcases List.mem_map.mp ((List.mem_filter.mp hp).1) with ⟨i, hi, rfl⟩
    exact Or.inl (Or.inl (within_of_add entry.2.2.2.2.2.2.2.1 (List.mem_range.mp hi)))

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  suffices ∃ tr f, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) ∧ ReturnedWithPlatform e f by
    obtain ⟨tr, f, hrun, hcl, hg, hr⟩ := this
    refine ⟨⟨f, project e f tr, tr, hrun, hcl, rfl⟩, ?_⟩
    intro f' run' ⟨tr', hr', hc', hproj⟩
    obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
    rw [hproj]
    exact ⟨hg, hr⟩
  by_cases good : validSize a
  · obtain ⟨tr, f, hrun, hcl, hg, hr, _⟩ := eval_fn e m a hent hfix hadm hbound good
    exact ⟨tr, f, hrun, hcl, hg, hr⟩
  · obtain ⟨f, hrun, hcl, hg, hr, _⟩ := eval_failure e m a hent hfix hadm hbound good
    exact ⟨_, f, hrun, hcl, hg, hr⟩


set_option maxRecDepth 16384 in
/-- Deterministic complete PC order, data-access order (including stack and text),
and resolved direct callees for two modeled executions with public agreement. -/
theorem observationsAtSameAddresses (e₁ e₂ : Env) (m₁ m₂ : Reference.Memory) (a : Args)
    (f₁ f₂ : Cpu) (tr₁ tr₂ : List (Val × Instr))
    (entry₁ : spec.entry m₁ a) (entry₂ : spec.entry m₂ a)
    (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (base : e₁.base = e₂.base) (text : e₁.textSize = e₂.textSize)
    (rsp : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp)
    (run₁ : Run e₁.fetch e₁.cpu tr₁ f₁) (close₁ : closes 0 tr₁ = true)
    (run₂ : Run e₂.fetch e₂.cpu tr₂ f₂) (close₂ : closes 0 tr₂ = true) :
    tr₁.map Prod.fst = tr₂.map Prod.fst ∧
    accessList (observe e₁.cpu (tr₁.map Prod.snd)) = accessList (observe e₂.cpu (tr₂.map Prod.snd)) ∧
    calls e₁ (observe e₁.cpu (tr₁.map Prod.snd)) = calls e₂ (observe e₂.cpu (tr₂.map Prod.snd)) := by
  rcases adm₁ with ⟨fix₁, admissible₁, bound₁⟩
  rcases adm₂ with ⟨fix₂, admissible₂, bound₂⟩
  have sha : shaAddress e₁ = shaAddress e₂ :=
    congrArg₂ (fun b t => b + BitVec.ofNat 64 (t - 1200)) base text
  have call : publicShaEvents e₁ a = publicShaEvents e₂ a :=
    congrArg₂ (fun b sp => publicShaEventsAt b sp a) sha rsp
  by_cases good : validSize a
  · obtain ⟨t₁, u₁, r₁, c₁, _, _, _, _, calls₁, _, _, pcs₁, acc₁⟩ :=
      eval_fn e₁ m₁ a entry₁ fix₁ admissible₁ bound₁ good
    obtain ⟨t₂, u₂, r₂, c₂, _, _, _, _, calls₂, _, _, pcs₂, acc₂⟩ :=
      eval_fn e₂ m₂ a entry₂ fix₂ admissible₂ bound₂ good
    obtain ⟨rfl, rfl⟩ := closes_unique r₁ c₁ run₁ close₁
    obtain ⟨rfl, rfl⟩ := closes_unique r₂ c₂ run₂ close₂
    refine ⟨?_, ?_, calls₁.trans calls₂.symm⟩
    · simp only [pcs₁, pcs₂, successPCs, preTrace, base, call]
    · simp only [acc₁, acc₂, successAccesses, rsp, call]
  · obtain ⟨u₁, r₁, c₁, _, _, _, _, calls₁, acc₁⟩ :=
      eval_failure e₁ m₁ a entry₁ fix₁ admissible₁ bound₁ good
    obtain ⟨u₂, r₂, c₂, _, _, _, _, calls₂, acc₂⟩ :=
      eval_failure e₂ m₂ a entry₂ fix₂ admissible₂ bound₂ good
    obtain ⟨rfl, rfl⟩ := closes_unique r₁ c₁ run₁ close₁
    obtain ⟨rfl, rfl⟩ := closes_unique r₂ c₂ run₂ close₂
    refine ⟨?_, ?_, calls₁.trans calls₂.symm⟩
    · simp only [checkedTrace, preTrace, failureTail, base]
    · rw [acc₁, acc₂, rsp]

theorem publicObservations (e₁ e₂ : Env) (m₁ m₂ : Reference.Memory) (a : Args)
    (f₁ f₂ : Cpu) (tr₁ tr₂ : List (Val × Instr))
    (entry₁ : spec.entry m₁ a) (entry₂ : spec.entry m₂ a)
    (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (run₁ : Run e₁.fetch e₁.cpu tr₁ f₁) (close₁ : closes 0 tr₁ = true)
    (run₂ : Run e₂.fetch e₂.cpu tr₂ f₂) (close₂ : closes 0 tr₂ = true) :
    tr₁.map Prod.fst = tr₂.map Prod.fst ∧
    accessList (observe e₁.cpu (tr₁.map Prod.snd)) = accessList (observe e₂.cpu (tr₂.map Prod.snd)) ∧
    calls e₁ (observe e₁.cpu (tr₁.map Prod.snd)) = calls e₂ (observe e₂.cpu (tr₂.map Prod.snd)) := by
  exact observationsAtSameAddresses e₁ e₂ m₁ m₂ a f₁ f₂ tr₁ tr₂ entry₁ entry₂ adm₁ adm₂
    pub.1 pub.2.1 pub.2.2.2.2.2.1 run₁ close₁ run₂ close₂

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ entry₁ entry₂ adm₁ adm₂ pub _ hex₁ hex₂
  rcases hex₁ with ⟨tr₁, run₁, close₁, proj₁⟩
  rcases hex₂ with ⟨tr₂, run₂, close₂, proj₂⟩
  obtain ⟨pc, acc, call⟩ :=
    publicObservations e₁ e₂ m₁ m₂ a f₁ f₂ tr₁ tr₂ entry₁ entry₂ adm₁ adm₂ pub run₁ close₁ run₂ close₂
  rcases pub with ⟨base, text, _, bound, _, rsp, _, _⟩
  have hst (p : Val) : stack e₁ p ↔ stack e₂ p := by simp only [stack, stackLow, rsp, bound]
  have hcd (p : Val) : Contract.code e₁ p ↔ Contract.code e₂ p := by simp only [Contract.code, base, text]
  have filtered (write : Bool) :
      dataBytes e₁ write (observe e₁.cpu (tr₁.map Prod.snd)) =
        dataBytes e₂ write (observe e₂.cpu (tr₂.map Prod.snd)) := by
    unfold dataBytes
    rw [acc]
    refine congrArg (fun f => List.filter f _) (funext fun p => ?_)
    by_cases hs : stack e₁ p <;> by_cases hc : Contract.code e₁ p
    · simp [hs, hc, (hst p).mp hs, (hcd p).mp hc]
    · simp [hs, hc, (hst p).mp hs, mt (hcd p).mpr hc]
    · simp [hs, hc, mt (hst p).mpr hs, (hcd p).mp hc]
    · simp [hs, hc, mt (hst p).mpr hs, mt (hcd p).mpr hc]
  rw [proj₁, proj₂]
  refine ⟨filtered false, filtered true, call, rfl, ?_⟩
  simpa [project] using congrArg List.length pc


section Witness

private def wBase : Val := 0x100000#64
private def wShaBase : Val := wBase + 80#64
private def wTextSize : Nat := 80 + 1200
private def wRsp : Val := 0x300008#64
private def wRet : Val := 0x400000#64
private def wArgs : Args := ⟨0x200000, 0x200018, 64, 0x200100, 0x200080⟩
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
    bytesLoaded (linkedBytes 22#64) wBase
      ((mkDualCodeMem wBase (linkedBytes 22#64) wShaBase wShaBytes).writeSize .q wRsp wRet) := by
  have hfit1 : wBase.toNat + (linkedBytes 22#64).size ≤ 2 ^ 64 := by
    rw [linkedBytes_size]; decide
  have hload0 : bytesLoaded (linkedBytes 22#64) wBase
      (mkDualCodeMem wBase (linkedBytes 22#64) wShaBase wShaBytes) := by
    refine ⟨hfit1, fun k => ⟨?_, ?_⟩⟩
    · have hk : k.val < 70 := by simpa [linkedBytes_size] using k.isLt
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
  have hlt : (p - wBase).toNat < 70 := by simpa [linkedBytes_size] using hp
  change (p - 0x100000#64).toNat < 70 at hlt
  change (0x300008#64 : Val).toNat ≤ p.toNat at h1
  change p.toNat < (0x300008#64 : Val).toNat + 8 at h2
  bv_omega

private theorem mkDualCodeMem_imageLoaded :
    Crypto.X86_64.ImageLoaded wShaBase
      ((mkDualCodeMem wBase (linkedBytes 22#64) wShaBase wShaBytes).writeSize .q wRsp wRet) := by
  have hfit1 : wBase.toNat + (linkedBytes 22#64).size ≤ 2 ^ 64 := by
    rw [linkedBytes_size]; decide
  have hfit2 : wShaBase.toNat + wShaBytes.size ≤ 2 ^ 64 := by
    have hs0 : wShaBase.toNat = 0x100050 := rfl
    rw [hs0, wShaBytes_size]; decide
  have hload0 : Crypto.X86_64.ImageLoaded wShaBase
      (mkDualCodeMem wBase (linkedBytes 22#64) wShaBase wShaBytes) := by
    intro i hi
    have hi1200 : i < 1200 := by rw [← shaImage_size]; exact hi
    have hi' : i < wShaBytes.size := by rw [wShaBytes_size]; exact hi1200
    let k : Fin wShaBytes.size := ⟨i, hi'⟩
    simp only [Mem.read, mkDualCodeMem, List.find?_append]
    have hnone : ((List.finRange (linkedBytes 22#64).size).map
        (fun j => (wBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (linkedBytes 22#64)[j.val].toNat))).find?
        (fun p => p.1 == wShaBase + BitVec.ofNat 64 i) = none := by
      rw [List.find?_eq_none]
      rintro ⟨a, v⟩ hm hbeq
      simp only [List.mem_map, List.mem_finRange, true_and] at hm
      rcases hm with ⟨j, hj⟩
      have ha : a = wBase + BitVec.ofNat 64 j.val := congrArg Prod.fst hj.symm
      rw [beq_iff_eq] at hbeq
      rw [ha] at hbeq
      have hj70 : j.val < 70 := by simpa [linkedBytes_size] using j.isLt
      have hj64 : j.val < 2 ^ 64 := by omega
      have hi64 : i < 2 ^ 64 := by omega
      have hb0 : (wBase : Val).toNat = 0x100000 := rfl
      have hs0 : (wShaBase : Val).toNat = 0x100050 := rfl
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
  have hs0 : wShaBase.toNat = 0x100050 := rfl
  have hr0 : wRsp.toNat = 0x300008 := rfl
  have hlt1 : 0x100050 ≤ p.toNat := by rw [← hs0]; exact hp.1
  have hlt2 : p.toNat < 0x100050 + 1200 := by
    have := hp.2; dsimp only [Crypto.X86_64.imageRegion] at this; rw [hs0, shaImage_size] at this; exact this
  rw [hr0] at h1 h2
  omega

private def wMemWithoutLength : Mem :=
  (mkDualCodeMem wBase (linkedBytes 22#64) wShaBase wShaBytes).writeSize .q wRsp wRet

private def wMem : Mem := wMemWithoutLength.writeSize .q (addr wArgs.lengthAddr) (addr wArgs.length)

private theorem witnessLengthApart (p : Val) (hp : p.toNat < 0x200080 ∨ 0x200088 ≤ p.toNat) :
    wMem.read p = wMemWithoutLength.read p := by
  unfold wMem
  rw [Mem.writeSize, Size.bytes]
  apply writeSize_q_unchanged _ _ _ (by unfold Fits wArgs; decide)
  change ¬(0x200080 ≤ p.toNat ∧ p.toNat < 0x200088)
  omega

private def wRegs : Regs :=
  ((((Regs.set default .rsp wRsp).set .rdi (addr wArgs.bytes)).set .rsi (addr wArgs.lengthAddr)).set
    .rdx (addr wArgs.header)).set .rcx (addr wArgs.out)

private def wCpu : Cpu :=
  { rip := wBase
    regs := wRegs
    flags := { df := false }
    mem := wMem }

private def wEnv : Env :=
  { base := wBase
    textSize := wTextSize
    fetch := fetchWithSha (fetchAt (linkedBytes 22#64) (instrAt 22#64) wBase) wShaBase
    loaded := fun mem => bytesLoaded (linkedBytes 22#64) wBase mem ∧ Crypto.X86_64.ImageLoaded wShaBase mem
    valid := True
    calleeName := fun p => if p = wShaBase then "crypto_sha256" else ""
    cpu := wCpu
    authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
    bound := 528
    entryOffset := 0 }

private def wMemory : Lantern.Reference.Memory := fun p => wMem.read p

end Witness

theorem pairWitness : ∃ e m a, spec.entry m a ∧ machine.admissible e m a ∧
    a.bytes = a.header + 24 ∧ a.length = 64 ∧ Apart a.header 88 a.lengthAddr 8 := by
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_, rfl, rfl, by unfold Apart wArgs; decide⟩
  · change entry wMemory wArgs
    have hlen : HoldsU64 wMemory wArgs.lengthAddr wArgs.length := by
      refine ⟨by decide, ?_⟩
      change u64At wMem.read wArgs.lengthAddr = wArgs.length
      unfold u64At wMem Mem.writeSize Size.bytes
      exact readLE_write8 _ wArgs.lengthAddr (addr wArgs.length) (by unfold Fits; decide)
    refine ⟨by decide, by decide, by decide, by decide, by decide, by unfold Fits; decide, by decide,
      by unfold Fits; decide, hlen, by unfold Apart; decide, by unfold Apart; decide,
      by unfold Apart; decide, ?_⟩
    intro _
    exact ⟨by unfold Fits; decide, by unfold Apart; decide⟩
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, ?_, rfl, rfl⟩
      intro p hp
      apply canon_lt47
      change (Crypto.X86_64.imageRegion wShaBase).Contains p at hp
      have hs0 : wShaBase.toNat = 0x100050 := rfl
      have h2 := hp.2
      dsimp only [Crypto.X86_64.imageRegion] at h2
      rw [hs0, shaImage_size] at h2
      omega
    · refine
        { valid := trivial
          loaded := ?_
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
      · refine ⟨bytesLoaded_preserved _ _ _ _ mkDualCodeMem_bytesLoaded ?_,
          imageLoaded_preserved _ _ _ (by rw [shaImage_size]; decide) mkDualCodeMem_imageLoaded ?_⟩
        · intro p hp
          apply witnessLengthApart
          rw [linkedBytes_size] at hp
          change (p - 0x100000#64).toNat < 70 at hp
          left; bv_omega
        · intro p hp
          apply witnessLengthApart
          have h2 := hp.2
          dsimp only [Crypto.X86_64.imageRegion] at h2
          rw [show wShaBase.toNat = 0x100050 from rfl, shaImage_size] at h2
          exact Or.inl (by omega)
      · intro i hi
        simp only [argsList, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
          simp [wEnv, wCpu, wRegs, sysvArgRegs, argsList, Regs.get, Regs.set]
      · have hret_read : wMem.readSize .q wRsp = wRet := by
          apply BitVec.eq_of_toNat_eq
          have h1 : (wMem.readSize .q (addr wRsp.toNat)).toNat = u64At wMem.read wRsp.toNat :=
            readSize_q_u64At wMem wMem.read wRsp.toNat (fun _ => rfl) (by unfold Fits; decide)
          have h2 : u64At wMem.read wRsp.toNat = wRet.toNat := by
            have hSame : wMem.readN wRsp 8 = wMemWithoutLength.readN wRsp 8 := by
              apply Mem.readN_congr
              intro i hi
              apply witnessLengthApart
              right
              change 0x200088 ≤ (0x300008#64 + BitVec.ofNat 64 i).toNat
              bv_omega
            have hOld := readSize_q_u64At wMemWithoutLength wMemWithoutLength.read wRsp.toNat
              (fun _ => rfl) (by unfold Fits; decide)
            have hOldRead : u64At wMemWithoutLength.read wRsp.toNat = wRet.toNat := by
              unfold u64At wMemWithoutLength Mem.writeSize Size.bytes
              exact readLE_write8 _ wRsp.toNat wRet (by unfold Fits; decide)
            rw [← h1, ← hOldRead, ← hOld]
            exact congrArg BitVec.toNat hSame
          change (wMem.readSize .q (addr wRsp.toNat)).toNat = wRet.toNat
          exact h1.trans h2
        change canonical (wMem.readSize .q wRsp) = true
        rw [hret_read]
        decide
      · intro p hstk
        change (p - (wRsp + 8#64 - 528#64)).toNat < 528 at hstk
        have hp_range : 0x2ffe00 ≤ p.toNat ∧ p.toNat < 0x300010 := by
          change (p - (0x300008#64 + 8#64 - 528#64)).toNat < 528 at hstk
          bv_omega
        refine ⟨?_, ?_, ?_⟩
        · intro hcd
          change (p - wBase).toNat < wTextSize at hcd
          change (p - 0x100000#64).toNat < 80 + 1200 at hcd
          bv_omega
        · change ¬(Within wArgs.lengthAddr 8 p ∨ (validSize wArgs ∧ Within wArgs.header (byteListSize wArgs) p))
          unfold Within byteListSize wArgs; dsimp only; omega
        · change ¬(Within wArgs.header 24 p ∨ Within wArgs.out 32 p)
          unfold Within wArgs; dsimp only; omega
      · intro p hw hcd
        change Within wArgs.header 24 p ∨ Within wArgs.out 32 p at hw
        change (p - wBase).toNat < wTextSize at hcd
        change (p - 0x100000#64).toNat < 80 + 1200 at hcd
        rcases hw with hw | hw
        · unfold Within wArgs at hw; dsimp only at hw; bv_omega
        · unfold Within wArgs at hw; dsimp only at hw; bv_omega
    · rfl

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, he, ha, _⟩ := pairWitness
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.X86_64.lantern_sha256_at

namespace Lantern.X86_64.lantern_sha256_at

abbrev machine : Lantern.Contract.Machine Lantern.Reference.Sha256At.Args :=
  Lantern.Proofs.X86_64.lantern_sha256_at.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.Sha256At.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_sha256_at.stepBound

theorem equal :
    Lantern.Reference.Sha256At.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_sha256_at.equal

theorem publicTrace :
    Lantern.Reference.Sha256At.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_sha256_at.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.Sha256At.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_sha256_at.nonVacuity

theorem controlTrace
    (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Lantern.Reference.Sha256At.Args)
    (f₁ f₂ : machine.Final) (pcs₁ pcs₂ : List Lantern.Reference.Address)
    (entry₁ : Lantern.Reference.Sha256At.spec.entry m₁ a)
    (entry₂ : Lantern.Reference.Sha256At.spec.entry m₂ a)
    (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (_ : ∀ p, Lantern.Reference.Sha256At.spec.readable m₁ a p →
       ¬Lantern.Reference.Sha256At.spec.secret m₁ a p → m₁ p = m₂ p)
    (run₁ : ∃ tr : List (BitVec 64 × X86.Instr),
       Lantern.Models.X86_64.Run e₁.fetch e₁.cpu tr f₁ ∧
       Lantern.Proofs.X86_64.Contract.closes 0 tr = true ∧ pcs₁ = tr.map Prod.fst)
    (run₂ : ∃ tr : List (BitVec 64 × X86.Instr),
       Lantern.Models.X86_64.Run e₂.fetch e₂.cpu tr f₂ ∧
       Lantern.Proofs.X86_64.Contract.closes 0 tr = true ∧ pcs₂ = tr.map Prod.fst) :
    pcs₁ = pcs₂ := by
  obtain ⟨tr₁, r₁, c₁, rfl⟩ := run₁
  obtain ⟨tr₂, r₂, c₂, rfl⟩ := run₂
  exact (Lantern.Proofs.X86_64.lantern_sha256_at.publicObservations
    e₁ e₂ m₁ m₂ a f₁ f₂ tr₁ tr₂ entry₁ entry₂ adm₁ adm₂ pub r₁ c₁ r₂ c₂).1

end Lantern.X86_64.lantern_sha256_at
