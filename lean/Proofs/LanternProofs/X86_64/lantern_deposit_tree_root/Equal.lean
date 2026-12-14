import X86.Theorems
import LanternReference.DepositTreeRoot
import LanternReference.E1Hash2
import LanternModels.X86_64.lantern_deposit_tree_rootImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.CryptoCall
import LanternProofs.X86_64.lantern_e1_hash2.Equal
import Proofs.X86_64.TraceSafety
import Proofs.X86_64.TraceLength
import Proofs.X86_64.Digest

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal equivalence (`equal`),
public-trace non-interference (`publicTrace`), and non-vacuity (`nonVacuity`) proofs for
`lantern_deposit_tree_root` (`docs/reference/eth1.md`, Role L0, `common`, `mainnet`/`minimal`,
calling `lantern_e1_hash2` -> `crypto_sha256`).
-/
namespace Lantern.Proofs.X86_64.lantern_deposit_tree_root

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_deposit_tree_root
open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Reference.DepositTreeRoot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.CryptoCall

abbrev spec := Lantern.Reference.DepositTreeRoot.spec
abbrev argsList := Lantern.Reference.DepositTreeRoot.argsList

private abbrev e1Bytes := Lantern.Proofs.X86_64.lantern_e1_hash2.linkedBytes
private abbrev e1InstrAt := Lantern.Proofs.X86_64.lantern_e1_hash2.instrAt

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat :=
  17 + 32 * (26 + 2 * (20 + Crypto.X86_64.callSteps 64)) + 18 + (20 + Crypto.X86_64.callSteps 64)

private theorem bytes0_size : bytes0.size = 267 := by decide +kernel
private theorem shaImage_size : Crypto.X86_64.image.size = 1200 := by decide +kernel

attribute [local irreducible] Crypto.X86_64.image

/-! ## Custom `fnDataAccesses` & `machine` (tracking 16-byte `movdqu` and `pxor`) -/

def fnDataAccesses (i : Instr) (s : Cpu) : Option (List DataAccess) :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .vload _ _ ea => some [⟨false, ea.addr s nr, 16⟩]
  | .vstore _ ea _ => some [⟨true, ea.addr s nr, 16⟩]
  | .vbin .. => some []
  | _ => dataAccesses i s

def fnAccessOf (i : Instr) (s : Cpu) : List DataAccess :=
  (fnDataAccesses i s).getD []

def fnAccessList (obs : List (Cpu × Instr)) : List DataAccess :=
  obs.flatMap fun x => fnAccessOf x.2 x.1

def fnDataBytes (e : Env) (write : Bool) (obs : List (Cpu × Instr)) :
    List Lantern.Reference.Address :=
  (((fnAccessList obs).filter (·.write == write)).flatMap DataAccess.addresses).filter
    fun p => !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) && !(decide (Contract.code e p))

def fnProject (e : Env) (f : Cpu) (trace : List (Val × Instr)) : Lantern.Contract.Run :=
  let obs := observe e.cpu (trace.map Prod.snd)
  { status := (f.regs.get .rax).toNat
    after := f.mem.read
    reads := fnDataBytes e false obs
    writes := fnDataBytes e true obs
    calls := calls e obs
    effects := []
    stack := stackUse e obs
    steps := trace.length }

def fnExec (e : Env) (f : Cpu) (run : Lantern.Contract.Run) : Prop :=
  ∃ trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧ run = fnProject e f trace

private theorem fnDataBytes_cons (e : Env) (b : Bool) (x : Cpu × Instr) (tl : List (Cpu × Instr)) :
    fnDataBytes e b (x :: tl) =
      (((fnAccessOf x.2 x.1).filter (·.write == b)).flatMap DataAccess.addresses).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) ++ fnDataBytes e b tl := by
  simp [fnDataBytes, fnAccessList]

private theorem fnDataBytes_append (e : Env) (b : Bool) (l1 l2 : List (Cpu × Instr)) :
    fnDataBytes e b (l1 ++ l2) = fnDataBytes e b l1 ++ fnDataBytes e b l2 := by
  simp [fnDataBytes, fnAccessList]

private theorem fnDataBytes_eq_dataBytes_of_scalar (e : Env) (b : Bool) (obs : List (Cpu × Instr))
    (hscalar : ∀ x ∈ obs, Crypto.X86_64.ScalarLeaf x.2) :
    fnDataBytes e b obs = dataBytes e b obs := by
  unfold fnDataBytes dataBytes fnAccessList accessList
  have hmap : obs.flatMap (fun x => fnAccessOf x.2 x.1) =
      obs.flatMap (fun x => accessOf x.2 x.1) := by
    induction obs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.flatMap_cons]
      have hhd : fnAccessOf hd.2 hd.1 = accessOf hd.2 hd.1 := by
        obtain ⟨form, hf⟩ := hscalar hd (by simp)
        unfold fnAccessOf accessOf fnDataAccesses
        cases hop : hd.2.op
        case vload => exfalso; rw [hop] at hf; cases form <;> simp [Crypto.X86_64.ScalarForm.op] at hf
        case vstore => exfalso; rw [hop] at hf; cases form <;> simp [Crypto.X86_64.ScalarForm.op] at hf
        case vbin => exfalso; rw [hop] at hf; cases form <;> simp [Crypto.X86_64.ScalarForm.op] at hf
        all_goals simp
      rw [hhd, ih (fun x hx => hscalar x (by simp [hx]))]
  rw [hmap]

private theorem fnDataBytes_nil_of_stack (e : Env) (b : Bool) (obs : List (Cpu × Instr))
    (hall : ∀ x ∈ obs, ∀ da ∈ fnAccessOf x.2 x.1, da.write = b →
      ∀ p ∈ da.addresses, stack e p) :
    fnDataBytes e b obs = [] := by
  unfold fnDataBytes fnAccessList
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp
  rcases hp with ⟨da, ⟨⟨x, hx, hda⟩, hwb⟩, hpad⟩
  have hstk := hall x hx da hda hwb p hpad
  simp [hstk]

/-! ## Instructions, Relocated Image & `Env` -/

/-- The stack loads and stores that copy the digest from the distinct
temporary output into the current node or zero-subtree slot. -/
private def slotLoad (reg : XmmReg) (off : Nat) : Instr :=
  ⟨.vload .dqu reg { base := some .rsp, disp := BitVec.ofNat 64 off }, 6⟩

private def slotStore (reg : XmmReg) (off : Nat) : Instr :=
  ⟨.vstore .dqu { base := some .rsp, disp := BitVec.ofNat 64 off } reg, 6⟩

private abbrev i0   : Instr := ⟨.push .q (.reg .rbx false), 1⟩
private abbrev i1   : Instr := ⟨.push .q (.reg .rbp false), 1⟩
private abbrev i2   : Instr := ⟨.push .q (.reg .r12 false), 2⟩
private abbrev i4   : Instr := ⟨.push .q (.reg .r13 false), 2⟩
private abbrev i6   : Instr := ⟨.push .q (.reg .r14 false), 2⟩
private abbrev i8   : Instr := ⟨.push .q (.reg .r15 false), 2⟩
private abbrev i10  : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 136#64), 7⟩
private abbrev i17  : Instr := ⟨.mov .q (.reg .r12 false) (.reg .rdi false), 3⟩
private abbrev i20  : Instr := ⟨.mov .q (.reg .r13 false) (.reg .rsi false), 3⟩
private abbrev i23  : Instr := ⟨.vbin .xor .x0 .x0, 4⟩
private abbrev i27  : Instr := ⟨.vstore .dqu { base := some .rsp, disp := 32#64 } .x0, 6⟩
private abbrev i33  : Instr := ⟨.vstore .dqu { base := some .rsp, disp := 48#64 } .x0, 6⟩
private abbrev i39  : Instr := ⟨.vstore .dqu { base := some .rsp, disp := 64#64 } .x0, 6⟩
private abbrev i45  : Instr := ⟨.vstore .dqu { base := some .rsp, disp := 80#64 } .x0, 6⟩
private abbrev i51  : Instr := ⟨.mov .q (.reg .rax false) (.mem { base := some .r12 }), 4⟩
private abbrev i55  : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rax false), 4⟩
private abbrev i59  : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.imm 0#64), 9⟩
private abbrev i68  : Instr := ⟨.mov .q (.reg .rcx false) (.mem { base := some .rsp, disp := 8#64 }), 5⟩
private abbrev i73  : Instr := ⟨.shift .shl .q (.reg .rcx false) (.imm8 5#8), 4⟩
private abbrev i77  : Instr := ⟨.lea .q .rdi { base := some .r12, index := some .rcx, disp := 8#64 }, 5⟩
private abbrev i82  : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 32#64 }, 5⟩
private abbrev i87  : Instr := ⟨.bin .test .q (.mem { base := some .rsp }) (.imm 1#64), 8⟩
private abbrev i95  : Instr := ⟨.jcc .ne 10#64, 2⟩
private abbrev i97  : Instr := ⟨.lea .q .rdi { base := some .rsp, disp := 32#64 }, 5⟩
private abbrev i102 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 64#64 }, 5⟩
private abbrev i107 : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 96#64 }, 5⟩
private def    i112 (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev i141 : Instr := ⟨.lea .q .rdi { base := some .rsp, disp := 64#64 }, 5⟩
private abbrev i146 : Instr := ⟨.mov .q (.reg .rsi false) (.reg .rdi false), 3⟩
private abbrev i149 : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 96#64 }, 5⟩
private def    i154 (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev i183 : Instr := ⟨.shift .shr .q (.mem { base := some .rsp }) (.imm8 1#8), 4⟩
private abbrev i187 : Instr := ⟨.un .inc .q (.mem { base := some .rsp, disp := 8#64 }), 5⟩
private abbrev i192 : Instr := ⟨.bin .cmp .q (.mem { base := some .rsp, disp := 8#64 }) (.imm 32#64), 6⟩
private abbrev i198 : Instr := ⟨.jcc .b (BitVec.ofInt 64 (-136)), 6⟩
private abbrev i204 : Instr := ⟨.mov .q (.reg .rax false) (.mem { base := some .r12 }), 4⟩
private abbrev i208 : Instr := ⟨.vbin .xor .x0 .x0, 4⟩
private abbrev i212 : Instr := ⟨.vstore .dqu { base := some .rsp, disp := 96#64 } .x0, 6⟩
private abbrev i218 : Instr := ⟨.vstore .dqu { base := some .rsp, disp := 112#64 } .x0, 6⟩
private abbrev i224 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 96#64 }) (.reg .rax false), 5⟩
private abbrev i229 : Instr := ⟨.lea .q .rdi { base := some .rsp, disp := 32#64 }, 5⟩
private abbrev i234 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 96#64 }, 5⟩
private abbrev i239 : Instr := ⟨.mov .q (.reg .rdx false) (.reg .r13 false), 3⟩
private def    i242 (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev i247 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev i249 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 136#64), 7⟩
private abbrev i256 : Instr := ⟨.pop .q (.reg .r15 false), 2⟩
private abbrev i258 : Instr := ⟨.pop .q (.reg .r14 false), 2⟩
private abbrev i260 : Instr := ⟨.pop .q (.reg .r13 false), 2⟩
private abbrev i262 : Instr := ⟨.pop .q (.reg .r12 false), 2⟩
private abbrev i264 : Instr := ⟨.pop .q (.reg .rbp false), 1⟩
private abbrev i265 : Instr := ⟨.pop .q (.reg .rbx false), 1⟩
private abbrev i266 : Instr := ⟨.ret, 1⟩

def instrAt (disp0 disp1 disp2 : Val) : Nat → Option Instr
  | 0   => some i0
  | 1   => some i1
  | 2   => some i2
  | 4   => some i4
  | 6   => some i6
  | 8   => some i8
  | 10  => some i10
  | 17  => some i17
  | 20  => some i20
  | 23  => some i23
  | 27  => some i27
  | 33  => some i33
  | 39  => some i39
  | 45  => some i45
  | 51  => some i51
  | 55  => some i55
  | 59  => some i59
  | 68  => some i68
  | 73  => some i73
  | 77  => some i77
  | 82  => some i82
  | 87  => some i87
  | 95  => some i95
  | 97  => some i97
  | 102 => some i102
  | 107 => some i107
  | 112 => some (i112 disp0)
  | 117 => some (slotLoad .x0 96)
  | 123 => some (slotLoad .x1 112)
  | 129 => some (slotStore .x0 32)
  | 135 => some (slotStore .x1 48)
  | 141 => some i141
  | 146 => some i146
  | 149 => some i149
  | 154 => some (i154 disp1)
  | 159 => some (slotLoad .x0 96)
  | 165 => some (slotLoad .x1 112)
  | 171 => some (slotStore .x0 64)
  | 177 => some (slotStore .x1 80)
  | 183 => some i183
  | 187 => some i187
  | 192 => some i192
  | 198 => some i198
  | 204 => some i204
  | 208 => some i208
  | 212 => some i212
  | 218 => some i218
  | 224 => some i224
  | 229 => some i229
  | 234 => some i234
  | 239 => some i239
  | 242 => some (i242 disp2)
  | 247 => some i247
  | 249 => some i249
  | 256 => some i256
  | 258 => some i258
  | 260 => some i260
  | 262 => some i262
  | 264 => some i264
  | 265 => some i265
  | 266 => some i266
  | _   => none

def linkedBytes (disp0 disp1 disp2 : Val) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 267) fun k : Fin 267 =>
    if k.val = 113 then UInt8.ofNat disp0.toNat
    else if k.val = 114 then UInt8.ofNat (disp0.toNat >>> 8)
    else if k.val = 115 then UInt8.ofNat (disp0.toNat >>> 16)
    else if k.val = 116 then UInt8.ofNat (disp0.toNat >>> 24)
    else if k.val = 155 then UInt8.ofNat disp1.toNat
    else if k.val = 156 then UInt8.ofNat (disp1.toNat >>> 8)
    else if k.val = 157 then UInt8.ofNat (disp1.toNat >>> 16)
    else if k.val = 158 then UInt8.ofNat (disp1.toNat >>> 24)
    else if k.val = 243 then UInt8.ofNat disp2.toNat
    else if k.val = 244 then UInt8.ofNat (disp2.toNat >>> 8)
    else if k.val = 245 then UInt8.ofNat (disp2.toNat >>> 16)
    else if k.val = 246 then UInt8.ofNat (disp2.toNat >>> 24)
    else bytes0[k.val]!)

private theorem linkedBytes_size (disp0 disp1 disp2 : Val) :
    (linkedBytes disp0 disp1 disp2).size = 267 :=
  Array.size_ofFn

private theorem e1Bytes_size (e1Disp : Val) : (e1Bytes e1Disp).size = 100 :=
  Array.size_ofFn

private theorem instrAt_lt {disp0 disp1 disp2 : Val} {n : Nat} {i : Instr}
    (h : instrAt disp0 disp1 disp2 n = some i) :
    267 ≤ n → False := by
  intro hge
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
  simp [instrAt] at h

private theorem e1InstrAt_lt {e1Disp : Val} {n : Nat} {i : Instr}
    (h : e1InstrAt e1Disp n = some i) :
    100 ≤ n → False := by
  intro hge
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
  simp [e1InstrAt, Lantern.Proofs.X86_64.lantern_e1_hash2.instrAt] at h

private theorem fetchAt_caller_none (disp0 disp1 disp2 base : Val) (s : Cpu)
    (h : 267 ≤ (s.rip - base).toNat) :
    fetchAt (linkedBytes disp0 disp1 disp2) (instrAt disp0 disp1 disp2) base s = none := by
  unfold fetchAt; dsimp only
  cases hi : instrAt disp0 disp1 disp2 (s.rip - base).toNat with
  | none => rfl
  | some ins => exact absurd hi (fun h' => instrAt_lt h' h)

private theorem fetchAt_e1_none (e1Disp e1Base : Val) (s : Cpu)
    (h : 100 ≤ (s.rip - e1Base).toNat) :
    fetchAt (e1Bytes e1Disp) (e1InstrAt e1Disp) e1Base s = none := by
  unfold fetchAt; dsimp only
  cases hi : e1InstrAt e1Disp (s.rip - e1Base).toNat with
  | none => rfl
  | some ins => exact absurd hi (fun h' => e1InstrAt_lt h' h)

def combinedFetch (disp0 disp1 disp2 e1Disp base e1Base shaBase : Val) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes disp0 disp1 disp2) (instrAt disp0 disp1 disp2) base s with
  | some i => some i
  | none => fetchWithSha (fetchAt (e1Bytes e1Disp) (e1InstrAt e1Disp) e1Base) shaBase s

def HasImage (e : Env) : Prop :=
  e.entryOffset = 0 ∧
  e.valid = True ∧
  e.base.toNat + e.textSize ≤ 2 ^ 64 ∧
  ∃ e1Base shaBase : Val,
    e.calleeName e1Base = "lantern_e1_hash2" ∧
    e.calleeName shaBase = "crypto_sha256" ∧
    e.base.toNat + 267 ≤ e1Base.toNat ∧
    e1Base.toNat + 100 ≤ shaBase.toNat ∧
    shaBase.toNat + Crypto.X86_64.image.size ≤ e.base.toNat + e.textSize ∧
    (∀ p, (Crypto.X86_64.imageRegion shaBase).Contains p → canonical p = true) ∧
    let disp0 := e1Base - (e.base + 117#64)
    let disp1 := e1Base - (e.base + 159#64)
    let disp2 := e1Base - (e.base + 247#64)
    let e1Disp := shaBase - (e1Base + 95#64)
    disp0 = (disp0.setWidth 32).signExtend 64 ∧
    disp1 = (disp1.setWidth 32).signExtend 64 ∧
    disp2 = (disp2.setWidth 32).signExtend 64 ∧
    e1Disp = (e1Disp.setWidth 32).signExtend 64 ∧
    e.fetch = combinedFetch disp0 disp1 disp2 e1Disp e.base e1Base shaBase ∧
    e.loaded = (fun mem =>
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base mem ∧
      bytesLoaded (e1Bytes e1Disp) e1Base mem ∧
      Crypto.X86_64.ImageLoaded shaBase mem)

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with exec := fnExec }

/-! ## Address, Stack, Memory & Flag Helpers -/

private theorem addr_sub_eq (a : Val) (k : Nat) (hk : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have ha := a.isLt
  have hk64 : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  have h1 : 2 ^ 64 - k + a.toNat = 2 ^ 64 + (a.toNat - k) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem stack_low_eq (rsp : Val) (hrsp : 816 ≤ rsp.toNat + 8 ∧ rsp.toNat + 8 ≤ 2 ^ 64) :
    (rsp + 8 - 816#64).toNat = rsp.toNat + 8 - 816 := by
  have hrsp_ge : 808 ≤ rsp.toNat := by omega
  have h8 : rsp + 8 - 816#64 = rsp - 808#64 := by bv_omega
  rw [h8, addr_sub_eq rsp 808 hrsp_ge]
  omega

private theorem stack_iff (e : Env) (hb : e.bound = 816)
    (hrsp : 816 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (p : Val) :
    stack e p ↔
      (e.cpu.regs.get .rsp).toNat + 8 - 816 ≤ p.toNat ∧
      p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  unfold stack stackLow
  rw [hb]
  let lo := e.cpu.regs.get .rsp + 8 - 816#64
  have hlo : lo.toNat = (e.cpu.regs.get .rsp).toNat + 8 - 816 :=
    stack_low_eq (e.cpu.regs.get .rsp) hrsp
  have hle := lo.isLt
  have hp := p.isLt
  constructor
  · intro h
    by_cases hge : lo.toNat ≤ p.toNat
    · have hsub : (p - lo).toNat = p.toNat - lo.toNat := by
        rw [BitVec.toNat_sub]
        have : 2 ^ 64 - lo.toNat + p.toNat = 2 ^ 64 + (p.toNat - lo.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h; omega
    · exfalso
      have hsub : (p - lo).toNat = 2 ^ 64 + p.toNat - lo.toNat := by
        rw [BitVec.toNat_sub]
        have : 2 ^ 64 - lo.toNat + p.toNat = 2 ^ 64 + p.toNat - lo.toNat := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h; omega
  · intro ⟨h1, h2⟩
    have hsub : (p - lo).toNat = p.toNat - lo.toNat := by
      rw [BitVec.toNat_sub]
      have : 2 ^ 64 - lo.toNat + p.toNat = 2 ^ 64 + (p.toNat - lo.toNat) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]; omega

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

private theorem stack_of_range (e : Env) (hbd : e.bound = 816)
    (hf : 816 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (p : Val) (hlo : (e.cpu.regs.get .rsp).toNat - 808 ≤ p.toNat)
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

private theorem writeMem_q_unchanged (mem : Mem) (a : Nat) (v : Val)
    (hfit : Fits a 8) (p : Val) (hnw : ¬Within a 8 p) :
    (mem.writeSize .q (addr a) v).read p = mem.read p :=
  writeSize_q_unchanged mem a v hfit p hnw

private theorem writeMem_q_inside (mem : Mem) (a : Nat) (v : Val)
    (hfit : Fits a 8) (i : Nat) (hi : i < 8) :
    (mem.writeSize .q (addr a) v).read (addr (a + i)) = ((v >>> (8 * i)).setWidth 8) := by
  change (mem.writeN (addr a) v 8).read (addr (a + i)) = _
  exact writeN_read_inside mem v 8 a hfit i hi

private theorem readSize_q_writeSize_q (mem : Mem) (a v : Val) (hfit : Fits a.toNat 8) :
    (mem.writeSize .q a v).readSize .q a = v := by
  apply BitVec.eq_of_toNat_eq
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  have h1 := readSize_q_u64At (mem.writeN (addr a.toNat) v 8)
    (mem.writeN (addr a.toNat) v 8).read a.toNat (fun _ => rfl) hfit
  have h2 : u64At (mem.writeN (addr a.toNat) v 8).read a.toNat = v.toNat :=
    readLE_write8 mem a.toNat v hfit
  have h3 : (mem.writeSize .q a v).readSize .q a =
      (mem.writeN (addr a.toNat) v 8).readSize .q (addr a.toNat) := by
    change (mem.writeN a v 8).readSize .q a = (mem.writeN (addr a.toNat) v 8).readSize .q (addr a.toNat)
    rw [ha]
  rw [h3]
  exact h1.trans h2

private theorem addr_add_any (a b : Nat) : addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem holdsBytes_eq_bytesAt (mem : Lantern.Reference.Memory) (a : Nat) (b : ByteArray)
    (_hfit : Fits a b.size) (hh : HoldsBytes mem a b) :
    bytesAt mem a b.size = b := by
  unfold bytesAt
  apply congrArg ByteArray.mk
  apply Array.ext
  · simp
  · intro i hi1 hi2
    have hlt : i < b.size := by simpa using hi1
    have h1 : (List.map (fun j => byteAt mem (a + j)) (List.range b.size)).toArray[i]'hi1 =
        byteAt mem (a + i) := by simp
    rw [h1]
    exact hh ⟨i, hlt⟩

private theorem holdsBytes_write32_zero (mem : Mem) (a : Nat) (hfit : Fits a 32)
    (m1 m2 : Mem)
    (hm1 : m1 = (mem.writeSize .q (addr a) 0#64).writeSize .q (addr (a + 8)) 0#64)
    (hm2 : m2 = (m1.writeSize .q (addr (a + 16)) 0#64).writeSize .q (addr (a + 24)) 0#64) :
    HoldsBytes m2.read a ⟨Array.replicate 32 0⟩ := by
  intro i
  have hi : i.val < 32 := i.isLt
  rw [show (⟨Array.replicate 32 0⟩ : ByteArray)[i] = (Array.replicate 32 (0 : UInt8))[i.val]'i.isLt from rfl,
      Array.getElem_replicate]
  simp only [byteAt]
  have hlt : a + i.val < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [hm2]
  rcases (by omega : i.val < 8 ∨ (8 ≤ i.val ∧ i.val < 16) ∨ (16 ≤ i.val ∧ i.val < 24) ∨ (24 ≤ i.val ∧ i.val < 32)) with hq | hq | hq | hq
  · rw [writeMem_q_unchanged _ (a + 24) _ (by unfold Fits at hfit ⊢; omega) _
        (fun ⟨h1, _⟩ => by simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1; omega),
      writeMem_q_unchanged _ (a + 16) _ (by unfold Fits at hfit ⊢; omega) _
        (fun ⟨h1, _⟩ => by simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1; omega),
      hm1,
      writeMem_q_unchanged _ (a + 8) _ (by unfold Fits at hfit ⊢; omega) _
        (fun ⟨h1, _⟩ => by simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1; omega),
      writeMem_q_inside _ a 0#64 (by unfold Fits at hfit ⊢; omega) i.val hq]
    simp
  · rw [writeMem_q_unchanged _ (a + 24) _ (by unfold Fits at hfit ⊢; omega) _
        (fun ⟨h1, _⟩ => by simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1; omega),
      writeMem_q_unchanged _ (a + 16) _ (by unfold Fits at hfit ⊢; omega) _
        (fun ⟨h1, _⟩ => by simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1; omega),
      hm1, show a + i.val = (a + 8) + (i.val - 8) by omega,
      writeMem_q_inside _ (a + 8) 0#64 (by unfold Fits at hfit ⊢; omega) (i.val - 8) (by omega)]
    simp
  · rw [writeMem_q_unchanged _ (a + 24) _ (by unfold Fits at hfit ⊢; omega) _
        (fun ⟨h1, _⟩ => by simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1; omega),
      show a + i.val = (a + 16) + (i.val - 16) by omega,
      writeMem_q_inside _ (a + 16) 0#64 (by unfold Fits at hfit ⊢; omega) (i.val - 16) (by omega)]
    simp
  · rw [show a + i.val = (a + 24) + (i.val - 24) by omega,
      writeMem_q_inside _ (a + 24) 0#64 (by unfold Fits at hfit ⊢; omega) (i.val - 24) (by omega)]
    simp

private theorem holdsBytes_u64Word (mem : Mem) (a : Nat) (v : Val) (hfit : Fits a 32)
    (m1 m2 m3 : Mem)
    (hm1 : m1 = (mem.writeSize .q (addr a) 0#64).writeSize .q (addr (a + 8)) 0#64)
    (hm2 : m2 = (m1.writeSize .q (addr (a + 16)) 0#64).writeSize .q (addr (a + 24)) 0#64)
    (hm3 : m3 = m2.writeSize .q (addr a) v) :
    HoldsBytes m3.read a (u64WordBytes v.toNat) := by
  intro i
  have hi32 : i.val < 32 := by simpa [u64WordBytes_size] using i.isLt
  simp only [byteAt]
  have hlt : a + i.val < 2 ^ 64 := by unfold Fits at hfit; omega
  have hbyte : (u64WordBytes v.toNat)[i] =
      if i.val < 8 then UInt8.ofNat (v.toNat / 256 ^ i.val) else 0 := by
    change (u64WordBytes v.toNat)[i.val]'i.isLt = _
    unfold u64WordBytes u64Bytes
    have h8 : (⟨Array.ofFn (n := 8) fun j : Fin 8 => UInt8.ofNat (v.toNat / 256 ^ j.val)⟩ : ByteArray).size = 8 :=
      Array.size_ofFn
    by_cases hi8 : i.val < 8
    · simp only [hi8, ↓reduceIte]
      rw [ByteArray.getElem_append_left (by omega)]
      change (Array.ofFn (n := 8) fun j : Fin 8 => UInt8.ofNat (v.toNat / 256 ^ j.val))[i.val]'(by rw [Array.size_ofFn]; exact hi8) = _
      simp
    · simp only [hi8, ↓reduceIte]
      have hge8 : (⟨Array.ofFn (n := 8) fun j : Fin 8 => UInt8.ofNat (v.toNat / 256 ^ j.val)⟩ : ByteArray).size ≤ i.val := by
        rw [h8]; omega
      rw [ByteArray.getElem_append_right hge8]
      simp only [h8]
      change (Array.replicate 24 (0 : UInt8))[i.val - 8]'(by rw [Array.size_replicate]; omega) = 0
      simp
  apply Eq.trans _ hbyte.symm
  rw [hm3]
  by_cases hi8 : i.val < 8
  · simp only [hi8, ↓reduceIte]
    rw [writeMem_q_inside _ a v (by unfold Fits at hfit ⊢; omega) i.val hi8]
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    have hpow : 2 ^ (8 * i.val) = 256 ^ i.val := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hpow]
    change (BitVec.toNat v / 256 ^ i.val) % 2 ^ 8 = (BitVec.ofNat 8 (BitVec.toNat v / 256 ^ i.val)).toNat
    rw [BitVec.toNat_ofNat]
  · simp only [hi8, ↓reduceIte]
    rw [writeMem_q_unchanged _ a v (by unfold Fits at hfit ⊢; omega) _
        (fun ⟨_, h2⟩ => by simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h2; omega)]
    have hz := holdsBytes_write32_zero mem a hfit m1 m2 hm1 hm2
      ⟨i.val, by change i.val < (Array.replicate 32 (0 : UInt8)).size; rw [Array.size_replicate]; exact hi32⟩
    exact hz.trans (by
      change (Array.replicate 32 (0 : UInt8))[i.val]'(by rw [Array.size_replicate]; exact hi32) = 0
      exact Array.getElem_replicate (by rw [Array.size_replicate]; exact hi32))

private theorem xmm_lo64 (a b : BitVec 64) :
    ((a.setWidth 128 <<< 64 ||| b.setWidth 128).setWidth 64) = b := by
  ext i hi; simp

private theorem xmm_hi64 (a b : BitVec 64) :
    (((a.setWidth 128 <<< 64 ||| b.setWidth 128) >>> 64).setWidth 64) = a := by
  ext i hi
  simp [show 64 + i < 128 by omega, show ¬(64 + i < 64) by omega, hi]

private theorem readN_getLsbD (mem : Mem) :
    ∀ (n : Nat) (_hn : n ≤ 8) (a : Val) (k : Nat) (_hk : k < 8 * n),
      (mem.readN a n).getLsbD k = (mem.read (a + BitVec.ofNat 64 (k / 8))).getLsbD (k % 8)
  | 0, _, _, _, hk => by omega
  | n + 1, hn, a, k, hk => by
    have ih := readN_getLsbD mem n (by omega) (a + 1)
    by_cases hk8 : k < 8
    · have hk64 : k < 64 := by omega
      have hk0 : k / 8 = 0 := Nat.div_eq_of_lt hk8
      have hkm : k % 8 = k := Nat.mod_eq_of_lt hk8
      simp [Mem.readN, hk64, hk8, hk0, hkm]
    · have hk64 : k < 64 := by omega
      have hdiv : k / 8 = 1 + (k - 8) / 8 := by omega
      have hmod : k % 8 = (k - 8) % 8 := by omega
      have hih := ih (k - 8) (by omega)
      have hadd : a + 1 + BitVec.ofNat 64 ((k - 8) / 8) = a + BitVec.ofNat 64 (k / 8) := by
        rw [hdiv, BitVec.ofNat_add, BitVec.add_assoc]; rfl
      rw [hadd, ← hmod] at hih
      have hhi : (mem.read a).getLsbD k = false := BitVec.getLsbD_of_ge (mem.read a) k (by omega)
      simp only [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        hk64, decide_true, Bool.true_and, hk8, decide_false, Bool.not_false, hhi, Bool.or_false]
      exact hih

private theorem readN_getByte (mem : Mem) (a : Nat) (hfit : Fits a 8) (i : Nat) (hi : i < 8) :
    ((mem.readN (addr a) 8) >>> (8 * i)).setWidth 8 = mem.read (addr (a + i)) := by
  ext k hk
  have hlt64 : 8 * i + k < 64 := by omega
  have h1 := readN_getLsbD mem 8 (Nat.le_refl 8) (addr a) (8 * i + k) hlt64
  have hdiv : (8 * i + k) / 8 = i := by omega
  have hmod : (8 * i + k) % 8 = k := by omega
  have hadd : addr a + BitVec.ofNat 64 i = addr (a + i) :=
    addr_add_nat a i (by unfold Fits at hfit; omega)
  rw [hdiv, hmod, hadd] at h1
  simp [hk, h1]

private theorem byteAt_toBitVec (f : Lantern.Reference.Memory) (p : Nat) :
    (byteAt f p).toBitVec = f (addr p) := rfl

private theorem bytesAt_getElem (m : Lantern.Reference.Memory) (a n i : Nat) (hi : i < n) :
    (bytesAt m a n)[i]'(by rw [bytesAt_size]; exact hi) = byteAt m (a + i) := by
  change (List.map (fun i => byteAt m (a + i)) (List.range n)).toArray[i]'(by simp [hi]) =
    byteAt m (a + i)
  simp

private theorem bytesAt_get! (m : Lantern.Reference.Memory) (a n k : Nat) (hk : k < n) :
    (bytesAt m a n).get! k = byteAt m (a + k) := by
  have hsz : k < (bytesAt m a n).data.size := by
    change k < (bytesAt m a n).size; rw [bytesAt_size]; exact hk
  change (bytesAt m a n).data[k]! = byteAt m (a + k)
  rw [getElem!_pos (bytesAt m a n).data k hsz]
  exact bytesAt_getElem m a n k hk

private theorem byteListAt_read_idx (f : Lantern.Reference.Memory) (addr0 n idx : Nat)
    (hoff : listOffset f addr0 = 24) (hcnt : listCount f addr0 = n) (hidx : idx < n) :
    f (addr (addr0 + (24 + idx))) = ((byteListAt f addr0).bytes.get! idx).toBitVec := by
  have hbytes : (byteListAt f addr0).bytes = bytesAt f (addr0 + 24) n := by
    unfold byteListAt byteListBytes
    rw [hoff, hcnt]
  rw [hbytes, bytesAt_get! f (addr0 + 24) n idx hidx, byteAt_toBitVec, Nat.add_assoc]

private theorem observed_scalar {shaBase : Val} {s out : Cpu}
    {events : List Crypto.X86_64.Event}
    (hobs : Crypto.X86_64.ObservedExecution shaBase s events out) :
    ∀ x ∈ observe s (events.map (fun ev => ev.2.1)), Crypto.X86_64.ScalarLeaf x.2 := by
  induction hobs with
  | nil => intro x hx; cases hx
  | @cons s next out i acc tail hfet hexec _ _ ih =>
    have hlive : s.ms = none := by
      cases h : s.ms with
      | none => rfl
      | some e => simp [Crypto.X86_64.stepLoaded, Cpu.stopped, h, guard, failure] at hexec
    have heq : X86.step i s = next := by
      simpa [Crypto.X86_64.stepLoaded, Cpu.stopped, hlive, guard, hfet] using hexec
    intro x hx
    simp only [List.map_cons, observe, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact Crypto.X86_64.fetched_scalar hfet
    · rw [heq] at hx'; exact ih x hx'

private theorem closes_append_no_ret_call (l r : List (Val × Instr))
    (hl : ∀ p ∈ l, isReturn p.2 = false ∧ isCall p.2 = false) (hr : closes 0 r = true) :
    closes 0 (l ++ r) = true := by
  induction l with
  | nil => exact hr
  | cons hd tl ih =>
    have hhd := hl hd (by simp)
    simp [closes, hhd.1, hhd.2]
    exact ih (fun p hp => hl p (by simp [hp]))

private theorem closes_append_flat (l r : List (Val × Instr))
    (hl : ∀ p ∈ l, isReturn p.2 = false ∧ isCall p.2 = false) :
    ∀ d, closes d (l ++ r) = closes d r := by
  induction l with
  | nil => intro d; rfl
  | cons hd tl ih =>
    intro d
    have hhd := hl hd (by simp)
    simp [closes, hhd.1, hhd.2]
    exact ih (fun p hp => hl p (by simp [hp])) d

private theorem zf_logic_test (v : Val) (bit : Bool) (f : Flags) :
    (Cc.ne.eval (Flags.logic .q (v &&& 1#64) bit f)) = decide (v.toNat % 2 = 1) := by
  unfold Cc.eval Flags.logic Flags.fromResult
  have hv : v &&& 1#64 = BitVec.ofNat 64 (v.toNat % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hmod : v.toNat % 2 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.and_one_is_mod, Nat.mod_eq_of_lt hmod]
  rw [hv]
  rcases Nat.mod_two_eq_zero_or_one v.toNat with h | h <;> simp [h, Value.isZero]

private theorem cf_cmp_32 (h : Nat) (hh : h ≤ 32) (f : Flags) :
    (Cc.b.eval (Flags.sub .q (BitVec.ofNat 64 h) 32#64 f)) = decide (h < 32) := by
  unfold Cc.eval Flags.sub Flags.subCF Value.uval Value.trunc Size.mask
  have hlt : h < 2 ^ 64 := by omega
  have hmask : h &&& (2 ^ 64 - 1) = h := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  change decide (h &&& (2 ^ 64 - 1) < 32) = decide (h < 32)
  rw [hmask]

/-! ## Per-Instruction Step Lemmas -/

private theorem step_push_q (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step ⟨.push .q (.reg r false), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.xmm = s.xmm ∧ s1.flags = s.flags ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.regs.get r) := by
  have heq := step_push_reg (len := len) .q r hlive
  dsimp only
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl, by rw [getReg_q]; rfl⟩
  · rw [Regs.get_set_same]; rfl
  · intro g hg; exact Regs.get_set_ne _ .rsp g _ hg.symm

private theorem step_pop_q (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) (hne : .rsp ≠ r) :
    let s1 := X86.step ⟨.pop .q (.reg r false), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    s1.regs.get r = s.mem.readSize .q (s.regs.get .rsp) ∧
    (∀ g, g ≠ .rsp → g ≠ r → s1.regs.get g = s.regs.get g) ∧
    s1.xmm = s.xmm ∧ s1.flags = s.flags ∧ s1.mem = s.mem := by
  have heq := step_pop_reg (len := len) .q r hlive hne
  dsimp only
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · rw [Regs.get_set_ne _ r .rsp _ hne.symm, Regs.get_set_same]; rfl
  · rw [Regs.get_set_same, Value.writeView_q]
  · intro g hgrsp hgr
    rw [Regs.get_set_ne _ r g _ hgr.symm, Regs.get_set_ne _ .rsp g _ hgrsp.symm]

private theorem step_sub_rsp (imm : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step ⟨.bin .sub .q (.reg .rsp false) (.imm imm), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get .rsp = s.regs.get .rsp - imm ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.xmm = s.xmm ∧ s1.flags.df = s.flags.df ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .sub .q (.reg .rsp false) (.imm imm), len⟩ s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) (Value.trunc .q imm) s.flags)).setReg .q .rsp
        (s.regs.get .rsp - imm)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.subResult, getReg_q]
  dsimp only
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, ?_, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.sub, Flags.fromResult]

private theorem step_add_rsp (imm : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step ⟨.bin .add .q (.reg .rsp false) (.imm imm), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get .rsp = s.regs.get .rsp + imm ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.xmm = s.xmm ∧ s1.flags.df = s.flags.df ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg .rsp false) (.imm imm), len⟩ s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) (Value.trunc .q imm) s.flags)).setReg .q .rsp
        (s.regs.get .rsp + imm)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, getReg_q]
  dsimp only
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, ?_, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.add, Flags.fromResult]

private theorem step_mov_rr (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step ⟨.mov .q (.reg dst false) (.reg src false), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get dst = s.regs.get src ∧
    (∀ g, g ≠ dst → s1.regs.get g = s.regs.get g) ∧
    s1.xmm = s.xmm ∧ s1.flags = s.flags ∧ s1.mem = s.mem := by
  have heq := step_mov_reg_reg (len := len) .q dst src hlive
  dsimp only
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · rw [Regs.get_set_same, getReg_q, Value.writeView_q]
  · intro g hg; exact Regs.get_set_ne _ dst g _ hg.symm

private theorem step_mov_rm (dst : GPR) (ea : Ea) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) (hlk : ea.lock = false) :
    let s1 := X86.step ⟨.mov .q (.reg dst false) (.mem ea), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get dst = s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) ∧
    (∀ g, g ≠ dst → s1.regs.get g = s.regs.get g) ∧
    s1.xmm = s.xmm ∧ s1.flags = s.flags ∧ s1.mem = s.mem := by
  have heq := step_mov_reg_mem (len := len) .q dst ea hlive hlk
  dsimp only
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · rw [Regs.get_set_same, Value.writeView_q]
  · intro g hg; exact Regs.get_set_ne _ dst g _ hg.symm

private theorem step_mov_mr (ea : Ea) (src : GPR) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) (hlk : ea.lock = false) :
    let s1 := X86.step ⟨.mov .q (.mem ea) (.reg src false), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs = s.regs ∧ s1.xmm = s.xmm ∧ s1.flags = s.flags ∧
    s1.mem = s.mem.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.regs.get src) := by
  have heq := step_mov_mem_reg (len := len) .q ea src hlive hlk
  dsimp only
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl, by rw [getReg_q]⟩

private theorem step_store_rsp_imm (disp imm : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step ⟨.mov .q (.mem { base := some .rsp, disp := disp }) (.imm imm), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs = s.regs ∧ s1.xmm = s.xmm ∧ s1.flags = s.flags ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rsp + disp) imm := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem { base := some .rsp, disp := disp }) (.imm imm), len⟩ s =
      (s.writeMem .q (s.regs.get .rsp + disp) imm).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  dsimp only
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_lea_ea (dst : GPR) (ea : Ea) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) (hlk : ea.lock = false) :
    let s1 := X86.step ⟨.lea .q dst ea, len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get dst = ea.offset s (s.rip + BitVec.ofNat 64 len) ∧
    (∀ g, g ≠ dst → s1.regs.get g = s.regs.get g) ∧
    s1.xmm = s.xmm ∧ s1.flags = s.flags ∧ s1.mem = s.mem := by
  have heq := step_lea (len := len) .q dst ea hlive hlk
  dsimp only
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · rw [Regs.get_set_same, Value.writeView_q]
  · intro g hg; exact Regs.get_set_ne _ dst g _ hg.symm

private theorem step_pxor0 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step ⟨.vbin .xor .x0 .x0, 4⟩ s
    s1.ms = none ∧ s1.rip = s.rip + 4#64 ∧
    s1.regs = s.regs ∧ s1.xmm = s.xmm.set .x0 0#128 ∧ s1.flags = s.flags ∧ s1.mem = s.mem := by
  have heq := step_vbin (len := 4) .xor .x0 .x0 hlive rfl
  dsimp only
  rw [heq]
  simp [vbinApply, BitVec.xor_self, hlive]

private theorem step_vload_dqu {s : Cpu} {len : Nat} (d : XmmReg) (ea : Ea)
    (h : s.ms = none) (hl : ea.lock = false) :
    X86.step ⟨.vload .dqu d ea, len⟩ s =
      { s with xmm := s.xmm.set d (s.readMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len))),
               rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, Cpu.setXmm, Cpu.setRip, Op.lockIllegal, Op.anyLocked,
    Op.lockable, VMovKind.aligned]

private theorem step_vstore_dqu {s : Cpu} {len : Nat} (ea : Ea) (r : XmmReg)
    (h : s.ms = none) (hl : ea.lock = false) :
    X86.step ⟨.vstore .dqu ea r, len⟩ s =
      { (s.writeMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.getXmm r)) with
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable,
    VMovKind.aligned]

private theorem step_shl_rcx_5 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i73 s
    s1.ms = none ∧ s1.rip = s.rip + 4#64 ∧
    s1.regs.get .rcx = s.regs.get .rcx <<< 5 ∧
    (∀ g, g ≠ .rcx → s1.regs.get g = s.regs.get g) ∧
    s1.xmm = s.xmm ∧ s1.flags.df = s.flags.df ∧ s1.mem = s.mem := by
  have hcnt : Flags.shiftCount .q 5#8 ≠ 0 := by decide
  have heq := step_shift_reg_nonzero (len := 4) .shl .q .rcx 5#8 hlive hcnt
  dsimp only [i73]
  rw [heq]
  have hc5 : Flags.shiftCount .q 5#8 = 5 := by decide
  refine ⟨hlive, rfl, ?_, ?_, rfl, ?_, rfl⟩
  · simp [hc5, getReg_q, Value.writeView_q]
  · intro g hg; exact Regs.get_set_ne _ .rcx g _ hg.symm
  · unfold Flags.shiftFlags; simp [Flags.fromResult]

private theorem step_test_rsp_1 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i87 s
    s1.ms = none ∧ s1.rip = s.rip + 8#64 ∧
    s1.regs = s.regs ∧ s1.xmm = s.xmm ∧ s1.flags.df = s.flags.df ∧
    Cc.ne.eval s1.flags = decide ((s.mem.readSize .q (s.regs.get .rsp)).toNat % 2 = 1) ∧
    s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hm1 : 1#64 &&& Size.q.mask = 1#64 := by decide
  have hm2 : ∀ x : Val, x &&& Size.q.mask = x := fun x => by
    simpa [Value.trunc] using trunc_q x
  have heq : X86.step i87 s =
      (s.undefBit.snd.setFlags (Flags.logic .q (s.mem.readSize .q (s.regs.get .rsp) &&& 1#64)
        (s.oracle.bits s.oracle.cursor) s.flags)).setRip (s.rip + 8#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Op.anyLocked, Op.lockable, Operand.locked, Operand.isMem,
      wellFormed2, Cpu.readOperand, Cpu.readMem, Cpu.undefBit, Ea.addr, Ea.offset, Value.trunc, hm1, hm2]
  dsimp only
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · simp [Cpu.setRip, Cpu.setFlags, Flags.logic, Flags.fromResult]
  · exact zf_logic_test _ _ _

private theorem step_shr_rsp_1 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i183 s
    s1.ms = none ∧ s1.rip = s.rip + 4#64 ∧
    s1.regs = s.regs ∧ s1.xmm = s.xmm ∧ s1.flags.df = s.flags.df ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rsp) (s.mem.readSize .q (s.regs.get .rsp) >>> 1) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hcnt : Flags.shiftCount .q 1#8 = 1 := by decide
  have hm2 : ∀ x : Val, x &&& Size.q.mask = x := fun x => by
    simpa [Value.trunc] using trunc_q x
  have heq : X86.step i183 s =
      ((s.undefBit.snd.undefBit.snd.undefBit.snd.writeMem .q (s.regs.get .rsp)
        (s.mem.readSize .q (s.regs.get .rsp) >>> 1)).setFlags
        (Flags.shiftFlags .shr .q (s.mem.readSize .q (s.regs.get .rsp))
          (s.mem.readSize .q (s.regs.get .rsp) >>> 1) 1
          (s.oracle.bits s.oracle.cursor) (s.undefBit.snd.oracle.bits s.undefBit.snd.oracle.cursor)
          (s.undefBit.snd.undefBit.snd.oracle.bits s.undefBit.snd.undefBit.snd.oracle.cursor) s.flags)).setRip
        (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.writeMem, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Ea.addr, Ea.offset,
      Value.trunc, hcnt, hm2]
  dsimp only
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  unfold Flags.shiftFlags; simp [Flags.fromResult]

private theorem step_inc_rsp8 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i187 s
    s1.ms = none ∧ s1.rip = s.rip + 5#64 ∧
    s1.regs = s.regs ∧ s1.xmm = s.xmm ∧ s1.flags.df = s.flags.df ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rsp + 8#64)
      (s.mem.readSize .q (s.regs.get .rsp + 8#64) + 1#64) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hm2 : ∀ x : Val, x &&& Size.q.mask = x := fun x => by
    simpa [Value.trunc] using trunc_q x
  have heq : X86.step i187 s =
      ((s.writeMem .q (s.regs.get .rsp + 8#64)
        (s.mem.readSize .q (s.regs.get .rsp + 8#64) + 1#64)).setFlags
        (Flags.inc .q (s.mem.readSize .q (s.regs.get .rsp + 8#64)) s.flags)).setRip
        (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.writeMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Value.trunc,
      Flags.addResult, hm2]
  dsimp only
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  simp [Flags.inc, Flags.fromResult]

private theorem step_cmp_rsp8_32 (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i192 s
    s1.ms = none ∧ s1.rip = s.rip + 6#64 ∧
    s1.regs = s.regs ∧ s1.xmm = s.xmm ∧ s1.flags.df = s.flags.df ∧
    s1.flags = Flags.sub .q (s.mem.readSize .q (s.regs.get .rsp + 8#64)) 32#64 s.flags ∧
    s1.mem = s.mem := by
  have heq := step_cmp_mem_imm (len := 6) .q { base := some .rsp, disp := 8#64 } 32#64 hlive rfl
  dsimp only [i192]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · simp [Flags.sub, Flags.fromResult]
  · simp [Ea.addr, Ea.offset]

private theorem step_xor_eax_eax (s : Cpu) (hlive : s.ms = none) :
    let s1 := X86.step i247 s
    s1.ms = none ∧ s1.rip = s.rip + 2#64 ∧
    s1.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s1.regs.get g = s.regs.get g) ∧
    s1.xmm = s.xmm ∧ s1.flags.df = s.flags.df ∧ s1.mem = s.mem := by
  have heq := step_xor_reg_reg (len := 2) .d .rax .rax hlive
  have hz : Value.writeView .d (s.regs.get .rax)
      (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)) = 0#64 := by
    rw [BitVec.xor_self]
    apply BitVec.eq_of_toNat_eq
    change (Value.trunc .d 0#64).toNat = 0
    decide
  dsimp only [i247]
  rw [heq, hz]
  refine ⟨hlive, rfl, ?_, ?_, rfl, ?_, rfl⟩
  · rw [Regs.get_set_same]
  · intro g hg; exact Regs.get_set_ne _ .rax g _ hg.symm
  · simp [Flags.logic, Flags.fromResult]

private theorem step_call_rel (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    let s1 := X86.step ⟨.call (.rel disp), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len + disp ∧
    s1.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.xmm = s.xmm ∧ s1.flags = s.flags ∧
    s1.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + BitVec.ofNat 64 len) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.call (.rel disp), len⟩ s =
      (((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + BitVec.ofNat 64 len)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + BitVec.ofNat 64 len + disp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.push, hcan, Cpu.setRip, Cpu.writeMem, Cpu.setReg]
  dsimp only
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s1 := X86.step ⟨.ret, 1⟩ s
    s1.ms = none ∧ s1.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s1.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g) ∧
    s1.xmm = s.xmm ∧ s1.flags = s.flags ∧ s1.mem = s.mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.ret, 1⟩ s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  dsimp only
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

/-! ## Fetch Lifting Helpers -/

private theorem fetch_caller (e : Env) (disp0 disp1 disp2 e1Disp e1Base shaBase : Val)
    (hFetch : e.fetch = combinedFetch disp0 disp1 disp2 e1Disp e.base e1Base shaBase)
    (s : Cpu) (off : Nat) (i : Instr)
    (hload : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s.mem)
    (hrip : s.rip = e.base + BitVec.ofNat 64 off)
    (hinstr : instrAt disp0 disp1 disp2 off = some i)
    (hfit : off + i.len ≤ 267) :
    e.fetch s = some i := by
  rw [hFetch]
  unfold combinedFetch
  have hf := fetchAt_of_loaded (linkedBytes disp0 disp1 disp2) (instrAt disp0 disp1 disp2)
    e.base s off i hload hrip hinstr (by rw [linkedBytes_size]; exact hfit)
    (by have := hload.1; rw [linkedBytes_size] at this; omega)
  simp [hf]

private theorem fetch_e1 (e : Env) (disp0 disp1 disp2 e1Disp e1Base shaBase : Val)
    (hFetch : e.fetch = combinedFetch disp0 disp1 disp2 e1Disp e.base e1Base shaBase)
    (hBaseE1 : e.base.toNat + 267 ≤ e1Base.toNat)
    (hE1Fit : e1Base.toNat + 100 ≤ 2 ^ 64)
    (s : Cpu) (off : Nat) (i : Instr)
    (hload : bytesLoaded (e1Bytes e1Disp) e1Base s.mem)
    (hrip : s.rip = e1Base + BitVec.ofNat 64 off)
    (hinstr : e1InstrAt e1Disp off = some i)
    (hfit : off + i.len ≤ 100) :
    e.fetch s = some i := by
  rw [hFetch]
  unfold combinedFetch
  have hcallerNone : fetchAt (linkedBytes disp0 disp1 disp2) (instrAt disp0 disp1 disp2) e.base s = none := by
    apply fetchAt_caller_none
    have hb := e.base.isLt; have he := e1Base.isLt
    have hoff_lt : off < 100 := by
      by_contra hge
      exact e1InstrAt_lt hinstr (by omega)
    have hrip_nat : s.rip.toNat = e1Base.toNat + off := by
      rw [hrip, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hsub : (s.rip - e.base).toNat = s.rip.toNat - e.base.toNat := by
      rw [BitVec.toNat_sub]
      have : 2 ^ 64 - e.base.toNat + s.rip.toNat = 2 ^ 64 + (s.rip.toNat - e.base.toNat) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  have hf := fetchAt_of_loaded (e1Bytes e1Disp) (e1InstrAt e1Disp)
    e1Base s off i hload hrip hinstr (by rw [e1Bytes_size]; exact hfit)
    (by have := hload.1; rw [e1Bytes_size] at this; omega)
  simp [hcallerNone, fetchWithSha, hf]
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
  all_goals try cases ‹Size›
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
    simp only [List.flatMap_cons, writeAccesses, List.filter_append, List.flatMap_append] at ih ⊢
    rw [ih]


/-! ## Aliasing-Safe `run_e1_hash2` Subroutine Lemma -/

private structure E1Result (e : Env) (s0 : Cpu) (rspFrame retAddr : Val)
    (leftAddr rightAddr outAddr : Nat) (f : Cpu) (tr : List (Val × Instr)) : Prop where
  run : Run e.fetch s0 tr f
  closed : closes 0 tr = true
  closesAppend : ∀ d rest, closes (d + 1) (tr ++ rest) = closes d rest
  live : f.ms = none
  rip : f.rip = retAddr
  rsp : f.regs.get .rsp = rspFrame
  rax : f.regs.get .rax = 0#64
  df : f.flags.df = false
  calleeSaved : ∀ g ∈ sysvCalleeSaved, f.regs.get g = s0.regs.get g
  digest : HoldsBytes f.mem.read outAddr
    (hashPairBytes (bytesAt s0.mem.read leftAddr 32) (bytesAt s0.mem.read rightAddr 32))
  frame : ∀ p, ¬Within outAddr 32 p → ¬Within (rspFrame.toNat - 624) 624 p →
    f.mem.read p = s0.mem.read p
  reads : fnDataBytes e false (observe s0 (tr.map Prod.snd)) =
    (((List.range 16).map (fun j => addr (leftAddr + j)) ++
      (List.range 16).map (fun j => addr (leftAddr + 16 + j))) ++
     ((List.range 16).map (fun j => addr (rightAddr + j)) ++
      (List.range 16).map (fun j => addr (rightAddr + 16 + j)))).filter
      (fun p => !decide (stack e p) && !decide (Contract.code e p))
  writes : fnDataBytes e true (observe s0 (tr.map Prod.snd)) =
    ((writeAccesses (Crypto.X86_64.callEvents 0#64
      { (default : Cpu) with
        regs := ((Regs.set default .rdi (addr (rspFrame.toNat - 104))).set .rsi (addr outAddr)).set .rsp (addr (rspFrame.toNat - 120)) }
      ⟨88, 24, bytesAt s0.mem.read leftAddr 32 ++ bytesAt s0.mem.read rightAddr 32⟩)).flatMap
      (fun a => (toLanternDA a).addresses)).filter
      (fun p => !decide (stack e p) && !decide (Contract.code e p))
  writes_in : ∀ p ∈ fnDataBytes e true (observe s0 (tr.map Prod.snd)), Within outAddr 32 p
  calls : calls e (observe s0 (tr.map Prod.snd)) = ["crypto_sha256"]
  stackBound : ∀ x ∈ observe s0 (tr.map Prod.snd),
    (rspFrame.toNat - x.1.regs.get .rsp).toNat ≤ 624 ∧
    (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat
  steps : tr.length = 20 + Crypto.X86_64.callSteps 64

private theorem apart_of_disjoint (a b : Nat) (ha : Fits a 32) (hb : Fits b 32)
    (noOverlap : ∀ p, Within a 32 p → ¬Within b 32 p) : Apart a 32 b 32 := by
  unfold Apart
  by_contra! h
  unfold Fits at ha hb
  let lo := max a b
  have hlt : lo < 2 ^ 64 := by dsimp [lo]; omega
  have hp : (addr lo).toNat = lo := by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  apply noOverlap (addr lo)
  · unfold Within; rw [hp]; dsimp [lo]; omega
  · unfold Within; rw [hp]; dsimp [lo]; omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
private theorem run_e1_hash2
    (e : Env) (disp0 disp1 disp2 e1Base shaBase rspFrame retAddr : Val)
    (leftAddr rightAddr outAddr : Nat) (s0 : Cpu)
    (hTextFit : e.base.toNat + e.textSize ≤ 2 ^ 64)
    (hBaseE1 : e.base.toNat + 267 ≤ e1Base.toNat)
    (hE1Sha : e1Base.toNat + 100 ≤ shaBase.toNat)
    (hShaText : shaBase.toNat + Crypto.X86_64.image.size ≤ e.base.toNat + e.textSize)
    (hShaCan : ∀ p, (Crypto.X86_64.imageRegion shaBase).Contains p → canonical p = true)
    (_hCalleeE1 : e.calleeName e1Base = "lantern_e1_hash2")
    (hCalleeSha : e.calleeName shaBase = "crypto_sha256")
    (hFetchEq : e.fetch = combinedFetch disp0 disp1 disp2 (shaBase - (e1Base + 95#64)) e.base e1Base shaBase)
    (hLoadCaller : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s0.mem)
    (hLoadE1 : bytesLoaded (e1Bytes (shaBase - (e1Base + 95#64))) e1Base s0.mem)
    (hLoadSha : Crypto.X86_64.ImageLoaded shaBase s0.mem)
    (hStackBound : 624 ≤ rspFrame.toNat ∧ rspFrame.toNat + 192 ≤ 2 ^ 64)
    (hRspMod : rspFrame.toNat % 16 = 0)
    (hStackNotCode : ∀ p, Within (rspFrame.toNat - 624) 624 p → ¬Contract.code e p)
    (hStackIsStack : ∀ p, Within (rspFrame.toNat - 624) 624 p → stack e p)
    (hlive0 : s0.ms = none) (hdf0 : s0.flags.df = false)
    (hrip0 : s0.rip = e1Base)
    (hrsp0 : s0.regs.get .rsp = addr (rspFrame.toNat - 8))
    (hretSlot : s0.mem.readSize .q (s0.regs.get .rsp) = retAddr)
    (hretCanon : canonical retAddr = true)
    (hrdi0 : s0.regs.get .rdi = addr leftAddr)
    (hrsi0 : s0.regs.get .rsi = addr rightAddr)
    (hrdx0 : s0.regs.get .rdx = addr outAddr)
    (hEntry : E1Hash2.entry s0.mem.read ⟨leftAddr, rightAddr, outAddr⟩)
    (hLeftNotShaStk : ∀ p, Within leftAddr 32 p → ¬Within (rspFrame.toNat - 624) 624 p)
    (hRightNotShaStk : ∀ p, Within rightAddr 32 p → ¬Within (rspFrame.toNat - 624) 624 p)
    (hOutNotShaStk : ∀ p, Within outAddr 32 p → ¬Within (rspFrame.toNat - 624) 624 p)
    (hOutNotCode : ∀ p, Within outAddr 32 p → ¬Contract.code e p) :
    ∃ f tr, E1Result e s0 rspFrame retAddr leftAddr rightAddr outAddr f tr := by
  have hLeftFit : Fits leftAddr 32 := hEntry.2.1
  have hRightFit : Fits rightAddr 32 := hEntry.2.2.2.1
  have hOutFit : Fits outAddr 32 := hEntry.2.2.2.2.2.1
  let e1Disp := shaBase - (e1Base + 95#64)
  have hShaFit : shaBase.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64 := by omega
  have hE1Fit : e1Base.toNat + 100 ≤ 2 ^ 64 := by omega
  let spE1 := addr (rspFrame.toNat - 112)
  have hrspFrame_eq : addr rspFrame.toNat = rspFrame := by
    apply BitVec.eq_of_toNat_eq; simp [addr]
  have hsp0_sub : addr (rspFrame.toNat - 8) - 104#64 = addr (rspFrame.toNat - 112) := by
    apply BitVec.eq_of_toNat_eq
    rw [addr_sub_eq _ 104 (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      addr, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hspE1_nat : spE1.toNat = rspFrame.toNat - 112 := by
    dsimp [spE1]; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsp0_nat : (s0.regs.get .rsp).toNat = rspFrame.toNat - 8 := by
    rw [hrsp0, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have haddrOff : ∀ off, off ≤ 104 → spE1 + BitVec.ofNat 64 off = addr (spE1.toNat + off) := by
    intro off hoff
    dsimp [spE1]; rw [hspE1_nat]; exact addr_add_nat (rspFrame.toNat - 112) off (by omega)
  have hfitOff : ∀ off, off ≤ 104 → Fits (spE1.toNat + off) 8 := by
    intro off hoff; unfold Fits; rw [hspE1_nat]; omega
  have hpres_loads : ∀ (lo : Nat) (mem : Mem) (v : Val),
      spE1.toNat ≤ lo → lo + 8 ≤ rspFrame.toNat - 8 →
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base mem →
      bytesLoaded (e1Bytes e1Disp) e1Base mem →
      Crypto.X86_64.ImageLoaded shaBase mem →
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base (mem.writeSize .q (addr lo) v) ∧
      bytesLoaded (e1Bytes e1Disp) e1Base (mem.writeSize .q (addr lo) v) ∧
      Crypto.X86_64.ImageLoaded shaBase (mem.writeSize .q (addr lo) v) := by
    intro lo mem v hlo hhi hlc hle hls
    have hfit : Fits lo 8 := by unfold Fits; rw [hspE1_nat] at hlo; omega
    have hnot_code : ∀ p, Within lo 8 p → ¬Contract.code e p := by
      intro p hw; apply hStackNotCode p; unfold Within at hw ⊢; rw [hspE1_nat] at hlo; omega
    refine ⟨?_, ?_, ?_⟩
    · apply bytesLoaded_preserved _ _ _ _ hlc
      intro p hp; apply writeMem_q_unchanged _ _ _ hfit; intro hw; apply hnot_code p hw
      unfold Contract.code; rw [linkedBytes_size] at hp; omega
    · apply bytesLoaded_preserved _ _ _ _ hle
      intro p hp; apply writeMem_q_unchanged _ _ _ hfit; intro hw; apply hnot_code p hw
      have hp_lt := p.isLt
      have h1 : e1Base.toNat ≤ p.toNat := by
        have := e1Base.isLt
        by_cases hge : e1Base.toNat ≤ p.toNat
        · exact hge
        · exfalso; rw [BitVec.toNat_sub] at hp; rw [e1Bytes_size] at hp
          have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + p.toNat - e1Base.toNat := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)] at hp; omega
      have hlt_p := p.isLt
      have hsub : (p - e1Base).toNat = p.toNat - e1Base.toNat := by
        rw [BitVec.toNat_sub]
        have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e1Base.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [e1Bytes_size] at hp; exact (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
    · apply imageLoaded_preserved _ _ _ hShaFit hls
      intro p hp; apply writeMem_q_unchanged _ _ _ hfit; intro hw; apply hnot_code p hw
      have h1 : shaBase.toNat ≤ p.toNat := hp.1
      have h2 : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := hp.2
      have hShaText' := hShaText
      rw [shaImage_size] at h2 hShaText'
      exact (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
  have hpres_in : ∀ (off : Nat) (mem : Mem) (v : Val),
      off ≤ 88 →
      (∀ p, (Within leftAddr 32 p ∨ Within rightAddr 32 p) →
        (mem.writeSize .q (addr (spE1.toNat + off)) v).read p = mem.read p) := by
    intro off mem v hoff p hp
    apply writeMem_q_unchanged _ _ _ (hfitOff off (by omega))
    intro ⟨h1, h2⟩
    have hstk : Within (rspFrame.toNat - 624) 624 p := by
      rw [hspE1_nat] at h1 h2; exact ⟨by omega, by omega⟩
    rcases hp with hl | hr
    · exact hLeftNotShaStk p hl hstk
    · exact hRightNotShaStk p hr hstk
  have hfetch_e1 : ∀ s (off : Nat) (i : Instr),
      bytesLoaded (e1Bytes e1Disp) e1Base s.mem →
      s.rip = e1Base + BitVec.ofNat 64 off →
      e1InstrAt e1Disp off = some i → off + i.len ≤ 100 → e.fetch s = some i :=
    fun s off i hld hrip hi hfit =>
      fetch_e1 e disp0 disp1 disp2 e1Disp e1Base shaBase hFetchEq hBaseE1 hE1Fit s off i hld hrip hi hfit

  let j0  : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 104#64), 4⟩
  let j4  : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rdx false), 4⟩
  let j8  : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.imm 88#64), 9⟩
  let j17 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 16#64 }) (.imm 24#64), 9⟩
  let j26 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 24#64 }) (.imm 64#64), 9⟩
  let j35 : Instr := ⟨.lea .q .rax { base := some .rsp, disp := 32#64 }, 5⟩
  let j40 : Instr := ⟨.vload .dqu .x0 { base := some .rdi }, 4⟩
  let j44 : Instr := ⟨.vload .dqu .x1 { base := some .rdi, disp := 16#64 }, 5⟩
  let j49 : Instr := ⟨.vstore .dqu { base := some .rax } .x0, 4⟩
  let j53 : Instr := ⟨.vstore .dqu { base := some .rax, disp := 16#64 } .x1, 5⟩
  let j58 : Instr := ⟨.lea .q .rax { base := some .rsp, disp := 64#64 }, 5⟩
  let j63 : Instr := ⟨.vload .dqu .x0 { base := some .rsi }, 4⟩
  let j67 : Instr := ⟨.vload .dqu .x1 { base := some .rsi, disp := 16#64 }, 5⟩
  let j72 : Instr := ⟨.vstore .dqu { base := some .rax } .x0, 4⟩
  let j76 : Instr := ⟨.vstore .dqu { base := some .rax, disp := 16#64 } .x1, 5⟩
  let j81 : Instr := ⟨.lea .q .rdi { base := some .rsp, disp := 8#64 }, 5⟩
  let j86 : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsp }), 4⟩
  let j90 : Instr := ⟨.call (.rel e1Disp), 5⟩
  let j95 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 104#64), 4⟩
  let j99 : Instr := ⟨.ret, 1⟩

  have hf0 : e.fetch s0 = some j0 := hfetch_e1 s0 0 j0 hLoadE1 (by rw [hrip0]; simp) rfl (by decide)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step j0 s0 := ⟨_, rfl⟩
  have ⟨hlive1, hrip1, hrsp1, hrg1, hxmm1, hdf1, hmem1⟩ := hs1 ▸ step_sub_rsp 104#64 4 s0 hlive0
  have hrsp1_eq : s1.regs.get .rsp = spE1 := by rw [hrsp1, hrsp0]; exact hsp0_sub
  have hloadC1 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s1.mem := by rw [hmem1]; exact hLoadCaller
  have hloadE1_1 : bytesLoaded (e1Bytes e1Disp) e1Base s1.mem := by rw [hmem1]; exact hLoadE1
  have hloadS1 : Crypto.X86_64.ImageLoaded shaBase s1.mem := by rw [hmem1]; exact hLoadSha

  have hf1 : e.fetch s1 = some j4 := hfetch_e1 s1 4 j4 hloadE1_1 (by rw [hrip1, hrip0]) rfl (by decide)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step j4 s1 := ⟨_, rfl⟩
  have ⟨hlive2, hrip2, hrg2_all, hxmm2, hdf2, hmem2⟩ := hs2 ▸ step_mov_mr { base := some .rsp } .rdx 4 s1 hlive1 rfl
  have hmem2' : s2.mem = s0.mem.writeSize .q (addr (spE1.toNat + 0)) (addr outAddr) := by
    rw [hmem2, hmem1]
    simp [Ea.addr, Ea.offset, hrsp1_eq, hrg1 .rdx (by decide), hrdx0, haddrOff 0 (by omega)]
  have ⟨hloadC2, hloadE1_2, hloadS2⟩ := hmem2' ▸ hpres_loads (spE1.toNat + 0) s0.mem (addr outAddr)
    (by omega) (by rw [hspE1_nat]; omega) hLoadCaller hLoadE1 hLoadSha

  have hf2 : e.fetch s2 = some j8 :=
    hfetch_e1 s2 8 j8 hloadE1_2 (by rw [hrip2, hrip1, hrip0, BitVec.add_assoc, ← BitVec.ofNat_add]) rfl (by decide)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = X86.step j8 s2 := ⟨_, rfl⟩
  have ⟨hlive3, hrip3, hrg3_all, hxmm3, hdf3, hmem3⟩ := hs3 ▸ step_store_rsp_imm 8#64 88#64 9 s2 hlive2
  have hrsp2 : s2.regs.get .rsp = spE1 := by rw [hrg2_all, hrsp1_eq]
  have hmem3' : s3.mem = s2.mem.writeSize .q (addr (spE1.toNat + 8)) 88#64 := by
    rw [hmem3, hrsp2, haddrOff 8 (by omega)]
  have ⟨hloadC3, hloadE1_3, hloadS3⟩ := hmem3' ▸ hpres_loads (spE1.toNat + 8) s2.mem 88#64
    (by omega) (by rw [hspE1_nat]; omega) hloadC2 hloadE1_2 hloadS2

  have hf3 : e.fetch s3 = some j17 :=
    hfetch_e1 s3 17 j17 hloadE1_3 (by rw [hrip3, hrip2, hrip1, hrip0]; simp [BitVec.add_assoc, ← BitVec.ofNat_add]) rfl (by decide)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = X86.step j17 s3 := ⟨_, rfl⟩
  have ⟨hlive4, hrip4, hrg4_all, hxmm4, hdf4, hmem4⟩ := hs4 ▸ step_store_rsp_imm 16#64 24#64 9 s3 hlive3
  have hrsp3 : s3.regs.get .rsp = spE1 := by rw [hrg3_all, hrsp2]
  have hmem4' : s4.mem = s3.mem.writeSize .q (addr (spE1.toNat + 16)) 24#64 := by
    rw [hmem4, hrsp3, haddrOff 16 (by omega)]
  have ⟨hloadC4, hloadE1_4, hloadS4⟩ := hmem4' ▸ hpres_loads (spE1.toNat + 16) s3.mem 24#64
    (by omega) (by rw [hspE1_nat]; omega) hloadC3 hloadE1_3 hloadS3

  have hf4 : e.fetch s4 = some j26 :=
    hfetch_e1 s4 26 j26 hloadE1_4 (by rw [hrip4, hrip3, hrip2, hrip1, hrip0]; simp [BitVec.add_assoc, ← BitVec.ofNat_add]) rfl (by decide)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = X86.step j26 s4 := ⟨_, rfl⟩
  have ⟨hlive5, hrip5, hrg5_all, hxmm5, hdf5, hmem5⟩ := hs5 ▸ step_store_rsp_imm 24#64 64#64 9 s4 hlive4
  have hrsp4 : s4.regs.get .rsp = spE1 := by rw [hrg4_all, hrsp3]
  have hmem5' : s5.mem = s4.mem.writeSize .q (addr (spE1.toNat + 24)) 64#64 := by
    rw [hmem5, hrsp4, haddrOff 24 (by omega)]
  have ⟨hloadC5, hloadE1_5, hloadS5⟩ := hmem5' ▸ hpres_loads (spE1.toNat + 24) s4.mem 64#64
    (by omega) (by rw [hspE1_nat]; omega) hloadC4 hloadE1_4 hloadS4

  have hf5 : e.fetch s5 = some j35 :=
    hfetch_e1 s5 35 j35 hloadE1_5 (by rw [hrip5, hrip4, hrip3, hrip2, hrip1, hrip0]; simp [BitVec.add_assoc, ← BitVec.ofNat_add]) rfl (by decide)
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = X86.step j35 s5 := ⟨_, rfl⟩
  have ⟨hlive6, hrip6, hrax6, hrg6, hxmm6, hdf6, hmem6⟩ :=
    hs6 ▸ step_lea_ea .rax { base := some .rsp, disp := 32#64 } 5 s5 hlive5 rfl
  have hrsp5 : s5.regs.get .rsp = spE1 := by rw [hrg5_all, hrsp4]
  have hrax6' : s6.regs.get .rax = addr (spE1.toNat + 32) := by
    rw [hrax6]; simp [Ea.offset, hrsp5, haddrOff 32 (by omega)]
  have hloadC6 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s6.mem := by rw [hmem6]; exact hloadC5
  have hloadE1_6 : bytesLoaded (e1Bytes e1Disp) e1Base s6.mem := by rw [hmem6]; exact hloadE1_5
  have hloadS6 : Crypto.X86_64.ImageLoaded shaBase s6.mem := by rw [hmem6]; exact hloadS5
  have hs6_rd : ∀ p, (Within leftAddr 32 p ∨ Within rightAddr 32 p) → s6.mem.read p = s0.mem.read p := by
    intro p hp
    rw [hmem6, hmem5', hpres_in 24 _ _ (by omega) p hp,
        hmem4', hpres_in 16 _ _ (by omega) p hp,
        hmem3', hpres_in 8 _ _ (by omega) p hp,
        hmem2', hpres_in 0 _ _ (by omega) p hp]

  have hrip6' : s6.rip = e1Base + 40#64 := by
    rw [hrip6, hrip5, hrip4, hrip3, hrip2, hrip1, hrip0]; simp [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hf6 : e.fetch s6 = some j40 := hfetch_e1 s6 40 j40 hloadE1_6 hrip6' rfl (by decide)
  obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step j40 s6 := ⟨_, rfl⟩
  have hrdi6 : s6.regs.get .rdi = addr leftAddr := by
    rw [hrg6 .rdi (by decide), hrg5_all, hrg4_all, hrg3_all, hrg2_all, hrg1 .rdi (by decide), hrdi0]
  have hrsi6 : s6.regs.get .rsi = addr rightAddr := by
    rw [hrg6 .rsi (by decide), hrg5_all, hrg4_all, hrg3_all, hrg2_all, hrg1 .rsi (by decide), hrsi0]
  have hrsp6 : s6.regs.get .rsp = spE1 := by rw [hrg6 .rsp (by decide), hrsp5]
  obtain ⟨lq0, hlq0⟩ : ∃ v, v = s6.mem.readSize .q (addr leftAddr) := ⟨_, rfl⟩
  obtain ⟨lq1, hlq1⟩ : ∃ v, v = s6.mem.readSize .q (addr (leftAddr + 8)) := ⟨_, rfl⟩
  obtain ⟨lv0, hlv0⟩ : ∃ v : BitVec 128, v = (lq1.setWidth 128 <<< 64) ||| lq0.setWidth 128 := ⟨_, rfl⟩
  have hs7 : s7 = { s6 with xmm := s6.xmm.set .x0 lv0, rip := e1Base + 44#64 } := by
    rw [hs7_raw]; dsimp only [j40]
    rw [step_vload_dqu .x0 { base := some .rdi } hlive6 rfl]
    have hEa : Ea.addr { base := some .rdi } s6 (s6.rip + 4#64) = addr leftAddr := by
      simp [Ea.addr, Ea.offset, hrdi6]
    have hadd8 : addr leftAddr + 8 = addr (leftAddr + 8) :=
      addr_add_nat leftAddr 8 (by unfold Fits at hLeftFit; omega)
    have h128 : s6.readMem128 (addr leftAddr) = lv0 := by
      unfold Cpu.readMem128 Cpu.readMem; rw [hadd8, ← hlq0, ← hlq1, hlv0]
    have hRip : s6.rip + 4#64 = e1Base + 44#64 := by rw [hrip6', BitVec.add_assoc]; rfl
    rw [hEa, h128, hRip]
  have hlive7 : s7.ms = none := by rw [hs7]; exact hlive6
  have hloadC7 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s7.mem := by rw [hs7]; exact hloadC6
  have hloadE1_7 : bytesLoaded (e1Bytes e1Disp) e1Base s7.mem := by rw [hs7]; exact hloadE1_6
  have hloadS7 : Crypto.X86_64.ImageLoaded shaBase s7.mem := by rw [hs7]; exact hloadS6

  have hf7 : e.fetch s7 = some j44 := hfetch_e1 s7 44 j44 hloadE1_7 (by rw [hs7]) rfl (by decide)
  obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step j44 s7 := ⟨_, rfl⟩
  obtain ⟨lq2, hlq2⟩ : ∃ v, v = s6.mem.readSize .q (addr (leftAddr + 16)) := ⟨_, rfl⟩
  obtain ⟨lq3, hlq3⟩ : ∃ v, v = s6.mem.readSize .q (addr (leftAddr + 24)) := ⟨_, rfl⟩
  obtain ⟨lv1, hlv1⟩ : ∃ v : BitVec 128, v = (lq3.setWidth 128 <<< 64) ||| lq2.setWidth 128 := ⟨_, rfl⟩
  have hs8 : s8 = { s7 with xmm := s7.xmm.set .x1 lv1, rip := e1Base + 49#64 } := by
    rw [hs8_raw]; dsimp only [j44]
    rw [step_vload_dqu .x1 { base := some .rdi, disp := 16#64 } hlive7 rfl]
    have hrdi7 : s7.regs.get .rdi = addr leftAddr := by rw [hs7]; exact hrdi6
    have hadd16 : addr leftAddr + 16#64 = addr (leftAddr + 16) :=
      addr_add_nat leftAddr 16 (by unfold Fits at hLeftFit; omega)
    have hEa : Ea.addr { base := some .rdi, disp := 16#64 } s7 (s7.rip + 5#64) = addr (leftAddr + 16) := by
      simp [Ea.addr, Ea.offset, hrdi7, hadd16]
    have hadd24 : addr (leftAddr + 16) + 8 = addr (leftAddr + 24) :=
      addr_add_nat (leftAddr + 16) 8 (by unfold Fits at hLeftFit; omega)
    have h128 : s7.readMem128 (addr (leftAddr + 16)) = lv1 := by
      have hm7 : s7.mem = s6.mem := by rw [hs7]
      unfold Cpu.readMem128 Cpu.readMem; rw [hm7, hadd24, ← hlq2, ← hlq3, hlv1]
    have hRip : s7.rip + 5#64 = e1Base + 49#64 := by rw [hs7, BitVec.add_assoc]; rfl
    rw [hEa, h128, hRip]
  have hlive8 : s8.ms = none := by rw [hs8]; exact hlive7
  have hloadC8 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s8.mem := by rw [hs8]; exact hloadC7
  have hloadE1_8 : bytesLoaded (e1Bytes e1Disp) e1Base s8.mem := by rw [hs8]; exact hloadE1_7
  have hloadS8 : Crypto.X86_64.ImageLoaded shaBase s8.mem := by rw [hs8]; exact hloadS7

  have hf8 : e.fetch s8 = some j49 := hfetch_e1 s8 49 j49 hloadE1_8 (by rw [hs8]) rfl (by decide)
  obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step j49 s8 := ⟨_, rfl⟩
  obtain ⟨memL1, hmemL1⟩ : ∃ m', m' = (s6.mem.writeSize .q (addr (spE1.toNat + 32)) lq0).writeSize .q (addr (spE1.toNat + 40)) lq1 := ⟨_, rfl⟩
  have hs9 : s9 = { s8 with mem := memL1, rip := e1Base + 53#64 } := by
    rw [hs9_raw]; dsimp only [j49]
    rw [step_vstore_dqu { base := some .rax } .x0 hlive8 rfl]
    have hrax8 : s8.regs.get .rax = addr (spE1.toNat + 32) := by rw [hs8, hs7]; exact hrax6'
    have hEa : Ea.addr { base := some .rax } s8 (s8.rip + 4#64) = addr (spE1.toNat + 32) := by
      simp [Ea.addr, Ea.offset, hrax8]
    have hadd40 : addr (spE1.toNat + 32) + 8 = addr (spE1.toNat + 40) :=
      addr_add_nat (spE1.toNat + 32) 8 (by rw [hspE1_nat]; omega)
    have hxmm8_0 : s8.getXmm .x0 = lv0 := by
      change s8.xmm.get .x0 = lv0; rw [hs8]; dsimp only
      rw [Xmms.get_set_ne _ .x1 .x0 lv1 (by decide), hs7]; dsimp only
      exact Xmms.get_set_same s6.xmm .x0 lv0
    have hm8 : s8.mem = s6.mem := by rw [hs8, hs7]
    have hRip : s8.rip + 4#64 = e1Base + 53#64 := by rw [hs8, BitVec.add_assoc]; rfl
    rw [hEa, hxmm8_0, hRip]; unfold Cpu.writeMem128 Cpu.writeMem
    rw [hm8, hadd40, hlv0, xmm_lo64, xmm_hi64, ← hmemL1]
  have hlive9 : s9.ms = none := by rw [hs9]; exact hlive8
  have ⟨hloadC9, hloadE1_9, hloadS9⟩ :
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s9.mem ∧
      bytesLoaded (e1Bytes e1Disp) e1Base s9.mem ∧ Crypto.X86_64.ImageLoaded shaBase s9.mem := by
    rw [hs9, hmemL1]
    have ⟨hc, he, hs⟩ := hpres_loads (spE1.toNat + 32) s6.mem lq0 (by omega) (by rw [hspE1_nat]; omega) hloadC6 hloadE1_6 hloadS6
    exact hpres_loads (spE1.toNat + 40) _ lq1 (by omega) (by rw [hspE1_nat]; omega) hc he hs

  have hf9 : e.fetch s9 = some j53 := hfetch_e1 s9 53 j53 hloadE1_9 (by rw [hs9]) rfl (by decide)
  obtain ⟨s10, hs10_raw⟩ : ∃ s10, s10 = X86.step j53 s9 := ⟨_, rfl⟩
  obtain ⟨memL2, hmemL2⟩ : ∃ m', m' = (memL1.writeSize .q (addr (spE1.toNat + 48)) lq2).writeSize .q (addr (spE1.toNat + 56)) lq3 := ⟨_, rfl⟩
  have hs10 : s10 = { s9 with mem := memL2, rip := e1Base + 58#64 } := by
    rw [hs10_raw]; dsimp only [j53]
    rw [step_vstore_dqu { base := some .rax, disp := 16#64 } .x1 hlive9 rfl]
    have hrax9 : s9.regs.get .rax = addr (spE1.toNat + 32) := by rw [hs9, hs8, hs7]; exact hrax6'
    have hadd48 : addr (spE1.toNat + 32) + 16#64 = addr (spE1.toNat + 48) :=
      addr_add_nat (spE1.toNat + 32) 16 (by rw [hspE1_nat]; omega)
    have hEa : Ea.addr { base := some .rax, disp := 16#64 } s9 (s9.rip + 5#64) = addr (spE1.toNat + 48) := by
      simp [Ea.addr, Ea.offset, hrax9, hadd48]
    have hadd56 : addr (spE1.toNat + 48) + 8 = addr (spE1.toNat + 56) :=
      addr_add_nat (spE1.toNat + 48) 8 (by rw [hspE1_nat]; omega)
    have hxmm9_1 : s9.getXmm .x1 = lv1 := by
      change s9.xmm.get .x1 = lv1; rw [hs9, hs8]; dsimp only
      exact Xmms.get_set_same _ .x1 lv1
    have hm9 : s9.mem = memL1 := by rw [hs9]
    have hRip : s9.rip + 5#64 = e1Base + 58#64 := by rw [hs9, BitVec.add_assoc]; rfl
    rw [hEa, hxmm9_1, hRip]; unfold Cpu.writeMem128 Cpu.writeMem
    rw [hm9, hadd56, hlv1, xmm_lo64, xmm_hi64, ← hmemL2]
  have hlive10 : s10.ms = none := by rw [hs10]; exact hlive9
  have ⟨hloadC10, hloadE1_10, hloadS10⟩ :
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s10.mem ∧
      bytesLoaded (e1Bytes e1Disp) e1Base s10.mem ∧ Crypto.X86_64.ImageLoaded shaBase s10.mem := by
    rw [hs10, hmemL2]
    have ⟨hc, he, hs⟩ := hpres_loads (spE1.toNat + 48) memL1 lq2 (by omega) (by rw [hspE1_nat]; omega)
      (by rw [← show s9.mem = memL1 from by rw [hs9]]; exact hloadC9)
      (by rw [← show s9.mem = memL1 from by rw [hs9]]; exact hloadE1_9)
      (by rw [← show s9.mem = memL1 from by rw [hs9]]; exact hloadS9)
    exact hpres_loads (spE1.toNat + 56) _ lq3 (by omega) (by rw [hspE1_nat]; omega) hc he hs

  have hf10 : e.fetch s10 = some j58 := hfetch_e1 s10 58 j58 hloadE1_10 (by rw [hs10]) rfl (by decide)
  obtain ⟨s11, hs11⟩ : ∃ s11, s11 = X86.step j58 s10 := ⟨_, rfl⟩
  have ⟨hlive11, hrip11, hrax11, hrg11, hxmm11, hdf11, hmem11⟩ :=
    hs11 ▸ step_lea_ea .rax { base := some .rsp, disp := 64#64 } 5 s10 hlive10 rfl
  have hrsp10 : s10.regs.get .rsp = spE1 := by rw [hs10, hs9, hs8, hs7]; exact hrsp6
  have hrax11' : s11.regs.get .rax = addr (spE1.toNat + 64) := by
    rw [hrax11]; simp [Ea.offset, hrsp10, haddrOff 64 (by omega)]
  have hrip11' : s11.rip = e1Base + 63#64 := by rw [hrip11, hs10, BitVec.add_assoc]; rfl
  have hloadC11 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s11.mem := by rw [hmem11]; exact hloadC10
  have hloadE1_11 : bytesLoaded (e1Bytes e1Disp) e1Base s11.mem := by rw [hmem11]; exact hloadE1_10
  have hloadS11 : Crypto.X86_64.ImageLoaded shaBase s11.mem := by rw [hmem11]; exact hloadS10
  have hs11_rd : ∀ p, (Within leftAddr 32 p ∨ Within rightAddr 32 p) → s11.mem.read p = s0.mem.read p := by
    intro p hp
    rw [hmem11, show s10.mem = memL2 from by rw [hs10], hmemL2, hmemL1,
        hpres_in 56 _ _ (by omega) p hp, hpres_in 48 _ _ (by omega) p hp,
        hpres_in 40 _ _ (by omega) p hp, hpres_in 32 _ _ (by omega) p hp]
    exact hs6_rd p hp

  have hf11 : e.fetch s11 = some j63 := hfetch_e1 s11 63 j63 hloadE1_11 hrip11' rfl (by decide)
  obtain ⟨s12, hs12_raw⟩ : ∃ s12, s12 = X86.step j63 s11 := ⟨_, rfl⟩
  have hrsi11 : s11.regs.get .rsi = addr rightAddr := by
    rw [hrg11 .rsi (by decide), hs10, hs9, hs8, hs7]; exact hrsi6
  have hrsp11 : s11.regs.get .rsp = spE1 := by rw [hrg11 .rsp (by decide), hrsp10]
  obtain ⟨rq0, hrq0⟩ : ∃ v, v = s11.mem.readSize .q (addr rightAddr) := ⟨_, rfl⟩
  obtain ⟨rq1, hrq1⟩ : ∃ v, v = s11.mem.readSize .q (addr (rightAddr + 8)) := ⟨_, rfl⟩
  obtain ⟨rv0, hrv0⟩ : ∃ v : BitVec 128, v = (rq1.setWidth 128 <<< 64) ||| rq0.setWidth 128 := ⟨_, rfl⟩
  have hs12 : s12 = { s11 with xmm := s11.xmm.set .x0 rv0, rip := e1Base + 67#64 } := by
    rw [hs12_raw]; dsimp only [j63]
    rw [step_vload_dqu .x0 { base := some .rsi } hlive11 rfl]
    have hEa : Ea.addr { base := some .rsi } s11 (s11.rip + 4#64) = addr rightAddr := by
      simp [Ea.addr, Ea.offset, hrsi11]
    have hadd8 : addr rightAddr + 8 = addr (rightAddr + 8) :=
      addr_add_nat rightAddr 8 (by unfold Fits at hRightFit; omega)
    have h128 : s11.readMem128 (addr rightAddr) = rv0 := by
      unfold Cpu.readMem128 Cpu.readMem; rw [hadd8, ← hrq0, ← hrq1, hrv0]
    have hRip : s11.rip + 4#64 = e1Base + 67#64 := by rw [hrip11', BitVec.add_assoc]; rfl
    rw [hEa, h128, hRip]
  have hlive12 : s12.ms = none := by rw [hs12]; exact hlive11
  have hloadC12 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s12.mem := by rw [hs12]; exact hloadC11
  have hloadE1_12 : bytesLoaded (e1Bytes e1Disp) e1Base s12.mem := by rw [hs12]; exact hloadE1_11
  have hloadS12 : Crypto.X86_64.ImageLoaded shaBase s12.mem := by rw [hs12]; exact hloadS11

  have hf12 : e.fetch s12 = some j67 := hfetch_e1 s12 67 j67 hloadE1_12 (by rw [hs12]) rfl (by decide)
  obtain ⟨s13, hs13_raw⟩ : ∃ s13, s13 = X86.step j67 s12 := ⟨_, rfl⟩
  obtain ⟨rq2, hrq2⟩ : ∃ v, v = s11.mem.readSize .q (addr (rightAddr + 16)) := ⟨_, rfl⟩
  obtain ⟨rq3, hrq3⟩ : ∃ v, v = s11.mem.readSize .q (addr (rightAddr + 24)) := ⟨_, rfl⟩
  obtain ⟨rv1, hrv1⟩ : ∃ v : BitVec 128, v = (rq3.setWidth 128 <<< 64) ||| rq2.setWidth 128 := ⟨_, rfl⟩
  have hs13 : s13 = { s12 with xmm := s12.xmm.set .x1 rv1, rip := e1Base + 72#64 } := by
    rw [hs13_raw]; dsimp only [j67]
    rw [step_vload_dqu .x1 { base := some .rsi, disp := 16#64 } hlive12 rfl]
    have hrsi12 : s12.regs.get .rsi = addr rightAddr := by rw [hs12]; exact hrsi11
    have hadd16 : addr rightAddr + 16#64 = addr (rightAddr + 16) :=
      addr_add_nat rightAddr 16 (by unfold Fits at hRightFit; omega)
    have hEa : Ea.addr { base := some .rsi, disp := 16#64 } s12 (s12.rip + 5#64) = addr (rightAddr + 16) := by
      simp [Ea.addr, Ea.offset, hrsi12, hadd16]
    have hadd24 : addr (rightAddr + 16) + 8 = addr (rightAddr + 24) :=
      addr_add_nat (rightAddr + 16) 8 (by unfold Fits at hRightFit; omega)
    have h128 : s12.readMem128 (addr (rightAddr + 16)) = rv1 := by
      have hm12 : s12.mem = s11.mem := by rw [hs12]
      unfold Cpu.readMem128 Cpu.readMem; rw [hm12, hadd24, ← hrq2, ← hrq3, hrv1]
    have hRip : s12.rip + 5#64 = e1Base + 72#64 := by rw [hs12, BitVec.add_assoc]; rfl
    rw [hEa, h128, hRip]
  have hlive13 : s13.ms = none := by rw [hs13]; exact hlive12
  have hloadC13 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s13.mem := by rw [hs13]; exact hloadC12
  have hloadE1_13 : bytesLoaded (e1Bytes e1Disp) e1Base s13.mem := by rw [hs13]; exact hloadE1_12
  have hloadS13 : Crypto.X86_64.ImageLoaded shaBase s13.mem := by rw [hs13]; exact hloadS12

  have hf13 : e.fetch s13 = some j72 := hfetch_e1 s13 72 j72 hloadE1_13 (by rw [hs13]) rfl (by decide)
  obtain ⟨s14, hs14_raw⟩ : ∃ s14, s14 = X86.step j72 s13 := ⟨_, rfl⟩
  obtain ⟨memR1, hmemR1⟩ : ∃ m', m' = (s11.mem.writeSize .q (addr (spE1.toNat + 64)) rq0).writeSize .q (addr (spE1.toNat + 72)) rq1 := ⟨_, rfl⟩
  have hs14 : s14 = { s13 with mem := memR1, rip := e1Base + 76#64 } := by
    rw [hs14_raw]; dsimp only [j72]
    rw [step_vstore_dqu { base := some .rax } .x0 hlive13 rfl]
    have hrax13 : s13.regs.get .rax = addr (spE1.toNat + 64) := by rw [hs13, hs12]; exact hrax11'
    have hEa : Ea.addr { base := some .rax } s13 (s13.rip + 4#64) = addr (spE1.toNat + 64) := by
      simp [Ea.addr, Ea.offset, hrax13]
    have hadd72 : addr (spE1.toNat + 64) + 8 = addr (spE1.toNat + 72) :=
      addr_add_nat (spE1.toNat + 64) 8 (by rw [hspE1_nat]; omega)
    have hxmm13_0 : s13.getXmm .x0 = rv0 := by
      change s13.xmm.get .x0 = rv0; rw [hs13]; dsimp only
      rw [Xmms.get_set_ne _ .x1 .x0 rv1 (by decide), hs12]; dsimp only
      exact Xmms.get_set_same s11.xmm .x0 rv0
    have hm13 : s13.mem = s11.mem := by rw [hs13, hs12]
    have hRip : s13.rip + 4#64 = e1Base + 76#64 := by rw [hs13, BitVec.add_assoc]; rfl
    rw [hEa, hxmm13_0, hRip]; unfold Cpu.writeMem128 Cpu.writeMem
    rw [hm13, hadd72, hrv0, xmm_lo64, xmm_hi64, ← hmemR1]
  have hlive14 : s14.ms = none := by rw [hs14]; exact hlive13
  have ⟨hloadC14, hloadE1_14, hloadS14⟩ :
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s14.mem ∧
      bytesLoaded (e1Bytes e1Disp) e1Base s14.mem ∧ Crypto.X86_64.ImageLoaded shaBase s14.mem := by
    rw [hs14, hmemR1]
    have ⟨hc, he, hs⟩ := hpres_loads (spE1.toNat + 64) s11.mem rq0 (by omega) (by rw [hspE1_nat]; omega) hloadC11 hloadE1_11 hloadS11
    exact hpres_loads (spE1.toNat + 72) _ rq1 (by omega) (by rw [hspE1_nat]; omega) hc he hs

  have hf14 : e.fetch s14 = some j76 := hfetch_e1 s14 76 j76 hloadE1_14 (by rw [hs14]) rfl (by decide)
  obtain ⟨s15, hs15_raw⟩ : ∃ s15, s15 = X86.step j76 s14 := ⟨_, rfl⟩
  obtain ⟨memR2, hmemR2⟩ : ∃ m', m' = (memR1.writeSize .q (addr (spE1.toNat + 80)) rq2).writeSize .q (addr (spE1.toNat + 88)) rq3 := ⟨_, rfl⟩
  have hs15 : s15 = { s14 with mem := memR2, rip := e1Base + 81#64 } := by
    rw [hs15_raw]; dsimp only [j76]
    rw [step_vstore_dqu { base := some .rax, disp := 16#64 } .x1 hlive14 rfl]
    have hrax14 : s14.regs.get .rax = addr (spE1.toNat + 64) := by rw [hs14, hs13, hs12]; exact hrax11'
    have hadd80 : addr (spE1.toNat + 64) + 16#64 = addr (spE1.toNat + 80) :=
      addr_add_nat (spE1.toNat + 64) 16 (by rw [hspE1_nat]; omega)
    have hEa : Ea.addr { base := some .rax, disp := 16#64 } s14 (s14.rip + 5#64) = addr (spE1.toNat + 80) := by
      simp [Ea.addr, Ea.offset, hrax14, hadd80]
    have hadd88 : addr (spE1.toNat + 80) + 8 = addr (spE1.toNat + 88) :=
      addr_add_nat (spE1.toNat + 80) 8 (by rw [hspE1_nat]; omega)
    have hxmm14_1 : s14.getXmm .x1 = rv1 := by
      change s14.xmm.get .x1 = rv1; rw [hs14, hs13]; dsimp only
      exact Xmms.get_set_same _ .x1 rv1
    have hm14 : s14.mem = memR1 := by rw [hs14]
    have hRip : s14.rip + 5#64 = e1Base + 81#64 := by rw [hs14, BitVec.add_assoc]; rfl
    rw [hEa, hxmm14_1, hRip]; unfold Cpu.writeMem128 Cpu.writeMem
    rw [hm14, hadd88, hrv1, xmm_lo64, xmm_hi64, ← hmemR2]
  have hlive15 : s15.ms = none := by rw [hs15]; exact hlive14
  have ⟨hloadC15, hloadE1_15, hloadS15⟩ :
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s15.mem ∧
      bytesLoaded (e1Bytes e1Disp) e1Base s15.mem ∧ Crypto.X86_64.ImageLoaded shaBase s15.mem := by
    rw [hs15, hmemR2]
    have ⟨hc, he, hs⟩ := hpres_loads (spE1.toNat + 80) memR1 rq2 (by omega) (by rw [hspE1_nat]; omega)
      (by rw [← show s14.mem = memR1 from by rw [hs14]]; exact hloadC14)
      (by rw [← show s14.mem = memR1 from by rw [hs14]]; exact hloadE1_14)
      (by rw [← show s14.mem = memR1 from by rw [hs14]]; exact hloadS14)
    exact hpres_loads (spE1.toNat + 88) _ rq3 (by omega) (by rw [hspE1_nat]; omega) hc he hs

  have hf15 : e.fetch s15 = some j81 := hfetch_e1 s15 81 j81 hloadE1_15 (by rw [hs15]) rfl (by decide)
  obtain ⟨s16, hs16⟩ : ∃ s16, s16 = X86.step j81 s15 := ⟨_, rfl⟩
  have ⟨hlive16, hrip16, hrdi16, hrg16, hxmm16, hdf16, hmem16⟩ :=
    hs16 ▸ step_lea_ea .rdi { base := some .rsp, disp := 8#64 } 5 s15 hlive15 rfl
  have hrsp15 : s15.regs.get .rsp = spE1 := by rw [hs15, hs14, hs13, hs12]; exact hrsp11
  have hrdi16' : s16.regs.get .rdi = addr (spE1.toNat + 8) := by
    rw [hrdi16]; simp [Ea.offset, hrsp15, haddrOff 8 (by omega)]
  have hrip16' : s16.rip = e1Base + 86#64 := by rw [hrip16, hs15, BitVec.add_assoc]; rfl
  have hloadC16 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s16.mem := by rw [hmem16]; exact hloadC15
  have hloadE1_16 : bytesLoaded (e1Bytes e1Disp) e1Base s16.mem := by rw [hmem16]; exact hloadE1_15
  have hloadS16 : Crypto.X86_64.ImageLoaded shaBase s16.mem := by rw [hmem16]; exact hloadS15

  have hf16 : e.fetch s16 = some j86 := hfetch_e1 s16 86 j86 hloadE1_16 hrip16' rfl (by decide)
  obtain ⟨s17, hs17⟩ : ∃ s17, s17 = X86.step j86 s16 := ⟨_, rfl⟩
  have ⟨hlive17, hrip17, hrsi17, hrg17, hxmm17, hdf17, hmem17⟩ :=
    hs17 ▸ step_mov_rm .rsi { base := some .rsp } 4 s16 hlive16 rfl
  have hrsp16 : s16.regs.get .rsp = spE1 := by rw [hrg16 .rsp (by decide), hrsp15]
  have hrip17' : s17.rip = e1Base + 90#64 := by rw [hrip17, hrip16', BitVec.add_assoc]; rfl
  have hloadE1_17 : bytesLoaded (e1Bytes e1Disp) e1Base s17.mem := by rw [hmem17]; exact hloadE1_16
  have hrsi17' : s17.regs.get .rsi = addr outAddr := by
    have hs16_out : s16.mem.readSize .q spE1 = addr outAddr := by
      have hm16 : s16.mem = memR2 := by rw [hmem16, hs15]
      rw [hm16]
      have hcongr_out : memR2.readSize .q spE1 = s2.mem.readSize .q spE1 := by
        unfold Mem.readSize Size.bytes
        apply Mem.readN_congr _ _ _ 8
        intro k hk
        have hknat : (spE1 + BitVec.ofNat 64 k).toNat = spE1.toNat + k := by
          have h1 : spE1 + BitVec.ofNat 64 k = addr (spE1.toNat + k) := haddrOff k (by omega)
          rw [h1, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hspE1_nat]; omega)]
        have hnot : ∀ off, 8 ≤ off → off ≤ 88 → ¬Within (spE1.toNat + off) 8 (spE1 + BitVec.ofNat 64 k) := by
          intro off h1 h2 ⟨ha, hb⟩; rw [hknat] at ha hb; omega
        rw [hmemR2, hmemR1]
        rw [writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ (hnot 88 (by omega) (by omega)),
            writeMem_q_unchanged _ _ _ (hfitOff 80 (by omega)) _ (hnot 80 (by omega) (by omega)),
            writeMem_q_unchanged _ _ _ (hfitOff 72 (by omega)) _ (hnot 72 (by omega) (by omega)),
            writeMem_q_unchanged _ _ _ (hfitOff 64 (by omega)) _ (hnot 64 (by omega) (by omega)),
            hmem11, show s10.mem = memL2 from by rw [hs10], hmemL2, hmemL1,
            writeMem_q_unchanged _ _ _ (hfitOff 56 (by omega)) _ (hnot 56 (by omega) (by omega)),
            writeMem_q_unchanged _ _ _ (hfitOff 48 (by omega)) _ (hnot 48 (by omega) (by omega)),
            writeMem_q_unchanged _ _ _ (hfitOff 40 (by omega)) _ (hnot 40 (by omega) (by omega)),
            writeMem_q_unchanged _ _ _ (hfitOff 32 (by omega)) _ (hnot 32 (by omega) (by omega)),
            hmem6, hmem5', writeMem_q_unchanged _ _ _ (hfitOff 24 (by omega)) _ (hnot 24 (by omega) (by omega)),
            hmem4', writeMem_q_unchanged _ _ _ (hfitOff 16 (by omega)) _ (hnot 16 (by omega) (by omega)),
            hmem3', writeMem_q_unchanged _ _ _ (hfitOff 8 (by omega)) _ (hnot 8 (by omega) (by omega))]
      have hsp_addr : addr (spE1.toNat + 0) = spE1 := by
        rw [Nat.add_zero]; apply BitVec.eq_of_toNat_eq; simp [addr]
      rw [hcongr_out, hmem2', hsp_addr]
      exact readSize_q_writeSize_q _ _ _ (by unfold Fits; rw [hspE1_nat]; omega)
    rw [hrsi17]; simp [Ea.addr, Ea.offset, hrsp16, hs16_out]

  have hcallTarget : s17.rip + 5#64 + e1Disp = shaBase := by
    rw [hrip17']; dsimp [e1Disp]; bv_omega
  have hcallCanon : canonical (s17.rip + 5#64 + e1Disp) = true := by
    rw [hcallTarget]; apply hShaCan shaBase
    refine ⟨le_refl _, ?_⟩
    change shaBase.toNat < shaBase.toNat + Crypto.X86_64.image.size
    rw [shaImage_size]; omega
  have hf17 : e.fetch s17 = some j90 := hfetch_e1 s17 90 j90 hloadE1_17 hrip17' rfl (by change 90 + 5 ≤ 100; omega)
  obtain ⟨sSha, hsSha_raw⟩ : ∃ sSha, sSha = X86.step j90 s17 := ⟨_, rfl⟩
  have ⟨hliveSha, hripSha, hrspSha, hrgSha, hxmmSha, hflSha, hmemSha⟩ :=
    hsSha_raw ▸ step_call_rel e1Disp 5 s17 hlive17 hcallCanon
  have hripSha' : sSha.rip = shaBase := by rw [hripSha, hcallTarget]
  have hrsp17 : s17.regs.get .rsp = spE1 := by rw [hrg17 .rsp (by decide), hrsp16]
  have hrspSha' : sSha.regs.get .rsp = addr (rspFrame.toNat - 120) := by
    rw [hrspSha, hrsp17]; dsimp [spE1]
    apply BitVec.eq_of_toNat_eq
    rw [addr_sub_eq _ 8 (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      addr, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hrspSha_nat : (sSha.regs.get .rsp).toNat = rspFrame.toNat - 120 := by
    rw [hrspSha', addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmemSha' : sSha.mem = s16.mem.writeSize .q (addr (rspFrame.toNat - 120)) (e1Base + 95#64) := by
    rw [hmemSha, hmem17, hrsp17, hrip17', BitVec.add_assoc]
    have hsub : spE1 - 8#64 = addr (rspFrame.toNat - 120) := by
      have := hrspSha'; rw [hrspSha, hrsp17] at this; exact this
    rw [hsub]; rfl
  have hretSlotSha : sSha.mem.readSize .q (sSha.regs.get .rsp) = e1Base + 95#64 := by
    rw [hmemSha', hrspSha']
    exact readSize_q_writeSize_q _ _ _ (by unfold Fits; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  let bufAddr := spE1.toNat + 8
  have hShaRdi : sSha.regs.get .rdi = addr bufAddr := by
    rw [hrgSha .rdi (by decide), hrg17 .rdi (by decide), hrdi16']
  have hShaRsi : sSha.regs.get .rsi = addr outAddr := by
    rw [hrgSha .rsi (by decide), hrsi17']
  have hpres_sha_ret : ∀ (mem : Mem), bytesLoaded (linkedBytes disp0 disp1 disp2) e.base mem →
      bytesLoaded (e1Bytes e1Disp) e1Base mem → Crypto.X86_64.ImageLoaded shaBase mem →
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base (mem.writeSize .q (addr (rspFrame.toNat - 120)) (e1Base + 95#64)) ∧
      bytesLoaded (e1Bytes e1Disp) e1Base (mem.writeSize .q (addr (rspFrame.toNat - 120)) (e1Base + 95#64)) ∧
      Crypto.X86_64.ImageLoaded shaBase (mem.writeSize .q (addr (rspFrame.toNat - 120)) (e1Base + 95#64)) := by
    intro mem hlc hle hls
    have hfit : Fits (rspFrame.toNat - 120) 8 := by unfold Fits; omega
    have hnc : ∀ p, Within (rspFrame.toNat - 120) 8 p → ¬Contract.code e p := fun p hw =>
      hStackNotCode p ⟨by unfold Within at hw; omega, by unfold Within at hw; omega⟩
    refine ⟨?_, ?_, ?_⟩
    · apply bytesLoaded_preserved _ _ _ _ hlc; intro p hp
      apply writeMem_q_unchanged _ _ _ hfit; intro hw; apply hnc p hw
      unfold Contract.code; rw [linkedBytes_size] at hp; omega
    · apply bytesLoaded_preserved _ _ _ _ hle; intro p hp
      apply writeMem_q_unchanged _ _ _ hfit; intro hw; apply hnc p hw
      have hp_lt := p.isLt
      have h1 : e1Base.toNat ≤ p.toNat := by
        have := e1Base.isLt
        by_cases hge : e1Base.toNat ≤ p.toNat
        · exact hge
        · exfalso; rw [BitVec.toNat_sub] at hp; rw [e1Bytes_size] at hp
          have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + p.toNat - e1Base.toNat := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)] at hp; omega
      have hlt_p := p.isLt
      have hsub : (p - e1Base).toNat = p.toNat - e1Base.toNat := by
        rw [BitVec.toNat_sub]
        have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e1Base.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [e1Bytes_size] at hp; exact (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
    · apply imageLoaded_preserved _ _ _ hShaFit hls; intro p hp
      apply writeMem_q_unchanged _ _ _ hfit; intro hw; apply hnc p hw
      have h1 : shaBase.toNat ≤ p.toNat := hp.1
      have h2 : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := hp.2
      have hShaText' := hShaText
      rw [shaImage_size] at h2 hShaText'
      exact (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
  have ⟨hloadCSha_pre, hloadE1Sha_pre, hloadSha_pre⟩ := hmemSha' ▸ hpres_sha_ret s16.mem hloadC16 hloadE1_16 hloadS16

  have hSha_pres_buf : ∀ p, ¬Within (rspFrame.toNat - 120) 8 p → sSha.mem.read p = s16.mem.read p := by
    intro p hnw; rw [hmemSha']
    exact writeMem_q_unchanged _ _ _ (by unfold Fits; omega) p hnw
  have hbuf_hdr :
      listOffset sSha.mem.read bufAddr = 24 ∧
      listCount sSha.mem.read bufAddr = 64 ∧
      u64At sSha.mem.read bufAddr = 88 := by
    have hcongr : ∀ off, off ≤ 16 →
        u64At sSha.mem.read (spE1.toNat + 8 + off) = u64At s5.mem.read (spE1.toNat + 8 + off) := by
      intro off hoff; unfold u64At
      suffices h : ∀ w ≤ 8, ∀ off0, off0 + w ≤ 8 →
          readLE sSha.mem.read (spE1.toNat + 8 + off + off0) w =
          readLE s5.mem.read (spE1.toNat + 8 + off + off0) w from
        by simpa only [Nat.add_zero] using h 8 (Nat.le_refl 8) 0 (by omega)
      intro w hw off0 hoff0
      induction w generalizing off0 with
      | zero => rfl
      | succ w ih =>
        unfold readLE
        have hbyte : byteAt sSha.mem.read (spE1.toNat + 8 + off + off0) =
            byteAt s5.mem.read (spE1.toNat + 8 + off + off0) := by
          apply congrArg (fun x => (⟨x⟩ : UInt8))
          have hlt : spE1.toNat + 8 + off + off0 < 2 ^ 64 := by rw [hspE1_nat]; omega
          have hnot_ret : ¬Within (rspFrame.toNat - 120) 8 (addr (spE1.toNat + 8 + off + off0)) := by
            intro ⟨ha, hb⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha hb
            rw [hspE1_nat] at ha hb; omega
          have hnot : ∀ lo, spE1.toNat + 32 ≤ lo → ¬Within lo 8 (addr (spE1.toNat + 8 + off + off0)) := by
            intro lo hlo ⟨ha, hb⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha hb; omega
          rw [hSha_pres_buf _ hnot_ret, hmem16, show s15.mem = memR2 from by rw [hs15],
              hmemR2, hmemR1,
              writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ (hnot _ (by omega)),
              writeMem_q_unchanged _ _ _ (hfitOff 80 (by omega)) _ (hnot _ (by omega)),
              writeMem_q_unchanged _ _ _ (hfitOff 72 (by omega)) _ (hnot _ (by omega)),
              writeMem_q_unchanged _ _ _ (hfitOff 64 (by omega)) _ (hnot _ (by omega)),
              hmem11, show s10.mem = memL2 from by rw [hs10], hmemL2, hmemL1,
              writeMem_q_unchanged _ _ _ (hfitOff 56 (by omega)) _ (hnot _ (by omega)),
              writeMem_q_unchanged _ _ _ (hfitOff 48 (by omega)) _ (hnot _ (by omega)),
              writeMem_q_unchanged _ _ _ (hfitOff 40 (by omega)) _ (hnot _ (by omega)),
              writeMem_q_unchanged _ _ _ (hfitOff 32 (by omega)) _ (hnot _ (by omega)),
              hmem6]
        have ih' := ih (by omega) (off0 + 1) (by omega)
        simp only [Nat.add_assoc] at ih' hbyte ⊢
        rw [hbyte, ih']
    have hsz88 : u64At s5.mem.read (spE1.toNat + 8) = 88 := by
      have hc : u64At s5.mem.read (spE1.toNat + 8) = u64At s3.mem.read (spE1.toNat + 8) := by
        unfold u64At
        suffices h : ∀ w ≤ 8, ∀ off0, off0 + w ≤ 8 →
            readLE s5.mem.read (spE1.toNat + 8 + off0) w = readLE s3.mem.read (spE1.toNat + 8 + off0) w
          from by simpa only [Nat.add_zero] using h 8 (Nat.le_refl 8) 0 (by omega)
        intro w hw off0 hoff0
        induction w generalizing off0 with
        | zero => rfl
        | succ w ih =>
          unfold readLE
          have hb : byteAt s5.mem.read (spE1.toNat + 8 + off0) = byteAt s3.mem.read (spE1.toNat + 8 + off0) := by
            apply congrArg (fun x => (⟨x⟩ : UInt8))
            have hlt : spE1.toNat + 8 + off0 < 2 ^ 64 := by rw [hspE1_nat]; omega
            have hn : ∀ lo, spE1.toNat + 16 ≤ lo → ¬Within lo 8 (addr (spE1.toNat + 8 + off0)) := by
              intro lo hlo ⟨ha, _⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha; omega
            rw [hmem5', writeMem_q_unchanged _ _ _ (hfitOff 24 (by omega)) _ (hn _ (by omega)),
                hmem4', writeMem_q_unchanged _ _ _ (hfitOff 16 (by omega)) _ (hn _ (by omega))]
          have ih' := ih (by omega) (off0 + 1) (by omega)
          simp only [Nat.add_assoc] at ih' hb ⊢; rw [hb, ih']
      rw [hc, hmem3']; unfold Mem.writeSize Size.bytes
      simpa [u64At] using readLE_write8 s2.mem (spE1.toNat + 8) 88#64 (hfitOff 8 (by omega))
    have hoff24 : u64At s5.mem.read (spE1.toNat + 16) = 24 := by
      have hc : u64At s5.mem.read (spE1.toNat + 16) = u64At s4.mem.read (spE1.toNat + 16) := by
        unfold u64At
        suffices h : ∀ w ≤ 8, ∀ off0, off0 + w ≤ 8 →
            readLE s5.mem.read (spE1.toNat + 16 + off0) w = readLE s4.mem.read (spE1.toNat + 16 + off0) w
          from by simpa only [Nat.add_zero] using h 8 (Nat.le_refl 8) 0 (by omega)
        intro w hw off0 hoff0
        induction w generalizing off0 with
        | zero => rfl
        | succ w ih =>
          unfold readLE
          have hb : byteAt s5.mem.read (spE1.toNat + 16 + off0) = byteAt s4.mem.read (spE1.toNat + 16 + off0) := by
            apply congrArg (fun x => (⟨x⟩ : UInt8))
            have hlt : spE1.toNat + 16 + off0 < 2 ^ 64 := by rw [hspE1_nat]; omega
            have hn : ¬Within (spE1.toNat + 24) 8 (addr (spE1.toNat + 16 + off0)) := by
              intro ⟨ha, _⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha; omega
            rw [hmem5', writeMem_q_unchanged _ _ _ (hfitOff 24 (by omega)) _ hn]
          have ih' := ih (by omega) (off0 + 1) (by omega)
          simp only [Nat.add_assoc] at ih' hb ⊢; rw [hb, ih']
      rw [hc, hmem4']; unfold Mem.writeSize Size.bytes
      simpa [u64At] using readLE_write8 s3.mem (spE1.toNat + 16) 24#64 (hfitOff 16 (by omega))
    have hcnt64 : u64At s5.mem.read (spE1.toNat + 24) = 64 := by
      rw [hmem5']; unfold Mem.writeSize Size.bytes
      simpa [u64At] using readLE_write8 s4.mem (spE1.toNat + 24) 64#64 (hfitOff 24 (by omega))
    refine ⟨?_, ?_, ?_⟩
    · unfold listOffset; dsimp only [bufAddr]; exact (hcongr 8 (by omega)).trans hoff24
    · unfold listCount; dsimp only [bufAddr]; exact (hcongr 16 (by omega)).trans hcnt64
    · dsimp only [bufAddr]; rw [Nat.add_zero]; exact (hcongr 0 (by omega)).trans hsz88

  have hbuf_left : ∀ i, i < 32 → sSha.mem.read (addr (bufAddr + 24 + i)) = s0.mem.read (addr (leftAddr + i)) := by
    intro i hi
    have hlt : spE1.toNat + 32 + i < 2 ^ 64 := by rw [hspE1_nat]; omega
    have hnot_ret : ¬Within (rspFrame.toNat - 120) 8 (addr (spE1.toNat + 32 + i)) := by
      intro ⟨ha, hb⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha hb
      rw [hspE1_nat] at ha hb; omega
    have hnot : ∀ lo, spE1.toNat + 64 ≤ lo → ¬Within lo 8 (addr (spE1.toNat + 32 + i)) := by
      intro lo hlo ⟨ha, _⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha; omega
    have hstep1 : sSha.mem.read (addr (bufAddr + 24 + i)) = memL2.read (addr (spE1.toNat + 32 + i)) := by
      have hbi : bufAddr + 24 + i = spE1.toNat + 32 + i := rfl
      rw [hbi, hSha_pres_buf _ hnot_ret, hmem16, show s15.mem = memR2 from by rw [hs15],
          hmemR2, hmemR1,
          writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ (hnot _ (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 80 (by omega)) _ (hnot _ (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 72 (by omega)) _ (hnot _ (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 64 (by omega)) _ (hnot _ (by omega)),
          hmem11, show s10.mem = memL2 from by rw [hs10]]
    rw [hstep1]
    have hmem_eq : ∀ q, q < 32 → Within leftAddr 32 (addr (leftAddr + q)) := by
      intro q hq; rw [← addr_add_nat leftAddr q (by unfold Fits at hLeftFit; omega)]
      exact within_of_add hLeftFit hq
    rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32)) with hq | hq | hq | hq
    · have hnot1 : ∀ off, 40 ≤ off → ¬Within (spE1.toNat + off) 8 (addr (spE1.toNat + 32 + i)) := by
        intro off hoff ⟨ha, _⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha; omega
      rw [hmemL2, hmemL1,
          writeMem_q_unchanged _ _ _ (hfitOff 56 (by omega)) _ (hnot1 56 (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 48 (by omega)) _ (hnot1 48 (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 40 (by omega)) _ (hnot1 40 (by omega)),
          writeMem_q_inside _ _ _ (hfitOff 32 (by omega)) i hq,
          hlq0]; dsimp only [Mem.readSize, Size.bytes]
      rw [readN_getByte s6.mem leftAddr (by unfold Fits at hLeftFit ⊢; omega) i hq]
      exact hs6_rd _ (Or.inl (hmem_eq i hi))
    · have hnot1 : ∀ off, off = 48 ∨ off = 56 → ¬Within (spE1.toNat + off) 8 (addr (spE1.toNat + 32 + i)) := by
        intro off hoff ⟨ha, _⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha; rcases hoff with rfl|rfl <;> omega
      rw [hmemL2, hmemL1,
          writeMem_q_unchanged _ _ _ (hfitOff 56 (by omega)) _ (hnot1 56 (Or.inr rfl)),
          writeMem_q_unchanged _ _ _ (hfitOff 48 (by omega)) _ (hnot1 48 (Or.inl rfl)),
          show spE1.toNat + 32 + i = spE1.toNat + 40 + (i - 8) by omega,
          writeMem_q_inside _ _ _ (hfitOff 40 (by omega)) (i - 8) (by omega),
          hlq1]; dsimp only [Mem.readSize, Size.bytes]
      rw [readN_getByte s6.mem (leftAddr + 8) (by unfold Fits at hLeftFit ⊢; omega) (i - 8) (by omega),
          show leftAddr + 8 + (i - 8) = leftAddr + i by omega]
      exact hs6_rd _ (Or.inl (hmem_eq i hi))
    · have hnot1 : ¬Within (spE1.toNat + 56) 8 (addr (spE1.toNat + 32 + i)) := by
        intro ⟨ha, _⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha; omega
      rw [hmemL2,
          writeMem_q_unchanged _ _ _ (hfitOff 56 (by omega)) _ hnot1,
          show spE1.toNat + 32 + i = spE1.toNat + 48 + (i - 16) by omega,
          writeMem_q_inside _ _ _ (hfitOff 48 (by omega)) (i - 16) (by omega),
          hlq2]; dsimp only [Mem.readSize, Size.bytes]
      rw [readN_getByte s6.mem (leftAddr + 16) (by unfold Fits at hLeftFit ⊢; omega) (i - 16) (by omega),
          show leftAddr + 16 + (i - 16) = leftAddr + i by omega]
      exact hs6_rd _ (Or.inl (hmem_eq i hi))
    · rw [hmemL2, show spE1.toNat + 32 + i = spE1.toNat + 56 + (i - 24) by omega,
          writeMem_q_inside _ _ _ (hfitOff 56 (by omega)) (i - 24) (by omega),
          hlq3]; dsimp only [Mem.readSize, Size.bytes]
      rw [readN_getByte s6.mem (leftAddr + 24) (by unfold Fits at hLeftFit ⊢; omega) (i - 24) (by omega),
          show leftAddr + 24 + (i - 24) = leftAddr + i by omega]
      exact hs6_rd _ (Or.inl (hmem_eq i hi))

  have hbuf_right : ∀ i, i < 32 → sSha.mem.read (addr (bufAddr + 24 + 32 + i)) = s0.mem.read (addr (rightAddr + i)) := by
    intro i hi
    have hlt : spE1.toNat + 64 + i < 2 ^ 64 := by rw [hspE1_nat]; omega
    have hnot_ret : ¬Within (rspFrame.toNat - 120) 8 (addr (spE1.toNat + 64 + i)) := by
      intro ⟨ha, hb⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha hb
      rw [hspE1_nat] at ha hb; omega
    have hstep1 : sSha.mem.read (addr (bufAddr + 24 + 32 + i)) = memR2.read (addr (spE1.toNat + 64 + i)) := by
      have hbi : bufAddr + 24 + 32 + i = spE1.toNat + 64 + i := rfl
      rw [hbi, hSha_pres_buf _ hnot_ret, hmem16, show s15.mem = memR2 from by rw [hs15]]
    rw [hstep1]
    have hmem_eq : ∀ q, q < 32 → Within rightAddr 32 (addr (rightAddr + q)) := by
      intro q hq; rw [← addr_add_nat rightAddr q (by unfold Fits at hRightFit; omega)]
      exact within_of_add hRightFit hq
    rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32)) with hq | hq | hq | hq
    · have hnot1 : ∀ off, 72 ≤ off → ¬Within (spE1.toNat + off) 8 (addr (spE1.toNat + 64 + i)) := by
        intro off hoff ⟨ha, _⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha; omega
      rw [hmemR2, hmemR1,
          writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ (hnot1 88 (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 80 (by omega)) _ (hnot1 80 (by omega)),
          writeMem_q_unchanged _ _ _ (hfitOff 72 (by omega)) _ (hnot1 72 (by omega)),
          writeMem_q_inside _ _ _ (hfitOff 64 (by omega)) i hq,
          hrq0]; dsimp only [Mem.readSize, Size.bytes]
      rw [readN_getByte s11.mem rightAddr (by unfold Fits at hRightFit ⊢; omega) i hq]
      exact hs11_rd _ (Or.inr (hmem_eq i hi))
    · have hnot1 : ∀ off, off = 80 ∨ off = 88 → ¬Within (spE1.toNat + off) 8 (addr (spE1.toNat + 64 + i)) := by
        intro off hoff ⟨ha, _⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha; rcases hoff with rfl|rfl <;> omega
      rw [hmemR2, hmemR1,
          writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ (hnot1 88 (Or.inr rfl)),
          writeMem_q_unchanged _ _ _ (hfitOff 80 (by omega)) _ (hnot1 80 (Or.inl rfl)),
          show spE1.toNat + 64 + i = spE1.toNat + 72 + (i - 8) by omega,
          writeMem_q_inside _ _ _ (hfitOff 72 (by omega)) (i - 8) (by omega),
          hrq1]; dsimp only [Mem.readSize, Size.bytes]
      rw [readN_getByte s11.mem (rightAddr + 8) (by unfold Fits at hRightFit ⊢; omega) (i - 8) (by omega),
          show rightAddr + 8 + (i - 8) = rightAddr + i by omega]
      exact hs11_rd _ (Or.inr (hmem_eq i hi))
    · have hnot1 : ¬Within (spE1.toNat + 88) 8 (addr (spE1.toNat + 64 + i)) := by
        intro ⟨ha, _⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ha; omega
      rw [hmemR2,
          writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ hnot1,
          show spE1.toNat + 64 + i = spE1.toNat + 80 + (i - 16) by omega,
          writeMem_q_inside _ _ _ (hfitOff 80 (by omega)) (i - 16) (by omega),
          hrq2]; dsimp only [Mem.readSize, Size.bytes]
      rw [readN_getByte s11.mem (rightAddr + 16) (by unfold Fits at hRightFit ⊢; omega) (i - 16) (by omega),
          show rightAddr + 16 + (i - 16) = rightAddr + i by omega]
      exact hs11_rd _ (Or.inr (hmem_eq i hi))
    · rw [hmemR2, show spE1.toNat + 64 + i = spE1.toNat + 88 + (i - 24) by omega,
          writeMem_q_inside _ _ _ (hfitOff 88 (by omega)) (i - 24) (by omega),
          hrq3]; dsimp only [Mem.readSize, Size.bytes]
      rw [readN_getByte s11.mem (rightAddr + 24) (by unfold Fits at hRightFit ⊢; omega) (i - 24) (by omega),
          show rightAddr + 24 + (i - 24) = rightAddr + i by omega]
      exact hs11_rd _ (Or.inr (hmem_eq i hi))

  have hblBytes : byteListBytes sSha.mem.read bufAddr =
      bytesAt s0.mem.read leftAddr 32 ++ bytesAt s0.mem.read rightAddr 32 :=
    Lantern.Reference.E1Hash2.byteListBytes_eq_concat s0.mem.read sSha.mem.read bufAddr leftAddr rightAddr
      hbuf_hdr.1 hbuf_hdr.2.1 hbuf_left hbuf_right
  let msg := byteListAt sSha.mem.read bufAddr
  have hmsgOff : msg.offset = 24 := hbuf_hdr.1
  have hmsgBytesSz : msg.bytes.size = 64 := by
    rw [byteListAt_bytes, hblBytes]; simp only [ByteArray.size_append, bytesAt_size]
  have hmsgSz : msg.size = 88 := hbuf_hdr.2.2
  have hblHeader : ByteListHeader sSha.mem.read bufAddr := by
    have hlo : u64At sSha.mem.read (bufAddr + 8) = 24 := by simpa [listOffset] using hbuf_hdr.1
    have hlc : u64At sSha.mem.read (bufAddr + 16) = 64 := by simpa [listCount] using hbuf_hdr.2.1
    refine ⟨by dsimp [bufAddr]; rw [hspE1_nat]; omega, by omega, by unfold listOffset; rw [hlo],
      by unfold listOffset listCount listSize; rw [hlo, hlc, hbuf_hdr.2.2], ?_⟩
    unfold Fits listSize; rw [hbuf_hdr.2.2]; dsimp [bufAddr]; rw [hspE1_nat]; omega
  have hmsgWf : msg.WellFormed := byteListAt_wellFormed sSha.mem.read bufAddr hblHeader
  have hEntry : Crypto.X86_64.CallerEntry shaBase sSha msg 88 := by
    have hbl_eq : bufAddr = (sSha.regs.get .rdi).toNat := by
      rw [hShaRdi, addr, BitVec.toNat_ofNat]; dsimp [bufAddr]
      rw [Nat.mod_eq_of_lt (by rw [hspE1_nat]; omega)]
    have hrsp_mod : (sSha.regs.get .rsp).toNat % 16 = 8 := by rw [hrspSha_nat]; omega
    have hsp_ge504 : 504 ≤ (sSha.regs.get .rsp).toNat := by rw [hrspSha_nat]; omega
    have hinValid : (Crypto.X86_64.inputRegion sSha 88).Valid := by
      change (sSha.regs.get .rdi).toNat + 88 ≤ 2 ^ 64
      rw [← hbl_eq]; dsimp [bufAddr]; rw [hspE1_nat]; omega
    have houtValid : (Crypto.X86_64.outputRegion sSha).Valid := by
      change (sSha.regs.get .rsi).toNat + 32 ≤ 2 ^ 64
      unfold Fits at hOutFit
      rw [hShaRsi, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : outAddr < 2 ^ 64)]; omega
    have hstkValid : (Crypto.X86_64.stackRegion sSha).Valid := by
      unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Valid; dsimp only
      change (sSha.regs.get .rsp - 504#64).toNat + 512 ≤ 2 ^ 64
      rw [addr_sub_eq _ 504 hsp_ge504, hrspSha_nat]; omega
    have hretCanonSha : canonical (sSha.mem.readSize .q (sSha.regs.get .rsp)) = true := by
      rw [hretSlotSha]; exact bytesLoaded_canonical_at hLoadE1 95 (by rw [e1Bytes_size]; decide)
    refine
      { live := hliveSha, pc := hripSha', loaded := hloadSha_pre, layout := hmsgWf,
        size64 := by rw [hmsgSz]; omega, accessible := by rw [hmsgSz],
        bound := by rw [hmsgBytesSz]; omega, stackAligned := hrsp_mod,
        inputAligned := by rw [← hbl_eq]; dsimp [bufAddr]; rw [hspE1_nat]; omega,
        inputValid := hinValid, outputValid := houtValid, stackValid := hstkValid,
        imageValid := hShaFit, inputStack := ?_, imageStack := ?_, stackOutput := ?_,
        imageOutput := ?_, inputOutput := ?_, imageCanonical := hShaCan,
        returnCanonical := hretCanonSha, sizeWord := ?_, offsetWord := ?_, countWord := ?_, bytes := ?_ }
    · intro p ⟨h1, h2⟩
      unfold Crypto.X86_64.inputRegion Crypto.Baseline.Region.Contains at h1; dsimp only at h1
      unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Contains at h2; dsimp only at h2
      change (sSha.regs.get .rdi).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rdi).toNat + 88 at h1
      change (sSha.regs.get .rsp - 504#64).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rsp - 504#64).toNat + 512 at h2
      rw [← hbl_eq] at h1; rw [addr_sub_eq _ 504 hsp_ge504, hrspSha_nat] at h2
      dsimp [bufAddr] at h1; rw [hspE1_nat] at h1; omega
    · intro p ⟨h1, h2⟩
      unfold Crypto.X86_64.imageRegion Crypto.Baseline.Region.Contains at h1; dsimp only at h1
      unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Contains at h2; dsimp only at h2
      change (sSha.regs.get .rsp - 504#64).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rsp - 504#64).toNat + 512 at h2
      rw [addr_sub_eq _ 504 hsp_ge504, hrspSha_nat] at h2
      have h1' : shaBase.toNat ≤ p.toNat := h1.1
      have h2' : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := h1.2
      rw [shaImage_size] at h2'
      exact hStackNotCode p ⟨by omega, by omega⟩ ((code_iff e hTextFit p).2 ⟨by omega, by omega⟩)
    · intro p ⟨h1, h2⟩
      unfold Crypto.X86_64.stackRegion Crypto.X86_64.frameBase Crypto.Baseline.Region.Contains at h1; dsimp only at h1
      unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at h2; dsimp only at h2
      change (sSha.regs.get .rsp - 504#64).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rsp - 504#64).toNat + 512 at h1
      rw [addr_sub_eq _ 504 hsp_ge504, hrspSha_nat] at h1
      unfold Fits at hOutFit
      rw [hShaRsi, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : outAddr < 2 ^ 64)] at h2
      exact hOutNotShaStk p h2 ⟨by omega, by omega⟩
    · intro p ⟨h1, h2⟩
      unfold Crypto.X86_64.imageRegion Crypto.Baseline.Region.Contains at h1; dsimp only at h1
      unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at h2; dsimp only at h2
      unfold Fits at hOutFit
      rw [hShaRsi, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : outAddr < 2 ^ 64)] at h2
      have h1' : shaBase.toNat ≤ p.toNat := h1.1
      have h2' : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := h1.2
      rw [shaImage_size] at h2'
      exact hOutNotCode p h2 ((code_iff e hTextFit p).2 ⟨by omega, by omega⟩)
    · intro p ⟨h1, h2⟩
      unfold Crypto.X86_64.inputRegion Crypto.Baseline.Region.Contains at h1; dsimp only at h1
      unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at h2; dsimp only at h2
      change (sSha.regs.get .rdi).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rdi).toNat + 88 at h1
      change (sSha.regs.get .rsi).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rsi).toNat + 32 at h2
      rw [← hbl_eq] at h1
      unfold Fits at hOutFit
      rw [hShaRsi, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : outAddr < 2 ^ 64)] at h2
      dsimp [bufAddr] at h1; rw [hspE1_nat] at h1
      exact hOutNotShaStk p h2 ⟨by omega, by omega⟩
    · rw [hShaRdi]; apply BitVec.eq_of_toNat_eq
      have hfit0 : Fits bufAddr 8 := by unfold Fits; dsimp [bufAddr]; rw [hspE1_nat]; omega
      rw [readSize_q_u64At sSha.mem sSha.mem.read bufAddr (fun _ => rfl) hfit0, hbuf_hdr.2.2, hmsgSz]; rfl
    · change sSha.mem.readSize .q (sSha.regs.get .rdi + 8#64) = BitVec.ofNat 64 msg.offset
      rw [hShaRdi, addr_add_nat bufAddr 8 (by dsimp [bufAddr]; rw [hspE1_nat]; omega)]
      apply BitVec.eq_of_toNat_eq
      have hfit8 : Fits (bufAddr + 8) 8 := by unfold Fits; dsimp [bufAddr]; rw [hspE1_nat]; omega
      have hlo : u64At sSha.mem.read (bufAddr + 8) = 24 := by simpa [listOffset] using hbuf_hdr.1
      rw [readSize_q_u64At sSha.mem sSha.mem.read (bufAddr + 8) (fun _ => rfl) hfit8, hlo, hmsgOff]; rfl
    · change (sSha.mem.readSize .q (sSha.regs.get .rdi + 16#64)).toNat = msg.bytes.size
      rw [hShaRdi, addr_add_nat bufAddr 16 (by dsimp [bufAddr]; rw [hspE1_nat]; omega)]
      have hfit16 : Fits (bufAddr + 16) 8 := by unfold Fits; dsimp [bufAddr]; rw [hspE1_nat]; omega
      have hlc : u64At sSha.mem.read (bufAddr + 16) = 64 := by simpa [listCount] using hbuf_hdr.2.1
      rw [readSize_q_u64At sSha.mem sSha.mem.read (bufAddr + 16) (fun _ => rfl) hfit16, hlc, hmsgBytesSz]
    · intro idx
      have hidx64 : idx.val < 64 := hmsgBytesSz ▸ idx.isLt
      rw [hShaRdi, hmsgOff, addr_add_nat _ (24 + idx.val) (by dsimp [bufAddr]; rw [hspE1_nat]; omega)]
      exact byteListAt_read_idx sSha.mem.read bufAddr 64 idx.val hbuf_hdr.1 hbuf_hdr.2.1 hidx64

  have hfetchSha : ∀ u i, Crypto.X86_64.fetch shaBase u = some i → e.fetch u = some i := by
    intro u i hi
    obtain ⟨off, pc, bound⟩ := Crypto.X86_64.fetched_extent hi
    have hce : Crypto.X86_64.codeEnd < Crypto.X86_64.image.size := by decide +kernel
    rw [shaImage_size] at hce
    have hcallerNone : fetchAt (linkedBytes disp0 disp1 disp2) (instrAt disp0 disp1 disp2) e.base u = none := by
      apply fetchAt_caller_none
      have hb := e.base.isLt; have hsb := shaBase.isLt; have hShaText' := hShaText; rw [shaImage_size] at hShaText'
      rw [pc]
      have hoff64 : off < 2 ^ 64 := by omega
      have hnat : (shaBase + BitVec.ofNat 64 off).toNat = shaBase.toNat + off := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt (by omega)]
      have hsub : (shaBase + BitVec.ofNat 64 off - e.base).toNat = shaBase.toNat + off - e.base.toNat := by
        rw [BitVec.toNat_sub, hnat]
        have : 2 ^ 64 - e.base.toNat + (shaBase.toNat + off) = 2 ^ 64 + (shaBase.toNat + off - e.base.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    have he1None : fetchAt (e1Bytes e1Disp) (e1InstrAt e1Disp) e1Base u = none := by
      apply fetchAt_e1_none
      have he := e1Base.isLt; have hsb := shaBase.isLt; have hShaText' := hShaText; rw [shaImage_size] at hShaText'
      rw [pc]
      have hoff64 : off < 2 ^ 64 := by omega
      have hnat : (shaBase + BitVec.ofNat 64 off).toNat = shaBase.toNat + off := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64, Nat.mod_eq_of_lt (by omega)]
      have hsub : (shaBase + BitVec.ofNat 64 off - e1Base).toNat = shaBase.toNat + off - e1Base.toNat := by
        rw [BitVec.toNat_sub, hnat]
        have : 2 ^ 64 - e1Base.toNat + (shaBase.toNat + off) = 2 ^ 64 + (shaBase.toNat + off - e1Base.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hFetchEq]; unfold combinedFetch fetchWithSha
    rw [hcallerNone, he1None]; simp [hi]

  have hShaBound : (byteListBytes sSha.mem.read bufAddr).size < 2 ^ 61 := by
    rw [hblBytes]; simp only [ByteArray.size_append, bytesAt_size]; decide
  obtain ⟨outSha, trSha, resSha⟩ := sha256_call hfetchSha hShaRsi hShaBound hEntry
  obtain ⟨outObs, _, _, hObs⟩ := Crypto.X86_64.sha256_observed shaBase sSha msg 88 hEntry
  obtain ⟨outSc, trSc, _obsSc, hSc⟩ := Crypto.X86_64.sha256_serial_contract hEntry
  have hclSc : closes 0 trSc = true := closes_sha hSc.last hSc.beforeReturn hSc.scalar
  have hrunScL : Run e.fetch sSha trSc outSc := lift_sha hfetchSha hSc.executed
  obtain ⟨htr_eq_sc, _⟩ := closes_unique resSha.run resSha.closes hrunScL hclSc
  have hexecObs := observed_to_execution hObs
  have hlenObs : (Crypto.X86_64.callEvents shaBase sSha msg).length = Crypto.X86_64.callSteps msg.bytes.size :=
    Crypto.X86_64.callEvents_length shaBase sSha msg
  have hlenEq : ((Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => (ev.1, ev.2.1))).length = trSc.length := by
    rw [List.length_map, hlenObs, hSc.count]
  obtain ⟨htr_obs_sc, _⟩ := execution_unique_of_len hexecObs hSc.executed hlenEq
  have htrSha_eq : trSha = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => (ev.1, ev.2.1)) :=
    htr_eq_sc.trans htr_obs_sc.symm
  have houtLive : outSha.ms = none := resSha.live
  have houtRip : outSha.rip = e1Base + 95#64 := resSha.pc.trans hretSlotSha
  have houtRsp : outSha.regs.get .rsp = spE1 := by
    rw [resSha.rsp, hrspSha']
    apply BitVec.eq_of_toNat_eq
    have h1 : rspFrame.toNat - 120 < 2 ^ 64 := by omega
    dsimp [spE1, addr]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega : rspFrame.toNat - 112 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have houtDf : outSha.flags.df = false := by
    rw [resSha.df, hflSha, hdf17, hdf16, hs15, hs14, hs13, hs12, hdf11, hs10, hs9, hs8, hs7,
      hdf6, hdf5, hdf4, hdf3, hdf2, hdf1, hdf0]
  have houtPres_outside : ∀ p, ¬Within outAddr 32 p → ¬Within (rspFrame.toNat - 624) 512 p →
      outSha.mem.read p = sSha.mem.read p := by
    intro p hnw hns
    apply resSha.frame p
    · intro h; apply hnw
      unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at h; dsimp only at h
      rw [hShaRsi] at h; unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hOutFit; omega)] at h; exact h
    · intro h; apply hns
      unfold Crypto.X86_64.stackRegion Crypto.Baseline.Region.Contains Crypto.X86_64.frameBase at h; dsimp only at h
      change (sSha.regs.get .rsp - 504#64).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rsp - 504#64).toNat + 512 at h
      have hge504 : 504 ≤ (sSha.regs.get .rsp).toNat := by rw [hrspSha_nat]; omega
      rw [addr_sub_eq _ 504 hge504, hrspSha_nat] at h
      exact ⟨by omega, by omega⟩
  have houtLoadE1 : bytesLoaded (e1Bytes e1Disp) e1Base outSha.mem := by
    apply bytesLoaded_preserved _ _ _ _ hloadE1Sha_pre
    intro p hp; apply houtPres_outside p
    · intro hw; apply hOutNotCode p hw
      have hp_lt := p.isLt
      have h1 : e1Base.toNat ≤ p.toNat := by
        have := e1Base.isLt
        by_cases hge : e1Base.toNat ≤ p.toNat
        · exact hge
        · exfalso; rw [BitVec.toNat_sub] at hp; rw [e1Bytes_size] at hp
          have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + p.toNat - e1Base.toNat := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)] at hp; omega
      have hlt_p := p.isLt
      have hsub : (p - e1Base).toNat = p.toNat - e1Base.toNat := by
        rw [BitVec.toNat_sub]
        have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e1Base.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [e1Bytes_size] at hp; exact (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
    · intro ⟨h1, h2⟩; apply hStackNotCode p ⟨by omega, by omega⟩
      have hlo : e1Base.toNat ≤ p.toNat := by
        have := e1Base.isLt
        by_cases hge : e1Base.toNat ≤ p.toNat
        · exact hge
        · exfalso; rw [BitVec.toNat_sub] at hp; rw [e1Bytes_size] at hp
          have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + p.toNat - e1Base.toNat := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)] at hp; omega
      have hlt_p := p.isLt
      have hsub : (p - e1Base).toNat = p.toNat - e1Base.toNat := by
        rw [BitVec.toNat_sub]
        have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e1Base.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [e1Bytes_size] at hp; exact (code_iff e hTextFit p).2 ⟨by omega, by omega⟩

  have hf18 : e.fetch outSha = some j95 := hfetch_e1 outSha 95 j95 houtLoadE1 houtRip rfl (by decide)
  obtain ⟨s19, hs19⟩ : ∃ s19, s19 = X86.step j95 outSha := ⟨_, rfl⟩
  have ⟨hlive19, hrip19, hrsp19, hrg19, hxmm19, hdf19, hmem19⟩ := hs19 ▸ step_add_rsp 104#64 4 outSha houtLive
  have hrsp19' : s19.regs.get .rsp = addr (rspFrame.toNat - 8) := by
    rw [hrsp19, houtRsp]; dsimp [spE1]
    apply BitVec.eq_of_toNat_eq
    have h1 : rspFrame.toNat - 112 < 2 ^ 64 := by omega
    have h8 : rspFrame.toNat - 8 < 2 ^ 64 := by omega
    simp only [BitVec.toNat_add, addr, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega : 104 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h8]
    omega
  have hrip19' : s19.rip = e1Base + 99#64 := by rw [hrip19, houtRip, BitVec.add_assoc]; rfl
  have hloadE1_19 : bytesLoaded (e1Bytes e1Disp) e1Base s19.mem := by rw [hmem19]; exact houtLoadE1

  have hretSlot_pres : outSha.mem.readSize .q (addr (rspFrame.toNat - 8)) = retAddr := by
    rw [← hretSlot, hrsp0]
    unfold Mem.readSize Size.bytes
    apply Mem.readN_congr _ _ _ 8
    intro k hk
    have hknat : (addr (rspFrame.toNat - 8) + BitVec.ofNat 64 k).toNat = rspFrame.toNat - 8 + k := by
      rw [addr_add_nat (rspFrame.toNat - 8) k (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hnot_out : ¬Within outAddr 32 (addr (rspFrame.toNat - 8) + BitVec.ofNat 64 k) := by
      intro hw; apply hOutNotShaStk _ hw ⟨by rw [hknat]; omega, by rw [hknat]; omega⟩
    have hnot_sha : ¬Within (rspFrame.toNat - 624) 512 (addr (rspFrame.toNat - 8) + BitVec.ofNat 64 k) := by
      intro ⟨h1, h2⟩; rw [hknat] at h1 h2; omega
    have hnot_ret : ¬Within (rspFrame.toNat - 120) 8 (addr (rspFrame.toNat - 8) + BitVec.ofNat 64 k) := by
      intro ⟨h1, h2⟩; rw [hknat] at h1 h2; omega
    have hnot_st : ∀ off, off ≤ 88 → ¬Within (spE1.toNat + off) 8 (addr (rspFrame.toNat - 8) + BitVec.ofNat 64 k) := by
      intro off hoff ⟨h1, h2⟩; rw [hknat, hspE1_nat] at h1 h2; omega
    rw [houtPres_outside _ hnot_out hnot_sha, hSha_pres_buf _ hnot_ret,
        hmem16, show s15.mem = memR2 from by rw [hs15], hmemR2, hmemR1,
        writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ (hnot_st 88 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 80 (by omega)) _ (hnot_st 80 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 72 (by omega)) _ (hnot_st 72 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 64 (by omega)) _ (hnot_st 64 (by omega)),
        hmem11, show s10.mem = memL2 from by rw [hs10], hmemL2, hmemL1,
        writeMem_q_unchanged _ _ _ (hfitOff 56 (by omega)) _ (hnot_st 56 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 48 (by omega)) _ (hnot_st 48 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 40 (by omega)) _ (hnot_st 40 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 32 (by omega)) _ (hnot_st 32 (by omega)),
        hmem6, hmem5', writeMem_q_unchanged _ _ _ (hfitOff 24 (by omega)) _ (hnot_st 24 (by omega)),
        hmem4', writeMem_q_unchanged _ _ _ (hfitOff 16 (by omega)) _ (hnot_st 16 (by omega)),
        hmem3', writeMem_q_unchanged _ _ _ (hfitOff 8 (by omega)) _ (hnot_st 8 (by omega)),
        hmem2', writeMem_q_unchanged _ _ _ (hfitOff 0 (by omega)) _ (hnot_st 0 (by omega))]

  have hs19_ret : s19.mem.readSize .q (s19.regs.get .rsp) = retAddr := by
    rw [hmem19, hrsp19', hretSlot_pres]
  have hs19_canon : canonical (s19.mem.readSize .q (s19.regs.get .rsp)) = true := by
    rw [hs19_ret]; exact hretCanon
  have hf19 : e.fetch s19 = some j99 := hfetch_e1 s19 99 j99 hloadE1_19 hrip19' rfl (by decide)
  obtain ⟨f, hsf⟩ : ∃ f, f = X86.step j99 s19 := ⟨_, rfl⟩
  have ⟨hlivef, hripf, hrspf, hrgf, hxmmf, hflf, hmemf⟩ := hs19_ret ▸ (hsf ▸ step_ret s19 hlive19 hs19_canon)

  let trPre : List (Val × Instr) :=
    [(s0.rip, j0), (s1.rip, j4), (s2.rip, j8), (s3.rip, j17), (s4.rip, j26), (s5.rip, j35),
     (s6.rip, j40), (s7.rip, j44), (s8.rip, j49), (s9.rip, j53), (s10.rip, j58), (s11.rip, j63),
     (s12.rip, j67), (s13.rip, j72), (s14.rip, j76), (s15.rip, j81), (s16.rip, j86)]
  let trPost : List (Val × Instr) := [(outSha.rip, j95), (s19.rip, j99)]
  let trFull : List (Val × Instr) := trPre ++ (s17.rip, j90) :: trSha ++ trPost
  have hrunPost : Run e.fetch outSha trPost f :=
    .step houtLive hf18 (hs19 ▸ .step hlive19 hf19 (hsf ▸ .nil f))
  have hclPost : closes 0 trPost = true := by simp [trPost, closes, isReturn, isCall, j95, j99]
  have hrunCall : Run e.fetch s17 ((s17.rip, j90) :: (trSha ++ trPost)) f :=
    .step hlive17 hf17 (hsSha_raw ▸ Run.append resSha.run hrunPost)
  have hclCall : closes 0 ((s17.rip, j90) :: (trSha ++ trPost)) = true := by
    simp only [closes, isReturn, isCall]; exact (resSha.closesAppend 0 trPost).trans hclPost
  have hrunFull : Run e.fetch s0 trFull f := by
    have hrunPre : Run e.fetch s0 (trPre ++ (s17.rip, j90) :: (trSha ++ trPost)) f :=
      .step hlive0 hf0 (hs1 ▸ .step hlive1 hf1 (hs2 ▸ .step hlive2 hf2 (hs3 ▸
      .step hlive3 hf3 (hs4 ▸ .step hlive4 hf4 (hs5 ▸ .step hlive5 hf5 (hs6 ▸
      .step hlive6 hf6 (hs7_raw ▸ .step hlive7 hf7 (hs8_raw ▸ .step hlive8 hf8 (hs9_raw ▸
      .step hlive9 hf9 (hs10_raw ▸ .step hlive10 hf10 (hs11 ▸ .step hlive11 hf11 (hs12_raw ▸
      .step hlive12 hf12 (hs13_raw ▸ .step hlive13 hf13 (hs14_raw ▸ .step hlive14 hf14 (hs15_raw ▸
      .step hlive15 hf15 (hs16 ▸ .step hlive16 hf16 (hs17 ▸ hrunCall)))))))))))))))))
    simpa only [trFull, List.append_assoc, List.cons_append] using hrunPre
  have hclPre : ∀ p ∈ trPre, isReturn p.2 = false ∧ isCall p.2 = false := by
    intro p hp
    simp only [trPre, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl, rfl⟩
  have hclFull : closes 0 trFull = true := by
    simpa only [trFull, List.append_assoc, List.cons_append] using
      closes_append_no_ret_call trPre ((s17.rip, j90) :: (trSha ++ trPost)) hclPre hclCall
  have hclApp : ∀ d rest, closes (d + 1) (trFull ++ rest) = closes d rest := by
    intro d rest
    simp only [trFull, List.append_assoc, List.cons_append]
    rw [closes_append_flat trPre _ hclPre (d + 1)]
    simp only [closes, isReturn, isCall, Bool.false_eq_true, ↓reduceIte]
    rw [resSha.closesAppend (d + 1) (trPost ++ rest)]
    simp [trPost, closes, isReturn, isCall, j95, j99]

  let obs := observe s0 (trFull.map Prod.snd)
  have hobsPre_eq : observe s0 (trPre.map Prod.snd) =
      [(s0, j0), (s1, j4), (s2, j8), (s3, j17), (s4, j26), (s5, j35),
       (s6, j40), (s7, j44), (s8, j49), (s9, j53), (s10, j58), (s11, j63),
       (s12, j67), (s13, j72), (s14, j76), (s15, j81), (s16, j86)] := by
    simp only [trPre, List.map_cons, List.map_nil, observe, hs1, hs2, hs3, hs4, hs5, hs6,
      hs7_raw, hs8_raw, hs9_raw, hs10_raw, hs11, hs12_raw, hs13_raw, hs14_raw, hs15_raw, hs16]
  have hobs_s17 : observe s0 (trPre.map Prod.snd) ++ [(s17, j90)] ++
      observe sSha (trSha.map Prod.snd) ++ [(outSha, j95), (s19, j99)] = obs := by
    have hsplit : trFull = trPre ++ ((s17.rip, j90) :: (trSha ++ trPost)) := by simp [trFull, List.append_assoc]
    have hsPre : List.foldl (fun u i => step i u) s0 (trPre.map Prod.snd) = s17 := by
      simp [trPre, hs1, hs2, hs3, hs4, hs5, hs6, hs7_raw, hs8_raw, hs9_raw, hs10_raw,
        hs11, hs12_raw, hs13_raw, hs14_raw, hs15_raw, hs16, hs17]
    have hsSha_end : List.foldl (fun u i => step i u) sSha (trSha.map Prod.snd) = outSha :=
      run_foldl_eq resSha.run
    have hobs_tail : observe s17 (((s17.rip, j90) :: (trSha ++ trPost)).map Prod.snd) =
        [(s17, j90)] ++ observe sSha (trSha.map Prod.snd) ++ [(outSha, j95), (s19, j99)] := by
      rw [List.map_cons, observe]; dsimp only
      rw [← hsSha_raw, List.map_append, observe_append, hsSha_end]
      simp [trPost, observe, hs19]
    dsimp [obs]; rw [hsplit, List.map_append, observe_append, hsPre, hobs_tail]
    simp only [List.append_assoc]

  have hScalarSha : ∀ x ∈ observe sSha (trSha.map Prod.snd), Crypto.X86_64.ScalarLeaf x.2 := by
    intro x hx; rw [htrSha_eq, List.map_map] at hx; exact observed_scalar hObs x hx
  have hdwSha : Crypto.X86_64.DataWithin (Crypto.X86_64.callRead shaBase sSha msg 88)
      (Crypto.X86_64.callBorrow shaBase sSha 88).exclusive (Crypto.X86_64.callEvents shaBase sSha msg) :=
    Crypto.X86_64.sha256_data_within hEntry
  have hstkShaRng : ∀ off, off ≤ 80 → ∀ k < 16, stack e (addr (spE1.toNat + off) + BitVec.ofNat 64 k) := by
    intro off hoff k hk
    rw [addr_add_nat _ k (by rw [hspE1_nat]; omega), Nat.add_assoc]
    apply hStackIsStack
    have hlt : spE1.toNat + (off + k) < 2 ^ 64 := by rw [hspE1_nat]; omega
    unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hspE1_nat]; omega
  have hreads_pre : fnDataBytes e false (observe s0 (trPre.map Prod.snd)) =
      (((List.range 16).map (fun j => addr (leftAddr + j)) ++
        (List.range 16).map (fun j => addr (leftAddr + 16 + j))) ++
       ((List.range 16).map (fun j => addr (rightAddr + j)) ++
        (List.range 16).map (fun j => addr (rightAddr + 16 + j)))).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
    rw [hobsPre_eq]
    have hacc_j40 : fnAccessOf j40 s6 = [⟨false, addr leftAddr, 16⟩] := by
      simp [j40, fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrdi6]
    have hacc_j44 : fnAccessOf j44 s7 = [⟨false, addr (leftAddr + 16), 16⟩] := by
      have hrdi7 : s7.regs.get .rdi = addr leftAddr := by rw [hs7]; exact hrdi6
      have hadd16 : addr leftAddr + 16#64 = addr (leftAddr + 16) :=
        addr_add_nat leftAddr 16 (by unfold Fits at hLeftFit; omega)
      simp [j44, fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrdi7, hadd16]
    have hacc_j63 : fnAccessOf j63 s11 = [⟨false, addr rightAddr, 16⟩] := by
      simp [j63, fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrsi11]
    have hacc_j67 : fnAccessOf j67 s12 = [⟨false, addr (rightAddr + 16), 16⟩] := by
      have hrsi12 : s12.regs.get .rsi = addr rightAddr := by rw [hs12]; exact hrsi11
      have hadd16 : addr rightAddr + 16#64 = addr (rightAddr + 16) :=
        addr_add_nat rightAddr 16 (by unfold Fits at hRightFit; omega)
      simp [j67, fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrsi12, hadd16]
    have hacc_j86 : fnAccessOf j86 s16 = [⟨false, spE1, 8⟩] := by
      simp [j86, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Size.bytes,
        Ea.addr, Ea.offset, hrsp16]
    have hmapL0 : (List.range 16).map (fun j => addr leftAddr + BitVec.ofNat 64 j) =
        (List.range 16).map (fun j => addr (leftAddr + j)) := by
      apply List.map_congr_left; intro j hj
      exact addr_add_nat leftAddr j (by unfold Fits at hLeftFit; have := List.mem_range.mp hj; omega)
    have hmapL1 : (List.range 16).map (fun j => addr (leftAddr + 16) + BitVec.ofNat 64 j) =
        (List.range 16).map (fun j => addr (leftAddr + 16 + j)) := by
      apply List.map_congr_left; intro j hj
      exact addr_add_nat (leftAddr + 16) j (by unfold Fits at hLeftFit; have := List.mem_range.mp hj; omega)
    have hmapR0 : (List.range 16).map (fun j => addr rightAddr + BitVec.ofNat 64 j) =
        (List.range 16).map (fun j => addr (rightAddr + j)) := by
      apply List.map_congr_left; intro j hj
      exact addr_add_nat rightAddr j (by unfold Fits at hRightFit; have := List.mem_range.mp hj; omega)
    have hmapR1 : (List.range 16).map (fun j => addr (rightAddr + 16) + BitVec.ofNat 64 j) =
        (List.range 16).map (fun j => addr (rightAddr + 16 + j)) := by
      apply List.map_congr_left; intro j hj
      exact addr_add_nat (rightAddr + 16) j (by unfold Fits at hRightFit; have := List.mem_range.mp hj; omega)
    have hsp_addr : addr (spE1.toNat + 0) = spE1 := by
      rw [Nat.add_zero]; apply BitVec.eq_of_toNat_eq; simp [addr]
    have hfilt86 : ((DataAccess.addresses ⟨false, spE1, 8⟩).filter
        fun p => !decide (stack e p) && !decide (Contract.code e p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩
      have hst : stack e (spE1 + BitVec.ofNat 64 k) := by
        rw [← hsp_addr]; exact hstkShaRng 0 (by omega) k (by omega)
      simp [hst]
    have hnil_step : ∀ (u : Cpu) (ins : Instr),
        (fnAccessOf ins u).filter (·.write == false) = [] →
        ∀ tl, fnDataBytes e false ((u, ins) :: tl) = fnDataBytes e false tl := by
      intro u ins hflt tl
      rw [fnDataBytes_cons, hflt]; simp
    have hacc_step : ∀ (u : Cpu) (ins : Instr) a,
        fnAccessOf ins u = [a] → a.write = false →
        ∀ tl, fnDataBytes e false ((u, ins) :: tl) =
          (a.addresses.filter fun p => !decide (stack e p) && !decide (Contract.code e p)) ++
            fnDataBytes e false tl := by
      intro u ins a ha hw tl
      rw [fnDataBytes_cons, ha]; simp [hw]
    rw [hnil_step s0 j0 (by simp [j0, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess])]
    rw [hnil_step s1 j4 (by simp [j4, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess])]
    rw [hnil_step s2 j8 (by simp [j8, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess])]
    rw [hnil_step s3 j17 (by simp [j17, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess])]
    rw [hnil_step s4 j26 (by simp [j26, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess])]
    rw [hnil_step s5 j35 (by simp [j35, fnAccessOf, fnDataAccesses, dataAccesses])]
    rw [hacc_step s6 j40 _ hacc_j40 rfl]
    rw [hacc_step s7 j44 _ hacc_j44 rfl]
    rw [hnil_step s8 j49 (by simp [j49, fnAccessOf, fnDataAccesses])]
    rw [hnil_step s9 j53 (by simp [j53, fnAccessOf, fnDataAccesses])]
    rw [hnil_step s10 j58 (by simp [j58, fnAccessOf, fnDataAccesses, dataAccesses])]
    rw [hacc_step s11 j63 _ hacc_j63 rfl]
    rw [hacc_step s12 j67 _ hacc_j67 rfl]
    rw [hnil_step s13 j72 (by simp [j72, fnAccessOf, fnDataAccesses])]
    rw [hnil_step s14 j76 (by simp [j76, fnAccessOf, fnDataAccesses])]
    rw [hnil_step s15 j81 (by simp [j81, fnAccessOf, fnDataAccesses, dataAccesses])]
    rw [hacc_step s16 j86 _ hacc_j86 rfl]
    have hnil_end : fnDataBytes e false [] = [] := rfl
    rw [hnil_end, List.append_nil, hfilt86, List.append_nil]
    simp only [DataAccess.addresses, hmapL0, hmapL1, hmapR0, hmapR1, List.filter_append, List.append_assoc]
  have hwrites_pre : fnDataBytes e true (observe s0 (trPre.map Prod.snd)) = [] := by
    rw [hobsPre_eq]
    apply fnDataBytes_nil_of_stack
    intro x hx da hda hwb p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [j0, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
    · simp [j4, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
      subst hda
      simp only [DataAccess.addresses, Ea.offset, Bool.false_eq_true, ↓reduceIte, hrsp1_eq, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩
      have hsp_addr : spE1 = addr (spE1.toNat + 0) := by
        rw [Nat.add_zero]; apply BitVec.eq_of_toNat_eq; simp [addr]
      rw [hsp_addr]
      simp only [show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
      exact hstkShaRng 0 (by omega) j (by omega)
    · simp [j8, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda; subst hda
      simp only [DataAccess.addresses, Ea.offset, Bool.false_eq_true, ↓reduceIte, hrsp2, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩
      rw [show (0 : Val) = 0#64 from rfl, BitVec.add_zero, haddrOff 8 (by omega)]
      exact hstkShaRng 8 (by omega) j (by omega)
    · simp [j17, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda; subst hda
      simp only [DataAccess.addresses, Ea.offset, Bool.false_eq_true, ↓reduceIte, hrsp3, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩
      rw [show (0 : Val) = 0#64 from rfl, BitVec.add_zero, haddrOff 16 (by omega)]
      exact hstkShaRng 16 (by omega) j (by omega)
    · simp [j26, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda; subst hda
      simp only [DataAccess.addresses, Ea.offset, Bool.false_eq_true, ↓reduceIte, hrsp4, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩
      rw [show (0 : Val) = 0#64 from rfl, BitVec.add_zero, haddrOff 24 (by omega)]
      exact hstkShaRng 24 (by omega) j (by omega)
    · simp [j35, fnAccessOf, fnDataAccesses, dataAccesses] at hda
    · simp [j40, fnAccessOf, fnDataAccesses] at hda; subst hda; simp at hwb
    · simp [j44, fnAccessOf, fnDataAccesses] at hda; subst hda; simp at hwb
    · simp [j49, fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset] at hda; subst hda
      have hrax8 : s8.regs.get .rax = addr (spE1.toNat + 32) := by rw [hs8, hs7]; exact hrax6'
      rw [hrax8] at hp'
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; exact hstkShaRng 32 (by omega) j hj
    · simp [j53, fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset] at hda; subst hda
      have hrax9 : s9.regs.get .rax = addr (spE1.toNat + 32) := by rw [hs9, hs8, hs7]; exact hrax6'
      rw [hrax9, addr_add_nat (spE1.toNat + 32) 16 (by rw [hspE1_nat]; omega)] at hp'
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; exact hstkShaRng 48 (by omega) j hj
    · simp [j58, fnAccessOf, fnDataAccesses, dataAccesses] at hda
    · simp [j63, fnAccessOf, fnDataAccesses] at hda; subst hda; simp at hwb
    · simp [j67, fnAccessOf, fnDataAccesses] at hda; subst hda; simp at hwb
    · simp [j72, fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset] at hda; subst hda
      have hrax13 : s13.regs.get .rax = addr (spE1.toNat + 64) := by rw [hs13, hs12]; exact hrax11'
      rw [hrax13] at hp'
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; exact hstkShaRng 64 (by omega) j hj
    · simp [j76, fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset] at hda; subst hda
      have hrax14 : s14.regs.get .rax = addr (spE1.toNat + 64) := by rw [hs14, hs13, hs12]; exact hrax11'
      rw [hrax14, addr_add_nat (spE1.toNat + 64) 16 (by rw [hspE1_nat]; omega)] at hp'
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; exact hstkShaRng 80 (by omega) j hj
    · simp [j81, fnAccessOf, fnDataAccesses, dataAccesses] at hda
    · simp [j86, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda; subst hda; simp at hwb
  have hreads_call : fnDataBytes e false [(s17, j90)] = [] := by
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, j90]
  have hwrites_call : fnDataBytes e true [(s17, j90)] = [] := by
    apply fnDataBytes_nil_of_stack
    intro x hx da hda hwb p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    simp [j90, fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
    rcases hp' with ⟨j, hj, rfl⟩
    have hsub : s17.regs.get .rsp - 8#64 = addr (rspFrame.toNat - 120) := by
      have := hrspSha'; rw [hrspSha] at this; exact this
    rw [hsub, addr_add_nat (rspFrame.toNat - 120) j (by omega)]
    apply hStackIsStack
    have hlt : rspFrame.toNat - 120 + j < 2 ^ 64 := by omega
    unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
  have hreads_post : fnDataBytes e false [(outSha, j95), (s19, j99)] = [] := by
    have hsp : [(outSha, j95), (s19, j99)] = [(outSha, j95)] ++ [(s19, j99)] := rfl
    rw [hsp, fnDataBytes_append]
    have h1 : fnDataBytes e false [(outSha, j95)] = [] := by
      simp [j95, fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]
    have h2 : fnDataBytes e false [(s19, j99)] = [] := by
      apply fnDataBytes_nil_of_stack
      intro x hx da hda _ p hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
      simp [j99, fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩
      rw [hrsp19', addr_add_nat (rspFrame.toNat - 8) j (by omega)]
      apply hStackIsStack
      have hlt : rspFrame.toNat - 8 + j < 2 ^ 64 := by omega
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    rw [h1, h2]; rfl
  have hwrites_post : fnDataBytes e true [(outSha, j95), (s19, j99)] = [] := by
    simp [j95, j99, fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]

  have hsha_reads_nil : fnDataBytes e false (observe sSha (trSha.map Prod.snd)) = [] := by
    rw [fnDataBytes_eq_dataBytes_of_scalar e false _ hScalarSha]
    have hmap : trSha.map Prod.snd = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => ev.2.1) := by
      rw [htrSha_eq, List.map_map]; rfl
    rw [hmap]; unfold dataBytes
    rw [observed_accessList hObs, flatMap_filter_dataBytes]
    apply dataWithin_events_filter_nil e false _ _ _ hdwSha
    intro p hp
    rcases hp with ⟨hinput, _⟩ | himg | hret | hstk
    · left
      unfold Crypto.X86_64.inputRegion Crypto.Baseline.Region.Contains at hinput; dsimp only at hinput
      change (sSha.regs.get .rdi).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rdi).toNat + 88 at hinput
      rw [hShaRdi, addr, BitVec.toNat_ofNat] at hinput
      dsimp [bufAddr] at hinput
      rw [Nat.mod_eq_of_lt (by rw [hspE1_nat]; omega), hspE1_nat] at hinput
      exact hStackIsStack p ⟨by omega, by omega⟩
    · right
      unfold Crypto.X86_64.imageRegion Crypto.Baseline.Region.Contains at himg; dsimp only at himg
      rw [code_iff e hTextFit]; exact ⟨by omega, by omega⟩
    · left
      unfold Crypto.Baseline.Region.Contains at hret; dsimp only at hret
      change (sSha.regs.get .rsp).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rsp).toNat + 8 at hret
      rw [hrspSha_nat] at hret; exact hStackIsStack p ⟨by omega, by omega⟩
    · left
      unfold Crypto.Baseline.Region.Contains Crypto.X86_64.frameBase at hstk; dsimp only at hstk
      change (sSha.regs.get .rsp - 504#64).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rsp - 504#64).toNat + 504 at hstk
      have hge504 : 504 ≤ (sSha.regs.get .rsp).toNat := by rw [hrspSha_nat]; omega
      rw [addr_sub_eq _ 504 hge504, hrspSha_nat] at hstk
      exact hStackIsStack p ⟨by omega, by omega⟩

  have hsha_writes_eq : fnDataBytes e true (observe sSha (trSha.map Prod.snd)) =
      ((writeAccesses (Crypto.X86_64.callEvents shaBase sSha msg)).flatMap (fun a => (toLanternDA a).addresses)).filter
        fun p => !decide (stack e p) && !decide (Contract.code e p) := by
    rw [fnDataBytes_eq_dataBytes_of_scalar e true _ hScalarSha]
    have hmap : trSha.map Prod.snd = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => ev.2.1) := by
      rw [htrSha_eq, List.map_map]; rfl
    rw [hmap]; unfold dataBytes
    rw [observed_accessList hObs, flatMap_filter_dataBytes, dataBytes_true_eq_writeAccesses]

  have hsha_writes_mem : ∀ p ∈ fnDataBytes e true (observe sSha (trSha.map Prod.snd)), Within outAddr 32 p := by
    intro p hp
    rw [fnDataBytes_eq_dataBytes_of_scalar e true _ hScalarSha] at hp
    have hmap : trSha.map Prod.snd = (Crypto.X86_64.callEvents shaBase sSha msg).map (fun ev => ev.2.1) := by
      rw [htrSha_eq, List.map_map]; rfl
    rw [hmap] at hp; unfold dataBytes at hp
    rw [observed_accessList hObs, flatMap_filter_dataBytes] at hp
    have hexcl := dataWithin_write_mem e _ _ _ hdwSha hp
    rcases hexcl with hout | hstk
    · unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Contains at hout; dsimp only at hout
      rw [hShaRsi] at hout; unfold Within
      unfold Fits at hOutFit
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : outAddr < 2 ^ 64)] at hout; exact hout
    · exfalso
      have hp' := hp
      simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at hp'
      rcases hp' with ⟨_, _, _, hnstk, _⟩
      apply hnstk
      unfold Crypto.Baseline.Region.Contains Crypto.X86_64.frameBase at hstk; dsimp only at hstk
      change (sSha.regs.get .rsp - 504#64).toNat ≤ p.toNat ∧ p.toNat < (sSha.regs.get .rsp - 504#64).toNat + 504 at hstk
      have hge504 : 504 ≤ (sSha.regs.get .rsp).toNat := by rw [hrspSha_nat]; omega
      rw [addr_sub_eq _ 504 hge504, hrspSha_nat] at hstk
      exact hStackIsStack p ⟨by omega, by omega⟩

  let refCpu : Cpu := { (default : Cpu) with
    regs := ((Regs.set default .rdi (addr (rspFrame.toNat - 104))).set .rsi (addr outAddr)).set .rsp (addr (rspFrame.toNat - 120)) }
  have hAllReads : fnDataBytes e false obs =
      (((List.range 16).map (fun j => addr (leftAddr + j)) ++
        (List.range 16).map (fun j => addr (leftAddr + 16 + j))) ++
       ((List.range 16).map (fun j => addr (rightAddr + j)) ++
        (List.range 16).map (fun j => addr (rightAddr + 16 + j)))).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
    rw [← hobs_s17, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append,
      hreads_pre, hreads_call, hsha_reads_nil, hreads_post]; simp
  have hAllWrites : fnDataBytes e true obs =
      ((writeAccesses (Crypto.X86_64.callEvents 0#64 refCpu
        ⟨88, 24, bytesAt s0.mem.read leftAddr 32 ++ bytesAt s0.mem.read rightAddr 32⟩)).flatMap
        (fun a => (toLanternDA a).addresses)).filter
        (fun p => !decide (stack e p) && !decide (Contract.code e p)) := by
    rw [← hobs_s17, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append,
      hwrites_pre, hwrites_call, hsha_writes_eq, hwrites_post]
    simp only [List.nil_append, List.append_nil]
    have hrdi_eq : sSha.regs.get .rdi = refCpu.regs.get .rdi := by
      rw [hShaRdi]; dsimp [bufAddr, refCpu]
      rw [hspE1_nat, show rspFrame.toNat - 112 + 8 = rspFrame.toNat - 104 by omega]
      simp
    have hwa := writeAccesses_callEvents_indep_base shaBase 0#64 sSha refCpu msg
      ⟨88, 24, bytesAt s0.mem.read leftAddr 32 ++ bytesAt s0.mem.read rightAddr 32⟩
      (by rw [hrspSha']; simp [refCpu]) hrdi_eq
      (by rw [hShaRsi]; simp [refCpu]) hmsgOff (by rw [hmsgBytesSz]; simp only [ByteArray.size_append, bytesAt_size])
    rw [hwa]
  have hwrites_in : ∀ p ∈ fnDataBytes e true obs, Within outAddr 32 p := by
    intro p hp
    rw [← hobs_s17, fnDataBytes_append, fnDataBytes_append, fnDataBytes_append,
      hwrites_pre, hwrites_call, hwrites_post] at hp
    simp only [List.nil_append, List.append_nil] at hp
    exact hsha_writes_mem p hp

  have hcalls_pre : calls e (observe s0 (trPre.map Prod.snd)) = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx; rw [hobsPre_eq] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hcalls_call : calls e [(s17, j90)] = ["crypto_sha256"] := by
    have hcn : callName e s17 j90 = some "crypto_sha256" := by
      unfold callName; dsimp [j90]
      rw [show s17.rip + BitVec.ofNat 64 5 + e1Disp = shaBase from hcallTarget, hCalleeSha]
    simp [calls, hcn]
  have hcalls_sha : calls e (observe sSha (trSha.map Prod.snd)) = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    have hsnd := observe_mem_snd hx; rw [List.mem_map] at hsnd
    rcases hsnd with ⟨p, hp, hpeq⟩; rw [← hpeq]; exact resSha.noCalls p hp
  have hcalls_post : calls e [(outSha, j95), (s19, j99)] = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  have hAllCalls : calls e obs = ["crypto_sha256"] := by
    rw [← hobs_s17, calls_append, calls_append, calls_append, hcalls_pre, hcalls_call, hcalls_sha, hcalls_post]
    simp

  have hsp_bounds : ∀ x ∈ obs, (BitVec.ofNat 64 rspFrame.toNat - x.1.regs.get .rsp).toNat ≤ 624 ∧
      (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat := by
    have hsp_frame_eq : ∀ u : Val, u.toNat ≤ rspFrame.toNat → rspFrame.toNat - u.toNat ≤ 624 →
        (BitVec.ofNat 64 rspFrame.toNat - u).toNat ≤ 624 ∧ u.toNat ≤ rspFrame.toNat := by
      intro u hu1 hu2
      have hsub : (BitVec.ofNat 64 rspFrame.toNat - u).toNat = rspFrame.toNat - u.toNat := by
        have hflt : rspFrame.toNat < 2 ^ 64 := by omega
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hflt]
        have : 2 ^ 64 - u.toNat + rspFrame.toNat = 2 ^ 64 + (rspFrame.toNat - u.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      exact ⟨by rw [hsub]; exact hu2, hu1⟩
    intro x hx; rw [← hobs_s17] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · rw [hobsPre_eq] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact hsp_frame_eq _ (by rw [hsp0_nat]; omega) (by rw [hsp0_nat]; omega)
          · exact hsp_frame_eq _ (by rw [hrsp1_eq, hspE1_nat]; omega) (by rw [hrsp1_eq, hspE1_nat]; omega)
          · exact hsp_frame_eq _ (by rw [hrsp2, hspE1_nat]; omega) (by rw [hrsp2, hspE1_nat]; omega)
          · exact hsp_frame_eq _ (by rw [hrsp3, hspE1_nat]; omega) (by rw [hrsp3, hspE1_nat]; omega)
          · exact hsp_frame_eq _ (by rw [hrsp4, hspE1_nat]; omega) (by rw [hrsp4, hspE1_nat]; omega)
          · exact hsp_frame_eq _ (by rw [hrsp5, hspE1_nat]; omega) (by rw [hrsp5, hspE1_nat]; omega)
          · exact hsp_frame_eq _ (by rw [hrsp6, hspE1_nat]; omega) (by rw [hrsp6, hspE1_nat]; omega)
          · exact hsp_frame_eq _ (by rw [show s7.regs.get .rsp = spE1 from by rw [hs7]; exact hrsp6, hspE1_nat]; omega)
              (by rw [show s7.regs.get .rsp = spE1 from by rw [hs7]; exact hrsp6, hspE1_nat]; omega)
          · exact hsp_frame_eq _ (by rw [show s8.regs.get .rsp = spE1 from by rw [hs8, hs7]; exact hrsp6, hspE1_nat]; omega)
              (by rw [show s8.regs.get .rsp = spE1 from by rw [hs8, hs7]; exact hrsp6, hspE1_nat]; omega)
          · exact hsp_frame_eq _ (by rw [show s9.regs.get .rsp = spE1 from by rw [hs9, hs8, hs7]; exact hrsp6, hspE1_nat]; omega)
              (by rw [show s9.regs.get .rsp = spE1 from by rw [hs9, hs8, hs7]; exact hrsp6, hspE1_nat]; omega)
          · exact hsp_frame_eq _ (by rw [hrsp10, hspE1_nat]; omega) (by rw [hrsp10, hspE1_nat]; omega)
          · exact hsp_frame_eq _ (by rw [hrsp11, hspE1_nat]; omega) (by rw [hrsp11, hspE1_nat]; omega)
          · exact hsp_frame_eq _ (by rw [show s12.regs.get .rsp = spE1 from by rw [hs12]; exact hrsp11, hspE1_nat]; omega)
              (by rw [show s12.regs.get .rsp = spE1 from by rw [hs12]; exact hrsp11, hspE1_nat]; omega)
          · exact hsp_frame_eq _ (by rw [show s13.regs.get .rsp = spE1 from by rw [hs13, hs12]; exact hrsp11, hspE1_nat]; omega)
              (by rw [show s13.regs.get .rsp = spE1 from by rw [hs13, hs12]; exact hrsp11, hspE1_nat]; omega)
          · exact hsp_frame_eq _ (by rw [show s14.regs.get .rsp = spE1 from by rw [hs14, hs13, hs12]; exact hrsp11, hspE1_nat]; omega)
              (by rw [show s14.regs.get .rsp = spE1 from by rw [hs14, hs13, hs12]; exact hrsp11, hspE1_nat]; omega)
          · exact hsp_frame_eq _ (by rw [hrsp15, hspE1_nat]; omega) (by rw [hrsp15, hspE1_nat]; omega)
          · exact hsp_frame_eq _ (by rw [hrsp16, hspE1_nat]; omega) (by rw [hrsp16, hspE1_nat]; omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rw [hx, hrsp17]
          exact hsp_frame_eq _ (by rw [hspE1_nat]; omega) (by rw [hspE1_nat]; omega)
      · have hmem_sp : x.1.regs.get .rsp ∈ Crypto.X86_64.stackTrace (trSha.map Prod.snd) sSha := by
          rw [stackTrace_eq_observe_rsp]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
        rw [htr_eq_sc] at hmem_sp
        obtain ⟨used, hused, heq⟩ := hSc.stackBound _ hmem_sp
        rw [heq, hrspSha']
        have hnat : (addr (rspFrame.toNat - 120) - BitVec.ofNat 64 used).toNat = rspFrame.toNat - 120 - used := by
          rw [addr_sub_eq _ used (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
            addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hsp_frame_eq _ (by rw [hnat]; omega) (by rw [hnat]; omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hsp_frame_eq _ (by rw [houtRsp, hspE1_nat]; omega) (by rw [houtRsp, hspE1_nat]; omega)
      · exact hsp_frame_eq _ (by rw [hrsp19', addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [hrsp19', addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)

  have hAllSteps : trFull.length = 20 + Crypto.X86_64.callSteps 64 := by
    simp only [trFull, trPre, trPost, List.length_append, List.length_cons, List.length_nil]
    rw [resSha.steps, hblBytes]; simp only [ByteArray.size_append, bytesAt_size]
    rw [show (32 + 32 : Nat) = 64 from rfl]; omega

  have hdigest : HoldsBytes f.mem.read outAddr
      (hashPairBytes (bytesAt s0.mem.read leftAddr 32) (bytesAt s0.mem.read rightAddr 32)) := by
    rw [hmemf, hmem19]
    have hd := resSha.digest
    rw [hblBytes] at hd
    exact hd

  have hframe : ∀ p, ¬Within outAddr 32 p → ¬Within (rspFrame.toNat - 624) 624 p →
      f.mem.read p = s0.mem.read p := by
    intro p hnw hns
    have hn_shaStack : ¬Within (rspFrame.toNat - 624) 512 p := fun ⟨h1, h2⟩ => hns ⟨h1, by omega⟩
    have hn_ret : ¬Within (rspFrame.toNat - 120) 8 p := fun ⟨h1, h2⟩ => hns ⟨by omega, by omega⟩
    have hn_st : ∀ off, off ≤ 88 → ¬Within (spE1.toNat + off) 8 p := fun off hoff ⟨h1, h2⟩ =>
      hns (by rw [hspE1_nat] at h1 h2; exact ⟨by omega, by omega⟩)
    rw [hmemf, hmem19, houtPres_outside p hnw hn_shaStack, hSha_pres_buf p hn_ret,
        hmem16, show s15.mem = memR2 from by rw [hs15], hmemR2, hmemR1,
        writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ (hn_st 88 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 80 (by omega)) _ (hn_st 80 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 72 (by omega)) _ (hn_st 72 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 64 (by omega)) _ (hn_st 64 (by omega)),
        hmem11, show s10.mem = memL2 from by rw [hs10], hmemL2, hmemL1,
        writeMem_q_unchanged _ _ _ (hfitOff 56 (by omega)) _ (hn_st 56 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 48 (by omega)) _ (hn_st 48 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 40 (by omega)) _ (hn_st 40 (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 32 (by omega)) _ (hn_st 32 (by omega)),
        hmem6, hmem5', writeMem_q_unchanged _ _ _ (hfitOff 24 (by omega)) _ (hn_st 24 (by omega)),
        hmem4', writeMem_q_unchanged _ _ _ (hfitOff 16 (by omega)) _ (hn_st 16 (by omega)),
        hmem3', writeMem_q_unchanged _ _ _ (hfitOff 8 (by omega)) _ (hn_st 8 (by omega)),
        hmem2', writeMem_q_unchanged _ _ _ (hfitOff 0 (by omega)) _ (hn_st 0 (by omega))]

  have hrsp_final : f.regs.get .rsp = rspFrame := by
    rw [hrspf, hrsp19']
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, addr, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hbounds_out : ∀ x ∈ obs, (rspFrame.toNat - x.1.regs.get .rsp).toNat ≤ 624 ∧
      (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat := by
    intro x hx
    simpa [hrspFrame_eq] using hsp_bounds x hx

  refine ⟨f, trFull,
    { run := hrunFull
      closed := hclFull
      closesAppend := hclApp
      live := hlivef
      rip := hripf
      rsp := hrsp_final
      rax := by rw [hrgf .rax (by decide), hrg19 .rax (by decide), resSha.status]; rfl
      df := (congrArg Flags.df hflf).trans (hdf19.trans houtDf)
      calleeSaved := fun g hg => by
        have hne_rsp : g ≠ .rsp := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have hne_rsi : g ≠ .rsi := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have hne_rdi : g ≠ .rdi := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have hne_rax : g ≠ .rax := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [hrgf g hne_rsp, hrg19 g hne_rsp, resSha.calleeSaved g hg,
          hrgSha g hne_rsp, hrg17 g hne_rsi, hrg16 g hne_rdi,
          show s15.regs.get g = s11.regs.get g from by rw [hs15, hs14, hs13, hs12],
          hrg11 g hne_rax,
          show s10.regs.get g = s6.regs.get g from by rw [hs10, hs9, hs8, hs7],
          hrg6 g hne_rax, hrg5_all, hrg4_all, hrg3_all, hrg2_all, hrg1 g hne_rsp]
      digest := hdigest
      frame := hframe
      reads := hAllReads
      writes := hAllWrites
      writes_in := hwrites_in
      calls := hAllCalls
      stackBound := hbounds_out
      steps := hAllSteps }⟩


private def copyDigest (mem : Mem) (src dst : Nat) : Mem :=
  let m0 := mem.writeSize .q (addr dst) (mem.readSize .q (addr src))
  let m1 := m0.writeSize .q (addr (dst + 8)) (mem.readSize .q (addr (src + 8)))
  let m2 := m1.writeSize .q (addr (dst + 16)) (mem.readSize .q (addr (src + 16)))
  m2.writeSize .q (addr (dst + 24)) (mem.readSize .q (addr (src + 24)))

private theorem copyDigest_frame (mem : Mem) (src dst : Nat) (hfit : Fits dst 32)
    (p : Val) (hp : ¬Within dst 32 p) : (copyDigest mem src dst).read p = mem.read p := by
  unfold Fits at hfit
  have away (off : Nat) (ho : off ≤ 24) : ¬Within (dst + off) 8 p := by
    unfold Within at hp ⊢
    omega
  unfold copyDigest
  rw [writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (away 24 (by decide)),
      writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (away 16 (by decide)),
      writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (away 8 (by decide)),
      writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (by simpa using away 0 (by decide))]

set_option maxHeartbeats 1000000 in
private theorem copyDigest_byte (mem : Mem) (src dst : Nat)
    (hs : Fits src 32) (hd : Fits dst 32) (j : Nat) (hj : j < 32) :
    (copyDigest mem src dst).read (addr (dst + j)) = mem.read (addr (src + j)) := by
  unfold Fits at hs hd
  have away (off : Nat) (h : j < off ∨ off + 8 ≤ j) :
      ¬Within (dst + off) 8 (addr (dst + j)) := by
    unfold Within
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dst + j < 2 ^ 64)]
    omega
  have copyWord (m : Mem) (off : Nat) (ho : off ≤ 24) (hj0 : off ≤ j) (hj1 : j < off + 8) :
      (m.writeSize .q (addr (dst + off)) (mem.readSize .q (addr (src + off)))).read (addr (dst + j)) =
        mem.read (addr (src + j)) := by
    have hdst : dst + j = (dst + off) + (j - off) := by omega
    have hsrc : (src + off) + (j - off) = src + j := by omega
    conv_lhs => rw [hdst]
    rw [writeMem_q_inside _ _ _ (by unfold Fits; omega) _ (by omega)]
    change (((mem.readN (addr (src + off)) 8) >>> (8 * (j - off))).setWidth 8) = _
    rw [readN_getByte _ _ (by unfold Fits; omega) _ (by omega), hsrc]
  unfold copyDigest
  by_cases h8 : j < 8
  · rw [writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (away 24 (by omega)),
        writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (away 16 (by omega)),
        writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (away 8 (by omega))]
    simpa using copyWord mem 0 (by decide) (Nat.zero_le j) (by omega)
  by_cases h16 : j < 16
  · rw [writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (away 24 (by omega)),
        writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (away 16 (by omega))]
    exact copyWord _ 8 (by decide) (by omega) (by omega)
  by_cases h24 : j < 24
  · rw [writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (away 24 (by omega))]
    exact copyWord _ 16 (by decide) (by omega) (by omega)
  exact copyWord _ 24 (by decide) (by omega) (by omega)

private structure DigestCopy (e : Env) (s f : Cpu) (tr : List (Val × Instr))
    (rsp : Val) (pc dst : Nat) : Prop where
  run : Run e.fetch s tr f
  flat : ∀ p ∈ tr, isReturn p.2 = false ∧ isCall p.2 = false
  live : f.ms = none
  rip : f.rip = e.base + BitVec.ofNat 64 (pc + 24)
  regs : f.regs = s.regs
  flags : f.flags = s.flags
  mem : f.mem = copyDigest s.mem (rsp.toNat + 96) (rsp.toNat + dst)
  data : ∀ w, fnDataBytes e w (observe s (tr.map Prod.snd)) = []
  calls : calls e (observe s (tr.map Prod.snd)) = []
  stack : ∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = rsp
  length : tr.length = 4

set_option maxHeartbeats 1000000 in
private theorem run_digest_copy (e : Env) (s : Cpu) (rsp : Val) (pc dst : Nat)
    (hl : s.ms = none) (hr : s.regs.get .rsp = rsp)
    (hpc : s.rip = e.base + BitVec.ofNat 64 pc)
    (hfit : rsp.toNat + 128 ≤ 2 ^ 64) (hdst : dst ≤ 96)
    (hstack : ∀ p, Within rsp.toNat 128 p → stack e p)
    (hfetch : ∀ u off i, u.rip = e.base + BitVec.ofNat 64 (pc + off) →
      (∀ p, ¬Within (rsp.toNat + dst) 32 p → u.mem.read p = s.mem.read p) →
      (off = 0 ∧ i = slotLoad .x0 96 ∨ off = 6 ∧ i = slotLoad .x1 112 ∨
       off = 12 ∧ i = slotStore .x0 dst ∨ off = 18 ∧ i = slotStore .x1 (dst + 16)) →
      e.fetch u = some i) :
    ∃ f tr, DigestCopy e s f tr rsp pc dst := by
  let lo0 := s.mem.readSize .q (addr (rsp.toNat + 96))
  let hi0 := s.mem.readSize .q (addr (rsp.toNat + 104))
  let lo1 := s.mem.readSize .q (addr (rsp.toNat + 112))
  let hi1 := s.mem.readSize .q (addr (rsp.toNat + 120))
  let pack (lo hi : Val) := hi.setWidth 128 <<< 64 ||| lo.setWidth 128
  let m1 := (s.mem.writeSize .q (addr (rsp.toNat + dst)) lo0).writeSize .q
    (addr (rsp.toNat + dst + 8)) hi0
  have addRsp (off : Nat) (h : off < 128) : rsp + BitVec.ofNat 64 off = addr (rsp.toNat + off) := by
    rw [← show addr rsp.toNat = rsp from by apply BitVec.eq_of_toNat_eq; simp [addr]]
    simp only [addr_add_any, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt rsp.isLt]
  have ea (u : Cpu) (hu : u.regs.get .rsp = rsp) (off : Nat) (ho : off < 128) :
      Ea.addr { base := some .rsp, disp := BitVec.ofNat 64 off } u (u.rip + 6#64) =
        addr (rsp.toNat + off) := by
    simpa [Ea.addr, Ea.offset, hu] using addRsp off ho
  have add8 (n : Nat) : addr n + (8 : Val) = addr (n + 8) := by
    exact addr_add_any n 8
  have addPC (off : Nat) :
      e.base + BitVec.ofNat 64 (pc + off) + 6#64 = e.base + BitVec.ofNat 64 (pc + off + 6) := by
    rw [BitVec.ofNat_add (x := pc + off) (y := 6), BitVec.ofNat_add (x := pc) (y := off), BitVec.add_assoc]
  have hfitDst : Fits (rsp.toNat + dst) 32 := by unfold Fits; omega
  have hpres1 (p : Val) (hp : ¬Within (rsp.toNat + dst) 32 p) : m1.read p = s.mem.read p := by
    unfold m1
    rw [writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (by unfold Within at hp ⊢; omega),
        writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (by unfold Within at hp ⊢; omega)]
  obtain ⟨s1, hs1Raw⟩ : ∃ u, u = X86.step (slotLoad .x0 96) s := ⟨_, rfl⟩
  have hs1 : s1 = { s with
      xmm := s.xmm.set .x0 (pack lo0 hi0)
      rip := e.base + BitVec.ofNat 64 (pc + 6) } := by
    rw [hs1Raw, slotLoad, step_vload_dqu _ _ hl rfl]
    rw [ea s hr 96 (by decide), hpc, ← Nat.add_zero pc, addPC]
    rw [Nat.add_zero]
    unfold Cpu.readMem128 Cpu.readMem lo0 hi0 pack
    rw [add8]
  have hl1 : s1.ms = none := by rw [hs1]; exact hl
  have hr1 : s1.regs.get .rsp = rsp := by rw [hs1]; exact hr
  obtain ⟨s2, hs2Raw⟩ : ∃ u, u = X86.step (slotLoad .x1 112) s1 := ⟨_, rfl⟩
  have hs2 : s2 = { s1 with
      xmm := s1.xmm.set .x1 (pack lo1 hi1)
      rip := e.base + BitVec.ofNat 64 (pc + 12) } := by
    rw [hs2Raw, slotLoad, step_vload_dqu _ _ hl1 rfl]
    have hpc1 : s1.rip = e.base + BitVec.ofNat 64 (pc + 6) := by rw [hs1]
    have hm1 : s1.mem = s.mem := by rw [hs1]
    rw [ea s1 hr1 112 (by decide), hpc1, addPC]
    have hread : s1.readMem128 (addr (rsp.toNat + 112)) = s.readMem128 (addr (rsp.toNat + 112)) := by
      unfold Cpu.readMem128 Cpu.readMem
      rw [hm1]
    rw [hread]
    unfold Cpu.readMem128 Cpu.readMem lo1 hi1 pack
    rw [add8]
  have hl2 : s2.ms = none := by rw [hs2]; exact hl1
  have hr2 : s2.regs.get .rsp = rsp := by rw [hs2]; exact hr1
  obtain ⟨s3, hs3Raw⟩ : ∃ u, u = X86.step (slotStore .x0 dst) s2 := ⟨_, rfl⟩
  have hs3 : s3 = { s2 with mem := m1, rip := e.base + BitVec.ofNat 64 (pc + 18) } := by
    rw [hs3Raw, slotStore, step_vstore_dqu _ _ hl2 rfl]
    change { s2.writeMem128 _ (s2.getXmm .x0) with rip := s2.rip + 6#64 } = _
    rw [ea s2 hr2 dst (by omega)]
    have hx : s2.getXmm .x0 = pack lo0 hi0 := by
      rw [hs2, hs1]
      change ((s.xmm.set .x0 (pack lo0 hi0)).set .x1 (pack lo1 hi1)).get .x0 = _
      rw [Xmms.get_set_ne _ _ _ _ (by decide), Xmms.get_set_same]
    have hp : s2.rip + 6#64 = e.base + BitVec.ofNat 64 (pc + 18) := by
      rw [hs2]; exact addPC 12
    rw [hx, hp]
    unfold Cpu.writeMem128 Cpu.writeMem m1 pack
    rw [add8, xmm_lo64, xmm_hi64]
    have hm : s2.mem = s.mem := by rw [hs2, hs1]
    rw [hm]
  have hl3 : s3.ms = none := by rw [hs3]; exact hl2
  have hr3 : s3.regs.get .rsp = rsp := by rw [hs3]; exact hr2
  obtain ⟨f, hfRaw⟩ : ∃ u, u = X86.step (slotStore .x1 (dst + 16)) s3 := ⟨_, rfl⟩
  have hf : f = { s3 with
      mem := copyDigest s.mem (rsp.toNat + 96) (rsp.toNat + dst)
      rip := e.base + BitVec.ofNat 64 (pc + 24) } := by
    rw [hfRaw, slotStore, step_vstore_dqu _ _ hl3 rfl]
    change { s3.writeMem128 _ (s3.getXmm .x1) with rip := s3.rip + 6#64 } = _
    rw [ea s3 hr3 (dst + 16) (by omega)]
    have hx : s3.getXmm .x1 = pack lo1 hi1 := by
      rw [hs3, hs2]
      change (s1.xmm.set .x1 (pack lo1 hi1)).get .x1 = _
      rw [Xmms.get_set_same]
    have hp : s3.rip + 6#64 = e.base + BitVec.ofNat 64 (pc + 24) := by
      rw [hs3]; exact addPC 18
    rw [hx, hp]
    unfold Cpu.writeMem128 Cpu.writeMem copyDigest pack
    rw [add8, xmm_lo64, xmm_hi64]
    have hm : s3.mem = m1 := by rw [hs3]
    rw [hm]
    rfl
  let tr := [(s.rip, slotLoad .x0 96), (s1.rip, slotLoad .x1 112),
    (s2.rip, slotStore .x0 dst), (s3.rip, slotStore .x1 (dst + 16))]
  have hobs : observe s (tr.map Prod.snd) =
      [(s, slotLoad .x0 96), (s1, slotLoad .x1 112),
        (s2, slotStore .x0 dst), (s3, slotStore .x1 (dst + 16))] := by
    simp only [tr, List.map_cons, List.map_nil, observe, ← hs1Raw, ← hs2Raw, ← hs3Raw]
  have run : Run e.fetch s tr f := by
    have h0 := hfetch s 0 (slotLoad .x0 96) (by simpa using hpc) (fun _ _ => rfl) (Or.inl ⟨rfl, rfl⟩)
    have h1 := hfetch s1 6 (slotLoad .x1 112) (by rw [hs1])
      (fun _ _ => by rw [hs1]) (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h2 := hfetch s2 12 (slotStore .x0 dst) (by rw [hs2])
      (fun _ _ => by rw [hs2, hs1]) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h3 := hfetch s3 18 (slotStore .x1 (dst + 16)) (by rw [hs3])
      (fun p hp => by rw [hs3]; exact hpres1 p hp) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    exact .step hl h0 (hs1Raw ▸ .step hl1 h1 (hs2Raw ▸
      .step hl2 h2 (hs3Raw ▸ .step hl3 h3 (hfRaw ▸ .nil f))))
  refine ⟨f, tr, ⟨run, ?_, by rw [hf]; exact hl3, by rw [hf],
    by rw [hf, hs3, hs2, hs1], by rw [hf, hs3, hs2, hs1], by rw [hf],
    ?_, ?_, ?_, rfl⟩⟩
  · intro p hp
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · intro w
    rw [hobs]
    apply fnDataBytes_nil_of_stack
    have inside (u : Cpu) (hu : u.regs.get .rsp = rsp) (off : Nat) (ho : off ≤ 112)
        (isWrite : Bool) (p : Val) (hp : p ∈ (DataAccess.mk isWrite
          (Ea.addr { base := some .rsp, disp := BitVec.ofNat 64 off } u (u.rip + 6#64)) 16).addresses) :
        stack e p := by
      rw [ea u hu off (by omega)] at hp
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩
      rw [addr_add_any]
      exact hstack _ (by unfold Within; simp only [addr, BitVec.toNat_ofNat]; omega)
    intro x hx da hda _ p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp [fnAccessOf, fnDataAccesses, slotLoad] at hda
      subst da
      exact inside s hr 96 (by decide) false p hp
    · simp [fnAccessOf, fnDataAccesses, slotLoad] at hda
      subst da
      exact inside s1 hr1 112 (by decide) false p hp
    · simp [fnAccessOf, fnDataAccesses, slotStore] at hda
      subst da
      exact inside s2 hr2 dst (by omega) true p hp
    · simp [fnAccessOf, fnDataAccesses, slotStore] at hda
      subst da
      exact inside s3 hr3 (dst + 16) (by omega) true p hp
  · rw [hobs]
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  · intro x hx
    rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hr
    · exact hr1
    · exact hr2
    · exact hr3

/-! ## Prologue, Loop, Epilogue & Main Proofs -/

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Lantern.Proofs.X86_64.Contract.stack e p) && !decide (Contract.code e p)

private def iterReads (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Nat) :
    List Lantern.Reference.Address :=
  if (countAt m a.tree >>> h) % 2 = 1 then
    ((List.range 16).map (fun j => addr (a.tree + 8 + 32 * h + j)) ++
     (List.range 16).map (fun j => addr (a.tree + 8 + 32 * h + 16 + j))).filter (pubFilter e)
  else []

private def loopReads (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → List Lantern.Reference.Address
  | _, 0 => []
  | h, rem + 1 => iterReads e m a h ++ loopReads e m a (h + 1) rem

private def iterSteps (m : Lantern.Reference.Memory) (a : Args) (h : Nat) : Nat :=
  24 + (if (countAt m a.tree >>> h) % 2 = 1 then 0 else 2) + 2 * (20 + Crypto.X86_64.callSteps 64)

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat
  | _, 0 => 0
  | h, rem + 1 => iterSteps m a h + loopSteps m a (h + 1) rem

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ rem h, loopSteps m a h rem ≤ rem * (26 + 2 * (20 + Crypto.X86_64.callSteps 64))
  | 0, _ => Nat.le_refl 0
  | rem + 1, h => by
    unfold loopSteps iterSteps
    have ih := loopSteps_le m a rem (h + 1)
    by_cases hodd : (countAt m a.tree >>> h) % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hmul : 2 * (20 + Crypto.X86_64.callSteps 64) =
          (20 + Crypto.X86_64.callSteps 64) + (20 + Crypto.X86_64.callSteps 64) := Nat.two_mul _
      rw [hmul] at ih ⊢; rw [Nat.succ_mul]; omega
    · simp only [hodd, ↓reduceIte]
      have hmul : 2 * (20 + Crypto.X86_64.callSteps 64) =
          (20 + Crypto.X86_64.callSteps 64) + (20 + Crypto.X86_64.callSteps 64) := Nat.two_mul _
      rw [hmul] at ih ⊢; rw [Nat.succ_mul]; omega

private theorem countAt_div_pow (m : Lantern.Reference.Memory) (treeAddr : Nat) :
    ∀ h, (loopRun m treeAddr h).2.2 = countAt m treeAddr / 2 ^ h
  | 0 => by simp [loopRun]
  | h + 1 => by
    unfold loopRun loopStep
    dsimp only
    rw [countAt_div_pow m treeAddr h, Nat.div_div_eq_div_mul, ← Nat.pow_succ]

private theorem countAt_congr (m1 m2 : Lantern.Reference.Memory) (a : Args)
    (heq : ∀ p, Within a.tree 1032 p → m1 p = m2 p) (hfit : Fits a.tree 1032) :
    countAt m1 a.tree = countAt m2 a.tree := by
  unfold countAt
  suffices h : ∀ w ≤ 8, ∀ off, off + w ≤ 8 → readLE m1 (a.tree + off) w = readLE m2 (a.tree + off) w from
    h 8 (Nat.le_refl 8) 0 (by omega)
  intro w hw off hoff
  induction w generalizing off with
  | zero => rfl
  | succ w ih =>
    unfold readLE
    have hbyte : byteAt m1 (a.tree + off) = byteAt m2 (a.tree + off) := by
      apply UInt8.eq_of_toBitVec_eq
      change m1 (addr (a.tree + off)) = m2 (addr (a.tree + off))
      rw [← addr_add_nat a.tree off (by unfold Fits at hfit; omega)]
      exact heq _ (within_of_add hfit (by omega))
    have ih' := ih (by omega) (off + 1) (by omega)
    simp only [Nat.add_assoc] at ih' ⊢
    rw [hbyte, ih']

private theorem bytesAt_congr (m1 m2 : Lantern.Reference.Memory) (a n : Nat)
    (heq : ∀ j < n, m1 (addr (a + j)) = m2 (addr (a + j))) :
    bytesAt m1 a n = bytesAt m2 a n := by
  unfold bytesAt
  apply congrArg ByteArray.mk
  apply Array.ext
  · simp
  · intro i hi1 hi2
    have hi : i < n := by simpa using hi1
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
    apply UInt8.eq_of_toBitVec_eq
    exact heq i hi

private theorem loopRun_congr (m1 m2 : Lantern.Reference.Memory) (a : Args)
    (heq : ∀ p, Within a.tree 1032 p → m1 p = m2 p) (hfit : Fits a.tree 1032) :
    ∀ h ≤ 32, loopRun m1 a.tree h = loopRun m2 a.tree h
  | 0, _ => by simp [loopRun, countAt_congr m1 m2 a heq hfit]
  | h + 1, hle => by
    unfold loopRun loopStep
    rw [loopRun_congr m1 m2 a heq hfit h (by omega)]
    have hb : bytesAt m1 (a.tree + 8 + 32 * h) 32 = bytesAt m2 (a.tree + 8 + 32 * h) 32 := by
      apply bytesAt_congr; intro j hj
      rw [show a.tree + 8 + 32 * h + j = a.tree + (8 + 32 * h + j) by omega,
          ← addr_add_nat a.tree (8 + 32 * h + j) (by unfold Fits at hfit; omega)]
      exact heq _ (within_of_add hfit (by omega))
    rw [hb]

private theorem iterReads_within (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Nat)
    (hh : h < 32) (hfit : Fits a.tree 1032) :
    ∀ p ∈ iterReads e m a h, Within a.tree 1032 p := by
  intro p hp
  unfold iterReads at hp
  split at hp
  · rw [List.mem_filter] at hp
    simp only [List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp.1 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [show a.tree + 8 + 32 * h + j = a.tree + (8 + 32 * h + j) by omega,
          ← addr_add_any a.tree (8 + 32 * h + j)]
      exact within_of_add hfit (by omega)
    · rw [show a.tree + 8 + 32 * h + 16 + j = a.tree + (8 + 32 * h + 16 + j) by omega,
          ← addr_add_any a.tree (8 + 32 * h + 16 + j)]
      exact within_of_add hfit (by omega)
  · simp at hp

private theorem loopReads_within (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.tree 1032) :
    ∀ rem h, h + rem ≤ 32 → ∀ p ∈ loopReads e m a h rem, Within a.tree 1032 p
  | 0, _, _, _, hp => by simp [loopReads] at hp
  | rem + 1, h, hle, p, hp => by
    unfold loopReads at hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact iterReads_within e m a h (by omega) hfit p hp1
    · exact loopReads_within e m a hfit rem (h + 1) (by omega) p hp2

private structure LoopInv (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (rspFrame : Val) (memRef : Mem) (h : Nat) (s : Cpu) : Prop where
  live : s.ms = none
  rip : s.rip = e.base + 68#64
  rsp : s.regs.get .rsp = rspFrame
  r12 : s.regs.get .r12 = addr a.tree
  r13 : s.regs.get .r13 = addr a.out
  df : s.flags.df = false
  sizeSlot : s.mem.readSize .q rspFrame = BitVec.ofNat 64 (loopRun m a.tree h).2.2
  heightSlot : s.mem.readSize .q (rspFrame + 8#64) = BitVec.ofNat 64 h
  nodeBytes : HoldsBytes s.mem.read (rspFrame.toNat + 32) (loopRun m a.tree h).1
  zeroBytes : HoldsBytes s.mem.read (rspFrame.toNat + 64) (loopRun m a.tree h).2.1
  pres : ∀ p, ¬Within rspFrame.toNat 128 p → ¬Within (rspFrame.toNat - 624) 624 p →
    s.mem.read p = memRef.read p

set_option maxHeartbeats 1200000 in
private theorem run_prologue
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (disp0 disp1 disp2 e1Base shaBase rspFrame : Val)
    (hTextFit : e.base.toNat + e.textSize ≤ 2 ^ 64)
    (hBaseE1 : e.base.toNat + 267 ≤ e1Base.toNat)
    (hE1Sha : e1Base.toNat + 100 ≤ shaBase.toNat)
    (hShaText : shaBase.toNat + Crypto.X86_64.image.size ≤ e.base.toNat + e.textSize)
    (hFetchEq : e.fetch = combinedFetch disp0 disp1 disp2 (shaBase - (e1Base + 95#64)) e.base e1Base shaBase)
    (hLoadC : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base e.cpu.mem)
    (hLoadE1 : bytesLoaded (e1Bytes (shaBase - (e1Base + 95#64))) e1Base e.cpu.mem)
    (hLoadS : Crypto.X86_64.ImageLoaded shaBase e.cpu.mem)
    (hlive0 : e.cpu.ms = none) (hrip0 : e.cpu.rip = e.base) (hdf0 : e.cpu.flags.df = false)
    (_hrsp0_eq : e.cpu.regs.get .rsp - 184#64 = rspFrame)
    (hStackBound : 624 ≤ rspFrame.toNat ∧ rspFrame.toNat + 192 ≤ 2 ^ 64)
    (hRspFits : (e.cpu.regs.get .rsp).toNat = rspFrame.toNat + 184)
    (hrdi0 : e.cpu.regs.get .rdi = addr a.tree) (hrsi0 : e.cpu.regs.get .rsi = addr a.out)
    (hmemEq : ∀ p, e.cpu.mem.read p = m p)
    (hTreeFit : Fits a.tree 1032)
    (hStackIsStack : ∀ p, Within (rspFrame.toNat - 624) 816 p → stack e p)
    (hStackNotCode : ∀ p, Within (rspFrame.toNat - 624) 816 p → ¬Contract.code e p)
    (hTreeNotStack : ∀ p, Within a.tree 1032 p → ¬Within (rspFrame.toNat - 624) 816 p) :
    ∃ sLoop trPro,
      Run e.fetch e.cpu trPro sLoop ∧
      (∀ p ∈ trPro, isReturn p.2 = false ∧ isCall p.2 = false) ∧
      LoopInv e m a rspFrame sLoop.mem 0 sLoop ∧
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base sLoop.mem ∧
      bytesLoaded (e1Bytes (shaBase - (e1Base + 95#64))) e1Base sLoop.mem ∧
      Crypto.X86_64.ImageLoaded shaBase sLoop.mem ∧
      (∀ p, Within a.tree 1032 p → sLoop.mem.read p = m p) ∧
      sLoop.mem.readSize .q (rspFrame + 176#64) = e.cpu.regs.get .rbx ∧
      sLoop.mem.readSize .q (rspFrame + 168#64) = e.cpu.regs.get .rbp ∧
      sLoop.mem.readSize .q (rspFrame + 160#64) = e.cpu.regs.get .r12 ∧
      sLoop.mem.readSize .q (rspFrame + 152#64) = e.cpu.regs.get .r13 ∧
      sLoop.mem.readSize .q (rspFrame + 144#64) = e.cpu.regs.get .r14 ∧
      sLoop.mem.readSize .q (rspFrame + 136#64) = e.cpu.regs.get .r15 ∧
      (∀ p, ¬Within rspFrame.toNat 184 p → sLoop.mem.read p = e.cpu.mem.read p) ∧
      fnDataBytes e false (observe e.cpu (trPro.map Prod.snd)) =
        ((List.range 8).map (fun j => addr (a.tree + j))).filter (pubFilter e) ∧
      fnDataBytes e true (observe e.cpu (trPro.map Prod.snd)) = [] ∧
      calls e (observe e.cpu (trPro.map Prod.snd)) = [] ∧
      (∀ x ∈ observe e.cpu (trPro.map Prod.snd), rspFrame.toNat - 624 ≤ (x.1.regs.get .rsp).toNat ∧
        (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat + 184) ∧
      trPro.length = 17 := by
  let e1Disp := shaBase - (e1Base + 95#64)
  have hShaFit : shaBase.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64 := by omega
  have hrspFrame_eq : addr rspFrame.toNat = rspFrame := by apply BitVec.eq_of_toNat_eq; simp [addr]
  have haddrOff : ∀ off, off ≤ 184 → rspFrame + BitVec.ofNat 64 off = addr (rspFrame.toNat + off) := fun off hoff => by
    conv_lhs => rw [← hrspFrame_eq]
    exact addr_add_nat rspFrame.toNat off (by omega)
  have hfitOff : ∀ off, off ≤ 176 → Fits (rspFrame.toNat + off) 8 := fun off hoff => by unfold Fits; omega
  have hpres_loads : ∀ (lo : Nat) (mem : Mem) (v : Val),
      rspFrame.toNat ≤ lo → lo + 8 ≤ rspFrame.toNat + 184 →
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base mem →
      bytesLoaded (e1Bytes e1Disp) e1Base mem →
      Crypto.X86_64.ImageLoaded shaBase mem →
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base (mem.writeSize .q (addr lo) v) ∧
      bytesLoaded (e1Bytes e1Disp) e1Base (mem.writeSize .q (addr lo) v) ∧
      Crypto.X86_64.ImageLoaded shaBase (mem.writeSize .q (addr lo) v) := by
    intro lo mem v hlo hhi hlc hle hls
    have hfit : Fits lo 8 := by unfold Fits; omega
    have hnc : ∀ p, Within lo 8 p → ¬Contract.code e p := fun p ⟨h1, h2⟩ =>
      hStackNotCode p ⟨by omega, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · apply bytesLoaded_preserved _ _ _ _ hlc; intro p hp
      apply writeMem_q_unchanged _ _ _ hfit; intro hw; apply hnc p hw
      unfold Contract.code; rw [linkedBytes_size] at hp; omega
    · apply bytesLoaded_preserved _ _ _ _ hle; intro p hp
      apply writeMem_q_unchanged _ _ _ hfit; intro hw; apply hnc p hw
      have hlt_p := p.isLt
      have h1 : e1Base.toNat ≤ p.toNat := by
        have := e1Base.isLt
        by_cases hge : e1Base.toNat ≤ p.toNat
        · exact hge
        · exfalso; rw [BitVec.toNat_sub] at hp; rw [e1Bytes_size] at hp
          have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + p.toNat - e1Base.toNat := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)] at hp; omega
      have hsub : (p - e1Base).toNat = p.toNat - e1Base.toNat := by
        rw [BitVec.toNat_sub]; have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e1Base.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [e1Bytes_size] at hp; exact (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
    · apply imageLoaded_preserved _ _ _ hShaFit hls; intro p hp
      apply writeMem_q_unchanged _ _ _ hfit; intro hw; apply hnc p hw
      have h1 : shaBase.toNat ≤ p.toNat := hp.1
      have h2 : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := hp.2
      have hShaText' := hShaText
      rw [shaImage_size] at h2 hShaText'; exact (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
  have hfetch_c : ∀ s (off : Nat) (i : Instr),
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s.mem →
      s.rip = e.base + BitVec.ofNat 64 off →
      instrAt disp0 disp1 disp2 off = some i → off + i.len ≤ 267 → e.fetch s = some i :=
    fun s off i hld hrip hi hfit =>
      fetch_caller e disp0 disp1 disp2 e1Disp e1Base shaBase hFetchEq s off i hld hrip hi hfit
  have hsub_rsp : ∀ (k : Nat) (hk : k ≤ 184), e.cpu.regs.get .rsp - BitVec.ofNat 64 k = addr (rspFrame.toNat + (184 - k)) := by
    intro k hk; apply BitVec.eq_of_toNat_eq
    rw [addr_sub_eq _ k (by omega), hRspFits, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

  let s0 := e.cpu
  -- 0..8: push rbx, rbp, r12, r13, r14, r15
  have hf0 : e.fetch s0 = some i0 := hfetch_c s0 0 i0 hLoadC (by rw [hrip0]; simp) rfl (by decide)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step i0 s0 := ⟨_, rfl⟩
  have ⟨hl1, hrip1, hrsp1, hrg1, hxmm1, hdf1, hmem1⟩ := hs1 ▸ step_push_q .rbx 1 s0 hlive0
  have hrsp1' : s1.regs.get .rsp = addr (rspFrame.toNat + 176) := by rw [hrsp1, hsub_rsp 8 (by omega)]
  have hmem1' : s1.mem = s0.mem.writeSize .q (addr (rspFrame.toNat + 176)) (s0.regs.get .rbx) := by
    rw [hmem1, hsub_rsp 8 (by omega)]
  have ⟨hloadC1, hloadE1_1, hloadS1⟩ := hmem1' ▸ hpres_loads (rspFrame.toNat + 176) s0.mem (s0.regs.get .rbx) (by omega) (by omega) hLoadC hLoadE1 hLoadS

  have hf1 : e.fetch s1 = some i1 := hfetch_c s1 1 i1 hloadC1 (by rw [hrip1, hrip0]) rfl (by decide)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step i1 s1 := ⟨_, rfl⟩
  have ⟨hl2, hrip2, hrsp2, hrg2, hxmm2, hdf2, hmem2⟩ := hs2 ▸ step_push_q .rbp 1 s1 hl1
  have hrsp2' : s2.regs.get .rsp = addr (rspFrame.toNat + 168) := by
    rw [hrsp2, hrsp1', ← haddrOff 176 (by omega), ← haddrOff 168 (by omega)]; bv_omega
  have hmem2' : s2.mem = s1.mem.writeSize .q (addr (rspFrame.toNat + 168)) (s0.regs.get .rbp) := by
    have hrsp_s : s1.regs.get .rsp - 8#64 = addr (rspFrame.toNat + 168) := by rw [← hrsp2]; exact hrsp2'
    rw [hmem2, hrsp_s, hrg1 .rbp (by decide)]
  have ⟨hloadC2, hloadE1_2, hloadS2⟩ := hmem2' ▸ hpres_loads (rspFrame.toNat + 168) s1.mem (s0.regs.get .rbp) (by omega) (by omega) hloadC1 hloadE1_1 hloadS1

  have hf2 : e.fetch s2 = some i2 := hfetch_c s2 2 i2 hloadC2 (by rw [hrip2, hrip1, hrip0, BitVec.add_assoc, ← BitVec.ofNat_add]) rfl (by decide)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = X86.step i2 s2 := ⟨_, rfl⟩
  have ⟨hl3, hrip3, hrsp3, hrg3, hxmm3, hdf3, hmem3⟩ := hs3 ▸ step_push_q .r12 2 s2 hl2
  have hrsp3' : s3.regs.get .rsp = addr (rspFrame.toNat + 160) := by
    rw [hrsp3, hrsp2', ← haddrOff 168 (by omega), ← haddrOff 160 (by omega)]; bv_omega
  have hmem3' : s3.mem = s2.mem.writeSize .q (addr (rspFrame.toNat + 160)) (s0.regs.get .r12) := by
    have hrsp_s : s2.regs.get .rsp - 8#64 = addr (rspFrame.toNat + 160) := by rw [← hrsp3]; exact hrsp3'
    rw [hmem3, hrsp_s, hrg2 .r12 (by decide), hrg1 .r12 (by decide)]
  have ⟨hloadC3, hloadE1_3, hloadS3⟩ := hmem3' ▸ hpres_loads (rspFrame.toNat + 160) s2.mem (s0.regs.get .r12) (by omega) (by omega) hloadC2 hloadE1_2 hloadS2

  have hf3 : e.fetch s3 = some i4 := hfetch_c s3 4 i4 hloadC3 (by rw [hrip3, hrip2, hrip1, hrip0]; simp [BitVec.add_assoc, ← BitVec.ofNat_add]) rfl (by decide)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = X86.step i4 s3 := ⟨_, rfl⟩
  have ⟨hl4, hrip4, hrsp4, hrg4, hxmm4, hdf4, hmem4⟩ := hs4 ▸ step_push_q .r13 2 s3 hl3
  have hrsp4' : s4.regs.get .rsp = addr (rspFrame.toNat + 152) := by
    rw [hrsp4, hrsp3', ← haddrOff 160 (by omega), ← haddrOff 152 (by omega)]; bv_omega
  have hmem4' : s4.mem = s3.mem.writeSize .q (addr (rspFrame.toNat + 152)) (s0.regs.get .r13) := by
    have hrsp_s : s3.regs.get .rsp - 8#64 = addr (rspFrame.toNat + 152) := by rw [← hrsp4]; exact hrsp4'
    rw [hmem4, hrsp_s, hrg3 .r13 (by decide), hrg2 .r13 (by decide), hrg1 .r13 (by decide)]
  have ⟨hloadC4, hloadE1_4, hloadS4⟩ := hmem4' ▸ hpres_loads (rspFrame.toNat + 152) s3.mem (s0.regs.get .r13) (by omega) (by omega) hloadC3 hloadE1_3 hloadS3

  have hf4 : e.fetch s4 = some i6 := hfetch_c s4 6 i6 hloadC4 (by rw [hrip4, hrip3, hrip2, hrip1, hrip0]; simp [BitVec.add_assoc, ← BitVec.ofNat_add]) rfl (by decide)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = X86.step i6 s4 := ⟨_, rfl⟩
  have ⟨hl5, hrip5, hrsp5, hrg5, hxmm5, hdf5, hmem5⟩ := hs5 ▸ step_push_q .r14 2 s4 hl4
  have hrsp5' : s5.regs.get .rsp = addr (rspFrame.toNat + 144) := by
    rw [hrsp5, hrsp4', ← haddrOff 152 (by omega), ← haddrOff 144 (by omega)]; bv_omega
  have hmem5' : s5.mem = s4.mem.writeSize .q (addr (rspFrame.toNat + 144)) (s0.regs.get .r14) := by
    have hrsp_s : s4.regs.get .rsp - 8#64 = addr (rspFrame.toNat + 144) := by rw [← hrsp5]; exact hrsp5'
    rw [hmem5, hrsp_s, hrg4 .r14 (by decide), hrg3 .r14 (by decide), hrg2 .r14 (by decide), hrg1 .r14 (by decide)]
  have ⟨hloadC5, hloadE1_5, hloadS5⟩ := hmem5' ▸ hpres_loads (rspFrame.toNat + 144) s4.mem (s0.regs.get .r14) (by omega) (by omega) hloadC4 hloadE1_4 hloadS4

  have hf5 : e.fetch s5 = some i8 := hfetch_c s5 8 i8 hloadC5 (by rw [hrip5, hrip4, hrip3, hrip2, hrip1, hrip0]; simp [BitVec.add_assoc, ← BitVec.ofNat_add]) rfl (by decide)
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = X86.step i8 s5 := ⟨_, rfl⟩
  have ⟨hl6, hrip6, hrsp6, hrg6, hxmm6, hdf6, hmem6⟩ := hs6 ▸ step_push_q .r15 2 s5 hl5
  have hrsp6' : s6.regs.get .rsp = addr (rspFrame.toNat + 136) := by
    rw [hrsp6, hrsp5', ← haddrOff 144 (by omega), ← haddrOff 136 (by omega)]; bv_omega
  have hmem6' : s6.mem = s5.mem.writeSize .q (addr (rspFrame.toNat + 136)) (s0.regs.get .r15) := by
    have hrsp_s : s5.regs.get .rsp - 8#64 = addr (rspFrame.toNat + 136) := by rw [← hrsp6]; exact hrsp6'
    rw [hmem6, hrsp_s, hrg5 .r15 (by decide), hrg4 .r15 (by decide), hrg3 .r15 (by decide), hrg2 .r15 (by decide), hrg1 .r15 (by decide)]
  have ⟨hloadC6, hloadE1_6, hloadS6⟩ := hmem6' ▸ hpres_loads (rspFrame.toNat + 136) s5.mem (s0.regs.get .r15) (by omega) (by omega) hloadC5 hloadE1_5 hloadS5

  -- 10: sub $136, %rsp
  have hrip6' : s6.rip = e.base + 10#64 := by
    rw [hrip6, hrip5, hrip4, hrip3, hrip2, hrip1, hrip0]; simp [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hf6 : e.fetch s6 = some i10 := hfetch_c s6 10 i10 hloadC6 hrip6' rfl (by decide)
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = X86.step i10 s6 := ⟨_, rfl⟩
  have ⟨hl7, hrip7, hrsp7, hrg7, hxmm7, hdf7, hmem7⟩ := hs7 ▸ step_sub_rsp 136#64 7 s6 hl6
  have hrsp7' : s7.regs.get .rsp = rspFrame := by
    rw [hrsp7, hrsp6', ← haddrOff 136 (by omega)]; bv_omega
  have hloadC7 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s7.mem := by rw [hmem7]; exact hloadC6
  have hloadE1_7 : bytesLoaded (e1Bytes e1Disp) e1Base s7.mem := by rw [hmem7]; exact hloadE1_6
  have hloadS7 : Crypto.X86_64.ImageLoaded shaBase s7.mem := by rw [hmem7]; exact hloadS6

  -- 17: mov rdi, r12
  have hrip7' : s7.rip = e.base + 17#64 := by rw [hrip7, hrip6', BitVec.add_assoc]; rfl
  have hf7 : e.fetch s7 = some i17 := hfetch_c s7 17 i17 hloadC7 hrip7' rfl (by decide)
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = X86.step i17 s7 := ⟨_, rfl⟩
  have ⟨hl8, hrip8, hr12_8, hrg8, hxmm8, hdf8, hmem8⟩ := hs8 ▸ step_mov_rr .r12 .rdi 3 s7 hl7
  have hr12_8' : s8.regs.get .r12 = addr a.tree := by
    rw [hr12_8, hrg7 .rdi (by decide), hrg6 .rdi (by decide), hrg5 .rdi (by decide), hrg4 .rdi (by decide),
      hrg3 .rdi (by decide), hrg2 .rdi (by decide), hrg1 .rdi (by decide), hrdi0]
  have hrsp8 : s8.regs.get .rsp = rspFrame := by rw [hrg8 .rsp (by decide), hrsp7']
  have hloadC8 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s8.mem := by rw [hmem8]; exact hloadC7

  -- 20: mov rsi, r13
  have hrip8' : s8.rip = e.base + 20#64 := by rw [hrip8, hrip7', BitVec.add_assoc]; rfl
  have hf8 : e.fetch s8 = some i20 := hfetch_c s8 20 i20 hloadC8 hrip8' rfl (by decide)
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = X86.step i20 s8 := ⟨_, rfl⟩
  have ⟨hl9, hrip9, hr13_9, hrg9, hxmm9, hdf9, hmem9⟩ := hs9 ▸ step_mov_rr .r13 .rsi 3 s8 hl8
  have hr13_9' : s9.regs.get .r13 = addr a.out := by
    rw [hr13_9, hrg8 .rsi (by decide), hrg7 .rsi (by decide), hrg6 .rsi (by decide), hrg5 .rsi (by decide),
      hrg4 .rsi (by decide), hrg3 .rsi (by decide), hrg2 .rsi (by decide), hrg1 .rsi (by decide), hrsi0]
  have hrsp9 : s9.regs.get .rsp = rspFrame := by rw [hrg9 .rsp (by decide), hrsp8]
  have hr12_9 : s9.regs.get .r12 = addr a.tree := by rw [hrg9 .r12 (by decide), hr12_8']
  have hloadC9 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s9.mem := by rw [hmem9]; exact hloadC8

  -- 23: pxor xmm0, xmm0
  have hrip9' : s9.rip = e.base + 23#64 := by rw [hrip9, hrip8', BitVec.add_assoc]; rfl
  have hf9 : e.fetch s9 = some i23 := hfetch_c s9 23 i23 hloadC9 hrip9' rfl (by decide)
  obtain ⟨s10, hs10⟩ : ∃ s10, s10 = X86.step i23 s9 := ⟨_, rfl⟩
  have ⟨hl10, hrip10, hrg10, hxmm10, hdf10, hmem10⟩ := hs10 ▸ step_pxor0 s9 hl9
  have hrip10' : s10.rip = e.base + 27#64 := by rw [hrip10, hrip9', BitVec.add_assoc]; rfl
  have hloadC10 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s10.mem := by rw [hmem10]; exact hloadC9
  have hs10_mem_eq : s10.mem = s6.mem := by rw [hmem10, hmem9, hmem8, hmem7]
  have hrsp10 : s10.regs.get .rsp = rspFrame := by rw [hrg10]; exact hrsp9
  have hr12_10 : s10.regs.get .r12 = addr a.tree := by rw [hrg10]; exact hr12_9
  have hr13_10 : s10.regs.get .r13 = addr a.out := by rw [hrg10]; exact hr13_9'
  have hdf10' : s10.flags.df = false := by rw [hdf10, hdf9, hdf8, hdf7, hdf6, hdf5, hdf4, hdf3, hdf2, hdf1, hdf0]
  have hxmm10_0 : s10.getXmm .x0 = 0#128 := by change s10.xmm.get .x0 = 0#128; rw [hxmm10, Xmms.get_set_same]

  -- 27, 33, 39, 45: zero 64 bytes
  have hadd8_nat : ∀ x, x + 8 < 2 ^ 64 → addr x + (8 : Val) = addr (x + 8) := fun x hx => by
    rw [show (8 : Val) = BitVec.ofNat 64 8 from rfl, addr_add_nat x 8 hx]
  have hf10 : e.fetch s10 = some i27 := hfetch_c s10 27 i27 hloadC10 hrip10' rfl (by decide)
  obtain ⟨s11, hs11_raw⟩ : ∃ s11, s11 = X86.step i27 s10 := ⟨_, rfl⟩
  obtain ⟨mz1, hmz1⟩ : ∃ m', m' = (s6.mem.writeSize .q (addr (rspFrame.toNat + 32)) 0#64).writeSize .q (addr (rspFrame.toNat + 40)) 0#64 := ⟨_, rfl⟩
  have hs11 : s11 = { s10 with mem := mz1, rip := e.base + 33#64 } := by
    rw [hs11_raw]; dsimp only [i27]; rw [step_vstore_dqu _ .x0 hl10 rfl]
    rw [show Ea.addr { base := some .rsp, disp := 32#64 } s10 (s10.rip + 6#64) = addr (rspFrame.toNat + 32) by
      simp [Ea.addr, Ea.offset, hrsp10, haddrOff 32 (by omega)]]
    rw [hxmm10_0, show s10.rip + 6#64 = e.base + 33#64 by rw [hrip10', BitVec.add_assoc]; rfl]
    unfold Cpu.writeMem128 Cpu.writeMem
    rw [hs10_mem_eq, hadd8_nat (rspFrame.toNat + 32) (by omega), hmz1]; rfl
  have hl11 : s11.ms = none := by rw [hs11]; exact hl10
  have ⟨hloadC11, hloadE1_11, hloadS11⟩ :
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s11.mem ∧
      bytesLoaded (e1Bytes e1Disp) e1Base s11.mem ∧ Crypto.X86_64.ImageLoaded shaBase s11.mem := by
    rw [hs11, hmz1]
    have ⟨hc, he, hs⟩ := hpres_loads (rspFrame.toNat + 32) s6.mem 0#64 (by omega) (by omega) hloadC6 hloadE1_6 hloadS6
    exact hpres_loads (rspFrame.toNat + 40) _ 0#64 (by omega) (by omega) hc he hs

  have hf11 : e.fetch s11 = some i33 := hfetch_c s11 33 i33 hloadC11 (by rw [hs11]) rfl (by decide)
  obtain ⟨s12, hs12_raw⟩ : ∃ s12, s12 = X86.step i33 s11 := ⟨_, rfl⟩
  obtain ⟨mz2, hmz2⟩ : ∃ m', m' = (mz1.writeSize .q (addr (rspFrame.toNat + 48)) 0#64).writeSize .q (addr (rspFrame.toNat + 56)) 0#64 := ⟨_, rfl⟩
  have hs12 : s12 = { s11 with mem := mz2, rip := e.base + 39#64 } := by
    rw [hs12_raw]; dsimp only [i33]; rw [step_vstore_dqu _ .x0 hl11 rfl]
    have hr11 : s11.regs.get .rsp = rspFrame := by rw [hs11]; exact hrsp10
    have hx11 : s11.getXmm .x0 = 0#128 := by change s11.xmm.get .x0 = 0#128; rw [hs11]; exact hxmm10_0
    rw [show Ea.addr { base := some .rsp, disp := 48#64 } s11 (s11.rip + 6#64) = addr (rspFrame.toNat + 48) by
      simp [Ea.addr, Ea.offset, hr11, haddrOff 48 (by omega)]]
    rw [hx11, show s11.rip + 6#64 = e.base + 39#64 by rw [hs11, BitVec.add_assoc]; rfl]
    unfold Cpu.writeMem128 Cpu.writeMem
    rw [show s11.mem = mz1 by rw [hs11], hadd8_nat (rspFrame.toNat + 48) (by omega), hmz2]; rfl
  have hl12 : s12.ms = none := by rw [hs12]; exact hl11
  have ⟨hloadC12, hloadE1_12, hloadS12⟩ :
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s12.mem ∧
      bytesLoaded (e1Bytes e1Disp) e1Base s12.mem ∧ Crypto.X86_64.ImageLoaded shaBase s12.mem := by
    rw [hs12, hmz2]
    have ⟨hc, he, hs⟩ := hpres_loads (rspFrame.toNat + 48) mz1 0#64 (by omega) (by omega)
      (by rw [← show s11.mem = mz1 by rw [hs11]]; exact hloadC11)
      (by rw [← show s11.mem = mz1 by rw [hs11]]; exact hloadE1_11)
      (by rw [← show s11.mem = mz1 by rw [hs11]]; exact hloadS11)
    exact hpres_loads (rspFrame.toNat + 56) _ 0#64 (by omega) (by omega) hc he hs

  have hf12 : e.fetch s12 = some i39 := hfetch_c s12 39 i39 hloadC12 (by rw [hs12]) rfl (by decide)
  obtain ⟨s13, hs13_raw⟩ : ∃ s13, s13 = X86.step i39 s12 := ⟨_, rfl⟩
  obtain ⟨mz3, hmz3⟩ : ∃ m', m' = (mz2.writeSize .q (addr (rspFrame.toNat + 64)) 0#64).writeSize .q (addr (rspFrame.toNat + 72)) 0#64 := ⟨_, rfl⟩
  have hs13 : s13 = { s12 with mem := mz3, rip := e.base + 45#64 } := by
    rw [hs13_raw]; dsimp only [i39]; rw [step_vstore_dqu _ .x0 hl12 rfl]
    have hr12 : s12.regs.get .rsp = rspFrame := by rw [hs12, hs11]; exact hrsp10
    have hx12 : s12.getXmm .x0 = 0#128 := by change s12.xmm.get .x0 = 0#128; rw [hs12, hs11]; exact hxmm10_0
    rw [show Ea.addr { base := some .rsp, disp := 64#64 } s12 (s12.rip + 6#64) = addr (rspFrame.toNat + 64) by
      simp [Ea.addr, Ea.offset, hr12, haddrOff 64 (by omega)]]
    rw [hx12, show s12.rip + 6#64 = e.base + 45#64 by rw [hs12, BitVec.add_assoc]; rfl]
    unfold Cpu.writeMem128 Cpu.writeMem
    rw [show s12.mem = mz2 by rw [hs12], hadd8_nat (rspFrame.toNat + 64) (by omega), hmz3]; rfl
  have hl13 : s13.ms = none := by rw [hs13]; exact hl12
  have ⟨hloadC13, hloadE1_13, hloadS13⟩ :
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s13.mem ∧
      bytesLoaded (e1Bytes e1Disp) e1Base s13.mem ∧ Crypto.X86_64.ImageLoaded shaBase s13.mem := by
    rw [hs13, hmz3]
    have ⟨hc, he, hs⟩ := hpres_loads (rspFrame.toNat + 64) mz2 0#64 (by omega) (by omega)
      (by rw [← show s12.mem = mz2 by rw [hs12]]; exact hloadC12)
      (by rw [← show s12.mem = mz2 by rw [hs12]]; exact hloadE1_12)
      (by rw [← show s12.mem = mz2 by rw [hs12]]; exact hloadS12)
    exact hpres_loads (rspFrame.toNat + 72) _ 0#64 (by omega) (by omega) hc he hs

  have hf13 : e.fetch s13 = some i45 := hfetch_c s13 45 i45 hloadC13 (by rw [hs13]) rfl (by decide)
  obtain ⟨s14, hs14_raw⟩ : ∃ s14, s14 = X86.step i45 s13 := ⟨_, rfl⟩
  obtain ⟨mz4, hmz4⟩ : ∃ m', m' = (mz3.writeSize .q (addr (rspFrame.toNat + 80)) 0#64).writeSize .q (addr (rspFrame.toNat + 88)) 0#64 := ⟨_, rfl⟩
  have hs14 : s14 = { s13 with mem := mz4, rip := e.base + 51#64 } := by
    rw [hs14_raw]; dsimp only [i45]; rw [step_vstore_dqu _ .x0 hl13 rfl]
    have hr13 : s13.regs.get .rsp = rspFrame := by rw [hs13, hs12, hs11]; exact hrsp10
    have hx13 : s13.getXmm .x0 = 0#128 := by change s13.xmm.get .x0 = 0#128; rw [hs13, hs12, hs11]; exact hxmm10_0
    rw [show Ea.addr { base := some .rsp, disp := 80#64 } s13 (s13.rip + 6#64) = addr (rspFrame.toNat + 80) by
      simp [Ea.addr, Ea.offset, hr13, haddrOff 80 (by omega)]]
    rw [hx13, show s13.rip + 6#64 = e.base + 51#64 by rw [hs13, BitVec.add_assoc]; rfl]
    unfold Cpu.writeMem128 Cpu.writeMem
    rw [show s13.mem = mz3 by rw [hs13], hadd8_nat (rspFrame.toNat + 80) (by omega), hmz4]; rfl
  have hl14 : s14.ms = none := by rw [hs14]; exact hl13
  have ⟨hloadC14, hloadE1_14, hloadS14⟩ :
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s14.mem ∧
      bytesLoaded (e1Bytes e1Disp) e1Base s14.mem ∧ Crypto.X86_64.ImageLoaded shaBase s14.mem := by
    rw [hs14, hmz4]
    have ⟨hc, he, hs⟩ := hpres_loads (rspFrame.toNat + 80) mz3 0#64 (by omega) (by omega)
      (by rw [← show s13.mem = mz3 by rw [hs13]]; exact hloadC13)
      (by rw [← show s13.mem = mz3 by rw [hs13]]; exact hloadE1_13)
      (by rw [← show s13.mem = mz3 by rw [hs13]]; exact hloadS13)
    exact hpres_loads (rspFrame.toNat + 88) _ 0#64 (by omega) (by omega) hc he hs

  -- Helpers for outside rspFrame..rspFrame+184 preservation across prologue writes
  have hs14_pres_out : ∀ p, ¬Within rspFrame.toNat 184 p → s14.mem.read p = s0.mem.read p := by
    intro p hnw
    have hnot : ∀ off, rspFrame.toNat ≤ off → off + 8 ≤ rspFrame.toNat + 184 → ¬Within off 8 p :=
      fun off h1 h2 ⟨ha, hb⟩ => hnw ⟨by omega, by omega⟩
    rw [show s14.mem = mz4 by rw [hs14], hmz4, hmz3, hmz2, hmz1,
        writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ (hnot _ (by omega) (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 80 (by omega)) _ (hnot _ (by omega) (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 72 (by omega)) _ (hnot _ (by omega) (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 64 (by omega)) _ (hnot _ (by omega) (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 56 (by omega)) _ (hnot _ (by omega) (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 48 (by omega)) _ (hnot _ (by omega) (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 40 (by omega)) _ (hnot _ (by omega) (by omega)),
        writeMem_q_unchanged _ _ _ (hfitOff 32 (by omega)) _ (hnot _ (by omega) (by omega)),
        hmem6', writeMem_q_unchanged _ _ _ (hfitOff 136 (by omega)) _ (hnot _ (by omega) (by omega)),
        hmem5', writeMem_q_unchanged _ _ _ (hfitOff 144 (by omega)) _ (hnot _ (by omega) (by omega)),
        hmem4', writeMem_q_unchanged _ _ _ (hfitOff 152 (by omega)) _ (hnot _ (by omega) (by omega)),
        hmem3', writeMem_q_unchanged _ _ _ (hfitOff 160 (by omega)) _ (hnot _ (by omega) (by omega)),
        hmem2', writeMem_q_unchanged _ _ _ (hfitOff 168 (by omega)) _ (hnot _ (by omega) (by omega)),
        hmem1', writeMem_q_unchanged _ _ _ (hfitOff 176 (by omega)) _ (hnot _ (by omega) (by omega))]

  -- 51: mov (%r12), %rax
  have hf14 : e.fetch s14 = some i51 := hfetch_c s14 51 i51 hloadC14 (by rw [hs14]) rfl (by decide)
  obtain ⟨s15, hs15⟩ : ∃ s15, s15 = X86.step i51 s14 := ⟨_, rfl⟩
  have ⟨hl15, hrip15, hrax15, hrg15, hxmm15, hdf15, hmem15⟩ :=
    hs15 ▸ step_mov_rm .rax { base := some .r12 } 4 s14 hl14 rfl
  have hr12_14 : s14.regs.get .r12 = addr a.tree := by rw [hs14, hs13, hs12, hs11]; exact hr12_10
  have hr13_14 : s14.regs.get .r13 = addr a.out := by rw [hs14, hs13, hs12, hs11]; exact hr13_10
  have hrsp14 : s14.regs.get .rsp = rspFrame := by rw [hs14, hs13, hs12, hs11]; exact hrsp10
  have hcount_lt : countAt m a.tree < 2 ^ 64 := u64At_lt m a.tree
  have hrax15' : s15.regs.get .rax = BitVec.ofNat 64 (countAt m a.tree) := by
    have hrd14 : s14.mem.readSize .q (addr a.tree) = BitVec.ofNat 64 (countAt m a.tree) := by
      have hcongr : s14.mem.readSize .q (addr a.tree) = s0.mem.readSize .q (addr a.tree) := by
        unfold Mem.readSize Size.bytes
        apply Mem.readN_congr _ _ _ 8
        intro k hk
        rw [addr_add_nat a.tree k (by unfold Fits at hTreeFit; omega)]
        apply hs14_pres_out
        intro ⟨h1, h2⟩
        have hw : Within a.tree 1032 (addr (a.tree + k)) := by
          rw [← addr_add_nat a.tree k (by unfold Fits at hTreeFit; omega)]
          exact within_of_add hTreeFit (by omega)
        exact hTreeNotStack _ hw ⟨by omega, by omega⟩
      rw [hcongr]
      apply BitVec.eq_of_toNat_eq
      rw [readSize_q_u64At s0.mem m a.tree hmemEq (by unfold Fits at hTreeFit ⊢; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcount_lt]
      rfl
    rw [hrax15]; simp [Ea.addr, Ea.offset, hr12_14, hrd14]
  have hrip15' : s15.rip = e.base + 55#64 := by rw [hrip15, hs14, BitVec.add_assoc]; rfl
  have hrsp15 : s15.regs.get .rsp = rspFrame := by rw [hrg15 .rsp (by decide), hrsp14]
  have hr12_15 : s15.regs.get .r12 = addr a.tree := by rw [hrg15 .r12 (by decide), hr12_14]
  have hr13_15 : s15.regs.get .r13 = addr a.out := by rw [hrg15 .r13 (by decide), hr13_14]
  have hloadC15 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s15.mem := by rw [hmem15]; exact hloadC14
  have hloadE1_15 : bytesLoaded (e1Bytes e1Disp) e1Base s15.mem := by rw [hmem15]; exact hloadE1_14
  have hloadS15 : Crypto.X86_64.ImageLoaded shaBase s15.mem := by rw [hmem15]; exact hloadS14

  -- 55: mov %rax, (%rsp)
  have hf15 : e.fetch s15 = some i55 := hfetch_c s15 55 i55 hloadC15 hrip15' rfl (by decide)
  obtain ⟨s16, hs16⟩ : ∃ s16, s16 = X86.step i55 s15 := ⟨_, rfl⟩
  have ⟨hl16, hrip16, hrg16, hxmm16, hdf16, hmem16⟩ :=
    hs16 ▸ step_mov_mr { base := some .rsp } .rax 4 s15 hl15 rfl
  have hmem16' : s16.mem = s14.mem.writeSize .q (addr (rspFrame.toNat + 0)) (BitVec.ofNat 64 (countAt m a.tree)) := by
    rw [hmem16, hmem15]
    simp [Ea.addr, Ea.offset, hrsp15, hrax15', hrspFrame_eq]
  have ⟨hloadC16, hloadE1_16, hloadS16⟩ := hmem16' ▸ hpres_loads (rspFrame.toNat + 0) s14.mem _ (by omega) (by omega) hloadC14 hloadE1_14 hloadS14

  -- 59: movq $0, 8(%rsp)
  have hrip16' : s16.rip = e.base + 59#64 := by rw [hrip16, hrip15', BitVec.add_assoc]; rfl
  have hf16 : e.fetch s16 = some i59 := hfetch_c s16 59 i59 hloadC16 hrip16' rfl (by decide)
  obtain ⟨s17, hs17⟩ : ∃ s17, s17 = X86.step i59 s16 := ⟨_, rfl⟩
  have ⟨hl17, hrip17, hrg17, hxmm17, hdf17, hmem17⟩ :=
    hs17 ▸ step_store_rsp_imm 8#64 0#64 9 s16 hl16
  have hrsp16 : s16.regs.get .rsp = rspFrame := by rw [hrg16, hrsp15]
  have hmem17' : s17.mem = s16.mem.writeSize .q (addr (rspFrame.toNat + 8)) 0#64 := by
    rw [hmem17, hrsp16, haddrOff 8 (by omega)]
  have ⟨hloadC17, hloadE1_17, hloadS17⟩ := hmem17' ▸ hpres_loads (rspFrame.toNat + 8) s16.mem 0#64 (by omega) (by omega) hloadC16 hloadE1_16 hloadS16

  have hrip17' : s17.rip = e.base + 68#64 := by rw [hrip17, hrip16', BitVec.add_assoc]; rfl
  have hrsp17 : s17.regs.get .rsp = rspFrame := by rw [hrg17, hrsp16]
  have hr12_17 : s17.regs.get .r12 = addr a.tree := by rw [hrg17, hrg16, hr12_15]
  have hr13_17 : s17.regs.get .r13 = addr a.out := by rw [hrg17, hrg16, hr13_15]
  have hdf17' : s17.flags.df = false := by
    rw [hdf17, hdf16, hdf15, show s14.flags.df = false by rw [hs14, hs13, hs12, hs11]; exact hdf10']

  have hs17_pres_out : ∀ p, ¬Within rspFrame.toNat 184 p → s17.mem.read p = s0.mem.read p := by
    intro p hnw
    have hnot : ∀ off, rspFrame.toNat ≤ off → off + 8 ≤ rspFrame.toNat + 184 → ¬Within off 8 p :=
      fun off h1 h2 ⟨ha, hb⟩ => hnw ⟨by omega, by omega⟩
    rw [hmem17', writeMem_q_unchanged _ _ _ (hfitOff 8 (by omega)) _ (hnot _ (by omega) (by omega)),
        hmem16', writeMem_q_unchanged _ _ _ (hfitOff 0 (by omega)) _ (hnot _ (by omega) (by omega)),
        hs14_pres_out p hnw]

  have hs17_tree : ∀ p, Within a.tree 1032 p → s17.mem.read p = m p := by
    intro p hp
    have hnw : ¬Within rspFrame.toNat 184 p := fun ⟨h1, h2⟩ => hTreeNotStack p hp ⟨by omega, by omega⟩
    rw [hs17_pres_out p hnw, hmemEq]

  have hs17_read_off : ∀ (off : Nat), off ≤ 176 →
      (∀ lo, lo ≠ off → ¬Within (rspFrame.toNat + lo) 8 (addr (rspFrame.toNat + off)) → True) →
      True := fun _ _ _ => trivial
  have hread_off_unch : ∀ (mem : Mem) (lo dst k : Nat) (v : Val),
      lo + 8 ≤ dst ∨ dst + 8 ≤ lo → Fits (rspFrame.toNat + lo) 8 →
      k < 8 → (hdst : dst ≤ 176 := by omega) →
      (mem.writeSize .q (addr (rspFrame.toNat + lo)) v).read (addr (rspFrame.toNat + dst) + BitVec.ofNat 64 k) =
        mem.read (addr (rspFrame.toNat + dst) + BitVec.ofNat 64 k) := by
    intro mem lo dst k v hdisj hft hk hdst
    rw [addr_add_nat (rspFrame.toNat + dst) k (by omega)]
    apply writeMem_q_unchanged _ _ _ hft
    intro ⟨h1, h2⟩
    have hlt : rspFrame.toNat + dst + k < 2 ^ 64 := by omega
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1 h2; omega

  have hs17_size : s17.mem.readSize .q rspFrame = BitVec.ofNat 64 (loopRun m a.tree 0).2.2 := by
    change s17.mem.readSize .q rspFrame = BitVec.ofNat 64 (countAt m a.tree)
    have hcongr : s17.mem.readSize .q rspFrame = s16.mem.readSize .q rspFrame := by
      unfold Mem.readSize Size.bytes; apply Mem.readN_congr _ _ _ 8; intro k hk
      rw [hmem17']
      apply writeMem_q_unchanged _ (rspFrame.toNat + 8) _ (hfitOff 8 (by omega))
      intro ⟨h1, h2⟩
      have hknat : (rspFrame + BitVec.ofNat 64 k).toNat = rspFrame.toNat + k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hknat] at h1 h2; omega
    rw [hcongr, hmem16', Nat.add_zero, hrspFrame_eq]
    exact readSize_q_writeSize_q _ _ _ (by unfold Fits; omega)

  have hs17_height : s17.mem.readSize .q (rspFrame + 8#64) = BitVec.ofNat 64 0 := by
    rw [hmem17', haddrOff 8 (by omega)]
    exact readSize_q_writeSize_q _ _ _ (by unfold Fits; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)

  have hs17_node : HoldsBytes s17.mem.read (rspFrame.toNat + 32) (loopRun m a.tree 0).1 := by
    have hz12 : HoldsBytes mz2.read (rspFrame.toNat + 32) ⟨Array.replicate 32 0⟩ :=
      holdsBytes_write32_zero s6.mem (rspFrame.toNat + 32) (by unfold Fits; omega) mz1 mz2 hmz1 hmz2
    intro i
    have hi : i.val < 32 := (loopRun_sizes m a.tree 0).1 ▸ i.isLt
    have hnot : ∀ lo, lo + 8 ≤ 32 ∨ 64 ≤ lo → ¬Within (rspFrame.toNat + lo) 8 (addr (rspFrame.toNat + 32) + BitVec.ofNat 64 i.val) := by
      intro lo hdisj ⟨h1, h2⟩
      rw [addr_add_nat _ i.val (by omega)] at h1 h2
      have hlt : rspFrame.toNat + 32 + i.val < 2 ^ 64 := by omega
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1 h2; omega
    simp only [byteAt]
    rw [← addr_add_nat (rspFrame.toNat + 32) i.val (by omega),
        hmem17', writeMem_q_unchanged _ _ _ (hfitOff 8 (by omega)) _ (hnot 8 (Or.inl (by omega))),
        hmem16', writeMem_q_unchanged _ _ _ (hfitOff 0 (by omega)) _ (hnot 0 (Or.inl (by omega))),
        show s14.mem = mz4 by rw [hs14], hmz4, hmz3,
        writeMem_q_unchanged _ _ _ (hfitOff 88 (by omega)) _ (hnot 88 (Or.inr (by omega))),
        writeMem_q_unchanged _ _ _ (hfitOff 80 (by omega)) _ (hnot 80 (Or.inr (by omega))),
        writeMem_q_unchanged _ _ _ (hfitOff 72 (by omega)) _ (hnot 72 (Or.inr (by omega))),
        writeMem_q_unchanged _ _ _ (hfitOff 64 (by omega)) _ (hnot 64 (Or.inr (by omega)))]
    have hz := hz12 ⟨i.val, by change i.val < (Array.replicate 32 (0 : UInt8)).size; rw [Array.size_replicate]; exact hi⟩
    rw [addr_add_nat (rspFrame.toNat + 32) i.val (by omega)]
    exact hz

  have hs17_zero : HoldsBytes s17.mem.read (rspFrame.toNat + 64) (loopRun m a.tree 0).2.1 := by
    have hz34 : HoldsBytes mz4.read (rspFrame.toNat + 64) ⟨Array.replicate 32 0⟩ :=
      holdsBytes_write32_zero mz2 (rspFrame.toNat + 64) (by unfold Fits; omega) mz3 mz4 hmz3 hmz4
    intro i
    have hi : i.val < 32 := (loopRun_sizes m a.tree 0).2 ▸ i.isLt
    have hnot : ∀ lo, lo + 8 ≤ 64 → ¬Within (rspFrame.toNat + lo) 8 (addr (rspFrame.toNat + 64) + BitVec.ofNat 64 i.val) := by
      intro lo hdisj ⟨h1, h2⟩
      rw [addr_add_nat _ i.val (by omega)] at h1 h2
      have hlt : rspFrame.toNat + 64 + i.val < 2 ^ 64 := by omega
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1 h2; omega
    simp only [byteAt]
    rw [← addr_add_nat (rspFrame.toNat + 64) i.val (by omega),
        hmem17', writeMem_q_unchanged _ _ _ (hfitOff 8 (by omega)) _ (hnot 8 (by omega)),
        hmem16', writeMem_q_unchanged _ _ _ (hfitOff 0 (by omega)) _ (hnot 0 (by omega)),
        show s14.mem = mz4 by rw [hs14]]
    have hz := hz34 ⟨i.val, by change i.val < (Array.replicate 32 (0 : UInt8)).size; rw [Array.size_replicate]; exact hi⟩
    rw [addr_add_nat (rspFrame.toNat + 64) i.val (by omega)]
    exact hz

  have hs17_saved : ∀ (off : Nat) (g : GPR),
      (off = 176 ∧ g = .rbx) ∨ (off = 168 ∧ g = .rbp) ∨ (off = 160 ∧ g = .r12) ∨
      (off = 152 ∧ g = .r13) ∨ (off = 144 ∧ g = .r14) ∨ (off = 136 ∧ g = .r15) →
      s17.mem.readSize .q (rspFrame + BitVec.ofNat 64 off) = s0.regs.get g := by
    intro off g hcase
    have hoff : off ≤ 176 ∧ 136 ≤ off := by
      rcases hcase with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
    rw [haddrOff off (by omega)]
    have hcongr : ∀ (memEnd memStart : Mem),
        (∀ k < 8, memEnd.read (addr (rspFrame.toNat + off) + BitVec.ofNat 64 k) =
                  memStart.read (addr (rspFrame.toNat + off) + BitVec.ofNat 64 k)) →
        memEnd.readSize .q (addr (rspFrame.toNat + off)) = memStart.readSize .q (addr (rspFrame.toNat + off)) := by
      intro mE mS h; unfold Mem.readSize Size.bytes; exact Mem.readN_congr _ _ _ 8 h
    have htop : s17.mem.readSize .q (addr (rspFrame.toNat + off)) = s6.mem.readSize .q (addr (rspFrame.toNat + off)) := by
      apply hcongr; intro k hk
      rw [hmem17', hread_off_unch _ 8 off k _ (Or.inl (by omega)) (hfitOff 8 (by omega)) hk,
          hmem16', hread_off_unch _ 0 off k _ (Or.inl (by omega)) (hfitOff 0 (by omega)) hk,
          show s14.mem = mz4 by rw [hs14], hmz4, hmz3, hmz2, hmz1,
          hread_off_unch _ 88 off k _ (Or.inl (by omega)) (hfitOff 88 (by omega)) hk,
          hread_off_unch _ 80 off k _ (Or.inl (by omega)) (hfitOff 80 (by omega)) hk,
          hread_off_unch _ 72 off k _ (Or.inl (by omega)) (hfitOff 72 (by omega)) hk,
          hread_off_unch _ 64 off k _ (Or.inl (by omega)) (hfitOff 64 (by omega)) hk,
          hread_off_unch _ 56 off k _ (Or.inl (by omega)) (hfitOff 56 (by omega)) hk,
          hread_off_unch _ 48 off k _ (Or.inl (by omega)) (hfitOff 48 (by omega)) hk,
          hread_off_unch _ 40 off k _ (Or.inl (by omega)) (hfitOff 40 (by omega)) hk,
          hread_off_unch _ 32 off k _ (Or.inl (by omega)) (hfitOff 32 (by omega)) hk]
    rw [htop]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hcongr s6.mem s1.mem (fun k hk => by
          rw [hmem6', hread_off_unch _ 136 176 k _ (Or.inl (by omega)) (hfitOff 136 (by omega)) hk,
              hmem5', hread_off_unch _ 144 176 k _ (Or.inl (by omega)) (hfitOff 144 (by omega)) hk,
              hmem4', hread_off_unch _ 152 176 k _ (Or.inl (by omega)) (hfitOff 152 (by omega)) hk,
              hmem3', hread_off_unch _ 160 176 k _ (Or.inl (by omega)) (hfitOff 160 (by omega)) hk,
              hmem2', hread_off_unch _ 168 176 k _ (Or.inl (by omega)) (hfitOff 168 (by omega)) hk]),
          hmem1']; exact readSize_q_writeSize_q _ _ _ (by unfold Fits; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    · rw [hcongr s6.mem s2.mem (fun k hk => by
          rw [hmem6', hread_off_unch _ 136 168 k _ (Or.inl (by omega)) (hfitOff 136 (by omega)) hk,
              hmem5', hread_off_unch _ 144 168 k _ (Or.inl (by omega)) (hfitOff 144 (by omega)) hk,
              hmem4', hread_off_unch _ 152 168 k _ (Or.inl (by omega)) (hfitOff 152 (by omega)) hk,
              hmem3', hread_off_unch _ 160 168 k _ (Or.inl (by omega)) (hfitOff 160 (by omega)) hk]),
          hmem2']; exact readSize_q_writeSize_q _ _ _ (by unfold Fits; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    · rw [hcongr s6.mem s3.mem (fun k hk => by
          rw [hmem6', hread_off_unch _ 136 160 k _ (Or.inl (by omega)) (hfitOff 136 (by omega)) hk,
              hmem5', hread_off_unch _ 144 160 k _ (Or.inl (by omega)) (hfitOff 144 (by omega)) hk,
              hmem4', hread_off_unch _ 152 160 k _ (Or.inl (by omega)) (hfitOff 152 (by omega)) hk]),
          hmem3']; exact readSize_q_writeSize_q _ _ _ (by unfold Fits; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    · rw [hcongr s6.mem s4.mem (fun k hk => by
          rw [hmem6', hread_off_unch _ 136 152 k _ (Or.inl (by omega)) (hfitOff 136 (by omega)) hk,
              hmem5', hread_off_unch _ 144 152 k _ (Or.inl (by omega)) (hfitOff 144 (by omega)) hk]),
          hmem4']; exact readSize_q_writeSize_q _ _ _ (by unfold Fits; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    · rw [hcongr s6.mem s5.mem (fun k hk => by
          rw [hmem6', hread_off_unch _ 136 144 k _ (Or.inl (by omega)) (hfitOff 136 (by omega)) hk]),
          hmem5']; exact readSize_q_writeSize_q _ _ _ (by unfold Fits; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    · rw [hmem6']; exact readSize_q_writeSize_q _ _ _ (by unfold Fits; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)

  let trPro : List (Val × Instr) :=
    [(s0.rip, i0), (s1.rip, i1), (s2.rip, i2), (s3.rip, i4), (s4.rip, i6), (s5.rip, i8),
     (s6.rip, i10), (s7.rip, i17), (s8.rip, i20), (s9.rip, i23), (s10.rip, i27), (s11.rip, i33),
     (s12.rip, i39), (s13.rip, i45), (s14.rip, i51), (s15.rip, i55), (s16.rip, i59)]
  have hrunPro : Run e.fetch s0 trPro s17 :=
    .step hlive0 hf0 (hs1 ▸ .step hl1 hf1 (hs2 ▸ .step hl2 hf2 (hs3 ▸ .step hl3 hf3 (hs4 ▸
    .step hl4 hf4 (hs5 ▸ .step hl5 hf5 (hs6 ▸ .step hl6 hf6 (hs7 ▸ .step hl7 hf7 (hs8 ▸
    .step hl8 hf8 (hs9 ▸ .step hl9 hf9 (hs10 ▸ .step hl10 hf10 (hs11_raw ▸
    .step hl11 hf11 (hs12_raw ▸ .step hl12 hf12 (hs13_raw ▸ .step hl13 hf13 (hs14_raw ▸
    .step hl14 hf14 (hs15 ▸ .step hl15 hf15 (hs16 ▸ .step hl16 hf16 (hs17 ▸ .nil s17)))))))))))))))))
  have hobsPro : observe s0 (trPro.map Prod.snd) =
      [(s0, i0), (s1, i1), (s2, i2), (s3, i4), (s4, i6), (s5, i8),
       (s6, i10), (s7, i17), (s8, i20), (s9, i23), (s10, i27), (s11, i33),
       (s12, i39), (s13, i45), (s14, i51), (s15, i55), (s16, i59)] := by
    simp only [trPro, List.map_cons, List.map_nil, observe, hs1, hs2, hs3, hs4, hs5, hs6, hs7,
      hs8, hs9, hs10, hs11_raw, hs12_raw, hs13_raw, hs14_raw, hs15, hs16]
  have hreadsPro : fnDataBytes e false (observe s0 (trPro.map Prod.snd)) =
      ((List.range 8).map (fun j => addr (a.tree + j))).filter (pubFilter e) := by
    rw [hobsPro]
    have hacc14 : fnAccessOf i51 s14 = [⟨false, addr a.tree, 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, hr12_14]
    have hnil_step : ∀ (u : Cpu) (ins : Instr),
        (fnAccessOf ins u).filter (·.write == false) = [] →
        ∀ tl, fnDataBytes e false ((u, ins) :: tl) = fnDataBytes e false tl := by
      intro u ins hflt tl; rw [fnDataBytes_cons, hflt]; simp
    have hacc_step : ∀ (u : Cpu) (ins : Instr) da,
        fnAccessOf ins u = [da] → da.write = false →
        ∀ tl, fnDataBytes e false ((u, ins) :: tl) =
          (da.addresses.filter (pubFilter e)) ++ fnDataBytes e false tl := by
      intro u ins da ha hw tl; rw [fnDataBytes_cons, ha]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons, List.filter_nil,
        hw, beq_self_eq_true, ↓reduceIte]
      rfl
    rw [hnil_step s0 i0 (by simp [fnAccessOf, fnDataAccesses, dataAccesses]),
        hnil_step s1 i1 (by simp [fnAccessOf, fnDataAccesses, dataAccesses]),
        hnil_step s2 i2 (by simp [fnAccessOf, fnDataAccesses, dataAccesses]),
        hnil_step s3 i4 (by simp [fnAccessOf, fnDataAccesses, dataAccesses]),
        hnil_step s4 i6 (by simp [fnAccessOf, fnDataAccesses, dataAccesses]),
        hnil_step s5 i8 (by simp [fnAccessOf, fnDataAccesses, dataAccesses]),
        hnil_step s6 i10 (by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]),
        hnil_step s7 i17 (by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]),
        hnil_step s8 i20 (by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]),
        hnil_step s9 i23 (by simp [fnAccessOf, fnDataAccesses]),
        hnil_step s10 i27 (by simp [fnAccessOf, fnDataAccesses]),
        hnil_step s11 i33 (by simp [fnAccessOf, fnDataAccesses]),
        hnil_step s12 i39 (by simp [fnAccessOf, fnDataAccesses]),
        hnil_step s13 i45 (by simp [fnAccessOf, fnDataAccesses]),
        hacc_step s14 i51 _ hacc14 rfl,
        hnil_step s15 i55 (by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]),
        hnil_step s16 i59 (by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess])]
    have hnil_end : fnDataBytes e false [] = [] := rfl
    rw [hnil_end, List.append_nil]
    simp only [DataAccess.addresses]
    congr 1
    apply List.map_congr_left; intro j hj
    exact addr_add_nat a.tree j (by unfold Fits at hTreeFit; have := List.mem_range.mp hj; omega)
  have hwritesPro : fnDataBytes e true (observe s0 (trPro.map Prod.snd)) = [] := by
    rw [hobsPro]
    apply fnDataBytes_nil_of_stack
    intro x hx da hda hwb p hp'
    have hstk_off : ∀ off, rspFrame.toNat ≤ off → off + 8 ≤ rspFrame.toNat + 184 →
        ∀ j < 8, stack e (addr off + BitVec.ofNat 64 j) := by
      intro off h1 h2 j hj; rw [addr_add_nat off j (by omega)]
      apply hStackIsStack; unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hstk_off16 : ∀ off, rspFrame.toNat ≤ off → off + 16 ≤ rspFrame.toNat + 184 →
        ∀ j < 16, stack e (addr off + BitVec.ofNat 64 j) := by
      intro off h1 h2 j hj; rw [addr_add_nat off j (by omega)]
      apply hStackIsStack; unfold Within
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; rw [hsub_rsp 8 (by omega)]; exact hstk_off _ (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩
      have hs : s1.regs.get .rsp - 8#64 = addr (rspFrame.toNat + 168) := by rw [← hrsp2]; exact hrsp2'
      rw [hs]; exact hstk_off _ (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩
      have hs : s2.regs.get .rsp - 8#64 = addr (rspFrame.toNat + 160) := by rw [← hrsp3]; exact hrsp3'
      rw [hs]; exact hstk_off _ (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩
      have hs : s3.regs.get .rsp - 8#64 = addr (rspFrame.toNat + 152) := by rw [← hrsp4]; exact hrsp4'
      rw [hs]; exact hstk_off _ (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩
      have hs : s4.regs.get .rsp - 8#64 = addr (rspFrame.toNat + 144) := by rw [← hrsp5]; exact hrsp5'
      rw [hs]; exact hstk_off _ (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩
      have hs : s5.regs.get .rsp - 8#64 = addr (rspFrame.toNat + 136) := by rw [← hrsp6]; exact hrsp6'
      rw [hs]; exact hstk_off _ (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
    · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
    · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
    · simp [fnAccessOf, fnDataAccesses] at hda
    · simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset] at hda; subst hda
      rw [hrsp10, haddrOff 32 (by omega)] at hp'
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; exact hstk_off16 _ (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset] at hda; subst hda
      rw [show s11.regs.get .rsp = rspFrame from by rw [hs11]; exact hrsp10, haddrOff 48 (by omega)] at hp'
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; exact hstk_off16 _ (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset] at hda; subst hda
      rw [show s12.regs.get .rsp = rspFrame from by rw [hs12, hs11]; exact hrsp10, haddrOff 64 (by omega)] at hp'
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; exact hstk_off16 _ (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset] at hda; subst hda
      rw [show s13.regs.get .rsp = rspFrame from by rw [hs13, hs12, hs11]; exact hrsp10, haddrOff 80 (by omega)] at hp'
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; exact hstk_off16 _ (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda; subst hda; simp at hwb
    · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda; subst hda
      simp only [DataAccess.addresses, Ea.offset, Bool.false_eq_true, ↓reduceIte, hrsp15, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩
      simp only [show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
      rw [← hrspFrame_eq]
      exact hstk_off rspFrame.toNat (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda; subst hda
      simp only [DataAccess.addresses, Ea.offset, Bool.false_eq_true, ↓reduceIte, hrsp16, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩
      rw [show (0 : Val) = 0#64 from rfl, BitVec.add_zero, haddrOff 8 (by omega)]
      exact hstk_off (rspFrame.toNat + 8) (by omega) (by omega) j hj

  have hspPro : ∀ x ∈ observe s0 (trPro.map Prod.snd),
      rspFrame.toNat - 624 ≤ (x.1.regs.get .rsp).toNat ∧ (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat + 184 := by
    intro x hx; rw [hobsPro] at hx
    have hr10 := hrsp10
    have hr11 : s11.regs.get .rsp = rspFrame := by rw [hs11]; exact hr10
    have hr12 : s12.regs.get .rsp = rspFrame := by rw [hs12]; exact hr11
    have hr13 : s13.regs.get .rsp = rspFrame := by rw [hs13]; exact hr12
    have hr14 : s14.regs.get .rsp = rspFrame := by rw [hs14]; exact hr13
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [hRspFits]; omega
    · rw [hrsp1', addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hrsp2', addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hrsp3', addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hrsp4', addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hrsp5', addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hrsp6', addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hrsp7']; omega
    · rw [hrsp8]; omega
    · rw [hrsp9]; omega
    · rw [hr10]; omega
    · rw [hr11]; omega
    · rw [hr12]; omega
    · rw [hr13]; omega
    · rw [hr14]; omega
    · rw [hrsp15]; omega
    · rw [hrsp16]; omega

  have hcallsPro : calls e (observe s0 (trPro.map Prod.snd)) = [] := by
    apply calls_eq_nil_of_no_call; intro x hx; rw [hobsPro] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hclPro : ∀ p ∈ trPro, isReturn p.2 = false ∧ isCall p.2 = false := by
    intro p hp; simp only [trPro, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl, rfl⟩
  have hinv0 : LoopInv e m a rspFrame s17.mem 0 s17 :=
    { live := hl17, rip := hrip17', rsp := hrsp17, r12 := hr12_17, r13 := hr13_17, df := hdf17',
      sizeSlot := hs17_size, heightSlot := hs17_height, nodeBytes := hs17_node, zeroBytes := hs17_zero,
      pres := fun _ _ _ => rfl }
  refine ⟨s17, trPro, hrunPro, hclPro, hinv0, hloadC17, hloadE1_17, hloadS17, hs17_tree,
    hs17_saved 176 .rbx (Or.inl ⟨rfl, rfl⟩),
    hs17_saved 168 .rbp (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    hs17_saved 160 .r12 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    hs17_saved 152 .r13 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
    hs17_saved 144 .r14 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))),
    hs17_saved 136 .r15 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))),
    hs17_pres_out, hreadsPro, hwritesPro, hcallsPro, hspPro, rfl⟩

set_option maxHeartbeats 1200000 in
private theorem run_iter
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (disp0 disp1 disp2 e1Base shaBase rspFrame : Val) (memRef : Mem)
    (hTextFit : e.base.toNat + e.textSize ≤ 2 ^ 64)
    (hBaseE1 : e.base.toNat + 267 ≤ e1Base.toNat)
    (hE1Sha : e1Base.toNat + 100 ≤ shaBase.toNat)
    (hShaText : shaBase.toNat + Crypto.X86_64.image.size ≤ e.base.toNat + e.textSize)
    (hShaCan : ∀ p, (Crypto.X86_64.imageRegion shaBase).Contains p → canonical p = true)
    (hDisp0 : disp0 = e1Base - (e.base + 117#64))
    (hDisp1 : disp1 = e1Base - (e.base + 159#64))
    (hCalleeE1 : e.calleeName e1Base = "lantern_e1_hash2")
    (hCalleeSha : e.calleeName shaBase = "crypto_sha256")
    (hFetchEq : e.fetch = combinedFetch disp0 disp1 disp2 (shaBase - (e1Base + 95#64)) e.base e1Base shaBase)
    (hStackBound : 624 ≤ rspFrame.toNat ∧ rspFrame.toNat + 192 ≤ 2 ^ 64)
    (hRspMod : rspFrame.toNat % 16 = 0)
    (hTreeFit : Fits a.tree 1032) (hTreeMod : a.tree % 8 = 0)
    (hRefLoadC : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base memRef)
    (hRefLoadE1 : bytesLoaded (e1Bytes (shaBase - (e1Base + 95#64))) e1Base memRef)
    (hRefLoadS : Crypto.X86_64.ImageLoaded shaBase memRef)
    (hRefTree : ∀ p, Within a.tree 1032 p → memRef.read p = m p)
    (hStackIsStack : ∀ p, Within (rspFrame.toNat - 624) 816 p → stack e p)
    (hStackNotCode : ∀ p, Within (rspFrame.toNat - 624) 816 p → ¬Contract.code e p)
    (hTreeNotStack : ∀ p, Within a.tree 1032 p → ¬Within (rspFrame.toNat - 624) 816 p)
    (hCan68 : canonical (e.base + 68#64) = true)
    (hE1Can0 : canonical e1Base = true)
    (h : Nat) (hlt : h < 32) (s0 : Cpu) (hinv : LoopInv e m a rspFrame memRef h s0) :
    ∃ sNext tr,
      Run e.fetch s0 tr sNext ∧
      (∀ d rest, closes d (tr ++ rest) = closes d rest) ∧
      (if h + 1 < 32 then LoopInv e m a rspFrame memRef (h + 1) sNext
       else sNext.ms = none ∧ sNext.rip = e.base + 204#64 ∧
         sNext.regs.get .rsp = rspFrame ∧ sNext.regs.get .r12 = addr a.tree ∧
         sNext.regs.get .r13 = addr a.out ∧ sNext.flags.df = false ∧
         HoldsBytes sNext.mem.read (rspFrame.toNat + 32) (loopRun m a.tree 32).1 ∧
         ∀ p, ¬Within rspFrame.toNat 128 p → ¬Within (rspFrame.toNat - 624) 624 p →
           sNext.mem.read p = memRef.read p) ∧
      fnDataBytes e false (observe s0 (tr.map Prod.snd)) = iterReads e m a h ∧
      fnDataBytes e true (observe s0 (tr.map Prod.snd)) = [] ∧
      calls e (observe s0 (tr.map Prod.snd)) =
        ["lantern_e1_hash2", "crypto_sha256", "lantern_e1_hash2", "crypto_sha256"] ∧
      (∀ x ∈ observe s0 (tr.map Prod.snd),
        rspFrame.toNat - 624 ≤ (x.1.regs.get .rsp).toNat ∧
        (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat + 184) ∧
      tr.length = iterSteps m a h := by
  let e1Disp := shaBase - (e1Base + 95#64)
  have hShaFit : shaBase.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64 := by omega
  have hE1Fit : e1Base.toNat + 100 ≤ 2 ^ 64 := by omega
  have hrspFrame_eq : addr rspFrame.toNat = rspFrame := by apply BitVec.eq_of_toNat_eq; simp [addr]
  have haddrOff : ∀ off, off ≤ 128 → rspFrame + BitVec.ofNat 64 off = addr (rspFrame.toNat + off) := fun off hoff => by
    conv_lhs => rw [← hrspFrame_eq]
    exact addr_add_nat rspFrame.toNat off (by omega)
  have hfitOff : ∀ off, off ≤ 120 → Fits (rspFrame.toNat + off) 8 := fun off hoff => by unfold Fits; omega
  have hadd8_nat : ∀ x, x + 8 < 2 ^ 64 → addr x + (8 : Val) = addr (x + 8) := fun x hx => by
    rw [show (8 : Val) = BitVec.ofNat 64 8 from rfl, addr_add_nat x 8 hx]
  have hsub8 : rspFrame - 8#64 = addr (rspFrame.toNat - 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [addr_sub_eq rspFrame 8 (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hstkSha : ∀ p, Within (rspFrame.toNat - 624) 624 p → stack e p := fun p ⟨h1, h2⟩ =>
    hStackIsStack p ⟨by omega, by omega⟩
  have hncSha : ∀ p, Within (rspFrame.toNat - 624) 624 p → ¬Contract.code e p := fun p ⟨h1, h2⟩ =>
    hStackNotCode p ⟨by omega, by omega⟩
  have hstkFrm : ∀ off, off ≤ 96 → ∀ p, Within (rspFrame.toNat + off) 32 p → stack e p := fun off hoff p ⟨h1, h2⟩ =>
    hStackIsStack p ⟨by omega, by omega⟩
  have hncFrm : ∀ off, off ≤ 96 → ∀ p, Within (rspFrame.toNat + off) 32 p → ¬Contract.code e p := fun off hoff p ⟨h1, h2⟩ =>
    hStackNotCode p ⟨by omega, by omega⟩
  have hnssFrm : ∀ off, off ≤ 96 → ∀ p, Within (rspFrame.toNat + off) 32 p → ¬Within (rspFrame.toNat - 624) 624 p :=
    fun off hoff p ⟨h1, h2⟩ ⟨s1, s2⟩ => by omega
  have hloads_of_pres : ∀ mem : Mem,
      (∀ p, ¬Within rspFrame.toNat 128 p → ¬Within (rspFrame.toNat - 624) 624 p → mem.read p = memRef.read p) →
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base mem ∧
      bytesLoaded (e1Bytes e1Disp) e1Base mem ∧ Crypto.X86_64.ImageLoaded shaBase mem := by
    intro mem hpr
    have hnot_code : ∀ p, Contract.code e p → ¬Within rspFrame.toNat 128 p ∧ ¬Within (rspFrame.toNat - 624) 624 p := by
      intro p hc
      exact ⟨fun hw => hStackNotCode p ⟨by unfold Within at hw; omega, by unfold Within at hw; omega⟩ hc,
             fun hw => hStackNotCode p ⟨by unfold Within at hw; omega, by unfold Within at hw; omega⟩ hc⟩
    refine ⟨bytesLoaded_preserved _ _ _ _ hRefLoadC (fun p hp => ?_),
            bytesLoaded_preserved _ _ _ _ hRefLoadE1 (fun p hp => ?_),
            imageLoaded_preserved _ _ _ hShaFit hRefLoadS (fun p hp => ?_)⟩
    · have hc : Contract.code e p := by unfold Contract.code; rw [linkedBytes_size] at hp; omega
      exact hpr p (hnot_code p hc).1 (hnot_code p hc).2
    · have hlt_p := p.isLt
      have h1 : e1Base.toNat ≤ p.toNat := by
        have := e1Base.isLt; by_cases hge : e1Base.toNat ≤ p.toNat
        · exact hge
        · exfalso; rw [BitVec.toNat_sub] at hp; rw [e1Bytes_size] at hp
          have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + p.toNat - e1Base.toNat := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)] at hp; omega
      have hsub : (p - e1Base).toNat = p.toNat - e1Base.toNat := by
        rw [BitVec.toNat_sub]; have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e1Base.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [e1Bytes_size] at hp
      have hc := (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
      exact hpr p (hnot_code p hc).1 (hnot_code p hc).2
    · have h1 : shaBase.toNat ≤ p.toNat := hp.1
      have h2 : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := hp.2
      have hShaText' := hShaText
      rw [shaImage_size] at h2 hShaText'
      have hc := (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
      exact hpr p (hnot_code p hc).1 (hnot_code p hc).2

  have ⟨hs0_loadC, hs0_loadE1, hs0_loadS⟩ := hloads_of_pres s0.mem hinv.pres
  have hfetch_c : ∀ s (off : Nat) (i : Instr),
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s.mem →
      s.rip = e.base + BitVec.ofNat 64 off →
      instrAt disp0 disp1 disp2 off = some i → off + i.len ≤ 267 → e.fetch s = some i :=
    fun s off i hld hrip hi hfit =>
      fetch_caller e disp0 disp1 disp2 e1Disp e1Base shaBase hFetchEq s off i hld hrip hi hfit

  -- 68..95
  have hf68 : e.fetch s0 = some i68 := hfetch_c s0 68 i68 hs0_loadC hinv.rip rfl (by decide)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step i68 s0 := ⟨_, rfl⟩
  have ⟨hl1, hrip1, hrcx1, hrg1, hxmm1, hdf1, hmem1⟩ :=
    hs1 ▸ step_mov_rm .rcx { base := some .rsp, disp := 8#64 } 5 s0 hinv.live rfl
  have hrcx1' : s1.regs.get .rcx = BitVec.ofNat 64 h := by
    rw [hrcx1]; simp [Ea.addr, Ea.offset, hinv.rsp, hinv.heightSlot]
  have hrsp1 : s1.regs.get .rsp = rspFrame := by rw [hrg1 .rsp (by decide), hinv.rsp]
  have hr12_1 : s1.regs.get .r12 = addr a.tree := by rw [hrg1 .r12 (by decide), hinv.r12]
  have hr13_1 : s1.regs.get .r13 = addr a.out := by rw [hrg1 .r13 (by decide), hinv.r13]
  have hloadC1 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s1.mem := by rw [hmem1]; exact hs0_loadC

  have hf73 : e.fetch s1 = some i73 := hfetch_c s1 73 i73 hloadC1 (by rw [hrip1, hinv.rip, BitVec.add_assoc]; rfl) rfl (by decide)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step i73 s1 := ⟨_, rfl⟩
  have ⟨hl2, hrip2, hrcx2, hrg2, hxmm2, hdf2, hmem2⟩ := hs2 ▸ step_shl_rcx_5 s1 hl1
  have hrcx2' : s2.regs.get .rcx = BitVec.ofNat 64 (32 * h) := by
    rw [hrcx2, hrcx1']; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : h < 2 ^ 64), Nat.shiftLeft_eq]
    rw [show h * 2 ^ 5 = 32 * h by omega, Nat.mod_eq_of_lt (by omega : 32 * h < 2 ^ 64)]
  have hrsp2 : s2.regs.get .rsp = rspFrame := by rw [hrg2 .rsp (by decide), hrsp1]
  have hr12_2 : s2.regs.get .r12 = addr a.tree := by rw [hrg2 .r12 (by decide), hr12_1]
  have hr13_2 : s2.regs.get .r13 = addr a.out := by rw [hrg2 .r13 (by decide), hr13_1]
  have hloadC2 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s2.mem := by rw [hmem2]; exact hloadC1

  have hrip2' : s2.rip = e.base + 77#64 := by rw [hrip2, hrip1, hinv.rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hf77 : e.fetch s2 = some i77 := hfetch_c s2 77 i77 hloadC2 hrip2' rfl (by decide)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = X86.step i77 s2 := ⟨_, rfl⟩
  have ⟨hl3, hrip3, hrdi3, hrg3, hxmm3, hdf3, hmem3⟩ :=
    hs3 ▸ step_lea_ea .rdi { base := some .r12, index := some .rcx, disp := 8#64 } 5 s2 hl2 rfl
  have hrdi3' : s3.regs.get .rdi = addr (a.tree + 8 + 32 * h) := by
    rw [hrdi3]; simp [Ea.offset, Scale.toVal, hr12_2, hrcx2']
    apply BitVec.eq_of_toNat_eq
    unfold Fits at hTreeFit
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hrsp3 : s3.regs.get .rsp = rspFrame := by rw [hrg3 .rsp (by decide), hrsp2]
  have hr12_3 : s3.regs.get .r12 = addr a.tree := by rw [hrg3 .r12 (by decide), hr12_2]
  have hr13_3 : s3.regs.get .r13 = addr a.out := by rw [hrg3 .r13 (by decide), hr13_2]
  have hloadC3 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s3.mem := by rw [hmem3]; exact hloadC2

  have hrip3' : s3.rip = e.base + 82#64 := by rw [hrip3, hrip2', BitVec.add_assoc]; rfl
  have hf82 : e.fetch s3 = some i82 := hfetch_c s3 82 i82 hloadC3 hrip3' rfl (by decide)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = X86.step i82 s3 := ⟨_, rfl⟩
  have ⟨hl4, hrip4, hrsi4, hrg4, hxmm4, hdf4, hmem4⟩ :=
    hs4 ▸ step_lea_ea .rsi { base := some .rsp, disp := 32#64 } 5 s3 hl3 rfl
  have hrsi4' : s4.regs.get .rsi = addr (rspFrame.toNat + 32) := by
    rw [hrsi4]; simp [Ea.offset, hrsp3, haddrOff 32 (by omega)]
  have hrdi4 : s4.regs.get .rdi = addr (a.tree + 8 + 32 * h) := by rw [hrg4 .rdi (by decide), hrdi3']
  have hrsp4 : s4.regs.get .rsp = rspFrame := by rw [hrg4 .rsp (by decide), hrsp3]
  have hr12_4 : s4.regs.get .r12 = addr a.tree := by rw [hrg4 .r12 (by decide), hr12_3]
  have hr13_4 : s4.regs.get .r13 = addr a.out := by rw [hrg4 .r13 (by decide), hr13_3]
  have hloadC4 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s4.mem := by rw [hmem4]; exact hloadC3

  have hrip4' : s4.rip = e.base + 87#64 := by rw [hrip4, hrip3', BitVec.add_assoc]; rfl
  have hf87 : e.fetch s4 = some i87 := hfetch_c s4 87 i87 hloadC4 hrip4' rfl (by decide)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = X86.step i87 s4 := ⟨_, rfl⟩
  have ⟨hl5, hrip5, hrg5, hxmm5, hdf5, hcond5, hmem5⟩ := hs5 ▸ step_test_rsp_1 s4 hl4
  have hs4_sz : s4.mem.readSize .q (s4.regs.get .rsp) = BitVec.ofNat 64 (loopRun m a.tree h).2.2 := by
    rw [hrsp4, hmem4, hmem3, hmem2, hmem1]; exact hinv.sizeSlot
  have hsz_lt : (loopRun m a.tree h).2.2 < 2 ^ 64 := by
    rw [countAt_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (u64At_lt m a.tree)
  have hcond5' : Cc.ne.eval s5.flags = decide ((loopRun m a.tree h).2.2 % 2 = 1) := by
    rw [hcond5, hs4_sz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]
  have hrip5' : s5.rip = e.base + 95#64 := by rw [hrip5, hrip4', BitVec.add_assoc]; rfl
  have hrsp5 : s5.regs.get .rsp = rspFrame := by rw [hrg5, hrsp4]
  have hrdi5 : s5.regs.get .rdi = addr (a.tree + 8 + 32 * h) := by rw [hrg5, hrdi4]
  have hrsi5 : s5.regs.get .rsi = addr (rspFrame.toNat + 32) := by rw [hrg5, hrsi4']
  have hr12_5 : s5.regs.get .r12 = addr a.tree := by rw [hrg5, hr12_4]
  have hr13_5 : s5.regs.get .r13 = addr a.out := by rw [hrg5, hr13_4]
  have hdf5' : s5.flags.df = false := by rw [hdf5, hdf4, hdf3, hdf2, hdf1, hinv.df]
  have hmem5_eq : s5.mem = s0.mem := by rw [hmem5, hmem4, hmem3, hmem2, hmem1]
  have hloadC5 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s5.mem := by rw [hmem5_eq]; exact hs0_loadC

  have hf95 : e.fetch s5 = some i95 := hfetch_c s5 95 i95 hloadC5 hrip5' rfl (by decide)
  have hcan107 : canonical (s5.rip + 2#64 + 10#64) = true := by
    rw [hrip5', BitVec.add_assoc, BitVec.add_assoc]
    exact bytesLoaded_canonical_at hloadC5 107 (by rw [linkedBytes_size]; decide)
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = X86.step i95 s5 := ⟨_, rfl⟩
  have hs6_eq : s6 = { s5 with rip := if Cc.ne.eval s5.flags = true then s5.rip + 2#64 + 10#64 else s5.rip + 2#64 } :=
    hs6.trans (step_jcc .ne 10#64 hl5 (fun _ => hcan107))

  -- Branch to 107
  have hbr : ∃ sPre107 trBranch leftAddr rightAddr,
      Run e.fetch s6 trBranch sPre107 ∧
      (∀ p ∈ trBranch, isReturn p.2 = false ∧ isCall p.2 = false) ∧
      sPre107.ms = none ∧ sPre107.rip = e.base + 107#64 ∧
      sPre107.regs.get .rsp = rspFrame ∧ sPre107.regs.get .rdi = addr leftAddr ∧
      sPre107.regs.get .rsi = addr rightAddr ∧ sPre107.regs.get .r12 = addr a.tree ∧
      sPre107.regs.get .r13 = addr a.out ∧ sPre107.flags.df = false ∧ sPre107.mem = s0.mem ∧
      E1Hash2.entry sPre107.mem.read ⟨leftAddr, rightAddr, rspFrame.toNat + 96⟩ ∧
      (∀ p, Within leftAddr 32 p → ¬Within (rspFrame.toNat - 624) 624 p) ∧
      (∀ p, Within rightAddr 32 p → ¬Within (rspFrame.toNat - 624) 624 p) ∧
      bytesAt sPre107.mem.read leftAddr 32 =
        (if (loopRun m a.tree h).2.2 % 2 = 1 then bytesAt m (a.tree + 8 + 32 * h) 32 else (loopRun m a.tree h).1) ∧
      bytesAt sPre107.mem.read rightAddr 32 =
        (if (loopRun m a.tree h).2.2 % 2 = 1 then (loopRun m a.tree h).1 else (loopRun m a.tree h).2.1) ∧
      fnDataBytes e false (observe s6 (trBranch.map Prod.snd)) = [] ∧
      fnDataBytes e true (observe s6 (trBranch.map Prod.snd)) = [] ∧
      calls e (observe s6 (trBranch.map Prod.snd)) = [] ∧
      (∀ x ∈ observe s6 (trBranch.map Prod.snd),
        rspFrame.toNat - 624 ≤ (x.1.regs.get .rsp).toNat ∧ (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat + 184) ∧
      trBranch.length = (if (loopRun m a.tree h).2.2 % 2 = 1 then 0 else 2) ∧
      (((List.range 16).map (fun j => addr (leftAddr + j)) ++
        (List.range 16).map (fun j => addr (leftAddr + 16 + j))) ++
       ((List.range 16).map (fun j => addr (rightAddr + j)) ++
        (List.range 16).map (fun j => addr (rightAddr + 16 + j)))).filter (pubFilter e) =
        iterReads e m a h := by
    have hpow_mod : (loopRun m a.tree h).2.2 % 2 = (countAt m a.tree >>> h) % 2 := by
      rw [countAt_div_pow, Nat.shiftRight_eq_div_pow]
    by_cases hodd : (loopRun m a.tree h).2.2 % 2 = 1
    · have hodd_c : (countAt m a.tree >>> h) % 2 = 1 := by rwa [← hpow_mod]
      have hct : Cc.ne.eval s5.flags = true := by rw [hcond5', hodd]; decide
      have hs6' : s6.ms = none ∧ s6.rip = e.base + 107#64 ∧ s6.regs = s5.regs ∧ s6.flags = s5.flags ∧ s6.mem = s5.mem := by
        rw [hs6_eq, hct]; dsimp only
        exact ⟨hl5, by rw [hrip5', BitVec.add_assoc, BitVec.add_assoc]; rfl, rfl, rfl, rfl⟩
      have hs0_tree : bytesAt s0.mem.read (a.tree + 8 + 32 * h) 32 = bytesAt m (a.tree + 8 + 32 * h) 32 := by
        apply bytesAt_congr; intro j hj
        have hw : Within a.tree 1032 (addr (a.tree + 8 + 32 * h + j)) := by
          rw [show a.tree + 8 + 32 * h + j = a.tree + (8 + 32 * h + j) by omega,
              ← addr_add_nat a.tree (8 + 32 * h + j) (by unfold Fits at hTreeFit; omega)]
          exact within_of_add hTreeFit (by omega)
        have hns := hTreeNotStack _ hw
        rw [hinv.pres _ (fun ⟨x1, x2⟩ => hns ⟨by omega, by omega⟩) (fun ⟨x1, x2⟩ => hns ⟨by omega, by omega⟩)]
        exact hRefTree _ hw
      have hfilt_r : ((List.range 16).map (fun j => addr (rspFrame.toNat + 32 + j)) ++
          (List.range 16).map (fun j => addr (rspFrame.toNat + 32 + 16 + j))).filter (pubFilter e) = [] := by
        rw [List.filter_eq_nil_iff]; intro p hp
        simp only [List.mem_append, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · have hst := hstkFrm 32 (by omega) (addr (rspFrame.toNat + 32 + j)) ⟨by
              have hlt' : rspFrame.toNat + 32 + j < 2 ^ 64 := by omega
              rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega, by
              have hlt' : rspFrame.toNat + 32 + j < 2 ^ 64 := by omega
              rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega⟩
          simp [pubFilter, hst]
        · have hst := hstkFrm 32 (by omega) (addr (rspFrame.toNat + 32 + 16 + j)) ⟨by
              have hlt' : rspFrame.toNat + 32 + 16 + j < 2 ^ 64 := by omega
              rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega, by
              have hlt' : rspFrame.toNat + 32 + 16 + j < 2 ^ 64 := by omega
              rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega⟩
          simp [pubFilter, hst]
      refine ⟨s6, [], a.tree + 8 + 32 * h, rspFrame.toNat + 32, .nil s6, (fun _ hx => by cases hx),
        hs6'.1, hs6'.2.1, by rw [hs6'.2.2.1]; exact hrsp5, by rw [hs6'.2.2.1]; exact hrdi5,
        by rw [hs6'.2.2.1]; exact hrsi5, by rw [hs6'.2.2.1]; exact hr12_5,
        by rw [hs6'.2.2.1]; exact hr13_5, by rw [hs6'.2.2.2.1]; exact hdf5',
        hs6'.2.2.2.2.trans hmem5_eq,
        by
          dsimp only [E1Hash2.entry]
          refine ⟨by omega, by unfold Fits at hTreeFit ⊢; omega, by omega, by unfold Fits; omega,
            by omega, by unfold Fits; omega, ?_, by unfold Apart; omega⟩
          apply apart_of_disjoint _ _ (by unfold Fits at hTreeFit ⊢; omega) (by unfold Fits; omega)
          intro p ⟨h1, h2⟩ ⟨h3, h4⟩
          exact hTreeNotStack p ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
        fun p ⟨h1, h2⟩ ⟨s1, s2⟩ => hTreeNotStack p ⟨by omega, by omega⟩ ⟨s1, by omega⟩,
        hnssFrm 32 (by omega),
        by simp only [hodd, ↓reduceIte]; rw [hs6'.2.2.2.2, hmem5_eq]; exact hs0_tree,
        by simp only [hodd, ↓reduceIte]; rw [hs6'.2.2.2.2, hmem5_eq]
           have hsz := (loopRun_sizes m a.tree h).1
           simpa [hsz] using holdsBytes_eq_bytesAt s0.mem.read (rspFrame.toNat + 32) _ (by rw [hsz]; unfold Fits; omega) hinv.nodeBytes,
        rfl, rfl, rfl, (fun _ hx => by cases hx), by simp [hodd], ?_⟩
      simp only [List.filter_append, hfilt_r, List.append_nil, iterReads, hodd_c, ↓reduceIte]
    · have hev_c : ¬((countAt m a.tree >>> h) % 2 = 1) := by rwa [← hpow_mod]
      have hcf : Cc.ne.eval s5.flags = false := by rw [hcond5']; simp [hodd]
      have hs6' : s6.ms = none ∧ s6.rip = e.base + 97#64 ∧ s6.regs = s5.regs ∧ s6.flags = s5.flags ∧ s6.mem = s5.mem := by
        simp only [hs6_eq, hcf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hl5, by rw [hrip5', BitVec.add_assoc]; rfl, trivial, trivial, trivial⟩
      have hloadC6 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s6.mem := by rw [hs6'.2.2.2.2]; exact hloadC5
      have hf97 : e.fetch s6 = some i97 := hfetch_c s6 97 i97 hloadC6 hs6'.2.1 rfl (by decide)
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = X86.step i97 s6 := ⟨_, rfl⟩
      have ⟨hl7, hrip7, hrdi7, hrg7, hxmm7, hdf7, hmem7⟩ :=
        hs7 ▸ step_lea_ea .rdi { base := some .rsp, disp := 32#64 } 5 s6 hs6'.1 rfl
      have hrsp7 : s7.regs.get .rsp = rspFrame := by rw [hrg7 .rsp (by decide), hs6'.2.2.1, hrsp5]
      have hrdi7' : s7.regs.get .rdi = addr (rspFrame.toNat + 32) := by
        rw [hrdi7]; simp [Ea.offset, hs6'.2.2.1, hrsp5, haddrOff 32 (by omega)]
      have hrip7' : s7.rip = e.base + 102#64 := by rw [hrip7, hs6'.2.1, BitVec.add_assoc]; rfl
      have hloadC7 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s7.mem := by rw [hmem7]; exact hloadC6
      have hf102 : e.fetch s7 = some i102 := hfetch_c s7 102 i102 hloadC7 hrip7' rfl (by decide)
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = X86.step i102 s7 := ⟨_, rfl⟩
      have ⟨hl8, hrip8, hrsi8, hrg8, hxmm8, hdf8, hmem8⟩ :=
        hs8 ▸ step_lea_ea .rsi { base := some .rsp, disp := 64#64 } 5 s7 hl7 rfl
      have hrsi8' : s8.regs.get .rsi = addr (rspFrame.toNat + 64) := by
        rw [hrsi8]; simp [Ea.offset, hrsp7, haddrOff 64 (by omega)]
      have hrsp8 : s8.regs.get .rsp = rspFrame := by rw [hrg8 .rsp (by decide), hrsp7]
      have hrdi8 : s8.regs.get .rdi = addr (rspFrame.toNat + 32) := by rw [hrg8 .rdi (by decide), hrdi7']
      have hr12_8 : s8.regs.get .r12 = addr a.tree := by rw [hrg8 .r12 (by decide), hrg7 .r12 (by decide), hs6'.2.2.1, hr12_5]
      have hr13_8 : s8.regs.get .r13 = addr a.out := by rw [hrg8 .r13 (by decide), hrg7 .r13 (by decide), hs6'.2.2.1, hr13_5]
      have hdf8' : s8.flags.df = false := by rw [hdf8, hdf7, hs6'.2.2.2.1, hdf5']
      have hmem8' : s8.mem = s0.mem := by rw [hmem8, hmem7, hs6'.2.2.2.2, hmem5_eq]
      have hobsB : observe s6 ([(s6.rip, i97), (s7.rip, i102)].map Prod.snd) = [(s6, i97), (s7, i102)] := by
        simp [observe, hs7]
      have hfilt_lr : (((List.range 16).map (fun j => addr (rspFrame.toNat + 32 + j)) ++
          (List.range 16).map (fun j => addr (rspFrame.toNat + 32 + 16 + j))) ++
          ((List.range 16).map (fun j => addr (rspFrame.toNat + 64 + j)) ++
          (List.range 16).map (fun j => addr (rspFrame.toNat + 64 + 16 + j)))).filter (pubFilter e) = [] := by
        rw [List.filter_eq_nil_iff]; intro p hp
        simp only [List.mem_append, List.mem_map, List.mem_range] at hp
        rcases hp with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;>
        · simp only [pubFilter]
          rw [decide_eq_true (hStackIsStack _ (by
            unfold Within; simp only [addr, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega))]
          simp
      refine ⟨s8, [(s6.rip, i97), (s7.rip, i102)], rspFrame.toNat + 32, rspFrame.toNat + 64,
        .step hs6'.1 hf97 (hs7 ▸ .step hl7 hf102 (hs8 ▸ .nil s8)),
        fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl <;> exact ⟨rfl, rfl⟩,
        hl8, by rw [hrip8, hrip7', BitVec.add_assoc]; rfl, hrsp8, hrdi8, hrsi8', hr12_8, hr13_8, hdf8', hmem8',
        by
          dsimp only [E1Hash2.entry]
          refine ⟨by omega, by unfold Fits; omega, by omega, by unfold Fits; omega,
            by omega, by unfold Fits; omega, by unfold Apart; omega, by unfold Apart; omega⟩,
        hnssFrm 32 (by omega), hnssFrm 64 (by omega),
        by simp only [hodd, ↓reduceIte]; rw [hmem8']
           have hsz := (loopRun_sizes m a.tree h).1
           simpa [hsz] using holdsBytes_eq_bytesAt s0.mem.read (rspFrame.toNat + 32) _ (by rw [hsz]; unfold Fits; omega) hinv.nodeBytes,
        by simp only [hodd, ↓reduceIte]; rw [hmem8']
           have hsz := (loopRun_sizes m a.tree h).2
           simpa [hsz] using holdsBytes_eq_bytesAt s0.mem.read (rspFrame.toNat + 64) _ (by rw [hsz]; unfold Fits; omega) hinv.zeroBytes,
        by rw [hobsB]; simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, i97, i102],
        by rw [hobsB]; simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, i97, i102],
        by rw [hobsB]; apply calls_eq_nil_of_no_call; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl <;> rfl,
        fun x hx => by rw [hobsB] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                       rcases hx with rfl|rfl <;> [rw [hs6'.2.2.1, hrsp5]; rw [hrsp7]] <;> omega,
        by simp [hodd], by rw [hfilt_lr]; simp [iterReads, hev_c]⟩

  rcases hbr with ⟨sPre107, trBranch, leftAddr, rightAddr,
      hrunBranch, hclBranch, hlive107, hrip107, hrsp107, hrdi107, hrsi107, hr12_107, hr13_107, hdf107, hmem107,
      hEntry0, hleftNotShaStk, hrightNotShaStk, hleftBytes, hrightBytes,
      hobsBranch_reads, hobsBranch_writes, hobsBranch_calls, hobsBranch_sp, hlenBranch, hiterReads_eq⟩

  have hleftFit : Fits leftAddr 32 := hEntry0.2.1
  have hrightFit : Fits rightAddr 32 := hEntry0.2.2.2.1

  -- 107: lea 96(%rsp), %rdx
  have hloadC107 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base sPre107.mem := by rw [hmem107]; exact hs0_loadC
  have hloadE1_107 : bytesLoaded (e1Bytes e1Disp) e1Base sPre107.mem := by rw [hmem107]; exact hs0_loadE1
  have hloadS107 : Crypto.X86_64.ImageLoaded shaBase sPre107.mem := by rw [hmem107]; exact hs0_loadS
  have hf107 : e.fetch sPre107 = some i107 := hfetch_c sPre107 107 i107 hloadC107 hrip107 rfl (by decide)
  obtain ⟨s107, hs107⟩ : ∃ s, s = X86.step i107 sPre107 := ⟨_, rfl⟩
  have ⟨hl107', hrip107', hrdx107, hrg107, hxmm107, hdf107', hmem107'⟩ :=
    hs107 ▸ step_lea_ea .rdx { base := some .rsp, disp := 96#64 } 5 sPre107 hlive107 rfl
  have hrdx107' : s107.regs.get .rdx = addr (rspFrame.toNat + 96) := by
    rw [hrdx107]; simp [Ea.offset, hrsp107, haddrOff 96 (by omega)]
  have hrsp107' : s107.regs.get .rsp = rspFrame := by rw [hrg107 .rsp (by decide), hrsp107]
  have hrdi107' : s107.regs.get .rdi = addr leftAddr := by rw [hrg107 .rdi (by decide), hrdi107]
  have hrsi107' : s107.regs.get .rsi = addr rightAddr := by rw [hrg107 .rsi (by decide), hrsi107]
  have hr12_107' : s107.regs.get .r12 = addr a.tree := by rw [hrg107 .r12 (by decide), hr12_107]
  have hr13_107' : s107.regs.get .r13 = addr a.out := by rw [hrg107 .r13 (by decide), hr13_107]
  have hrip107_eq : s107.rip = e.base + 112#64 := by rw [hrip107', hrip107, BitVec.add_assoc]; rfl
  have hloadC107' : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s107.mem := by rw [hmem107']; exact hloadC107

  -- 112: call lantern_e1_hash2 -> retAddr = e.base + 117#64
  have hf112 : e.fetch s107 = some (i112 disp0) := hfetch_c s107 112 (i112 disp0) hloadC107' hrip107_eq rfl (by simp [i112])
  have htarget112 : s107.rip + 5#64 + disp0 = e1Base := by rw [hrip107_eq, hDisp0]; bv_omega
  have hcan112 : canonical (s107.rip + 5#64 + disp0) = true := by rw [htarget112]; exact hE1Can0
  obtain ⟨sC0, hsC0⟩ : ∃ s, s = X86.step (i112 disp0) s107 := ⟨_, rfl⟩
  have ⟨hlC0, hripC0, hrspC0, hrgC0, hxmmC0, hdfC0, hmemC0⟩ :=
    hsC0 ▸ step_call_rel disp0 5 s107 hl107' hcan112
  have hrspC0' : sC0.regs.get .rsp = addr (rspFrame.toNat - 8) := by
    rw [hrspC0, hrsp107', ← hrspFrame_eq]
    apply BitVec.eq_of_toNat_eq
    rw [addr_sub_eq _ 8 (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      addr, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmemC0' : sC0.mem = sPre107.mem.writeSize .q (addr (rspFrame.toNat - 8)) (e.base + 117#64) := by
    rw [hmemC0, hmem107', hrsp107', hrip107_eq, BitVec.add_assoc]
    have hs : rspFrame - 8#64 = addr (rspFrame.toNat - 8) := by rw [← hrspC0', hrspC0, hrsp107']
    rw [hs]; rfl
  have hpresC0 : ∀ p, ¬Within rspFrame.toNat 128 p → ¬Within (rspFrame.toNat - 624) 624 p →
      sC0.mem.read p = memRef.read p := by
    intro p hnw1 hnw2
    rw [hmemC0', writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _
        (fun ⟨h1, h2⟩ => hnw2 ⟨by omega, by omega⟩), hmem107]
    exact hinv.pres p hnw1 hnw2
  have ⟨hloadCC0, hloadE1C0, hloadSC0⟩ := hloads_of_pres sC0.mem hpresC0
  have hretSlotC0 : sC0.mem.readSize .q (sC0.regs.get .rsp) = e.base + 117#64 := by
    rw [hmemC0', hrspC0']
    exact readSize_q_writeSize_q _ _ _ (by unfold Fits; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hretCanonC0 : canonical (e.base + 117#64) = true :=
    bytesLoaded_canonical_at hloadCC0 117 (by rw [linkedBytes_size]; decide)
  obtain ⟨sPost0, trC0, res0⟩ := run_e1_hash2 e disp0 disp1 disp2 e1Base shaBase rspFrame (e.base + 117#64)
    leftAddr rightAddr (rspFrame.toNat + 96) sC0
    hTextFit hBaseE1 hE1Sha hShaText hShaCan hCalleeE1 hCalleeSha hFetchEq hloadCC0 hloadE1C0 hloadSC0
    hStackBound hRspMod hncSha hstkSha hlC0 (by rw [hdfC0, hdf107', hdf107])
    (by rw [hripC0, htarget112]) hrspC0' hretSlotC0 hretCanonC0
    (by rw [hrgC0 .rdi (by decide), hrdi107']) (by rw [hrgC0 .rsi (by decide), hrsi107'])
    (by rw [hrgC0 .rdx (by decide), hrdx107'])
    hEntry0 hleftNotShaStk hrightNotShaStk (hnssFrm 96 (by omega)) (hncFrm 96 (by omega))
  have hpresPost0 : ∀ p, ¬Within rspFrame.toNat 128 p → ¬Within (rspFrame.toNat - 624) 624 p →
      sPost0.mem.read p = memRef.read p := by
    intro p hnw1 hnw2
    have hnw32 : ¬Within (rspFrame.toNat + 96) 32 p := fun ⟨h1, h2⟩ => hnw1 ⟨by omega, by omega⟩
    rw [res0.frame p hnw32 hnw2]; exact hpresC0 p hnw1 hnw2
  have hnodeTemp0 : HoldsBytes sPost0.mem.read (rspFrame.toNat + 96) (loopRun m a.tree (h + 1)).1 := by
    have hdig := res0.digest
    have hsC0_l : bytesAt sC0.mem.read leftAddr 32 = bytesAt sPre107.mem.read leftAddr 32 := by
      apply bytesAt_congr; intro j hj
      rw [hmemC0', writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (fun hw => by
        unfold Fits at hleftFit
        apply hleftNotShaStk (addr (leftAddr + j))
        · rw [← addr_add_nat leftAddr j (by omega)]; exact within_of_add hleftFit hj
        · unfold Within at hw ⊢; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw ⊢
          exact ⟨by omega, by omega⟩)]
    have hsC0_r : bytesAt sC0.mem.read rightAddr 32 = bytesAt sPre107.mem.read rightAddr 32 := by
      apply bytesAt_congr; intro j hj
      rw [hmemC0', writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (fun hw => by
        unfold Fits at hrightFit
        apply hrightNotShaStk (addr (rightAddr + j))
        · rw [← addr_add_nat rightAddr j (by omega)]; exact within_of_add hrightFit hj
        · unfold Within at hw ⊢; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw ⊢
          exact ⟨by omega, by omega⟩)]
    rw [hsC0_l, hsC0_r, hleftBytes, hrightBytes] at hdig
    have hstep1 : (loopRun m a.tree (h + 1)).1 =
        if (loopRun m a.tree h).2.2 % 2 = 1 then hashPairBytes (bytesAt m (a.tree + 8 + 32 * h) 32) (loopRun m a.tree h).1
        else hashPairBytes (loopRun m a.tree h).1 (loopRun m a.tree h).2.1 := rfl
    rw [hstep1]
    by_cases ho : (loopRun m a.tree h).2.2 % 2 = 1 <;> simp only [ho, ↓reduceIte] at hdig ⊢ <;> exact hdig
  have hzeroPost0 : HoldsBytes sPost0.mem.read (rspFrame.toNat + 64) (loopRun m a.tree h).2.1 := by
    intro i; have hi : i.val < 32 := (loopRun_sizes m a.tree h).2 ▸ i.isLt
    have hfit64 : Fits (rspFrame.toNat + 64) 32 := by unfold Fits; omega
    have hp64 : Within (rspFrame.toNat + 64) 32 (addr (rspFrame.toNat + 64) + BitVec.ofNat 64 i.val) := by
      exact within_of_add hfit64 hi
    have hnw32 : ¬Within (rspFrame.toNat + 96) 32 (addr (rspFrame.toNat + 64) + BitVec.ofNat 64 i.val) := by
      intro ⟨h1, _⟩; rw [addr_add_nat _ i.val (by omega)] at h1
      have hlt' : rspFrame.toNat + 64 + i.val < 2 ^ 64 := by omega
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1; omega
    have hnwSha := hnssFrm 64 (by omega) _ hp64
    simp only [byteAt]
    rw [← addr_add_nat (rspFrame.toNat + 64) i.val (by omega),
        res0.frame _ hnw32 hnwSha, hmemC0', writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _
        (fun ⟨h1, h2⟩ => by
          have hlt' : rspFrame.toNat + 64 + i.val < 2 ^ 64 := by omega
          rw [addr_add_nat _ i.val hlt', addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1 h2
          exact hnwSha ⟨by omega, by omega⟩), hmem107]
    have hz := hinv.zeroBytes i
    rw [byteAt, ← addr_add_nat (rspFrame.toNat + 64) i.val (by omega)] at hz
    exact hz

  obtain ⟨sCopy0, trCopy0, copy0⟩ := run_digest_copy e sPost0 rspFrame 117 32
    res0.live res0.rsp res0.rip (by omega) (by decide) (fun p ⟨h1, h2⟩ => hStackIsStack p ⟨by omega, by omega⟩)
    (fun u off ins hp hframe hins => by
      have ⟨hload, _, _⟩ := hloads_of_pres u.mem (fun p h1 h2 => by
        rw [hframe p (fun ⟨h3, h4⟩ => h1 ⟨by omega, by omega⟩)]
        exact hpresPost0 p h1 h2)
      rcases hins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact hfetch_c u _ _ hload hp rfl (by decide))
  have hCopy0Rsp : sCopy0.regs.get .rsp = rspFrame := by rw [copy0.regs, res0.rsp]
  have hCopy0Df : sCopy0.flags.df = false := by rw [copy0.flags, res0.df]
  have hCopy0Pres : ∀ p, ¬Within rspFrame.toNat 128 p → ¬Within (rspFrame.toNat - 624) 624 p →
      sCopy0.mem.read p = memRef.read p := by
    intro p h1 h2
    rw [copy0.mem, copyDigest_frame _ _ _ (by unfold Fits; omega) _ (fun ⟨h3, h4⟩ => h1 ⟨by omega, by omega⟩)]
    exact hpresPost0 p h1 h2
  have ⟨hloadCopy0, _, _⟩ := hloads_of_pres sCopy0.mem hCopy0Pres
  have hnodeCopy0 : HoldsBytes sCopy0.mem.read (rspFrame.toNat + 32) (loopRun m a.tree (h + 1)).1 := by
    intro j
    have hj : j.val < 32 := (loopRun_sizes m a.tree (h + 1)).1 ▸ j.isLt
    have ht := hnodeTemp0 j
    simp only [byteAt] at ht ⊢
    rw [copy0.mem, copyDigest_byte _ _ _ (by unfold Fits; omega) (by unfold Fits; omega) _ hj]
    simpa only [addr_add_any] using ht
  have hzeroCopy0 : HoldsBytes sCopy0.mem.read (rspFrame.toNat + 64) (loopRun m a.tree h).2.1 := by
    intro j
    have hj : j.val < 32 := (loopRun_sizes m a.tree h).2 ▸ j.isLt
    have ht := hzeroPost0 j
    simp only [byteAt] at ht ⊢
    rw [copy0.mem, copyDigest_frame _ _ _ (by unfold Fits; omega) _ (by
      unfold Within
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rspFrame.toNat + 64 + j.val < 2 ^ 64)]
      omega)]
    exact ht

  -- Prepare the zero-pair hash in a separate output slot.
  have hf117 : e.fetch sCopy0 = some i141 := hfetch_c sCopy0 141 i141 hloadCopy0 copy0.rip rfl (by decide)
  obtain ⟨s118, hs118⟩ : ∃ s, s = X86.step i141 sCopy0 := ⟨_, rfl⟩
  have ⟨hl118, hrip118, hrdi118, hrg118, hxmm118, hdf118, hmem118⟩ :=
    hs118 ▸ step_lea_ea .rdi { base := some .rsp, disp := 64#64 } 5 sCopy0 copy0.live rfl
  have hrdi118' : s118.regs.get .rdi = addr (rspFrame.toNat + 64) := by
    rw [hrdi118]; simp [Ea.offset, hCopy0Rsp, haddrOff 64 (by omega)]
  have hrsp118 : s118.regs.get .rsp = rspFrame := by rw [hrg118 .rsp (by decide), hCopy0Rsp]
  have hrip118' : s118.rip = e.base + 146#64 := by rw [hrip118, copy0.rip, BitVec.add_assoc]; rfl
  have hloadC118 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s118.mem := by rw [hmem118]; exact hloadCopy0

  have hf122 : e.fetch s118 = some i146 := hfetch_c s118 146 i146 hloadC118 hrip118' rfl (by decide)
  obtain ⟨s119, hs119⟩ : ∃ s, s = X86.step i146 s118 := ⟨_, rfl⟩
  have ⟨hl119, hrip119, hrsi119, hrg119, hxmm119, hdf119, hmem119⟩ :=
    hs119 ▸ step_mov_rr .rsi .rdi 3 s118 hl118
  have hrsi119' : s119.regs.get .rsi = addr (rspFrame.toNat + 64) := by rw [hrsi119, hrdi118']
  have hrdi119 : s119.regs.get .rdi = addr (rspFrame.toNat + 64) := by rw [hrg119 .rdi (by decide), hrdi118']
  have hrsp119 : s119.regs.get .rsp = rspFrame := by rw [hrg119 .rsp (by decide), hrsp118]
  have hrip119' : s119.rip = e.base + 149#64 := by rw [hrip119, hrip118', BitVec.add_assoc]; rfl
  have hloadC119 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s119.mem := by rw [hmem119]; exact hloadC118

  have hf125 : e.fetch s119 = some i149 := hfetch_c s119 149 i149 hloadC119 hrip119' rfl (by decide)
  obtain ⟨s120, hs120⟩ : ∃ s, s = X86.step i149 s119 := ⟨_, rfl⟩
  have ⟨hl120, hrip120, hrdx120, hrg120, hxmm120, hdf120, hmem120⟩ :=
    hs120 ▸ step_lea_ea .rdx { base := some .rsp, disp := 96#64 } 5 s119 hl119 rfl
  have hrdx120' : s120.regs.get .rdx = addr (rspFrame.toNat + 96) := by
    rw [hrdx120]; simp [Ea.offset, hrsp119, haddrOff 96 (by omega)]
  have hrdi120 : s120.regs.get .rdi = addr (rspFrame.toNat + 64) := by rw [hrg120 .rdi (by decide), hrdi119]
  have hrsi120 : s120.regs.get .rsi = addr (rspFrame.toNat + 64) := by rw [hrg120 .rsi (by decide), hrsi119']
  have hrsp120 : s120.regs.get .rsp = rspFrame := by rw [hrg120 .rsp (by decide), hrsp119]
  have hrip120' : s120.rip = e.base + 154#64 := by rw [hrip120, hrip119', BitVec.add_assoc]; rfl
  have hloadC120 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s120.mem := by rw [hmem120]; exact hloadC119

  -- 154: call lantern_e1_hash2 -> retAddr = e.base + 159#64
  have hf128 : e.fetch s120 = some (i154 disp1) := hfetch_c s120 154 (i154 disp1) hloadC120 hrip120' rfl (by simp [i154])
  have htarget128 : s120.rip + 5#64 + disp1 = e1Base := by
    rw [hrip120', hDisp1]
    have h133 : (e.base + 154#64) + 5#64 = e.base + 159#64 := by rw [BitVec.add_assoc]; rfl
    rw [h133, BitVec.add_comm (e.base + 159#64), BitVec.sub_add_cancel]
  have hcan128 : canonical (s120.rip + 5#64 + disp1) = true := by rw [htarget128]; exact hE1Can0
  obtain ⟨sC1, hsC1⟩ : ∃ s, s = X86.step (i154 disp1) s120 := ⟨_, rfl⟩
  have ⟨hlC1, hripC1, hrspC1, hrgC1, hxmmC1, hdfC1, hmemC1⟩ :=
    hsC1 ▸ step_call_rel disp1 5 s120 hl120 hcan128
  have hrspC1' : sC1.regs.get .rsp = addr (rspFrame.toNat - 8) := by
    rw [hrspC1, hrsp120, ← hrspFrame_eq]
    apply BitVec.eq_of_toNat_eq
    rw [addr_sub_eq _ 8 (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      addr, addr, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmemC1' : sC1.mem = sCopy0.mem.writeSize .q (addr (rspFrame.toNat - 8)) (e.base + 159#64) := by
    rw [hmemC1, hmem120, hmem119, hmem118, hrsp120, hrip120', BitVec.add_assoc]
    have hs : rspFrame - 8#64 = addr (rspFrame.toNat - 8) := by rw [← hrspC1', hrspC1, hrsp120]
    rw [hs]; rfl
  have hpresC1 : ∀ p, ¬Within rspFrame.toNat 128 p → ¬Within (rspFrame.toNat - 624) 624 p →
      sC1.mem.read p = memRef.read p := by
    intro p hnw1 hnw2
    rw [hmemC1', writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (fun ⟨h1, h2⟩ => hnw2 ⟨by omega, by omega⟩)]
    exact hCopy0Pres p hnw1 hnw2
  have ⟨hloadCC1, hloadE1C1, hloadSC1⟩ := hloads_of_pres sC1.mem hpresC1
  have hretSlotC1 : sC1.mem.readSize .q (sC1.regs.get .rsp) = e.base + 159#64 := by
    rw [hmemC1', hrspC1']
    exact readSize_q_writeSize_q _ _ _ (by unfold Fits; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hretCanonC1 : canonical (e.base + 159#64) = true :=
    bytesLoaded_canonical_at hloadCC1 159 (by rw [linkedBytes_size]; decide)
  obtain ⟨sPost1, trC1, res1⟩ := run_e1_hash2 e disp0 disp1 disp2 e1Base shaBase rspFrame (e.base + 159#64)
    (rspFrame.toNat + 64) (rspFrame.toNat + 64) (rspFrame.toNat + 96) sC1
    hTextFit hBaseE1 hE1Sha hShaText hShaCan hCalleeE1 hCalleeSha hFetchEq hloadCC1 hloadE1C1 hloadSC1
    hStackBound hRspMod hncSha hstkSha hlC1 (by rw [hdfC1, hdf120, hdf119, hdf118, hCopy0Df])
    (by rw [hripC1, htarget128]) hrspC1' hretSlotC1 hretCanonC1
    (by rw [hrgC1 .rdi (by decide), hrdi120]) (by rw [hrgC1 .rsi (by decide), hrsi120])
    (by rw [hrgC1 .rdx (by decide), hrdx120'])
    (by
      dsimp only [E1Hash2.entry]
      refine ⟨by omega, by unfold Fits; omega, by omega, by unfold Fits; omega,
        by omega, by unfold Fits; omega, by unfold Apart; omega, by unfold Apart; omega⟩)
    (hnssFrm 64 (by omega)) (hnssFrm 64 (by omega)) (hnssFrm 96 (by omega)) (hncFrm 96 (by omega))
  have hpresPost1 : ∀ p, ¬Within rspFrame.toNat 128 p → ¬Within (rspFrame.toNat - 624) 624 p →
      sPost1.mem.read p = memRef.read p := by
    intro p hnw1 hnw2
    have hnw64 : ¬Within (rspFrame.toNat + 96) 32 p := fun ⟨h1, h2⟩ => hnw1 ⟨by omega, by omega⟩
    rw [res1.frame p hnw64 hnw2]; exact hpresC1 p hnw1 hnw2
  have hzeroTemp1 : HoldsBytes sPost1.mem.read (rspFrame.toNat + 96) (loopRun m a.tree (h + 1)).2.1 := by
    have hdig := res1.digest
    have hsC1_64 : bytesAt sC1.mem.read (rspFrame.toNat + 64) 32 = (loopRun m a.tree h).2.1 := by
      have hh : HoldsBytes sC1.mem.read (rspFrame.toNat + 64) (loopRun m a.tree h).2.1 := by
        intro i; have hi : i.val < 32 := (loopRun_sizes m a.tree h).2 ▸ i.isLt
        simp only [byteAt]
        rw [← addr_add_nat (rspFrame.toNat + 64) i.val (by omega),
            hmemC1', writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (fun ⟨_, h2⟩ => by
              have hlt' : rspFrame.toNat + 64 + i.val < 2 ^ 64 := by omega
              rw [addr_add_nat _ i.val hlt', addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h2
              omega)]
        have hz := hzeroCopy0 i; rw [byteAt, ← addr_add_nat (rspFrame.toNat + 64) i.val (by omega)] at hz; exact hz
      have hsz := (loopRun_sizes m a.tree h).2
      simpa [hsz] using holdsBytes_eq_bytesAt sC1.mem.read (rspFrame.toNat + 64) _ (by rw [hsz]; unfold Fits; omega) hh
    rw [hsC1_64] at hdig
    exact hdig
  have hnodePost1 : HoldsBytes sPost1.mem.read (rspFrame.toNat + 32) (loopRun m a.tree (h + 1)).1 := by
    intro i; have hi : i.val < 32 := (loopRun_sizes m a.tree (h + 1)).1 ▸ i.isLt
    have hnw64 : ¬Within (rspFrame.toNat + 96) 32 (addr (rspFrame.toNat + 32) + BitVec.ofNat 64 i.val) := by
      intro ⟨h1, h2⟩; rw [addr_add_nat _ i.val (by omega)] at h1 h2
      have hlt' : rspFrame.toNat + 32 + i.val < 2 ^ 64 := by omega
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1 h2; omega
    have hnwSha : ¬Within (rspFrame.toNat - 624) 624 (addr (rspFrame.toNat + 32) + BitVec.ofNat 64 i.val) := by
      have hlt' : rspFrame.toNat + 32 + i.val < 2 ^ 64 := by omega
      intro ⟨_, h2⟩; rw [addr_add_nat _ i.val hlt', addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h2; omega
    simp only [byteAt]
    rw [← addr_add_nat (rspFrame.toNat + 32) i.val (by omega),
        res1.frame _ hnw64 hnwSha, hmemC1', writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _
        (fun ⟨h1, h2⟩ => by
          have hlt' : rspFrame.toNat + 32 + i.val < 2 ^ 64 := by omega
          rw [addr_add_nat _ i.val hlt', addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1 h2
          exact hnwSha ⟨by omega, by omega⟩)]
    have hn := hnodeCopy0 i; rw [byteAt, ← addr_add_nat (rspFrame.toNat + 32) i.val (by omega)] at hn; exact hn

  obtain ⟨sCopy1, trCopy1, copy1⟩ := run_digest_copy e sPost1 rspFrame 159 64
    res1.live res1.rsp res1.rip (by omega) (by decide) (fun p ⟨h1, h2⟩ => hStackIsStack p ⟨by omega, by omega⟩)
    (fun u off ins hp hframe hins => by
      have ⟨hload, _, _⟩ := hloads_of_pres u.mem (fun p h1 h2 => by
        rw [hframe p (fun ⟨h3, h4⟩ => h1 ⟨by omega, by omega⟩)]
        exact hpresPost1 p h1 h2)
      rcases hins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact hfetch_c u _ _ hload hp rfl (by decide))
  have hCopy1Rsp : sCopy1.regs.get .rsp = rspFrame := by rw [copy1.regs, res1.rsp]
  have hCopy1Df : sCopy1.flags.df = false := by rw [copy1.flags, res1.df]
  have hCopy1Pres : ∀ p, ¬Within rspFrame.toNat 128 p → ¬Within (rspFrame.toNat - 624) 624 p →
      sCopy1.mem.read p = memRef.read p := by
    intro p h1 h2
    rw [copy1.mem, copyDigest_frame _ _ _ (by unfold Fits; omega) _ (fun ⟨h3, h4⟩ => h1 ⟨by omega, by omega⟩)]
    exact hpresPost1 p h1 h2
  have ⟨hloadCopy1, _, _⟩ := hloads_of_pres sCopy1.mem hCopy1Pres
  have hzeroCopy1 : HoldsBytes sCopy1.mem.read (rspFrame.toNat + 64) (loopRun m a.tree (h + 1)).2.1 := by
    intro j
    have hj : j.val < 32 := (loopRun_sizes m a.tree (h + 1)).2 ▸ j.isLt
    have ht := hzeroTemp1 j
    simp only [byteAt] at ht ⊢
    rw [copy1.mem, copyDigest_byte _ _ _ (by unfold Fits; omega) (by unfold Fits; omega) _ hj]
    simpa only [addr_add_any] using ht
  have hnodeCopy1 : HoldsBytes sCopy1.mem.read (rspFrame.toNat + 32) (loopRun m a.tree (h + 1)).1 := by
    intro j
    have hj : j.val < 32 := (loopRun_sizes m a.tree (h + 1)).1 ▸ j.isLt
    have ht := hnodePost1 j
    simp only [byteAt] at ht ⊢
    rw [copy1.mem, copyDigest_frame _ _ _ (by unfold Fits; omega) _ (by
      unfold Within
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rspFrame.toNat + 32 + j.val < 2 ^ 64)]
      omega)]
    exact ht

  -- The copies preserve sizeSlot, heightSlot, r12, and r13.
  have hr12_Post1 : sCopy1.regs.get .r12 = addr a.tree := by
    have h1 := res1.calleeSaved .r12 (by simp [sysvCalleeSaved])
    have h2 := res0.calleeSaved .r12 (by simp [sysvCalleeSaved])
    rw [copy1.regs, h1, hrgC1 .r12 (by decide), hrg120 .r12 (by decide), hrg119 .r12 (by decide), hrg118 .r12 (by decide),
        copy0.regs, h2, hrgC0 .r12 (by decide), hr12_107']
  have hr13_Post1 : sCopy1.regs.get .r13 = addr a.out := by
    have h1 := res1.calleeSaved .r13 (by simp [sysvCalleeSaved])
    have h2 := res0.calleeSaved .r13 (by simp [sysvCalleeSaved])
    rw [copy1.regs, h1, hrgC1 .r13 (by decide), hrg120 .r13 (by decide), hrg119 .r13 (by decide), hrg118 .r13 (by decide),
        copy0.regs, h2, hrgC0 .r13 (by decide), hr13_107']
  have hPost1_unch16 : ∀ off, off ≤ 8 →
      sCopy1.mem.readSize .q (addr (rspFrame.toNat + off)) = s0.mem.readSize .q (addr (rspFrame.toNat + off)) := by
    intro off hoff
    unfold Mem.readSize Size.bytes; apply Mem.readN_congr _ _ _ 8; intro k hk
    rw [addr_add_nat (rspFrame.toNat + off) k (by omega)]
    have hlt' : rspFrame.toNat + off + k < 2 ^ 64 := by omega
    have hnw : ∀ lo, (lo = rspFrame.toNat - 8 ∨ lo = rspFrame.toNat + 32 ∨ lo = rspFrame.toNat + 64) →
        ¬Within lo 8 (addr (rspFrame.toNat + off + k)) := by
      intro lo hlo ⟨h1, h2⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1 h2
      rcases hlo with rfl|rfl|rfl <;> omega
    have hnwSha : ¬Within (rspFrame.toNat - 624) 624 (addr (rspFrame.toNat + off + k)) := by
      intro ⟨h1, h2⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1 h2; omega
    have hnw64 : ¬Within (rspFrame.toNat + 64) 32 (addr (rspFrame.toNat + off + k)) := by
      intro ⟨h1, h2⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1 h2; omega
    have hnw32 : ¬Within (rspFrame.toNat + 32) 32 (addr (rspFrame.toNat + off + k)) := by
      intro ⟨h1, h2⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1 h2; omega
    have hnw96 : ¬Within (rspFrame.toNat + 96) 32 (addr (rspFrame.toNat + off + k)) := by
      intro ⟨h1, h2⟩; simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1 h2; omega
    rw [copy1.mem, copyDigest_frame _ _ _ (by unfold Fits; omega) _ hnw64,
        res1.frame _ hnw96 hnwSha, hmemC1', writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (hnw _ (Or.inl rfl)),
        copy0.mem, copyDigest_frame _ _ _ (by unfold Fits; omega) _ hnw32,
        res0.frame _ hnw96 hnwSha, hmemC0', writeMem_q_unchanged _ _ _ (by unfold Fits; omega) _ (hnw _ (Or.inl rfl)),
        hmem107]
  have hsz_Post1 : sCopy1.mem.readSize .q rspFrame = BitVec.ofNat 64 (loopRun m a.tree h).2.2 := by
    rw [← hrspFrame_eq, ← Nat.add_zero rspFrame.toNat, hPost1_unch16 0 (by omega), Nat.add_zero, hrspFrame_eq]
    exact hinv.sizeSlot
  have hh_Post1 : sCopy1.mem.readSize .q (rspFrame + 8#64) = BitVec.ofNat 64 h := by
    rw [haddrOff 8 (by omega), hPost1_unch16 8 (by omega), ← haddrOff 8 (by omega)]; exact hinv.heightSlot

  -- 183: shr $1, (%rsp)
  have hf133 : e.fetch sCopy1 = some i183 := hfetch_c sCopy1 183 i183 hloadCopy1 copy1.rip rfl (by decide)
  obtain ⟨s134, hs134⟩ : ∃ s, s = X86.step i183 sCopy1 := ⟨_, rfl⟩
  have ⟨hl134, hrip134, hrg134, hxmm134, hdf134, hmem134⟩ := hs134 ▸ step_shr_rsp_1 sCopy1 copy1.live
  have hmem134' : s134.mem = sCopy1.mem.writeSize .q (addr (rspFrame.toNat + 0))
      (BitVec.ofNat 64 (loopRun m a.tree (h + 1)).2.2) := by
    have hv : BitVec.ofNat 64 (loopRun m a.tree h).2.2 >>> 1 = BitVec.ofNat 64 (loopRun m a.tree (h + 1)).2.2 := by
      apply BitVec.eq_of_toNat_eq
      change ((BitVec.ofNat 64 (loopRun m a.tree h).2.2).toNat >>> 1) = (loopRun m a.tree h).2.2 / 2 % 2 ^ 64
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hsz_lt)).symm
    rw [hmem134, hCopy1Rsp, hsz_Post1, hv]; simp only [Nat.add_zero, hrspFrame_eq]
  have hpres134 : ∀ p, ¬Within rspFrame.toNat 128 p → ¬Within (rspFrame.toNat - 624) 624 p →
      s134.mem.read p = memRef.read p := by
    intro p hnw1 hnw2
    rw [hmem134', writeMem_q_unchanged _ _ _ (hfitOff 0 (by omega)) _ (fun ⟨h1, h2⟩ => hnw1 ⟨by omega, by omega⟩)]
    exact hCopy1Pres p hnw1 hnw2
  have ⟨hloadC134, _, _⟩ := hloads_of_pres s134.mem hpres134
  have hrip134' : s134.rip = e.base + 187#64 := by rw [hrip134, copy1.rip, BitVec.add_assoc]; rfl
  have hrsp134 : s134.regs.get .rsp = rspFrame := by rw [hrg134, hCopy1Rsp]

  -- 187: incq 8(%rsp)
  have hf137 : e.fetch s134 = some i187 := hfetch_c s134 187 i187 hloadC134 hrip134' rfl (by decide)
  obtain ⟨s135, hs135⟩ : ∃ s, s = X86.step i187 s134 := ⟨_, rfl⟩
  have ⟨hl135, hrip135, hrg135, hxmm135, hdf135, hmem135⟩ := hs135 ▸ step_inc_rsp8 s134 hl134
  have hs134_h : s134.mem.readSize .q (rspFrame + 8#64) = BitVec.ofNat 64 h := by
    rw [hmem134', haddrOff 8 (by omega)]
    unfold Mem.readSize Size.bytes
    have hcongr : (sCopy1.mem.writeSize .q (addr (rspFrame.toNat + 0))
        (BitVec.ofNat 64 (loopRun m a.tree (h + 1)).2.2)).readSize .q (addr (rspFrame.toNat + 8)) =
        sCopy1.mem.readSize .q (addr (rspFrame.toNat + 8)) := by
      unfold Mem.readSize Size.bytes; apply Mem.readN_congr _ _ _ 8; intro k hk
      rw [addr_add_nat (rspFrame.toNat + 8) k (by omega)]
      apply writeMem_q_unchanged _ _ _ (hfitOff 0 (by omega))
      intro ⟨_, h2⟩; have hlt' : rspFrame.toNat + 8 + k < 2 ^ 64 := by omega
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h2; omega
    unfold Mem.readSize Size.bytes at hcongr
    rw [hcongr, ← haddrOff 8 (by omega)]; exact hh_Post1
  have hmem135' : s135.mem = s134.mem.writeSize .q (addr (rspFrame.toNat + 8)) (BitVec.ofNat 64 (h + 1)) := by
    rw [hmem135, hrsp134, hs134_h, haddrOff 8 (by omega)]
    congr 1; apply BitVec.eq_of_toNat_eq
    bv_omega
  have hpres135 : ∀ p, ¬Within rspFrame.toNat 128 p → ¬Within (rspFrame.toNat - 624) 624 p →
      s135.mem.read p = memRef.read p := by
    intro p hnw1 hnw2
    rw [hmem135', writeMem_q_unchanged _ _ _ (hfitOff 8 (by omega)) _ (fun ⟨h1, h2⟩ => hnw1 ⟨by omega, by omega⟩)]
    exact hpres134 p hnw1 hnw2
  have ⟨hloadC135, _, _⟩ := hloads_of_pres s135.mem hpres135
  have hrip135' : s135.rip = e.base + 192#64 := by rw [hrip135, hrip134', BitVec.add_assoc]; rfl
  have hrsp135 : s135.regs.get .rsp = rspFrame := by rw [hrg135, hrsp134]

  -- 192: cmpq $32, 8(%rsp)
  have hf142 : e.fetch s135 = some i192 := hfetch_c s135 192 i192 hloadC135 hrip135' rfl (by decide)
  obtain ⟨s136, hs136⟩ : ∃ s, s = X86.step i192 s135 := ⟨_, rfl⟩
  have ⟨hl136, hrip136, hrg136, hxmm136, hdf136, hflags136, hmem136⟩ := hs136 ▸ step_cmp_rsp8_32 s135 hl135
  have hs135_h : s135.mem.readSize .q (rspFrame + 8#64) = BitVec.ofNat 64 (h + 1) := by
    rw [hmem135', haddrOff 8 (by omega)]
    exact readSize_q_writeSize_q _ _ _ (by unfold Fits; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hcond136 : Cc.b.eval s136.flags = decide (h + 1 < 32) := by
    rw [hflags136, hrsp135, hs135_h]; exact cf_cmp_32 (h + 1) (by omega) s135.flags
  have hrip136' : s136.rip = e.base + 198#64 := by rw [hrip136, hrip135', BitVec.add_assoc]; rfl
  have hrsp136 : s136.regs.get .rsp = rspFrame := by rw [hrg136, hrsp135]
  have hloadC136 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s136.mem := by rw [hmem136]; exact hloadC135

  -- 198: jb -82 (back to 68)
  have hf148 : e.fetch s136 = some i198 := hfetch_c s136 198 i198 hloadC136 hrip136' rfl (by decide)
  have hcan148 : canonical (s136.rip + 6#64 + BitVec.ofInt 64 (-136)) = true := by
    have heq : s136.rip + 6#64 + BitVec.ofInt 64 (-136) = e.base + 68#64 := by rw [hrip136', BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [heq]; exact hCan68
  obtain ⟨sNext, hsNext⟩ : ∃ s, s = X86.step i198 s136 := ⟨_, rfl⟩
  have hsNext_eq : sNext =
      { s136 with rip := if Cc.b.eval s136.flags = true then s136.rip + 6#64 + BitVec.ofInt 64 (-136) else s136.rip + 6#64 } :=
    hsNext.trans (step_jcc (len := 6) .b (BitVec.ofInt 64 (-136)) hl136 (fun _ => hcan148))
  have hlNext : sNext.ms = none := by rw [hsNext_eq]; exact hl136
  have hrspNext : sNext.regs.get .rsp = rspFrame := by rw [hsNext_eq]; exact hrsp136
  have hr12Next : sNext.regs.get .r12 = addr a.tree := by rw [hsNext_eq, hrg136, hrg135, hrg134]; exact hr12_Post1
  have hr13Next : sNext.regs.get .r13 = addr a.out := by rw [hsNext_eq, hrg136, hrg135, hrg134]; exact hr13_Post1
  have hdfNext : sNext.flags.df = false := by
    rw [hsNext_eq]; dsimp only
    rw [hdf136, hdf135, hdf134, hCopy1Df]
  have hmemNext : sNext.mem = s135.mem := by rw [hsNext_eq, hmem136]
  have hpresNext : ∀ p, ¬Within rspFrame.toNat 128 p → ¬Within (rspFrame.toNat - 624) 624 p →
      sNext.mem.read p = memRef.read p := fun p h1 h2 => hmemNext ▸ hpres135 p h1 h2
  have hnodeNext : HoldsBytes sNext.mem.read (rspFrame.toNat + 32) (loopRun m a.tree (h + 1)).1 := by
    intro i; have hi : i.val < 32 := (loopRun_sizes m a.tree (h + 1)).1 ▸ i.isLt
    have hnot : ∀ off, off ≤ 8 → ¬Within (rspFrame.toNat + off) 8 (addr (rspFrame.toNat + 32) + BitVec.ofNat 64 i.val) := by
      intro off hoff ⟨h1, h2⟩; rw [addr_add_nat _ i.val (by omega)] at h1 h2
      have hlt' : rspFrame.toNat + 32 + i.val < 2 ^ 64 := by omega
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1 h2; omega
    simp only [byteAt]
    rw [← addr_add_nat (rspFrame.toNat + 32) i.val (by omega),
        hmemNext, hmem135', writeMem_q_unchanged _ _ _ (hfitOff 8 (by omega)) _ (hnot 8 (by omega)),
        hmem134', writeMem_q_unchanged _ _ _ (hfitOff 0 (by omega)) _ (hnot 0 (by omega))]
    have hn := hnodeCopy1 i; rw [byteAt, ← addr_add_nat (rspFrame.toNat + 32) i.val (by omega)] at hn; exact hn
  have hzeroNext : HoldsBytes sNext.mem.read (rspFrame.toNat + 64) (loopRun m a.tree (h + 1)).2.1 := by
    intro i; have hi : i.val < 32 := (loopRun_sizes m a.tree (h + 1)).2 ▸ i.isLt
    have hnot : ∀ off, off ≤ 8 → ¬Within (rspFrame.toNat + off) 8 (addr (rspFrame.toNat + 64) + BitVec.ofNat 64 i.val) := by
      intro off hoff ⟨h1, h2⟩; rw [addr_add_nat _ i.val (by omega)] at h1 h2
      have hlt' : rspFrame.toNat + 64 + i.val < 2 ^ 64 := by omega
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1 h2; omega
    simp only [byteAt]
    rw [← addr_add_nat (rspFrame.toNat + 64) i.val (by omega),
        hmemNext, hmem135', writeMem_q_unchanged _ _ _ (hfitOff 8 (by omega)) _ (hnot 8 (by omega)),
        hmem134', writeMem_q_unchanged _ _ _ (hfitOff 0 (by omega)) _ (hnot 0 (by omega))]
    have hz := hzeroCopy1 i; rw [byteAt, ← addr_add_nat (rspFrame.toNat + 64) i.val (by omega)] at hz; exact hz
  have hszNext : sNext.mem.readSize .q rspFrame = BitVec.ofNat 64 (loopRun m a.tree (h + 1)).2.2 := by
    rw [hmemNext, hmem135']; unfold Mem.readSize Size.bytes
    have hcongr : (s134.mem.writeSize .q (addr (rspFrame.toNat + 8)) (BitVec.ofNat 64 (h + 1))).readSize .q rspFrame =
        s134.mem.readSize .q rspFrame := by
      unfold Mem.readSize Size.bytes; apply Mem.readN_congr _ _ _ 8; intro k hk
      have hknat : rspFrame + BitVec.ofNat 64 k = addr (rspFrame.toNat + k) := by
        conv_lhs => rw [← hrspFrame_eq]
        exact addr_add_nat rspFrame.toNat k (by omega)
      rw [hknat]
      apply writeMem_q_unchanged _ _ _ (hfitOff 8 (by omega))
      intro ⟨h1, _⟩; have hlt' : rspFrame.toNat + k < 2 ^ 64 := by omega
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1; omega
    unfold Mem.readSize Size.bytes at hcongr
    rw [hcongr, hmem134', Nat.add_zero, hrspFrame_eq]
    exact readSize_q_writeSize_q sCopy1.mem rspFrame (BitVec.ofNat 64 (loopRun m a.tree (h + 1)).2.2)
      (by unfold Fits; omega)
  have hhNext : sNext.mem.readSize .q (rspFrame + 8#64) = BitVec.ofNat 64 (h + 1) := by
    rw [hmemNext]; exact hs135_h

  -- Trace assembly
  let trA : List (Val × Instr) := [(s0.rip, i68), (s1.rip, i73), (s2.rip, i77), (s3.rip, i82), (s4.rip, i87), (s5.rip, i95)]
  let trB : List (Val × Instr) := [(sPre107.rip, i107), (s107.rip, i112 disp0)]
  let trC : List (Val × Instr) := [(sCopy0.rip, i141), (s118.rip, i146), (s119.rip, i149), (s120.rip, i154 disp1)]
  let trD : List (Val × Instr) := [(sCopy1.rip, i183), (s134.rip, i187), (s135.rip, i192), (s136.rip, i198)]
  let trAll : List (Val × Instr) := trA ++ trBranch ++ trB ++ trC0 ++ trCopy0 ++ trC ++ trC1 ++ trCopy1 ++ trD
  have hrunD : Run e.fetch sCopy1 trD sNext :=
    .step copy1.live hf133 (hs134 ▸ .step hl134 hf137 (hs135 ▸ .step hl135 hf142 (hs136 ▸ .step hl136 hf148 (hsNext ▸ .nil sNext))))
  have hrunC1 : Run e.fetch s120 ((s120.rip, i154 disp1) :: (trC1 ++ (trCopy1 ++ trD))) sNext :=
    .step hl120 hf128 (hsC1 ▸ Run.append res1.run (Run.append copy1.run hrunD))
  have hrunC : Run e.fetch sCopy0 (trC ++ (trC1 ++ (trCopy1 ++ trD))) sNext :=
    .step copy0.live hf117 (hs118 ▸ .step hl118 hf122 (hs119 ▸ .step hl119 hf125 (hs120 ▸ hrunC1)))
  have hrunC0 : Run e.fetch s107 ((s107.rip, i112 disp0) :: (trC0 ++ (trCopy0 ++ (trC ++ (trC1 ++ (trCopy1 ++ trD)))))) sNext :=
    .step hl107' hf112 (hsC0 ▸ Run.append res0.run (Run.append copy0.run hrunC))
  have hrunB : Run e.fetch sPre107 ((sPre107.rip, i107) :: ((s107.rip, i112 disp0) :: (trC0 ++ (trCopy0 ++ (trC ++ (trC1 ++ (trCopy1 ++ trD))))))) sNext :=
    .step hlive107 hf107 (hs107 ▸ hrunC0)
  have hrunMid : Run e.fetch s6 (trBranch ++ ((sPre107.rip, i107) :: ((s107.rip, i112 disp0) :: (trC0 ++ (trCopy0 ++ (trC ++ (trC1 ++ (trCopy1 ++ trD)))))))) sNext :=
    Run.append hrunBranch hrunB
  have hrunFull : Run e.fetch s0 trAll sNext := by
    have hr : Run e.fetch s0 (trA ++ trBranch ++ ((sPre107.rip, i107) :: (s107.rip, i112 disp0) :: (trC0 ++ (trCopy0 ++ (trC ++ (trC1 ++ (trCopy1 ++ trD))))))) sNext :=
      .step hinv.live hf68 (hs1 ▸ .step hl1 hf73 (hs2 ▸ .step hl2 hf77 (hs3 ▸
      .step hl3 hf82 (hs4 ▸ .step hl4 hf87 (hs5 ▸ .step hl5 hf95 (hs6 ▸ hrunMid))))))
    simpa only [trAll, trA, trB, trC, List.append_assoc, List.cons_append, List.nil_append] using hr

  have hclAll : ∀ d rest, closes d (trAll ++ rest) = closes d rest := by
    intro d rest
    have hclA : ∀ p ∈ trA, isReturn p.2 = false ∧ isCall p.2 = false := fun p hp => by
      simp only [trA, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl, rfl⟩
    have hclC3 : ∀ p ∈ [(sCopy0.rip, i141), (s118.rip, i146), (s119.rip, i149)],
        isReturn p.2 = false ∧ isCall p.2 = false := fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl <;> exact ⟨rfl, rfl⟩
    have hclD : ∀ p ∈ trD, isReturn p.2 = false ∧ isCall p.2 = false := fun p hp => by
      simp only [trD, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> exact ⟨rfl, rfl⟩
    simp only [trAll, trB, trC, List.append_assoc, List.cons_append]
    rw [closes_append_flat trA _ hclA d,
        closes_append_flat trBranch _ hclBranch d]
    have h107 : isReturn i107 = false ∧ isCall i107 = false := ⟨rfl, rfl⟩
    have h112c : isReturn (i112 disp0) = false ∧ isCall (i112 disp0) = true := ⟨rfl, rfl⟩
    have h128c : isReturn (i154 disp1) = false ∧ isCall (i154 disp1) = true := ⟨rfl, rfl⟩
    change closes d ((sPre107.rip, i107) :: (s107.rip, i112 disp0) :: (trC0 ++ (trCopy0 ++ ((sCopy0.rip, i141) :: (s118.rip, i146) :: (s119.rip, i149) :: (s120.rip, i154 disp1) :: (trC1 ++ (trCopy1 ++ (trD ++ rest))))))) = _
    simp only [closes, h107, h112c, Bool.false_eq_true, ↓reduceIte]
    rw [res0.closesAppend d _, closes_append_flat trCopy0 _ copy0.flat d]
    have hnilC3 : closes d ([(sCopy0.rip, i141), (s118.rip, i146), (s119.rip, i149)] ++ ((s120.rip, i154 disp1) :: (trC1 ++ (trCopy1 ++ (trD ++ rest))))) =
        closes d ((s120.rip, i154 disp1) :: (trC1 ++ (trCopy1 ++ (trD ++ rest)))) :=
      closes_append_flat _ _ hclC3 d
    rw [show (sCopy0.rip, i141) :: (s118.rip, i146) :: (s119.rip, i149) :: (s120.rip, i154 disp1) :: (trC1 ++ (trCopy1 ++ (trD ++ rest))) =
      [(sCopy0.rip, i141), (s118.rip, i146), (s119.rip, i149)] ++ ((s120.rip, i154 disp1) :: (trC1 ++ (trCopy1 ++ (trD ++ rest)))) from rfl, hnilC3]
    simp only [closes, h128c, Bool.false_eq_true, ↓reduceIte]
    rw [res1.closesAppend d _, closes_append_flat trCopy1 _ copy1.flat d, closes_append_flat trD _ hclD d]

  -- Observe splitting for trAll
  let obsAll := observe s0 (trAll.map Prod.snd)
  have hobsA_eq : observe s0 (trA.map Prod.snd) =
      [(s0, i68), (s1, i73), (s2, i77), (s3, i82), (s4, i87), (s5, i95)] := by
    simp only [trA, List.map_cons, List.map_nil, observe, hs1, hs2, hs3, hs4, hs5]
  have hsA_end : List.foldl (fun u i => step i u) s0 (trA.map Prod.snd) = s6 := by
    simp [trA, hs1, hs2, hs3, hs4, hs5, hs6]
  have hsBranch_end : List.foldl (fun u i => step i u) s6 (trBranch.map Prod.snd) = sPre107 :=
    run_foldl_eq hrunBranch
  have hsC0_end : List.foldl (fun u i => step i u) sC0 (trC0.map Prod.snd) = sPost0 :=
    run_foldl_eq res0.run
  have hsC1_end : List.foldl (fun u i => step i u) sC1 (trC1.map Prod.snd) = sPost1 :=
    run_foldl_eq res1.run
  have hsCopy0_end : List.foldl (fun u i => step i u) sPost0 (trCopy0.map Prod.snd) = sCopy0 :=
    run_foldl_eq copy0.run
  have hsCopy1_end : List.foldl (fun u i => step i u) sPost1 (trCopy1.map Prod.snd) = sCopy1 :=
    run_foldl_eq copy1.run
  have hobs_eq :
      obsAll = observe s0 (trA.map Prod.snd) ++ observe s6 (trBranch.map Prod.snd) ++
        [(sPre107, i107), (s107, i112 disp0)] ++ observe sC0 (trC0.map Prod.snd) ++
        observe sPost0 (trCopy0.map Prod.snd) ++
        [(sCopy0, i141), (s118, i146), (s119, i149), (s120, i154 disp1)] ++
        observe sC1 (trC1.map Prod.snd) ++
        observe sPost1 (trCopy1.map Prod.snd) ++
        [(sCopy1, i183), (s134, i187), (s135, i192), (s136, i198)] := by
    have hB : observe sPre107 (trB.map Prod.snd) = [(sPre107, i107), (s107, i112 disp0)] := by
      simp [trB, observe, hs107]
    have hsB_end : List.foldl (fun u i => step i u) sPre107 (trB.map Prod.snd) = sC0 := by
      simp [trB, hs107, hsC0]
    have hC : observe sCopy0 (trC.map Prod.snd) =
        [(sCopy0, i141), (s118, i146), (s119, i149), (s120, i154 disp1)] := by
      simp [trC, observe, hs118, hs119, hs120]
    have hsC_end : List.foldl (fun u i => step i u) sCopy0 (trC.map Prod.snd) = sC1 := by
      simp [trC, hs118, hs119, hs120, hsC1]
    have hD : observe sCopy1 (trD.map Prod.snd) =
        [(sCopy1, i183), (s134, i187), (s135, i192), (s136, i198)] := by
      simp [trD, observe, hs134, hs135, hs136]
    dsimp [obsAll, trAll]
    simp only [List.map_append, observe_append, hsA_end, hsBranch_end,
      hsB_end, hsC0_end, hsC_end, hsC1_end, hsCopy0_end, hsCopy1_end, hB, hC, hD, List.append_assoc]

  have hreads_iter : fnDataBytes e false obsAll = iterReads e m a h := by
    have hnilA : fnDataBytes e false (observe s0 (trA.map Prod.snd)) = [] := by
      rw [hobsA_eq]
      apply fnDataBytes_nil_of_stack; intro x hx da hda hwb p hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
      · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda; subst hda
        simp only [DataAccess.addresses, Ea.offset, hinv.rsp,
          show (0 : Val) = 0#64 from rfl, BitVec.add_zero, List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte, haddrOff 8 (by omega)]
        exact hstkFrm 0 (by omega) _ (by
          rw [addr_add_nat (rspFrame.toNat + 8) j (by omega)]
          unfold Within; simp only [addr, BitVec.toNat_ofNat]; omega)
      · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
      · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda
      · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda
      · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda; subst hda
        simp only [DataAccess.addresses, Ea.offset, hrsp4,
          show (0 : Val) = 0#64 from rfl, BitVec.add_zero, List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hrspFrame_eq]
        exact hstkFrm 0 (by omega) _ (by
          rw [addr_add_nat rspFrame.toNat j (by omega)]
          unfold Within; simp only [addr, BitVec.toNat_ofNat]; omega)
      · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda
    have hnilB : fnDataBytes e false [(sPre107, i107), (s107, i112 disp0)] = [] := by
      simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, i107, i112]
    have hnilC : fnDataBytes e false [(sCopy0, i141), (s118, i146), (s119, i149), (s120, i154 disp1)] = [] := by
      simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, i141, i146, i149, i154]
    have hnilC1 : fnDataBytes e false (observe sC1 (trC1.map Prod.snd)) = [] := by
      rw [res1.reads]
      rw [List.filter_eq_nil_iff]; intro p hp
      simp only [List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;>
      · intro hnc
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hnc
        exact hnc.1 (hstkFrm 64 (by omega) _ (by
          unfold Within; simp only [addr, BitVec.toNat_ofNat]; omega))
    have hnilD : fnDataBytes e false [(sCopy1, i183), (s134, i187), (s135, i192), (s136, i198)] = [] := by
      apply fnDataBytes_nil_of_stack; intro x hx da hda hwb p hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
        rcases hda with hda | hda <;> [subst hda; (subst hda; simp at hwb)]
        simp only [DataAccess.addresses, Ea.offset, hCopy1Rsp,
          show (0 : Val) = 0#64 from rfl, BitVec.add_zero, List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hrspFrame_eq]
        exact hstkFrm 0 (by omega) _ (by
          rw [addr_add_nat rspFrame.toNat j (by omega)]
          unfold Within; simp only [addr, BitVec.toNat_ofNat]; omega)
      · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
        rcases hda with hda | hda <;> [subst hda; (subst hda; simp at hwb)]
        simp only [DataAccess.addresses, Ea.offset, hrsp134,
          show (0 : Val) = 0#64 from rfl, BitVec.add_zero, List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte, haddrOff 8 (by omega)]
        exact hstkFrm 0 (by omega) _ (by
          rw [addr_add_nat (rspFrame.toNat + 8) j (by omega)]
          unfold Within; simp only [addr, BitVec.toNat_ofNat]; omega)
      · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda; subst hda
        simp only [DataAccess.addresses, Ea.offset, hrsp135,
          show (0 : Val) = 0#64 from rfl, BitVec.add_zero, List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte, haddrOff 8 (by omega)]
        exact hstkFrm 0 (by omega) _ (by
          rw [addr_add_nat (rspFrame.toNat + 8) j (by omega)]
          unfold Within; simp only [addr, BitVec.toNat_ofNat]; omega)
      · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda
    rw [hobs_eq]
    simp only [fnDataBytes_append, hnilA, hobsBranch_reads, hnilB, res0.reads, copy0.data false, hnilC, hnilC1, copy1.data false, hnilD,
      List.nil_append, List.append_nil]
    exact hiterReads_eq

  have hwrites_iter : fnDataBytes e true obsAll = [] := by
    have hnilA : fnDataBytes e true (observe s0 (trA.map Prod.snd)) = [] := by
      rw [hobsA_eq]; simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess,
        i68, i73, i77, i82, i87, i95]
    have hnilB : fnDataBytes e true [(sPre107, i107), (s107, i112 disp0)] = [] := by
      apply fnDataBytes_nil_of_stack; intro x hx da hda hwb p hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda
      · simp [i112, fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
        simp only [DataAccess.addresses, hrsp107', List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩
        have hs : rspFrame - 8#64 = addr (rspFrame.toNat - 8) := by rw [← hrspC0', hrspC0, hrsp107']
        rw [hs, addr_add_nat (rspFrame.toNat - 8) j (by omega)]
        exact hstkSha _ (by unfold Within; simp only [addr, BitVec.toNat_ofNat]; omega)
    have hnilC0 : fnDataBytes e true (observe sC0 (trC0.map Prod.snd)) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]; intro p hp
      have hw := res0.writes_in p hp
      have hst := hstkFrm 96 (by omega) p hw
      have hmem : p ∈ fnDataBytes e true (observe sC0 (trC0.map Prod.snd)) := hp
      unfold fnDataBytes at hmem; rw [List.mem_filter] at hmem
      simp [hst] at hmem
    have hnilC : fnDataBytes e true [(sCopy0, i141), (s118, i146), (s119, i149), (s120, i154 disp1)] = [] := by
      apply fnDataBytes_nil_of_stack; intro x hx da hda hwb p hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda
      · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
      · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda
      · simp [i154, fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
        simp only [DataAccess.addresses, hrsp120, List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩
        have hs : rspFrame - 8#64 = addr (rspFrame.toNat - 8) := by rw [← hrspC1', hrspC1, hrsp120]
        rw [hs, addr_add_nat (rspFrame.toNat - 8) j (by omega)]
        exact hstkSha _ (by unfold Within; simp only [addr, BitVec.toNat_ofNat]; omega)
    have hnilC1 : fnDataBytes e true (observe sC1 (trC1.map Prod.snd)) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]; intro p hp
      have hw := res1.writes_in p hp
      have hst := hstkFrm 96 (by omega) p hw
      have hmem : p ∈ fnDataBytes e true (observe sC1 (trC1.map Prod.snd)) := hp
      unfold fnDataBytes at hmem; rw [List.mem_filter] at hmem
      simp [hst] at hmem
    have hnilD : fnDataBytes e true [(sCopy1, i183), (s134, i187), (s135, i192), (s136, i198)] = [] := by
      apply fnDataBytes_nil_of_stack; intro x hx da hda hwb p hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
        rcases hda with hda | hda <;> [(subst hda; simp at hwb); subst hda]
        simp only [DataAccess.addresses, Ea.offset, hCopy1Rsp,
          show (0 : Val) = 0#64 from rfl, BitVec.add_zero, List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hrspFrame_eq]
        exact hstkFrm 0 (by omega) _ (by
          rw [addr_add_nat rspFrame.toNat j (by omega)]
          unfold Within; simp only [addr, BitVec.toNat_ofNat]; omega)
      · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
        rcases hda with hda | hda <;> [(subst hda; simp at hwb); subst hda]
        simp only [DataAccess.addresses, Ea.offset, hrsp134,
          show (0 : Val) = 0#64 from rfl, BitVec.add_zero, List.mem_map, List.mem_range] at hp'
        rcases hp' with ⟨j, hj, rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte, haddrOff 8 (by omega)]
        exact hstkFrm 0 (by omega) _ (by
          rw [addr_add_nat (rspFrame.toNat + 8) j (by omega)]
          unfold Within; simp only [addr, BitVec.toNat_ofNat]; omega)
      · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda; subst hda; simp at hwb
      · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda
    rw [hobs_eq]
    simp only [fnDataBytes_append, hnilA, hobsBranch_writes, hnilB, hnilC0, copy0.data true, hnilC, hnilC1, copy1.data true, hnilD,
      List.append_nil]

  have hcalls_iter : calls e obsAll = ["lantern_e1_hash2", "crypto_sha256", "lantern_e1_hash2", "crypto_sha256"] := by
    have hcA : calls e (observe s0 (trA.map Prod.snd)) = [] := by
      rw [hobsA_eq]; apply calls_eq_nil_of_no_call; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    have hcB : calls e [(sPre107, i107), (s107, i112 disp0)] = ["lantern_e1_hash2"] := by
      have h1 : callName e sPre107 i107 = none := rfl
      have h2 : callName e s107 (i112 disp0) = some "lantern_e1_hash2" := by
        unfold callName; dsimp [i112]
        rw [show s107.rip + BitVec.ofNat 64 5 + disp0 = e1Base from htarget112, hCalleeE1]
      simp [calls, h1, h2]
    have hcC : calls e [(sCopy0, i141), (s118, i146), (s119, i149), (s120, i154 disp1)] = ["lantern_e1_hash2"] := by
      have h1 : callName e sCopy0 i141 = none := rfl
      have h2 : callName e s118 i146 = none := rfl
      have h3 : callName e s119 i149 = none := rfl
      have h4 : callName e s120 (i154 disp1) = some "lantern_e1_hash2" := by
        unfold callName; dsimp [i154]
        rw [show s120.rip + BitVec.ofNat 64 5 + disp1 = e1Base from htarget128, hCalleeE1]
      simp [calls, h1, h2, h3, h4]
    have hcD : calls e [(sCopy1, i183), (s134, i187), (s135, i192), (s136, i198)] = [] := by
      apply calls_eq_nil_of_no_call; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> rfl
    rw [hobs_eq]
    simp only [calls_append, hcA, hobsBranch_calls, hcB, res0.calls, copy0.calls, hcC, res1.calls, copy1.calls, hcD]
    rfl

  have hsp_iter : ∀ x ∈ obsAll,
      rspFrame.toNat - 624 ≤ (x.1.regs.get .rsp).toNat ∧ (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat + 184 := by
    intro x hx
    have ofDepth (hlo : 624 ≥ ((rspFrame.toNat : Val) - x.1.regs.get .rsp).toNat)
        (hhi : (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat) :
        rspFrame.toNat - 624 ≤ (x.1.regs.get .rsp).toNat ∧
          (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat + 184 := by
      have hsub : ((rspFrame.toNat : Val) - x.1.regs.get .rsp).toNat =
          rspFrame.toNat - (x.1.regs.get .rsp).toNat := by
        have hflt : rspFrame.toNat < 2 ^ 64 := by omega
        rw [show (rspFrame.toNat : Val) = BitVec.ofNat 64 rspFrame.toNat from rfl,
          BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hflt]
        have : 2 ^ 64 - (x.1.regs.get .rsp).toNat + rspFrame.toNat =
            2 ^ 64 + (rspFrame.toNat - (x.1.regs.get .rsp).toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hlo
      omega
    rw [hobs_eq] at hx
    simp only [List.mem_append] at hx
    rcases hx with ((((((((hA | hBr) | hB) | hC0) | hCopy0) | hC) | hC1) | hCopy1) | hD)
    · rw [hobsA_eq] at hA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
        [rw [hinv.rsp]; rw [hrsp1]; rw [hrsp2]; rw [hrsp3]; rw [hrsp4]; rw [hrsp5]] <;> omega
    · exact hobsBranch_sp x hBr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl <;> [rw [hrsp107]; rw [hrsp107']] <;> omega
    · exact ofDepth (res0.stackBound x hC0).1 (res0.stackBound x hC0).2
    · rw [copy0.stack x hCopy0]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl | rfl <;> [rw [hCopy0Rsp]; rw [hrsp118]; rw [hrsp119]; rw [hrsp120]] <;> omega
    · exact ofDepth (res1.stackBound x hC1).1 (res1.stackBound x hC1).2
    · rw [copy1.stack x hCopy1]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> [rw [hCopy1Rsp]; rw [hrsp134]; rw [hrsp135]; rw [hrsp136]] <;> omega

  have hlen_iter : trAll.length = iterSteps m a h := by
    have hcnt_div : (loopRun m a.tree h).2.2 = countAt m a.tree / 2 ^ h := countAt_div_pow m a.tree h
    have hmod_eq : (loopRun m a.tree h).2.2 % 2 = countAt m a.tree / 2 ^ h % 2 := by rw [hcnt_div]
    simp only [trAll, trA, trB, trC, trD, List.length_append, List.length_cons, List.length_nil]
    rw [hlenBranch, res0.steps, res1.steps, copy0.length, copy1.length, iterSteps]
    simp only [Nat.shiftRight_eq_div_pow]
    by_cases hodd : countAt m a.tree / 2 ^ h % 2 = 1
    · rw [ite_eq_left (hmod_eq.trans hodd), ite_eq_left hodd]; omega
    · rw [ite_eq_right (fun hc => hodd (hmod_eq.symm.trans hc)), ite_eq_right hodd]; omega

  refine ⟨sNext, trAll, hrunFull, hclAll, ?_, hreads_iter, hwrites_iter, hcalls_iter, hsp_iter, hlen_iter⟩
  by_cases hcont : h + 1 < 32
  · simp only [hcont, ↓reduceIte]
    have hct : Cc.b.eval s136.flags = true := by rw [hcond136]; simp [hcont]
    have hripNext : sNext.rip = e.base + 68#64 := by
      rw [hsNext_eq, hct]; simp only [↓reduceIte, hrip136', BitVec.add_assoc]; rfl
    exact ⟨hlNext, hripNext, hrspNext, hr12Next, hr13Next, hdfNext,
      hszNext, hhNext, hnodeNext, hzeroNext, hpresNext⟩
  · have heq32 : h + 1 = 32 := by omega
    simp only [hcont, ↓reduceIte]
    have hcf : Cc.b.eval s136.flags = false := by rw [hcond136]; simp [hcont]
    have hripNext : sNext.rip = e.base + 204#64 := by
      rw [hsNext_eq, hcf]; simp only [Bool.false_eq_true, ↓reduceIte, hrip136', BitVec.add_assoc]; rfl
    rw [heq32] at hnodeNext
    exact ⟨hlNext, hripNext, hrspNext, hr12Next, hr13Next, hdfNext, hnodeNext, hpresNext⟩

private def loopCalls : Nat → List String
  | 0 => []
  | n + 1 => ["lantern_e1_hash2", "crypto_sha256", "lantern_e1_hash2", "crypto_sha256"] ++ loopCalls n

set_option maxHeartbeats 800000 in
private theorem run_loop
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (disp0 disp1 disp2 e1Base shaBase rspFrame : Val) (memRef : Mem)
    (hTextFit : e.base.toNat + e.textSize ≤ 2 ^ 64)
    (hBaseE1 : e.base.toNat + 267 ≤ e1Base.toNat)
    (hE1Sha : e1Base.toNat + 100 ≤ shaBase.toNat)
    (hShaText : shaBase.toNat + Crypto.X86_64.image.size ≤ e.base.toNat + e.textSize)
    (hShaCan : ∀ p, (Crypto.X86_64.imageRegion shaBase).Contains p → canonical p = true)
    (hDisp0 : disp0 = e1Base - (e.base + 117#64))
    (hDisp1 : disp1 = e1Base - (e.base + 159#64))
    (hCalleeE1 : e.calleeName e1Base = "lantern_e1_hash2")
    (hCalleeSha : e.calleeName shaBase = "crypto_sha256")
    (hFetchEq : e.fetch = combinedFetch disp0 disp1 disp2 (shaBase - (e1Base + 95#64)) e.base e1Base shaBase)
    (hStackBound : 624 ≤ rspFrame.toNat ∧ rspFrame.toNat + 192 ≤ 2 ^ 64)
    (hRspMod : rspFrame.toNat % 16 = 0)
    (hTreeFit : Fits a.tree 1032) (hTreeMod : a.tree % 8 = 0)
    (hRefLoadC : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base memRef)
    (hRefLoadE1 : bytesLoaded (e1Bytes (shaBase - (e1Base + 95#64))) e1Base memRef)
    (hRefLoadS : Crypto.X86_64.ImageLoaded shaBase memRef)
    (hRefTree : ∀ p, Within a.tree 1032 p → memRef.read p = m p)
    (hStackIsStack : ∀ p, Within (rspFrame.toNat - 624) 816 p → stack e p)
    (hStackNotCode : ∀ p, Within (rspFrame.toNat - 624) 816 p → ¬Contract.code e p)
    (hTreeNotStack : ∀ p, Within a.tree 1032 p → ¬Within (rspFrame.toNat - 624) 816 p)
    (hCan68 : canonical (e.base + 68#64) = true)
    (hE1Can0 : canonical e1Base = true) :
    ∀ rem, 0 < rem → ∀ h, h + rem = 32 → ∀ s, LoopInv e m a rspFrame memRef h s →
      ∃ sEnd trLoop,
        Run e.fetch s trLoop sEnd ∧
        (∀ d rest, closes d (trLoop ++ rest) = closes d rest) ∧
        sEnd.ms = none ∧ sEnd.rip = e.base + 204#64 ∧
        sEnd.regs.get .rsp = rspFrame ∧ sEnd.regs.get .r12 = addr a.tree ∧
        sEnd.regs.get .r13 = addr a.out ∧ sEnd.flags.df = false ∧
        HoldsBytes sEnd.mem.read (rspFrame.toNat + 32) (loopRun m a.tree 32).1 ∧
        (∀ p, ¬Within rspFrame.toNat 128 p → ¬Within (rspFrame.toNat - 624) 624 p →
          sEnd.mem.read p = memRef.read p) ∧
        fnDataBytes e false (observe s (trLoop.map Prod.snd)) = loopReads e m a h rem ∧
        fnDataBytes e true (observe s (trLoop.map Prod.snd)) = [] ∧
        calls e (observe s (trLoop.map Prod.snd)) = loopCalls rem ∧
        (∀ x ∈ observe s (trLoop.map Prod.snd),
          rspFrame.toNat - 624 ≤ (x.1.regs.get .rsp).toNat ∧
          (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat + 184) ∧
        trLoop.length = loopSteps m a h rem := by
  intro rem
  induction rem with
  | zero => intro hpos; omega
  | succ rem ih =>
    intro _ h hsum s hinv
    obtain ⟨sNext, tr1, hrun1, hcl1, hpost1, hreads1, hwrites1, hcalls1, hsp1, hlen1⟩ :=
      run_iter e m a disp0 disp1 disp2 e1Base shaBase rspFrame memRef hTextFit hBaseE1 hE1Sha hShaText
        hShaCan hDisp0 hDisp1 hCalleeE1 hCalleeSha hFetchEq hStackBound hRspMod hTreeFit hTreeMod
        hRefLoadC hRefLoadE1 hRefLoadS hRefTree hStackIsStack hStackNotCode hTreeNotStack hCan68 hE1Can0
        h (by omega) s hinv
    cases rem with
    | zero =>
      have hn : ¬(h + 1 < 32) := by omega
      simp only [hn, ↓reduceIte] at hpost1
      rcases hpost1 with ⟨hl, hr, hsp, hr12, hr13, hdf, hnd, hpr⟩
      refine ⟨sNext, tr1, hrun1, hcl1, hl, hr, hsp, hr12, hr13, hdf, hnd, hpr, ?_, hwrites1, ?_, hsp1, ?_⟩
      · simpa [loopReads] using hreads1
      · simpa [loopCalls] using hcalls1
      · simpa [loopSteps] using hlen1
    | succ rem' =>
      have hlt' : h + 1 < 32 := by omega
      simp only [hlt', ↓reduceIte] at hpost1
      obtain ⟨sEnd, tr2, hrun2, hcl2, hl, hr, hsp, hr12, hr13, hdf, hnd, hpr,
        hreads2, hwrites2, hcalls2, hsp2, hlen2⟩ := ih (by omega) (h + 1) (by omega) sNext hpost1
      have hfold1 : List.foldl (fun u i => step i u) s (tr1.map Prod.snd) = sNext :=
        run_foldl_eq hrun1
      refine ⟨sEnd, tr1 ++ tr2, Run.append hrun1 hrun2, ?_, hl, hr, hsp, hr12, hr13, hdf, hnd, hpr, ?_, ?_, ?_, ?_, ?_⟩
      · intro d rest; rw [List.append_assoc, hcl1 d (tr2 ++ rest), hcl2 d rest]
      · rw [List.map_append, observe_append, hfold1, fnDataBytes_append, hreads1, hreads2]; rfl
      · rw [List.map_append, observe_append, hfold1, fnDataBytes_append, hwrites1, hwrites2]; rfl
      · rw [List.map_append, observe_append, hfold1, calls_append, hcalls1, hcalls2]; rfl
      · intro x hx; rw [List.map_append, observe_append, hfold1] at hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hsp1 x hx1
        · exact hsp2 x hx2
      · rw [List.length_append, hlen1, hlen2]; rfl

set_option maxHeartbeats 1200000 in
private theorem calls_cons_no_call (e : Env) (u : Cpu) (ins : Instr) (hc : isCall ins = false)
    (tl : List (Cpu × Instr)) : calls e ((u, ins) :: tl) = calls e tl := by
  cases ins with
  | mk op _ => cases op <;> simp_all [calls, callName, isCall]

private theorem run_epilogue
    (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (disp0 disp1 disp2 e1Base shaBase rspFrame : Val) (memRef : Mem) (s0 : Cpu)
    (hTextFit : e.base.toNat + e.textSize ≤ 2 ^ 64)
    (hBaseE1 : e.base.toNat + 267 ≤ e1Base.toNat)
    (hE1Sha : e1Base.toNat + 100 ≤ shaBase.toNat)
    (hShaText : shaBase.toNat + Crypto.X86_64.image.size ≤ e.base.toNat + e.textSize)
    (hShaCan : ∀ p, (Crypto.X86_64.imageRegion shaBase).Contains p → canonical p = true)
    (hDisp2 : disp2 = e1Base - (e.base + 247#64))
    (hCalleeE1 : e.calleeName e1Base = "lantern_e1_hash2")
    (hCalleeSha : e.calleeName shaBase = "crypto_sha256")
    (hFetchEq : e.fetch = combinedFetch disp0 disp1 disp2 (shaBase - (e1Base + 95#64)) e.base e1Base shaBase)
    (hStackBound : 624 ≤ rspFrame.toNat ∧ rspFrame.toNat + 192 ≤ 2 ^ 64)
    (hRspMod : rspFrame.toNat % 16 = 0)
    (hRsp0Eq : e.cpu.regs.get .rsp = rspFrame + 184#64)
    (hTreeFit : Fits a.tree 1032) (hOutFit : Fits a.out 32)
    (hRefLoadC : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base memRef)
    (hRefLoadE1 : bytesLoaded (e1Bytes (shaBase - (e1Base + 95#64))) e1Base memRef)
    (hRefLoadS : Crypto.X86_64.ImageLoaded shaBase memRef)
    (hRefTree : ∀ p, Within a.tree 1032 p → memRef.read p = m p)
    (hRefSaved : memRef.readSize .q (rspFrame + 176#64) = e.cpu.regs.get .rbx ∧
                 memRef.readSize .q (rspFrame + 168#64) = e.cpu.regs.get .rbp ∧
                 memRef.readSize .q (rspFrame + 160#64) = e.cpu.regs.get .r12 ∧
                 memRef.readSize .q (rspFrame + 152#64) = e.cpu.regs.get .r13 ∧
                 memRef.readSize .q (rspFrame + 144#64) = e.cpu.regs.get .r14 ∧
                 memRef.readSize .q (rspFrame + 136#64) = e.cpu.regs.get .r15)
    (hRefOut : ∀ p, ¬Within rspFrame.toNat 184 p → memRef.read p = e.cpu.mem.read p)
    (hRetCan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (hStackIsStack : ∀ p, Within (rspFrame.toNat - 624) 816 p → stack e p)
    (hStackNotCode : ∀ p, Within (rspFrame.toNat - 624) 816 p → ¬Contract.code e p)
    (hTreeNotStack : ∀ p, Within a.tree 1032 p → ¬Within (rspFrame.toNat - 624) 816 p)
    (hOutNotStack : ∀ p, Within a.out 32 p → ¬Within (rspFrame.toNat - 624) 816 p)
    (hOutNotCode : ∀ p, Within a.out 32 p → ¬Contract.code e p)
    (hE1Can0 : canonical e1Base = true)
    (hCan193 : canonical (e.base + 247#64) = true)
    (hEnt : entry m a)
    (hl0 : s0.ms = none) (hrip0 : s0.rip = e.base + 204#64)
    (hrsp0 : s0.regs.get .rsp = rspFrame)
    (hr12_0 : s0.regs.get .r12 = addr a.tree) (hr13_0 : s0.regs.get .r13 = addr a.out)
    (hdf0 : s0.flags.df = false)
    (hnode0 : HoldsBytes s0.mem.read (rspFrame.toNat + 32) (loopRun m a.tree 32).1)
    (hpres0 : ∀ p, ¬Within rspFrame.toNat 128 p → ¬Within (rspFrame.toNat - 624) 624 p → s0.mem.read p = memRef.read p) :
    ∃ f trEpi,
      Run e.fetch s0 trEpi f ∧
      closes 0 trEpi = true ∧
      f.ms = none ∧
      f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      f.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 ∧
      f.regs.get .rax = 0#64 ∧
      f.flags.df = false ∧
      (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
      HoldsBytes f.mem.read a.out (depositTreeRootBytes m a) ∧
      (∀ p, ¬Within a.out 32 p → ¬Within (rspFrame.toNat - 624) 816 p → f.mem.read p = e.cpu.mem.read p) ∧
      fnDataBytes e false (observe s0 (trEpi.map Prod.snd)) =
        ((List.range 8).map (fun j => addr (a.tree + j))).filter (pubFilter e) ∧
      fnDataBytes e true (observe s0 (trEpi.map Prod.snd)) =
        ((writeAccesses (Crypto.X86_64.callEvents 0#64
          { (default : Cpu) with
            regs := ((Regs.set default .rdi (addr (rspFrame.toNat - 104))).set .rsi (addr a.out)).set .rsp (addr (rspFrame.toNat - 120)) }
          ⟨88, 24, (loopRun m a.tree 32).1 ++ u64WordBytes (countAt m a.tree)⟩)).flatMap
          (fun a => (toLanternDA a).addresses)).filter (pubFilter e) ∧
      (∀ p ∈ fnDataBytes e true (observe s0 (trEpi.map Prod.snd)), Within a.out 32 p) ∧
      calls e (observe s0 (trEpi.map Prod.snd)) = ["lantern_e1_hash2", "crypto_sha256"] ∧
      (∀ x ∈ observe s0 (trEpi.map Prod.snd),
        rspFrame.toNat - 624 ≤ (x.1.regs.get .rsp).toNat ∧
        (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat + 184) ∧
      trEpi.length = 18 + (20 + Crypto.X86_64.callSteps 64) := by
  let e1Disp := shaBase - (e1Base + 95#64)
  have hShaFit : shaBase.toNat + Crypto.X86_64.image.size ≤ 2 ^ 64 := by omega
  have hrspFrame_eq : addr rspFrame.toNat = rspFrame := by apply BitVec.eq_of_toNat_eq; simp [addr]
  have haddrOff : ∀ off, off ≤ 184 → rspFrame + BitVec.ofNat 64 off = addr (rspFrame.toNat + off) := fun off hoff => by
    conv_lhs => rw [← hrspFrame_eq]
    exact addr_add_nat rspFrame.toNat off (by omega)
  have hfitOff : ∀ off, off ≤ 120 → Fits (rspFrame.toNat + off) 8 := fun off hoff => by unfold Fits; omega
  have hadd8_nat : ∀ x, x + 8 < 2 ^ 64 → addr x + (8 : Val) = addr (x + 8) := fun x hx => by
    rw [show (8 : Val) = BitVec.ofNat 64 8 from rfl, addr_add_nat x 8 hx]
  have hsub8 : rspFrame - 8#64 = addr (rspFrame.toNat - 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [addr_sub_eq rspFrame 8 (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hstkSha : ∀ p, Within (rspFrame.toNat - 624) 624 p → stack e p := fun p ⟨h1, h2⟩ =>
    hStackIsStack p ⟨by omega, by omega⟩
  have hncSha : ∀ p, Within (rspFrame.toNat - 624) 624 p → ¬Contract.code e p := fun p ⟨h1, h2⟩ =>
    hStackNotCode p ⟨by omega, by omega⟩
  have hstkFrm : ∀ off, off ≤ 152 → ∀ p, Within (rspFrame.toNat + off) 32 p → stack e p := fun off hoff p ⟨h1, h2⟩ =>
    hStackIsStack p ⟨by omega, by omega⟩
  have hnssFrm : ∀ off, off ≤ 96 → ∀ p, Within (rspFrame.toNat + off) 32 p → ¬Within (rspFrame.toNat - 624) 624 p :=
    fun off hoff p ⟨h1, h2⟩ ⟨s1, s2⟩ => by omega
  have hloads_of_pres : ∀ mem : Mem,
      (∀ p, ¬Within a.out 32 p → ¬Within rspFrame.toNat 128 p → ¬Within (rspFrame.toNat - 624) 624 p →
        mem.read p = memRef.read p) →
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base mem ∧
      bytesLoaded (e1Bytes e1Disp) e1Base mem ∧ Crypto.X86_64.ImageLoaded shaBase mem := by
    intro mem hpr
    have hnot_bad : ∀ p, Contract.code e p →
        ¬Within a.out 32 p ∧ ¬Within rspFrame.toNat 128 p ∧ ¬Within (rspFrame.toNat - 624) 624 p := by
      intro p hc
      exact ⟨fun hw => hOutNotCode p hw hc,
             fun hw => hStackNotCode p ⟨by unfold Within at hw; omega, by unfold Within at hw; omega⟩ hc,
             fun hw => hStackNotCode p ⟨by unfold Within at hw; omega, by unfold Within at hw; omega⟩ hc⟩
    refine ⟨bytesLoaded_preserved _ _ _ _ hRefLoadC (fun p hp => ?_),
            bytesLoaded_preserved _ _ _ _ hRefLoadE1 (fun p hp => ?_),
            imageLoaded_preserved _ _ _ hShaFit hRefLoadS (fun p hp => ?_)⟩
    · have hc : Contract.code e p := by unfold Contract.code; rw [linkedBytes_size] at hp; omega
      exact hpr p (hnot_bad p hc).1 (hnot_bad p hc).2.1 (hnot_bad p hc).2.2
    · have hlt_p := p.isLt
      have h1 : e1Base.toNat ≤ p.toNat := by
        have := e1Base.isLt; by_cases hge : e1Base.toNat ≤ p.toNat
        · exact hge
        · exfalso; rw [BitVec.toNat_sub] at hp; rw [e1Bytes_size] at hp
          have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + p.toNat - e1Base.toNat := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)] at hp; omega
      have hsub : (p - e1Base).toNat = p.toNat - e1Base.toNat := by
        rw [BitVec.toNat_sub]; have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e1Base.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [e1Bytes_size] at hp
      have hc := (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
      exact hpr p (hnot_bad p hc).1 (hnot_bad p hc).2.1 (hnot_bad p hc).2.2
    · have h1 : shaBase.toNat ≤ p.toNat := hp.1
      have h2 : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := hp.2
      have hShaText' := hShaText
      rw [shaImage_size] at h2 hShaText'
      have hc := (code_iff e hTextFit p).2 ⟨by omega, by omega⟩
      exact hpr p (hnot_bad p hc).1 (hnot_bad p hc).2.1 (hnot_bad p hc).2.2

  have ⟨hs0_loadC, hs0_loadE1, hs0_loadS⟩ := hloads_of_pres s0.mem (fun p _ h1 h2 => hpres0 p h1 h2)
  have hfetch_c : ∀ s (off : Nat) (i : Instr),
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s.mem →
      s.rip = e.base + BitVec.ofNat 64 off →
      instrAt disp0 disp1 disp2 off = some i → off + i.len ≤ 267 → e.fetch s = some i :=
    fun s off i hld hrip hi hfit =>
      fetch_caller e disp0 disp1 disp2 e1Disp e1Base shaBase hFetchEq s off i hld hrip hi hfit

  have hpres_loads : ∀ (lo : Nat) (mem : Mem) (v : Val),
      rspFrame.toNat ≤ lo → lo + 8 ≤ rspFrame.toNat + 184 →
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base mem →
      bytesLoaded (e1Bytes e1Disp) e1Base mem →
      Crypto.X86_64.ImageLoaded shaBase mem →
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base (mem.writeSize .q (addr lo) v) ∧
      bytesLoaded (e1Bytes e1Disp) e1Base (mem.writeSize .q (addr lo) v) ∧
      Crypto.X86_64.ImageLoaded shaBase (mem.writeSize .q (addr lo) v) := by
    intro lo mem v hlo hhi hlc hle hls
    have hnw : ∀ p, Contract.code e p → ¬Within lo 8 p := fun p hc ⟨h1, h2⟩ =>
      hStackNotCode p ⟨by omega, by omega⟩ hc
    exact ⟨bytesLoaded_preserved _ _ _ _ hlc (fun p hp =>
        writeSize_q_unchanged _ lo v (by unfold Fits; omega) p (hnw p (by unfold Contract.code; rw [linkedBytes_size] at hp; omega))),
      bytesLoaded_preserved _ _ _ _ hle (fun p hp =>
        writeSize_q_unchanged _ lo v (by unfold Fits; omega) p (hnw p (by
          have hlt_p := p.isLt
          have h1 : e1Base.toNat ≤ p.toNat := by
            have := e1Base.isLt; by_cases hge : e1Base.toNat ≤ p.toNat
            · exact hge
            · exfalso; rw [BitVec.toNat_sub] at hp; rw [e1Bytes_size] at hp
              have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + p.toNat - e1Base.toNat := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)] at hp; omega
          have hsub : (p - e1Base).toNat = p.toNat - e1Base.toNat := by
            rw [BitVec.toNat_sub]; have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e1Base.toNat) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [e1Bytes_size] at hp
          exact (code_iff e hTextFit p).2 ⟨by omega, by omega⟩))),
      imageLoaded_preserved _ _ _ hShaFit hls (fun p hp =>
        writeSize_q_unchanged _ lo v (by unfold Fits; omega) p (hnw p (by
          have h1 : shaBase.toNat ≤ p.toNat := hp.1
          have h2 : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := hp.2
          have hShaText' := hShaText
          rw [shaImage_size] at h2 hShaText'; exact (code_iff e hTextFit p).2 ⟨by omega, by omega⟩)))⟩

  -- 204: mov (%r12), %rax
  have hf150 : e.fetch s0 = some i204 := hfetch_c s0 204 i204 hs0_loadC hrip0 rfl (by decide)
  obtain ⟨s1, hs1⟩ : ∃ s, s = X86.step i204 s0 := ⟨_, rfl⟩
  have ⟨hl1, hrip1, hrax1, hrg1, hxmm1, hdf1, hmem1⟩ := hs1 ▸ step_mov_rm .rax { base := some .r12 } 4 s0 hl0 rfl
  have hrax1' : s1.regs.get .rax = BitVec.ofNat 64 (countAt m a.tree) := by
    have hrd0 : s0.mem.readSize .q (addr a.tree) = BitVec.ofNat 64 (countAt m a.tree) := by
      have h1 := readSize_q_eq_ofNat_u64At s0.mem s0.mem.read a.tree (fun _ => rfl)
        (by unfold Fits at hTreeFit ⊢; omega)
      have hcnt : u64At s0.mem.read a.tree = countAt m a.tree :=
        countAt_congr s0.mem.read m a (fun p hw => by
          have hns := hTreeNotStack p hw
          rw [hpres0 p (fun h => by unfold Within at h; exact hns ⟨by omega, by omega⟩)
                       (fun h => by unfold Within at h; exact hns ⟨by omega, by omega⟩)]
          exact hRefTree p hw) hTreeFit
      rw [h1, hcnt]
    rw [hrax1]; simp [Ea.addr, Ea.offset, hr12_0, hrd0]
  have hrip1' : s1.rip = e.base + 208#64 := by rw [hrip1, hrip0, BitVec.add_assoc]; rfl
  have hrsp1 : s1.regs.get .rsp = rspFrame := by rw [hrg1 .rsp (by decide), hrsp0]
  have hr13_1 : s1.regs.get .r13 = addr a.out := by rw [hrg1 .r13 (by decide), hr13_0]
  have hdf1' : s1.flags.df = false := by rw [hdf1, hdf0]
  have hloadC1 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s1.mem := by rw [hmem1]; exact hs0_loadC

  -- 208: pxor %xmm0, %xmm0
  have hf154 : e.fetch s1 = some i208 := hfetch_c s1 208 i208 hloadC1 hrip1' rfl (by decide)
  obtain ⟨s2, hs2⟩ : ∃ s, s = X86.step i208 s1 := ⟨_, rfl⟩
  have ⟨hl2, hrip2, hrg2, hxmm2, hdf2, hmem2⟩ := hs2 ▸ step_pxor0 s1 hl1
  have hrip2' : s2.rip = e.base + 212#64 := by rw [hrip2, hrip1', BitVec.add_assoc]; rfl
  have hrsp2 : s2.regs.get .rsp = rspFrame := by rw [hrg2, hrsp1]
  have hrax2 : s2.regs.get .rax = BitVec.ofNat 64 (countAt m a.tree) := by rw [hrg2, hrax1']
  have hr13_2 : s2.regs.get .r13 = addr a.out := by rw [hrg2, hr13_1]
  have hxmm2_0 : s2.xmm.get .x0 = 0#128 := by rw [hxmm2, Xmms.get_set_same]
  have hdf2' : s2.flags = s1.flags := hdf2
  have hloadC2 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s2.mem := by rw [hmem2]; exact hloadC1

  -- 212: movdqu %xmm0, 96(%rsp)
  have hf158 : e.fetch s2 = some i212 := hfetch_c s2 212 i212 hloadC2 hrip2' rfl (by decide)
  obtain ⟨s3, hs3⟩ : ∃ s, s = X86.step i212 s2 := ⟨_, rfl⟩
  obtain ⟨mc1, hmc1⟩ : ∃ m', m' = (s2.mem.writeSize .q (addr (rspFrame.toNat + 96)) 0#64).writeSize .q (addr (rspFrame.toNat + 104)) 0#64 := ⟨_, rfl⟩
  have hs3_raw : s3 = X86.step ⟨.vstore .dqu { base := some .rsp, disp := 96#64 } .x0, 6⟩ s2 := hs3
  have hs3_eq : s3 = { s2 with mem := mc1, rip := e.base + 218#64 } := by
    rw [hs3_raw, step_vstore_dqu _ .x0 hl2 rfl]
    rw [show Ea.addr { base := some .rsp, disp := 96#64 } s2 (s2.rip + 6#64) = addr (rspFrame.toNat + 96) by
      simp [Ea.addr, Ea.offset, hrsp2, haddrOff 96 (by omega)]]
    have hx2 : s2.getXmm .x0 = 0#128 := hxmm2_0
    rw [hx2, show s2.rip + 6#64 = e.base + 218#64 by rw [hrip2', BitVec.add_assoc]; rfl]
    unfold Cpu.writeMem128 Cpu.writeMem
    rw [hadd8_nat (rspFrame.toNat + 96) (by omega), hmc1]; rfl
  have hl3 : s3.ms = none := by rw [hs3_eq]; exact hl2
  have hrip3' : s3.rip = e.base + 218#64 := by rw [hs3_eq]
  have hmem3 : s3.mem = mc1 := by rw [hs3_eq]
  have ⟨hloadC3, hloadE1_3, hloadS3⟩ :
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base mc1 ∧
      bytesLoaded (e1Bytes e1Disp) e1Base mc1 ∧ Crypto.X86_64.ImageLoaded shaBase mc1 := by
    rw [hmc1]
    have ⟨hc, he, hs⟩ := hpres_loads (rspFrame.toNat + 96) s2.mem 0#64 (by omega) (by omega)
      (by rw [hmem2, hmem1]; exact hs0_loadC) (by rw [hmem2, hmem1]; exact hs0_loadE1) (by rw [hmem2, hmem1]; exact hs0_loadS)
    exact hpres_loads (rspFrame.toNat + 104) _ 0#64 (by omega) (by omega) hc he hs

  -- 218: movdqu %xmm0, 112(%rsp)
  have hf164 : e.fetch s3 = some i218 := hfetch_c s3 218 i218 (by rw [hmem3]; exact hloadC3) hrip3' rfl (by decide)
  obtain ⟨s4, hs4⟩ : ∃ s, s = X86.step i218 s3 := ⟨_, rfl⟩
  obtain ⟨mc2, hmc2⟩ : ∃ m', m' = (mc1.writeSize .q (addr (rspFrame.toNat + 112)) 0#64).writeSize .q (addr (rspFrame.toNat + 120)) 0#64 := ⟨_, rfl⟩
  have hs4_raw : s4 = X86.step ⟨.vstore .dqu { base := some .rsp, disp := 112#64 } .x0, 6⟩ s3 := hs4
  have hs4_eq : s4 = { s3 with mem := mc2, rip := e.base + 224#64 } := by
    rw [hs4_raw, step_vstore_dqu _ .x0 hl3 rfl]
    have hr3 : s3.regs.get .rsp = rspFrame := by rw [hs3_eq]; exact hrsp2
    have hx3 : s3.getXmm .x0 = 0#128 := by change s3.xmm.get .x0 = 0#128; rw [hs3_eq]; exact hxmm2_0
    rw [show Ea.addr { base := some .rsp, disp := 112#64 } s3 (s3.rip + 6#64) = addr (rspFrame.toNat + 112) by
      simp [Ea.addr, Ea.offset, hr3, haddrOff 112 (by omega)]]
    rw [hx3, show s3.rip + 6#64 = e.base + 224#64 by rw [hrip3', BitVec.add_assoc]; rfl]
    unfold Cpu.writeMem128 Cpu.writeMem
    rw [hmem3, hadd8_nat (rspFrame.toNat + 112) (by omega), hmc2]; rfl
  have hl4 : s4.ms = none := by rw [hs4_eq]; exact hl3
  have hrip4' : s4.rip = e.base + 224#64 := by rw [hs4_eq]
  have hmem4 : s4.mem = mc2 := by rw [hs4_eq]
  have ⟨hloadC4, hloadE1_4, hloadS4⟩ :
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base mc2 ∧
      bytesLoaded (e1Bytes e1Disp) e1Base mc2 ∧ Crypto.X86_64.ImageLoaded shaBase mc2 := by
    rw [hmc2]
    have ⟨hc, he, hs⟩ := hpres_loads (rspFrame.toNat + 112) mc1 0#64 (by omega) (by omega) hloadC3 hloadE1_3 hloadS3
    exact hpres_loads (rspFrame.toNat + 120) _ 0#64 (by omega) (by omega) hc he hs

  -- 224: mov %rax, 96(%rsp)
  have hf170 : e.fetch s4 = some i224 := hfetch_c s4 224 i224 (by rw [hmem4]; exact hloadC4) hrip4' rfl (by decide)
  obtain ⟨s5, hs5⟩ : ∃ s, s = X86.step i224 s4 := ⟨_, rfl⟩
  have ⟨hl5, hrip5, hrg5, hxmm5, hdf5, hmem5⟩ := hs5 ▸ step_mov_mr { base := some .rsp, disp := 96#64 } .rax 5 s4 hl4 rfl
  let mc3 : Mem := mc2.writeSize .q (addr (rspFrame.toNat + 96)) (BitVec.ofNat 64 (countAt m a.tree))
  have hmem5_eq : s5.mem = mc3 := by
    have hr4 : s4.regs.get .rsp = rspFrame := by rw [hs4_eq, hs3_eq]; exact hrsp2
    have hrax4 : s4.regs.get .rax = BitVec.ofNat 64 (countAt m a.tree) := by rw [hs4_eq, hs3_eq]; exact hrax2
    rw [hmem5]; simp [Ea.addr, Ea.offset, hr4, hrax4, haddrOff 96 (by omega), hmem4, mc3]
  have hrip5' : s5.rip = e.base + 229#64 := by rw [hrip5, hrip4', BitVec.add_assoc]; rfl
  have hrsp5 : s5.regs.get .rsp = rspFrame := by rw [hrg5, hs4_eq, hs3_eq]; exact hrsp2
  have hr13_5 : s5.regs.get .r13 = addr a.out := by rw [hrg5, hs4_eq, hs3_eq]; exact hr13_2
  have hdf5' : s5.flags.df = false := by rw [hdf5, hs4_eq, hs3_eq, hdf2']; exact hdf1'
  have ⟨hloadC5, hloadE1_5, hloadS5⟩ :
      bytesLoaded (linkedBytes disp0 disp1 disp2) e.base mc3 ∧
      bytesLoaded (e1Bytes e1Disp) e1Base mc3 ∧ Crypto.X86_64.ImageLoaded shaBase mc3 :=
    hpres_loads (rspFrame.toNat + 96) mc2 _ (by omega) (by omega) hloadC4 hloadE1_4 hloadS4

  -- 229: lea 32(%rsp), %rdi
  have hf175 : e.fetch s5 = some i229 := hfetch_c s5 229 i229 (by rw [hmem5_eq]; exact hloadC5) hrip5' rfl (by decide)
  obtain ⟨s6, hs6⟩ : ∃ s, s = X86.step i229 s5 := ⟨_, rfl⟩
  have ⟨hl6, hrip6, hrdi6, hrg6, hxmm6, hdf6, hmem6⟩ :=
    hs6 ▸ step_lea_ea .rdi { base := some .rsp, disp := 32#64 } 5 s5 hl5 rfl
  have hrip6' : s6.rip = e.base + 234#64 := by rw [hrip6, hrip5', BitVec.add_assoc]; rfl
  have hrsp6 : s6.regs.get .rsp = rspFrame := by rw [hrg6 .rsp (by decide), hrsp5]
  have hrdi6' : s6.regs.get .rdi = addr (rspFrame.toNat + 32) := by
    rw [hrdi6]; simp [Ea.offset, hrsp5, haddrOff 32 (by omega)]
  have hr13_6 : s6.regs.get .r13 = addr a.out := by rw [hrg6 .r13 (by decide), hr13_5]
  have hdf6' : s6.flags.df = false := by rw [hdf6, hdf5']
  have hmem6' : s6.mem = mc3 := by rw [hmem6, hmem5_eq]

  -- 234: lea 96(%rsp), %rsi
  have hf180 : e.fetch s6 = some i234 := hfetch_c s6 234 i234 (by rw [hmem6']; exact hloadC5) hrip6' rfl (by decide)
  obtain ⟨s7, hs7⟩ : ∃ s, s = X86.step i234 s6 := ⟨_, rfl⟩
  have ⟨hl7, hrip7, hrsi7, hrg7, hxmm7, hdf7, hmem7⟩ :=
    hs7 ▸ step_lea_ea .rsi { base := some .rsp, disp := 96#64 } 5 s6 hl6 rfl
  have hrip7' : s7.rip = e.base + 239#64 := by rw [hrip7, hrip6', BitVec.add_assoc]; rfl
  have hrsp7 : s7.regs.get .rsp = rspFrame := by rw [hrg7 .rsp (by decide), hrsp6]
  have hrdi7 : s7.regs.get .rdi = addr (rspFrame.toNat + 32) := by rw [hrg7 .rdi (by decide), hrdi6']
  have hrsi7' : s7.regs.get .rsi = addr (rspFrame.toNat + 96) := by
    rw [hrsi7]; simp [Ea.offset, hrsp6, haddrOff 96 (by omega)]
  have hr13_7 : s7.regs.get .r13 = addr a.out := by rw [hrg7 .r13 (by decide), hr13_6]
  have hdf7' : s7.flags.df = false := by rw [hdf7, hdf6']
  have hmem7' : s7.mem = mc3 := by rw [hmem7, hmem6']

  -- 239: mov %r13, %rdx
  have hf185 : e.fetch s7 = some i239 := hfetch_c s7 239 i239 (by rw [hmem7']; exact hloadC5) hrip7' rfl (by decide)
  obtain ⟨s8, hs8⟩ : ∃ s, s = X86.step i239 s7 := ⟨_, rfl⟩
  have ⟨hl8, hrip8, hrdx8, hrg8, hxmm8, hdf8, hmem8⟩ := hs8 ▸ step_mov_rr .rdx .r13 3 s7 hl7
  have hrip8' : s8.rip = e.base + 242#64 := by rw [hrip8, hrip7', BitVec.add_assoc]; rfl
  have hrsp8 : s8.regs.get .rsp = rspFrame := by rw [hrg8 .rsp (by decide), hrsp7]
  have hrdi8 : s8.regs.get .rdi = addr (rspFrame.toNat + 32) := by rw [hrg8 .rdi (by decide), hrdi7]
  have hrsi8 : s8.regs.get .rsi = addr (rspFrame.toNat + 96) := by rw [hrg8 .rsi (by decide), hrsi7']
  have hrdx8' : s8.regs.get .rdx = addr a.out := by rw [hrdx8, hr13_7]
  have hdf8' : s8.flags.df = false := by rw [hdf8, hdf7']
  have hmem8' : s8.mem = mc3 := by rw [hmem8, hmem7']

  -- 242: call lantern_e1_hash2
  have hf188 : e.fetch s8 = some (i242 disp2) := hfetch_c s8 242 (i242 disp2) (by rw [hmem8']; exact hloadC5) hrip8' rfl (by dsimp [i242]; decide)
  have htarget2 : s8.rip + 5#64 + disp2 = e1Base := by
    rw [hrip8', hDisp2]
    have h193 : (e.base + 242#64) + 5#64 = e.base + 247#64 := by rw [BitVec.add_assoc]; rfl
    rw [h193, BitVec.add_comm (e.base + 247#64), BitVec.sub_add_cancel]
  obtain ⟨sC2, hsC2⟩ : ∃ s, s = X86.step (i242 disp2) s8 := ⟨_, rfl⟩
  have ⟨hlC2, hripC2, hrspC2, hrgC2, _, hdfC2, hmemC2⟩ :=
    hsC2 ▸ step_call_rel disp2 5 s8 hl8 (by rw [htarget2]; exact hE1Can0)
  have hripC2' : sC2.rip = e1Base := by rw [hripC2]; exact htarget2
  have hrspC2' : sC2.regs.get .rsp = addr (rspFrame.toNat - 8) := by
    rw [hrspC2, hrsp8]; apply BitVec.eq_of_toNat_eq
    rw [addr_sub_eq rspFrame 8 (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrdiC2 : sC2.regs.get .rdi = addr (rspFrame.toNat + 32) := by rw [hrgC2 .rdi (by decide), hrdi8]
  have hrsiC2 : sC2.regs.get .rsi = addr (rspFrame.toNat + 96) := by rw [hrgC2 .rsi (by decide), hrsi8]
  have hrdxC2 : sC2.regs.get .rdx = addr a.out := by rw [hrgC2 .rdx (by decide), hrdx8']
  have hdfC2' : sC2.flags.df = false := by rw [hdfC2, hdf8']
  have hretSlotC2 : sC2.mem.readSize .q (sC2.regs.get .rsp) = e.base + 247#64 := by
    rw [hmemC2, hrspC2', hrsp8, hsub8,
        hrip8', show (e.base + 242#64) + 5#64 = e.base + 247#64 by rw [BitVec.add_assoc]; rfl]
    exact readSize_q_writeSize_q _ _ _ (by unfold Fits; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hloadC_C2 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base sC2.mem := by
    rw [hmemC2, hmem8', hrsp8, hsub8]
    exact bytesLoaded_preserved _ _ _ _ hloadC5 (fun p hp => writeSize_q_unchanged _ (rspFrame.toNat - 8) _ (by unfold Fits; omega) p (fun hw =>
      hStackNotCode p ⟨by unfold Within at hw; omega, by unfold Within at hw; omega⟩
        (by unfold Contract.code; rw [linkedBytes_size] at hp; omega)))
  have hloadE1_C2 : bytesLoaded (e1Bytes e1Disp) e1Base sC2.mem := by
    rw [hmemC2, hmem8', hrsp8, hsub8]
    exact bytesLoaded_preserved _ _ _ _ hloadE1_5 (fun p hp => writeSize_q_unchanged _ (rspFrame.toNat - 8) _ (by unfold Fits; omega) p (fun hw =>
      hStackNotCode p ⟨by unfold Within at hw; omega, by unfold Within at hw; omega⟩ (by
        have hlt_p := p.isLt
        have h1 : e1Base.toNat ≤ p.toNat := by
          have := e1Base.isLt; by_cases hge : e1Base.toNat ≤ p.toNat
          · exact hge
          · exfalso; rw [BitVec.toNat_sub] at hp; rw [e1Bytes_size] at hp
            have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + p.toNat - e1Base.toNat := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)] at hp; omega
        have hsub : (p - e1Base).toNat = p.toNat - e1Base.toNat := by
          rw [BitVec.toNat_sub]; have : 2 ^ 64 - e1Base.toNat + p.toNat = 2 ^ 64 + (p.toNat - e1Base.toNat) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [e1Bytes_size] at hp
        exact (code_iff e hTextFit p).2 ⟨by omega, by omega⟩)))
  have hloadS_C2 : Crypto.X86_64.ImageLoaded shaBase sC2.mem := by
    rw [hmemC2, hmem8', hrsp8, hsub8]
    exact imageLoaded_preserved _ _ _ hShaFit hloadS5 (fun p hp => writeSize_q_unchanged _ (rspFrame.toNat - 8) _ (by unfold Fits; omega) p (fun hw =>
      hStackNotCode p ⟨by unfold Within at hw; omega, by unfold Within at hw; omega⟩
        (by have h1 : shaBase.toNat ≤ p.toNat := hp.1; have h2 : p.toNat < shaBase.toNat + Crypto.X86_64.image.size := hp.2; have hShaText' := hShaText; rw [shaImage_size] at h2 hShaText'; exact (code_iff e hTextFit p).2 ⟨by omega, by omega⟩)))

  obtain ⟨sPost2, trC2, res2⟩ := run_e1_hash2 e disp0 disp1 disp2 e1Base shaBase rspFrame (e.base + 247#64)
    (rspFrame.toNat + 32) (rspFrame.toNat + 96) a.out sC2
    hTextFit hBaseE1 hE1Sha hShaText hShaCan hCalleeE1 hCalleeSha hFetchEq
    hloadC_C2 hloadE1_C2 hloadS_C2 hStackBound hRspMod
    (fun p hw => hStackNotCode p ⟨by unfold Within at hw; omega, by unfold Within at hw; omega⟩)
    (fun p hw => hStackIsStack p ⟨by unfold Within at hw; omega, by unfold Within at hw; omega⟩)
    hlC2 hdfC2' hripC2' hrspC2' hretSlotC2 hCan193 hrdiC2 hrsiC2 hrdxC2
    (by
      dsimp only [E1Hash2.entry]
      refine ⟨by omega, by unfold Fits; omega, by omega, by unfold Fits; omega, hEnt.2.2.1, hOutFit, ?_, ?_⟩
      · apply apart_of_disjoint _ _ (by unfold Fits; omega) hOutFit
        intro p ⟨h1, h2⟩ hout
        exact hOutNotStack p hout ⟨by omega, by omega⟩
      · apply apart_of_disjoint _ _ (by unfold Fits; omega) hOutFit
        intro p ⟨h1, h2⟩ hout
        exact hOutNotStack p hout ⟨by omega, by omega⟩)
    (hnssFrm 32 (by omega)) (hnssFrm 96 (by omega))
    (fun p hw hns => hOutNotStack p hw ⟨by unfold Within at hns; omega, by unfold Within at hns; omega⟩)
    hOutNotCode

  have hpres_buf : ∀ p, Within (rspFrame.toNat + 32) 32 p → sC2.mem.read p = s0.mem.read p := by
    intro p ⟨h1, h2⟩
    have hnot : ∀ lo len, lo + len ≤ rspFrame.toNat + 32 ∨ rspFrame.toNat + 64 ≤ lo → ¬Within lo len p := by
      intro lo len h ⟨a1, a2⟩; omega
    rw [hmemC2, hmem8', hrsp8, hsub8,
        writeSize_q_unchanged _ (rspFrame.toNat - 8) _ (by unfold Fits; omega) p (hnot _ _ (by omega))]
    change mc3.read p = s0.mem.read p
    dsimp only [mc3]; rw [hmc2, hmc1]
    rw [writeSize_q_unchanged _ (rspFrame.toNat + 96) _ (hfitOff 96 (by omega)) p (hnot _ _ (by omega)),
        writeSize_q_unchanged _ (rspFrame.toNat + 120) _ (hfitOff 120 (by omega)) p (hnot _ _ (by omega)),
        writeSize_q_unchanged _ (rspFrame.toNat + 112) _ (hfitOff 112 (by omega)) p (hnot _ _ (by omega)),
        writeSize_q_unchanged _ (rspFrame.toNat + 104) _ (hfitOff 104 (by omega)) p (hnot _ _ (by omega)),
        writeSize_q_unchanged _ (rspFrame.toNat + 96) _ (hfitOff 96 (by omega)) p (hnot _ _ (by omega)),
        hmem2, hmem1]
  have hleft_bytes : bytesAt sC2.mem.read (rspFrame.toNat + 32) 32 = (loopRun m a.tree 32).1 := by
    have hnd : HoldsBytes sC2.mem.read (rspFrame.toNat + 32) (loopRun m a.tree 32).1 := by
      intro i; have hi : i.val < 32 := by simpa [(loopRun_sizes m a.tree 32).1] using i.isLt
      have hw : Within (rspFrame.toNat + 32) 32 (addr (rspFrame.toNat + 32) + BitVec.ofNat 64 i.val) := by
        rw [addr_add_nat _ i.val (by omega)]
        have hlt' : rspFrame.toNat + 32 + i.val < 2 ^ 64 := by omega
        exact ⟨by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega,
               by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; omega⟩
      simp only [byteAt]; rw [← addr_add_nat (rspFrame.toNat + 32) i.val (by omega), hpres_buf _ hw]
      have hn := hnode0 i; rw [byteAt, ← addr_add_nat (rspFrame.toNat + 32) i.val (by omega)] at hn; exact hn
    have hsz := (loopRun_sizes m a.tree 32).1
    simpa [hsz] using holdsBytes_eq_bytesAt sC2.mem.read (rspFrame.toNat + 32) _ (by rw [hsz]; unfold Fits; omega) hnd
  have hright_bytes : bytesAt sC2.mem.read (rspFrame.toNat + 96) 32 = u64WordBytes (countAt m a.tree) := by
    have hu : HoldsBytes mc3.read (rspFrame.toNat + 96) (u64WordBytes (BitVec.ofNat 64 (countAt m a.tree)).toNat) :=
      holdsBytes_u64Word s2.mem (rspFrame.toNat + 96) (BitVec.ofNat 64 (countAt m a.tree)) (by unfold Fits; omega)
        mc1 mc2 mc3 hmc1 hmc2 rfl
    have hlt_c : countAt m a.tree < 2 ^ 64 := u64At_lt m a.tree
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_c] at hu
    have huC2 : HoldsBytes sC2.mem.read (rspFrame.toNat + 96) (u64WordBytes (countAt m a.tree)) := by
      intro i; have hi : i.val < 32 := by simpa [u64WordBytes_size] using i.isLt
      simp only [byteAt]
      rw [← addr_add_nat (rspFrame.toNat + 96) i.val (by omega), hmemC2, hmem8', hrsp8, hsub8,
          writeSize_q_unchanged _ (rspFrame.toNat - 8) _ (by unfold Fits; omega) _ (by
            have hlt' : rspFrame.toNat + 96 + i.val < 2 ^ 64 := by omega
            intro ⟨_, h2⟩; rw [addr_add_nat _ i.val hlt'] at h2
            rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h2; omega)]
      have hui := hu i; rw [byteAt, ← addr_add_nat (rspFrame.toNat + 96) i.val (by omega)] at hui; exact hui
    exact holdsBytes_eq_bytesAt sC2.mem.read (rspFrame.toNat + 96) _ (by rw [u64WordBytes_size]; unfold Fits; omega) huC2

  have hpost2_pres : ∀ p, ¬Within a.out 32 p → ¬Within rspFrame.toNat 128 p →
      ¬Within (rspFrame.toNat - 624) 624 p → sPost2.mem.read p = memRef.read p := by
    intro p hno hn128 hnsha
    have hnmc : mc3.read p = s0.mem.read p := by
      have hnot : ∀ off, off ≤ 120 → ¬Within (rspFrame.toNat + off) 8 p := fun off hoff ⟨h1, h2⟩ =>
        hn128 ⟨by omega, by omega⟩
      dsimp only [mc3]; rw [hmc2, hmc1]
      rw [writeSize_q_unchanged _ (rspFrame.toNat + 96) _ (hfitOff 96 (by omega)) p (hnot 96 (by omega)),
          writeSize_q_unchanged _ (rspFrame.toNat + 120) _ (hfitOff 120 (by omega)) p (hnot 120 (by omega)),
          writeSize_q_unchanged _ (rspFrame.toNat + 112) _ (hfitOff 112 (by omega)) p (hnot 112 (by omega)),
          writeSize_q_unchanged _ (rspFrame.toNat + 104) _ (hfitOff 104 (by omega)) p (hnot 104 (by omega)),
          writeSize_q_unchanged _ (rspFrame.toNat + 96) _ (hfitOff 96 (by omega)) p (hnot 96 (by omega)),
          hmem2, hmem1]
    rw [res2.frame p hno hnsha, hmemC2, hmem8', hrsp8, hsub8,
        writeSize_q_unchanged _ (rspFrame.toNat - 8) _ (by unfold Fits; omega) p (fun ⟨h1, h2⟩ => hnsha ⟨by omega, by omega⟩),
        hnmc, hpres0 p hn128 hnsha]
  have ⟨hloadC_P2, _, _⟩ := hloads_of_pres sPost2.mem hpost2_pres
  have hrspP2 : sPost2.regs.get .rsp = rspFrame := res2.rsp
  have hsaved_P2 : ∀ off, 136 ≤ off → off ≤ 176 →
      sPost2.mem.readSize .q (rspFrame + BitVec.ofNat 64 off) = memRef.readSize .q (rspFrame + BitVec.ofNat 64 off) := by
    intro off hlo hhi
    rw [haddrOff off (by omega)]; unfold Mem.readSize Size.bytes; apply Mem.readN_congr _ _ _ 8; intro k hk
    rw [addr_add_nat (rspFrame.toNat + off) k (by omega)]
    have hstk : Within (rspFrame.toNat - 624) 816 (addr (rspFrame.toNat + off + k)) := by
      have hlt' : rspFrame.toNat + off + k < 2 ^ 64 := by omega
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; exact ⟨by omega, by omega⟩
    have hno : ¬Within a.out 32 (addr (rspFrame.toNat + off + k)) := fun hw => hOutNotStack _ hw hstk
    have hn128 : ¬Within rspFrame.toNat 128 (addr (rspFrame.toNat + off + k)) := by
      have hlt' : rspFrame.toNat + off + k < 2 ^ 64 := by omega
      intro ⟨h1, h2⟩; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1 h2; omega
    have hnsha : ¬Within (rspFrame.toNat - 624) 624 (addr (rspFrame.toNat + off + k)) := by
      have hlt' : rspFrame.toNat + off + k < 2 ^ 64 := by omega
      intro ⟨h1, h2⟩; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1 h2; omega
    exact hpost2_pres _ hno hn128 hnsha
  have hret_P2 : sPost2.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hRsp0Eq, haddrOff 184 (by omega)]; unfold Mem.readSize Size.bytes; apply Mem.readN_congr _ _ _ 8; intro k hk
    rw [addr_add_nat (rspFrame.toNat + 184) k (by omega)]
    have hstk : Within (rspFrame.toNat - 624) 816 (addr (rspFrame.toNat + 184 + k)) := by
      have hlt' : rspFrame.toNat + 184 + k < 2 ^ 64 := by omega
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']; exact ⟨by omega, by omega⟩
    have hno : ¬Within a.out 32 (addr (rspFrame.toNat + 184 + k)) := fun hw => hOutNotStack _ hw hstk
    have hn128 : ¬Within rspFrame.toNat 128 (addr (rspFrame.toNat + 184 + k)) := by
      have hlt' : rspFrame.toNat + 184 + k < 2 ^ 64 := by omega
      intro ⟨h1, h2⟩; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1 h2; omega
    have hnsha : ¬Within (rspFrame.toNat - 624) 624 (addr (rspFrame.toNat + 184 + k)) := by
      have hlt' : rspFrame.toNat + 184 + k < 2 ^ 64 := by omega
      intro ⟨h1, h2⟩; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1 h2; omega
    have hn184 : ¬Within rspFrame.toNat 184 (addr (rspFrame.toNat + 184 + k)) := by
      have hlt' : rspFrame.toNat + 184 + k < 2 ^ 64 := by omega
      intro ⟨h1, h2⟩; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at h1 h2; omega
    rw [hpost2_pres _ hno hn128 hnsha, hRefOut _ hn184]

  -- 247: xor %eax, %eax
  have hf193 : e.fetch sPost2 = some i247 := hfetch_c sPost2 247 i247 hloadC_P2 res2.rip rfl (by decide)
  obtain ⟨s10, hs10⟩ : ∃ s, s = X86.step i247 sPost2 := ⟨_, rfl⟩
  have ⟨hl10, hrip10, hrax10, hrg10, _, hdf10, hmem10⟩ := hs10 ▸ step_xor_eax_eax sPost2 res2.live
  have hrip10' : s10.rip = e.base + 249#64 := by rw [hrip10, res2.rip, BitVec.add_assoc]; rfl
  have hrsp10 : s10.regs.get .rsp = rspFrame := by rw [hrg10 .rsp (by decide), hrspP2]
  have hdf10' : s10.flags.df = false := by rw [hdf10, res2.df]
  have hloadC10 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s10.mem := by rw [hmem10]; exact hloadC_P2

  -- 249: add $136, %rsp
  have hf195 : e.fetch s10 = some i249 := hfetch_c s10 249 i249 hloadC10 hrip10' rfl (by decide)
  obtain ⟨s11, hs11⟩ : ∃ s, s = X86.step i249 s10 := ⟨_, rfl⟩
  have ⟨hl11, hrip11, hrsp11, hrg11, _, hdf11, hmem11⟩ := hs11 ▸ step_add_rsp 136#64 7 s10 hl10
  have hrip11' : s11.rip = e.base + 256#64 := by rw [hrip11, hrip10', BitVec.add_assoc]; rfl
  have hrsp11' : s11.regs.get .rsp = rspFrame + 136#64 := by rw [hrsp11, hrsp10]
  have hrax11 : s11.regs.get .rax = 0#64 := by rw [hrg11 .rax (by decide), hrax10]
  have hdf11' : s11.flags.df = false := by rw [hdf11, hdf10']
  have hmem11' : s11.mem = sPost2.mem := by rw [hmem11, hmem10]
  have hloadC11 : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base s11.mem := by rw [hmem11']; exact hloadC_P2

  -- 256: pop %r15
  have hf202 : e.fetch s11 = some i256 := hfetch_c s11 256 i256 hloadC11 hrip11' rfl (by decide)
  obtain ⟨s12, hs12⟩ : ∃ s, s = X86.step i256 s11 := ⟨_, rfl⟩
  have ⟨hl12, hrip12, hrsp12, hr15_12, hrg12, _, hfl12, hmem12⟩ := hs12 ▸ step_pop_q .r15 2 s11 hl11 (by decide)
  have hrip12' : s12.rip = e.base + 258#64 := by rw [hrip12, hrip11', BitVec.add_assoc]; rfl
  have hrsp12' : s12.regs.get .rsp = rspFrame + 144#64 := by rw [hrsp12, hrsp11', BitVec.add_assoc]; rfl
  have hr15_12' : s12.regs.get .r15 = e.cpu.regs.get .r15 := by
    rw [hr15_12, hrsp11', hmem11', hsaved_P2 136 (by omega) (by omega), hRefSaved.2.2.2.2.2]
  have hmem12' : s12.mem = sPost2.mem := by rw [hmem12, hmem11']

  -- 258: pop %r14
  have hf204 : e.fetch s12 = some i258 := hfetch_c s12 258 i258 (by rw [hmem12']; exact hloadC_P2) hrip12' rfl (by decide)
  obtain ⟨s13, hs13⟩ : ∃ s, s = X86.step i258 s12 := ⟨_, rfl⟩
  have ⟨hl13, hrip13, hrsp13, hr14_13, hrg13, _, hfl13, hmem13⟩ := hs13 ▸ step_pop_q .r14 2 s12 hl12 (by decide)
  have hrip13' : s13.rip = e.base + 260#64 := by rw [hrip13, hrip12', BitVec.add_assoc]; rfl
  have hrsp13' : s13.regs.get .rsp = rspFrame + 152#64 := by rw [hrsp13, hrsp12', BitVec.add_assoc]; rfl
  have hr14_13' : s13.regs.get .r14 = e.cpu.regs.get .r14 := by
    rw [hr14_13, hrsp12', hmem12', hsaved_P2 144 (by omega) (by omega), hRefSaved.2.2.2.2.1]
  have hmem13' : s13.mem = sPost2.mem := by rw [hmem13, hmem12']

  -- 260: pop %r13
  have hf206 : e.fetch s13 = some i260 := hfetch_c s13 260 i260 (by rw [hmem13']; exact hloadC_P2) hrip13' rfl (by decide)
  obtain ⟨s14, hs14⟩ : ∃ s, s = X86.step i260 s13 := ⟨_, rfl⟩
  have ⟨hl14, hrip14, hrsp14, hr13_14, hrg14, _, hfl14, hmem14⟩ := hs14 ▸ step_pop_q .r13 2 s13 hl13 (by decide)
  have hrip14' : s14.rip = e.base + 262#64 := by rw [hrip14, hrip13', BitVec.add_assoc]; rfl
  have hrsp14' : s14.regs.get .rsp = rspFrame + 160#64 := by rw [hrsp14, hrsp13', BitVec.add_assoc]; rfl
  have hr13_14' : s14.regs.get .r13 = e.cpu.regs.get .r13 := by
    rw [hr13_14, hrsp13', hmem13', hsaved_P2 152 (by omega) (by omega), hRefSaved.2.2.2.1]
  have hmem14' : s14.mem = sPost2.mem := by rw [hmem14, hmem13']

  -- 262: pop %r12
  have hf208 : e.fetch s14 = some i262 := hfetch_c s14 262 i262 (by rw [hmem14']; exact hloadC_P2) hrip14' rfl (by decide)
  obtain ⟨s15, hs15⟩ : ∃ s, s = X86.step i262 s14 := ⟨_, rfl⟩
  have ⟨hl15, hrip15, hrsp15, hr12_15, hrg15, _, hfl15, hmem15⟩ := hs15 ▸ step_pop_q .r12 2 s14 hl14 (by decide)
  have hrip15' : s15.rip = e.base + 264#64 := by rw [hrip15, hrip14', BitVec.add_assoc]; rfl
  have hrsp15' : s15.regs.get .rsp = rspFrame + 168#64 := by rw [hrsp15, hrsp14', BitVec.add_assoc]; rfl
  have hr12_15' : s15.regs.get .r12 = e.cpu.regs.get .r12 := by
    rw [hr12_15, hrsp14', hmem14', hsaved_P2 160 (by omega) (by omega), hRefSaved.2.2.1]
  have hmem15' : s15.mem = sPost2.mem := by rw [hmem15, hmem14']

  -- 264: pop %rbp
  have hf210 : e.fetch s15 = some i264 := hfetch_c s15 264 i264 (by rw [hmem15']; exact hloadC_P2) hrip15' rfl (by decide)
  obtain ⟨s16, hs16⟩ : ∃ s, s = X86.step i264 s15 := ⟨_, rfl⟩
  have ⟨hl16, hrip16, hrsp16, hrbp_16, hrg16, _, hfl16, hmem16⟩ := hs16 ▸ step_pop_q .rbp 1 s15 hl15 (by decide)
  have hrip16' : s16.rip = e.base + 265#64 := by rw [hrip16, hrip15', BitVec.add_assoc]; rfl
  have hrsp16' : s16.regs.get .rsp = rspFrame + 176#64 := by rw [hrsp16, hrsp15', BitVec.add_assoc]; rfl
  have hrbp_16' : s16.regs.get .rbp = e.cpu.regs.get .rbp := by
    rw [hrbp_16, hrsp15', hmem15', hsaved_P2 168 (by omega) (by omega), hRefSaved.2.1]
  have hmem16' : s16.mem = sPost2.mem := by rw [hmem16, hmem15']

  -- 265: pop %rbx
  have hf211 : e.fetch s16 = some i265 := hfetch_c s16 265 i265 (by rw [hmem16']; exact hloadC_P2) hrip16' rfl (by decide)
  obtain ⟨s17, hs17⟩ : ∃ s, s = X86.step i265 s16 := ⟨_, rfl⟩
  have ⟨hl17, hrip17, hrsp17, hrbx_17, hrg17, _, hfl17, hmem17⟩ := hs17 ▸ step_pop_q .rbx 1 s16 hl16 (by decide)
  have hrip17' : s17.rip = e.base + 266#64 := by rw [hrip17, hrip16', BitVec.add_assoc]; rfl
  have hrsp17' : s17.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hrsp17, hrsp16', BitVec.add_assoc, hRsp0Eq]; bv_omega
  have hrbx_17' : s17.regs.get .rbx = e.cpu.regs.get .rbx := by
    rw [hrbx_17, hrsp16', hmem16', hsaved_P2 176 (by omega) (by omega), hRefSaved.1]
  have hmem17' : s17.mem = sPost2.mem := by rw [hmem17, hmem16']

  -- 266: ret
  have hf212 : e.fetch s17 = some i266 := hfetch_c s17 266 i266 (by rw [hmem17']; exact hloadC_P2) hrip17' rfl (by decide)
  obtain ⟨f, hf_eq⟩ : ∃ s, s = X86.step i266 s17 := ⟨_, rfl⟩
  have ⟨hlf, hripf, hrspf, hrgf, _, hflf, hmemf⟩ :=
    hf_eq ▸ step_ret s17 hl17 (by rw [hrsp17', hmem17', hret_P2]; exact hRetCan)

  -- Assemble trEpi
  let trPre : List (Val × Instr) :=
    [(s0.rip, i204), (s1.rip, i208), (s2.rip, i212), (s3.rip, i218),
     (s4.rip, i224), (s5.rip, i229), (s6.rip, i234), (s7.rip, i239), (s8.rip, i242 disp2)]
  let trPost : List (Val × Instr) :=
    [(sPost2.rip, i247), (s10.rip, i249), (s11.rip, i256), (s12.rip, i258),
     (s13.rip, i260), (s14.rip, i262), (s15.rip, i264), (s16.rip, i265), (s17.rip, i266)]
  let trEpi : List (Val × Instr) := trPre ++ trC2 ++ trPost
  have hrunPost : Run e.fetch sPost2 trPost f :=
    .step res2.live hf193 (hs10 ▸ .step hl10 hf195 (hs11 ▸ .step hl11 hf202 (hs12 ▸
      .step hl12 hf204 (hs13 ▸ .step hl13 hf206 (hs14 ▸ .step hl14 hf208 (hs15 ▸
      .step hl15 hf210 (hs16 ▸ .step hl16 hf211 (hs17 ▸ .step hl17 hf212 (hf_eq ▸ .nil f)))))))))
  have hrunEpi : Run e.fetch s0 trEpi f :=
    .step hl0 hf150 (hs1 ▸ .step hl1 hf154 (hs2 ▸ .step hl2 hf158 (hs3 ▸
      .step hl3 hf164 (hs4 ▸ .step hl4 hf170 (hs5 ▸ .step hl5 hf175 (hs6 ▸
      .step hl6 hf180 (hs7 ▸ .step hl7 hf185 (hs8 ▸ .step hl8 hf188 (hsC2 ▸
      Run.append res2.run hrunPost)))))))))

  have hclEpi : closes 0 trEpi = true := by
    have hpre_flat : ∀ p ∈ [(s0.rip, i204), (s1.rip, i208), (s2.rip, i212), (s3.rip, i218),
        (s4.rip, i224), (s5.rip, i229), (s6.rip, i234), (s7.rip, i239)], isReturn p.2 = false ∧ isCall p.2 = false := by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl, rfl⟩
    have hpost_flat : ∀ p ∈ [(sPost2.rip, i247), (s10.rip, i249), (s11.rip, i256), (s12.rip, i258),
        (s13.rip, i260), (s14.rip, i262), (s15.rip, i264), (s16.rip, i265)], isReturn p.2 = false ∧ isCall p.2 = false := by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl, rfl⟩
    dsimp only [trEpi, trPre]
    rw [show [(s0.rip, i204), (s1.rip, i208), (s2.rip, i212), (s3.rip, i218),
        (s4.rip, i224), (s5.rip, i229), (s6.rip, i234), (s7.rip, i239), (s8.rip, i242 disp2)] ++ trC2 ++ trPost =
        [(s0.rip, i204), (s1.rip, i208), (s2.rip, i212), (s3.rip, i218),
        (s4.rip, i224), (s5.rip, i229), (s6.rip, i234), (s7.rip, i239)] ++ ((s8.rip, i242 disp2) :: (trC2 ++ trPost)) by simp]
    rw [closes_append_flat _ _ hpre_flat 0]
    simp only [closes, isReturn, isCall, i242, Bool.false_eq_true, ↓reduceIte]
    rw [res2.closesAppend 0 trPost]
    dsimp only [trPost]
    rw [show [(sPost2.rip, i247), (s10.rip, i249), (s11.rip, i256), (s12.rip, i258),
        (s13.rip, i260), (s14.rip, i262), (s15.rip, i264), (s16.rip, i265), (s17.rip, i266)] =
        [(sPost2.rip, i247), (s10.rip, i249), (s11.rip, i256), (s12.rip, i258),
        (s13.rip, i260), (s14.rip, i262), (s15.rip, i264), (s16.rip, i265)] ++ [(s17.rip, i266)] by simp]
    rw [closes_append_flat _ _ hpost_flat 0]
    simp [closes, isReturn]

  let obsEpi := observe s0 (trEpi.map Prod.snd)
  have hsPre_end : List.foldl (fun u i => step i u) s0 (trPre.map Prod.snd) = sC2 := by
    simp [trPre, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hsC2]
  have hsC2_end : List.foldl (fun u i => step i u) sC2 (trC2.map Prod.snd) = sPost2 :=
    run_foldl_eq res2.run
  have hobs_pre : observe s0 (trPre.map Prod.snd) =
      [(s0, i204), (s1, i208), (s2, i212), (s3, i218),
       (s4, i224), (s5, i229), (s6, i234), (s7, i239), (s8, i242 disp2)] := by
    simp [trPre, observe, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  have hobs_post : observe sPost2 (trPost.map Prod.snd) =
      [(sPost2, i247), (s10, i249), (s11, i256), (s12, i258),
       (s13, i260), (s14, i262), (s15, i264), (s16, i265), (s17, i266)] := by
    simp [trPost, observe, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17]
  have hobsEpi : obsEpi =
      observe s0 (trPre.map Prod.snd) ++ observe sC2 (trC2.map Prod.snd) ++ observe sPost2 (trPost.map Prod.snd) := by
    dsimp [obsEpi, trEpi]; simp only [List.map_append, observe_append, hsPre_end, hsC2_end, List.append_assoc]

  have hstk_off8 : ∀ off, rspFrame.toNat - 624 ≤ off → off + 8 ≤ rspFrame.toNat + 192 →
      ∀ j < 8, stack e (addr off + BitVec.ofNat 64 j) := by
    intro off h1 h2 j hj; rw [addr_add_nat off j (by omega)]
    apply hStackIsStack; unfold Within
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hstk_off16 : ∀ off, rspFrame.toNat - 624 ≤ off → off + 16 ≤ rspFrame.toNat + 192 →
      ∀ j < 16, stack e (addr off + BitVec.ofNat 64 j) := by
    intro off h1 h2 j hj; rw [addr_add_nat off j (by omega)]
    apply hStackIsStack; unfold Within
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

  have hreads_pre : fnDataBytes e false (observe s0 (trPre.map Prod.snd)) =
      ((List.range 8).map (fun j => addr (a.tree + j))).filter (pubFilter e) := by
    rw [hobs_pre]
    have hstep1 : fnAccessOf i204 s0 = [⟨false, addr a.tree, 8⟩] := by
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, hr12_0]
    have hnil : ∀ u ins, fnAccessOf ins u = [] → ∀ tl, fnDataBytes e false ((u, ins) :: tl) = fnDataBytes e false tl := by
      intro u ins ha tl; rw [fnDataBytes_cons, ha]; rfl
    have ha1 : fnAccessOf i208 s1 = [] := by simp [fnAccessOf, fnDataAccesses]
    have ha2 : fnAccessOf i212 s2 = [⟨true, addr (rspFrame.toNat + 96), 16⟩] := by
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrsp2, haddrOff 96 (by omega)]
    have ha3 : fnAccessOf i218 s3 = [⟨true, addr (rspFrame.toNat + 112), 16⟩] := by
      have hr3 : s3.regs.get .rsp = rspFrame := by rw [hs3_eq]; exact hrsp2
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hr3, haddrOff 112 (by omega)]
    have ha4 : fnAccessOf i224 s4 = [⟨true, addr (rspFrame.toNat + 96), 8⟩] := by
      have hr4 : s4.regs.get .rsp = rspFrame := by rw [hs4_eq, hs3_eq]; exact hrsp2
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, hr4, haddrOff 96 (by omega)]
    have ha5 : fnAccessOf i229 s5 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses]
    have ha6 : fnAccessOf i234 s6 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses]
    have ha7 : fnAccessOf i239 s7 = [] := by simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess]
    have ha8 : fnAccessOf (i242 disp2) s8 = [⟨true, addr (rspFrame.toNat - 8), 8⟩] := by
      have hsub : s8.regs.get .rsp - 8#64 = addr (rspFrame.toNat - 8) := by
        rw [hrsp8]; apply BitVec.eq_of_toNat_eq
        rw [addr_sub_eq rspFrame 8 (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [i242, fnAccessOf, fnDataAccesses, dataAccesses, hsub]
    have hw_only : ∀ u ins da tl, fnAccessOf ins u = [da] → da.write = true →
        fnDataBytes e false ((u, ins) :: tl) = fnDataBytes e false tl := by
      intro u ins da tl ha hw; rw [fnDataBytes_cons, ha]; simp [hw]
    rw [fnDataBytes_cons, hstep1, hnil _ _ ha1, hw_only _ _ _ _ ha2 rfl, hw_only _ _ _ _ ha3 rfl,
        hw_only _ _ _ _ ha4 rfl, hnil _ _ ha5, hnil _ _ ha6, hnil _ _ ha7, hw_only _ _ _ _ ha8 rfl]
    have hnil_end : fnDataBytes e false [] = [] := rfl
    rw [hnil_end, List.append_nil]
    simp only [List.filter, List.flatMap_cons, List.flatMap_nil, List.append_nil, beq_self_eq_true, DataAccess.addresses]
    congr 1; apply List.map_congr_left; intro j hj
    exact addr_add_nat a.tree j (by unfold Fits at hTreeFit; have := List.mem_range.mp hj; omega)

  have hreads_C2 : fnDataBytes e false (observe sC2 (trC2.map Prod.snd)) = [] := by
    rw [res2.reads, List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)) <;>
    · intro hnc
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hnc
      exact hnc.1 (hStackIsStack _ (by
        unfold Within; simp only [addr, BitVec.toNat_ofNat]; omega))

  have hreads_post : fnDataBytes e false (observe sPost2 (trPost.map Prod.snd)) = [] := by
    rw [hobs_post]; apply fnDataBytes_nil_of_stack; intro x hx da hda hwb p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
    · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; rw [hrsp11', haddrOff 136 (by omega)]; exact hstk_off8 _ (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; rw [hrsp12', haddrOff 144 (by omega)]; exact hstk_off8 _ (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; rw [hrsp13', haddrOff 152 (by omega)]; exact hstk_off8 _ (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; rw [hrsp14', haddrOff 160 (by omega)]; exact hstk_off8 _ (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; rw [hrsp15', haddrOff 168 (by omega)]; exact hstk_off8 _ (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; rw [hrsp16', haddrOff 176 (by omega)]; exact hstk_off8 _ (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; rw [hrsp17', hRsp0Eq, haddrOff 184 (by omega)]; exact hstk_off8 _ (by omega) (by omega) j hj

  have hwrites_pre : fnDataBytes e true (observe s0 (trPre.map Prod.snd)) = [] := by
    rw [hobs_pre]; apply fnDataBytes_nil_of_stack; intro x hx da hda hwb p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda; subst hda; cases hwb
    · simp [fnAccessOf, fnDataAccesses] at hda
    · simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hrsp2, haddrOff 96 (by omega)] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; exact hstk_off16 (rspFrame.toNat + 96) (by omega) (by omega) j hj
    · have hr3 : s3.regs.get .rsp = rspFrame := by rw [hs3_eq]; exact hrsp2
      simp [fnAccessOf, fnDataAccesses, Ea.addr, Ea.offset, hr3, haddrOff 112 (by omega)] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; exact hstk_off16 (rspFrame.toNat + 112) (by omega) (by omega) j hj
    · have hr4 : s4.regs.get .rsp = rspFrame := by rw [hs4_eq, hs3_eq]; exact hrsp2
      simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, hr4, haddrOff 96 (by omega)] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; exact hstk_off8 (rspFrame.toNat + 96) (by omega) (by omega) j hj
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda
    · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
    · have hsub : s8.regs.get .rsp - 8#64 = addr (rspFrame.toNat - 8) := by
        rw [hrsp8]; apply BitVec.eq_of_toNat_eq
        rw [addr_sub_eq rspFrame 8 (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [i242, fnAccessOf, fnDataAccesses, dataAccesses, hsub] at hda; subst hda
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
      rcases hp' with ⟨j, hj, rfl⟩; exact hstk_off8 _ (by omega) (by omega) j hj

  have hwrites_post : fnDataBytes e true (observe sPost2 (trPost.map Prod.snd)) = [] := by
    rw [hobs_post]; apply fnDataBytes_nil_of_stack; intro x hx da hda hwb p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
    · simp [fnAccessOf, fnDataAccesses, dataAccesses, operandAccess] at hda
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda; cases hwb
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda; cases hwb
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda; cases hwb
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda; cases hwb
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda; cases hwb
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda; cases hwb
    · simp [fnAccessOf, fnDataAccesses, dataAccesses] at hda; subst hda; cases hwb

  have hcalls_pre : calls e (observe s0 (trPre.map Prod.snd)) = ["lantern_e1_hash2"] := by
    rw [hobs_pre]
    have hnone := calls_cons_no_call e
    rw [hnone s0 i204 rfl, hnone s1 i208 rfl, hnone s2 i212 rfl, hnone s3 i218 rfl,
        hnone s4 i224 rfl, hnone s5 i229 rfl, hnone s6 i234 rfl, hnone s7 i239 rfl]
    have hcn : callName e s8 (i242 disp2) = some "lantern_e1_hash2" := by
      simp [callName, i242, htarget2, hCalleeE1]
    simp [calls, hcn]

  have hcalls_post : calls e (observe sPost2 (trPost.map Prod.snd)) = [] := by
    rw [hobs_post]; apply calls_eq_nil_of_no_call; intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

  have hsp_pre : ∀ x ∈ observe s0 (trPre.map Prod.snd),
      rspFrame.toNat - 624 ≤ (x.1.regs.get .rsp).toNat ∧ (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat + 184 := by
    intro x hx; rw [hobs_pre] at hx
    have hr3 : s3.regs.get .rsp = rspFrame := by rw [hs3_eq]; exact hrsp2
    have hr4 : s4.regs.get .rsp = rspFrame := by rw [hs4_eq]; exact hr3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [hrsp0]; omega
    · rw [hrsp1]; omega
    · rw [hrsp2]; omega
    · rw [hr3]; omega
    · rw [hr4]; omega
    · rw [hrsp5]; omega
    · rw [hrsp6]; omega
    · rw [hrsp7]; omega
    · rw [hrsp8]; omega

  have hsp_C2 : ∀ x ∈ observe sC2 (trC2.map Prod.snd),
      rspFrame.toNat - 624 ≤ (x.1.regs.get .rsp).toNat ∧ (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat + 184 := by
    intro x hx
    have ⟨hlo, hhi⟩ := res2.stackBound x hx
    have hle_diff : (BitVec.ofNat 64 rspFrame.toNat - x.1.regs.get .rsp).toNat ≤ 624 := by
      simpa [hrspFrame_eq] using hlo
    have hlo' : rspFrame.toNat - 624 ≤ (x.1.regs.get .rsp).toNat := by
      have hxlt := (x.1.regs.get .rsp).isLt
      by_cases hge : (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat
      · have hrlt : rspFrame.toNat < 2 ^ 64 := by omega
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrlt] at hle_diff
        have : 2 ^ 64 - (x.1.regs.get .rsp).toNat + rspFrame.toNat =
            2 ^ 64 + (rspFrame.toNat - (x.1.regs.get .rsp).toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hle_diff; omega
      · omega
    exact ⟨hlo', by omega⟩

  have hsp_post : ∀ x ∈ observe sPost2 (trPost.map Prod.snd),
      rspFrame.toNat - 624 ≤ (x.1.regs.get .rsp).toNat ∧ (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat + 184 := by
    intro x hx; rw [hobs_post] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [hrspP2]; omega
    · rw [hrsp10]; omega
    · rw [hrsp11', haddrOff 136 (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hrsp12', haddrOff 144 (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hrsp13', haddrOff 152 (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hrsp14', haddrOff 160 (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hrsp15', haddrOff 168 (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hrsp16', haddrOff 176 (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hrsp17', hRsp0Eq, haddrOff 184 (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

  have hsaved_f : ∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne_rsp : g ≠ .rsp := by simp [sysvCalleeSaved] at hg; rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hrgf g hne_rsp]
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hrbx_17'
    · rw [hrg17 .rbp (by decide) (by decide)]; exact hrbp_16'
    · rw [hrg17 .r12 (by decide) (by decide), hrg16 .r12 (by decide) (by decide)]; exact hr12_15'
    · rw [hrg17 .r13 (by decide) (by decide), hrg16 .r13 (by decide) (by decide), hrg15 .r13 (by decide) (by decide)]; exact hr13_14'
    · rw [hrg17 .r14 (by decide) (by decide), hrg16 .r14 (by decide) (by decide), hrg15 .r14 (by decide) (by decide), hrg14 .r14 (by decide) (by decide)]; exact hr14_13'
    · rw [hrg17 .r15 (by decide) (by decide), hrg16 .r15 (by decide) (by decide), hrg15 .r15 (by decide) (by decide), hrg14 .r15 (by decide) (by decide), hrg13 .r15 (by decide) (by decide)]; exact hr15_12'

  refine ⟨f, trEpi, hrunEpi, hclEpi, hlf, ?_, ?_, ?_, ?_, hsaved_f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hripf, hrsp17', hmem17', hret_P2]
  · rw [hrspf, hrsp17']
  · rw [hrgf .rax (by decide), hrg17 .rax (by decide) (by decide), hrg16 .rax (by decide) (by decide),
        hrg15 .rax (by decide) (by decide), hrg14 .rax (by decide) (by decide), hrg13 .rax (by decide) (by decide),
        hrg12 .rax (by decide) (by decide), hrax11]
  · exact (congrArg Flags.df hflf).trans ((congrArg Flags.df hfl17).trans ((congrArg Flags.df hfl16).trans
      ((congrArg Flags.df hfl15).trans ((congrArg Flags.df hfl14).trans ((congrArg Flags.df hfl13).trans
      ((congrArg Flags.df hfl12).trans hdf11'))))))
  · rw [hmemf, hmem17', depositTreeRoot_eq_loop m a hEnt, ← hleft_bytes, ← hright_bytes]; exact res2.digest
  · intro p hno hnstk
    have hn128 : ¬Within rspFrame.toNat 128 p := fun ⟨h1, h2⟩ => hnstk ⟨by omega, by omega⟩
    have hn184 : ¬Within rspFrame.toNat 184 p := fun ⟨h1, h2⟩ => hnstk ⟨by omega, by omega⟩
    have hnsha : ¬Within (rspFrame.toNat - 624) 624 p := fun ⟨h1, h2⟩ => hnstk ⟨by omega, by omega⟩
    rw [hmemf, hmem17', hpost2_pres p hno hn128 hnsha, hRefOut p hn184]
  · dsimp only [obsEpi] at hobsEpi
    rw [hobsEpi, fnDataBytes_append, fnDataBytes_append, hreads_pre, hreads_C2, hreads_post, List.append_nil, List.append_nil]
  · dsimp only [obsEpi] at hobsEpi
    rw [hobsEpi, fnDataBytes_append, fnDataBytes_append, hwrites_pre, hwrites_post, List.nil_append, List.append_nil]
    rw [res2.writes, hleft_bytes, hright_bytes]; rfl
  · intro p hp
    dsimp only [obsEpi] at hobsEpi
    rw [hobsEpi, fnDataBytes_append, fnDataBytes_append, hwrites_pre, hwrites_post, List.nil_append, List.append_nil] at hp
    exact res2.writes_in p hp
  · dsimp only [obsEpi] at hobsEpi
    rw [hobsEpi, calls_append, calls_append, hcalls_pre, res2.calls, hcalls_post]; rfl
  · intro x hx
    dsimp only [obsEpi] at hobsEpi
    rw [hobsEpi] at hx
    rcases List.mem_append.mp hx with hx12 | hx3
    · rcases List.mem_append.mp hx12 with hx1 | hx2
      · exact hsp_pre x hx1
      · exact hsp_C2 x hx2
    · exact hsp_post x hx3
  · dsimp only [trEpi, trPre, trPost]; simp only [List.length_append, List.length_cons, List.length_nil, res2.steps]; omega

/-! ## Top-Level `eval_fn`, `equal`, `publicTrace`, and `nonVacuity` -/

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, hts, _, hbound, _, hrsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.X86_64.Contract.stack, stackLow,
    Lantern.Proofs.X86_64.Contract.code, hbase, hts, hbound, hrsp]

private theorem loopReads_pub_eq (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.tree 1032) (heq : ∀ p, Within a.tree 1032 p → m₁ p = m₂ p)
    (hpub : pubFilter e₁ = pubFilter e₂) :
    ∀ rem h, h + rem ≤ 32 → loopReads e₁ m₁ a h rem = loopReads e₂ m₂ a h rem := by
  intro rem
  induction rem with
  | zero => intro _ _; rfl
  | succ rem ih =>
    intro h hsum
    unfold loopReads
    have hc : countAt m₁ a.tree = countAt m₂ a.tree := countAt_congr m₁ m₂ a heq hfit
    have hi : iterReads e₁ m₁ a h = iterReads e₂ m₂ a h := by
      unfold iterReads; rw [hc, hpub]
    rw [hi, ih (h + 1) (by omega)]

private theorem loopSteps_eq (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (hfit : Fits a.tree 1032) (heq : ∀ p, Within a.tree 1032 p → m₁ p = m₂ p) :
    ∀ rem h, loopSteps m₁ a h rem = loopSteps m₂ a h rem := by
  intro rem
  induction rem with
  | zero => intro _; rfl
  | succ rem ih =>
    intro h
    unfold loopSteps iterSteps
    rw [countAt_congr m₁ m₂ a heq hfit, ih (h + 1)]

private theorem mem_loopCalls :
    ∀ n c, c ∈ loopCalls n → c = "lantern_e1_hash2" ∨ c = "crypto_sha256"
  | 0, _, h => by simp [loopCalls] at h
  | n + 1, c, h => by
    simp only [loopCalls, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl | rfl | rfl) | htl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact mem_loopCalls n c htl

private theorem foldl_max_le (f : Cpu × Instr → Nat) (b : Nat) :
    ∀ (obs : List (Cpu × Instr)) (acc : Nat),
      acc ≤ b → (∀ x ∈ obs, f x ≤ b) → obs.foldl (fun a x => max a (f x)) acc ≤ b := by
  intro obs
  induction obs with
  | nil => intro acc hacc _; exact hacc
  | cons hd tl ih =>
    intro acc hacc hall
    exact ih (max acc (f hd)) (Nat.max_le.mpr ⟨hacc, hall hd (by simp)⟩) (fun x hx => hall x (by simp [hx]))

set_option maxHeartbeats 1200000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : entry m a) (hFix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hBound : e.bound = 816) :
    ∃ tr f,
      Run e.fetch e.cpu tr f ∧
      closes 0 tr = true ∧
      spec.Guarantees .x86_64 stepBound (Lantern.Proofs.X86_64.Contract.stack e) m a (fnProject e f tr) ∧
      Returned e f ∧
      fnDataBytes e false (observe e.cpu (tr.map Prod.snd)) =
        (((List.range 8).map (fun j => addr (a.tree + j))).filter (pubFilter e) ++
          loopReads e m a 0 32 ++
          ((List.range 8).map (fun j => addr (a.tree + j))).filter (pubFilter e)) ∧
      fnDataBytes e true (observe e.cpu (tr.map Prod.snd)) =
        ((writeAccesses (Crypto.X86_64.callEvents 0#64
          { (default : Cpu) with
            regs := ((Regs.set default .rdi (addr ((e.cpu.regs.get .rsp - 184#64).toNat - 104))).set .rsi (addr a.out)).set .rsp (addr ((e.cpu.regs.get .rsp - 184#64).toNat - 120)) }
          ⟨88, 24, (loopRun m a.tree 32).1 ++ u64WordBytes (countAt m a.tree)⟩)).flatMap
          (fun a => (toLanternDA a).addresses)).filter (pubFilter e) ∧
      calls e (observe e.cpu (tr.map Prod.snd)) = loopCalls 32 ++ ["lantern_e1_hash2", "crypto_sha256"] ∧
      (fnProject e f tr).effects = [] ∧
      tr.length = 17 + loopSteps m a 0 32 + (18 + (20 + Crypto.X86_64.callSteps 64)) := by
  rcases hFix with ⟨hEntryOff, hValid, hTextFit, e1Base, shaBase, hCalleeE1, hCalleeSha,
    hBaseE1, hE1Sha, hShaText, hShaCan, _, _, _, _, hFetchEq, hLoadedEq⟩
  let disp0 := e1Base - (e.base + 117#64)
  let disp1 := e1Base - (e.base + 159#64)
  let disp2 := e1Base - (e.base + 247#64)
  let e1Disp := shaBase - (e1Base + 95#64)
  have hLoaded : bytesLoaded (linkedBytes disp0 disp1 disp2) e.base e.cpu.mem ∧
      bytesLoaded (e1Bytes e1Disp) e1Base e.cpu.mem ∧
      Crypto.X86_64.ImageLoaded shaBase e.cpu.mem := by
    have h := hadm.loaded; rwa [hLoadedEq] at h
  have hStackFits : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 :=
    hadm.stackFits
  rw [hBound] at hStackFits
  let rspFrame := e.cpu.regs.get .rsp - 184#64
  have hRsp0Nat : 808 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  have hrspFrame_nat : rspFrame.toNat = (e.cpu.regs.get .rsp).toNat - 184 :=
    addr_sub_eq (e.cpu.regs.get .rsp) 184 (by omega)
  have hRspFits : (e.cpu.regs.get .rsp).toNat = rspFrame.toNat + 184 := by omega
  have hRsp0Eq : e.cpu.regs.get .rsp = rspFrame + 184#64 := by dsimp [rspFrame]; bv_omega
  have hStackBound : 624 ≤ rspFrame.toNat ∧ rspFrame.toNat + 192 ≤ 2 ^ 64 := by omega
  have hRspMod : rspFrame.toNat % 16 = 0 := by
    have ha := hadm.aligned
    rw [hRspFits] at ha
    omega
  have hTreeFit : Fits a.tree 1032 := hEnt.2.1
  have hOutFit : Fits a.out 32 := hEnt.2.2.2.1
  have hArg0 : e.cpu.regs.get .rdi = addr a.tree := by
    have h := hadm.argValues 0 (by simp [argsList, DepositTreeRoot.argsList]); simpa [argsList, DepositTreeRoot.argsList, sysvArgRegs] using h
  have hArg1 : e.cpu.regs.get .rsi = addr a.out := by
    have h := hadm.argValues 1 (by simp [argsList, DepositTreeRoot.argsList]); simpa [argsList, DepositTreeRoot.argsList, sysvArgRegs] using h
  have hStackIff : ∀ p, stack e p ↔ Within (rspFrame.toNat - 624) 816 p := by
    intro p; rw [stack_iff e hBound hStackFits p]; unfold Within; omega
  have hStackIsStack : ∀ p, Within (rspFrame.toNat - 624) 816 p → stack e p := fun p hw => (hStackIff p).2 hw
  have hStackNotCode : ∀ p, Within (rspFrame.toNat - 624) 816 p → ¬Contract.code e p := by
    intro p hw hc; exact (hadm.stackApart p (hStackIsStack p hw)).1 hc
  have hTreeNotStack : ∀ p, Within a.tree 1032 p → ¬Within (rspFrame.toNat - 624) 816 p := by
    intro p hw hstk
    have hm : a.tree ≤ p.toNat ∧ p.toNat < a.tree + 1032 := hw
    have hst := (hStackIff p).2 hstk
    have hna := (hadm.stackApart p hst).2.1
    change ¬spec.readable m a p at hna
    exact hna hm
  have hOutNotStack : ∀ p, Within a.out 32 p → ¬Within (rspFrame.toNat - 624) 816 p := by
    intro p hw hstk
    have hm : a.out ≤ p.toNat ∧ p.toNat < a.out + 32 := hw
    have hst := (hStackIff p).2 hstk
    have hna := (hadm.stackApart p hst).2.2
    change ¬spec.writable m a p at hna
    exact hna hm
  have hOutNotCode : ∀ p, Within a.out 32 p → ¬Contract.code e p := by
    intro p hw hc; exact hadm.dataApart p hw hc
  have hCan68 : canonical (e.base + 68#64) = true :=
    (hLoaded.1.2 ⟨68, by rw [linkedBytes_size]; omega⟩).1
  have hCan193 : canonical (e.base + 247#64) = true :=
    (hLoaded.1.2 ⟨247, by rw [linkedBytes_size]; omega⟩).1
  have hE1Can0 : canonical e1Base = true := by
    simpa using (hLoaded.2.1.2 ⟨0, by rw [e1Bytes_size]; omega⟩).1
  have hPc : e.cpu.rip = e.base := by rw [hadm.pc, hEntryOff]; simp

  obtain ⟨sLoop, trPro, hrunPro, hclPro, hinv0, hloadC_L, hloadE1_L, hloadS_L,
      hTree_L, hRbx_L, hRbp_L, hR12_L, hR13_L, hR14_L, hR15_L, hPres_L,
      hreadsPro, hwritesPro, hcallsPro, hspPro, hlenPro⟩ :=
    run_prologue e m a disp0 disp1 disp2 e1Base shaBase rspFrame
      hTextFit hBaseE1 hE1Sha hShaText hFetchEq
      hLoaded.1 hLoaded.2.1 hLoaded.2.2
      hadm.live hPc hadm.direction rfl hStackBound hRspFits hArg0 hArg1 hadm.memory
      hTreeFit hStackIsStack hStackNotCode hTreeNotStack

  obtain ⟨sEnd, trLoop, hrunLoop, hclLoop, hlEnd, hripEnd, hrspEnd, hr12End, hr13End, hdfEnd, hnodeEnd, hpresEnd,
      hreadsLoop, hwritesLoop, hcallsLoop, hspLoop, hlenLoop⟩ :=
    run_loop e m a disp0 disp1 disp2 e1Base shaBase rspFrame sLoop.mem
      hTextFit hBaseE1 hE1Sha hShaText hShaCan rfl rfl hCalleeE1 hCalleeSha hFetchEq
      hStackBound hRspMod hTreeFit hEnt.1 hloadC_L hloadE1_L hloadS_L hTree_L
      hStackIsStack hStackNotCode hTreeNotStack hCan68 hE1Can0
      32 (by omega) 0 rfl sLoop hinv0

  obtain ⟨f, trEpi, hrunEpi, hclEpi, hlf, hripf, hrspf, hraxf, hdff, hsavedf,
      hdigf, hpresf, hreadsEpi, hwritesEpi, hwritesInEpi, hcallsEpi, hspEpi, hlenEpi⟩ :=
    run_epilogue e m a disp0 disp1 disp2 e1Base shaBase rspFrame sLoop.mem sEnd
      hTextFit hBaseE1 hE1Sha hShaText hShaCan rfl hCalleeE1 hCalleeSha hFetchEq
      hStackBound hRspMod hRsp0Eq hTreeFit hOutFit
      hloadC_L hloadE1_L hloadS_L hTree_L
      ⟨hRbx_L, hRbp_L, hR12_L, hR13_L, hR14_L, hR15_L⟩ hPres_L
      hadm.returnCanonical hStackIsStack hStackNotCode hTreeNotStack hOutNotStack hOutNotCode
      hE1Can0 hCan193 hEnt
      hlEnd hripEnd hrspEnd hr12End hr13End hdfEnd hnodeEnd hpresEnd

  let trAll : List (Val × Instr) := trPro ++ (trLoop ++ trEpi)
  have hrunAll : Run e.fetch e.cpu trAll f :=
    Run.append hrunPro (Run.append hrunLoop hrunEpi)
  have hclAll : closes 0 trAll = true := by
    dsimp [trAll]
    rw [closes_append_flat trPro _ hclPro 0, hclLoop 0 trEpi, hclEpi]

  let obsAll := observe e.cpu (trAll.map Prod.snd)
  have hsPro_end : List.foldl (fun u i => step i u) e.cpu (trPro.map Prod.snd) = sLoop :=
    run_foldl_eq hrunPro
  have hsLoop_end : List.foldl (fun u i => step i u) sLoop (trLoop.map Prod.snd) = sEnd :=
    run_foldl_eq hrunLoop
  have hobsAll : obsAll =
      observe e.cpu (trPro.map Prod.snd) ++ observe sLoop (trLoop.map Prod.snd) ++ observe sEnd (trEpi.map Prod.snd) := by
    dsimp [obsAll, trAll]; rw [List.map_append, List.map_append, observe_append, hsPro_end, observe_append, hsLoop_end, ← List.append_assoc]

  have hAllReads : fnDataBytes e false obsAll =
      (((List.range 8).map (fun j => addr (a.tree + j))).filter (pubFilter e) ++
        loopReads e m a 0 32 ++
        ((List.range 8).map (fun j => addr (a.tree + j))).filter (pubFilter e)) := by
    rw [hobsAll, fnDataBytes_append, fnDataBytes_append, hreadsPro, hreadsLoop, hreadsEpi]
  have hAllWrites : fnDataBytes e true obsAll =
      ((writeAccesses (Crypto.X86_64.callEvents 0#64
        { (default : Cpu) with
          regs := ((Regs.set default .rdi (addr (rspFrame.toNat - 104))).set .rsi (addr a.out)).set .rsp (addr (rspFrame.toNat - 120)) }
        ⟨88, 24, (loopRun m a.tree 32).1 ++ u64WordBytes (countAt m a.tree)⟩)).flatMap
        (fun a => (toLanternDA a).addresses)).filter (pubFilter e) := by
    rw [hobsAll, fnDataBytes_append, fnDataBytes_append, hwritesPro, hwritesLoop, hwritesEpi]; rfl
  have hAllCalls : calls e obsAll = loopCalls 32 ++ ["lantern_e1_hash2", "crypto_sha256"] := by
    rw [hobsAll, calls_append, calls_append, hcallsPro, hcallsLoop, hcallsEpi]; rfl
  have hAllSteps : trAll.length = 17 + loopSteps m a 0 32 + (18 + (20 + Crypto.X86_64.callSteps 64)) := by
    dsimp [trAll]; rw [List.length_append, List.length_append, hlenPro, hlenLoop, hlenEpi, ← Nat.add_assoc]

  have hAllStack : stackUse e obsAll ≤ e.bound := by
    rw [hBound]; unfold stackUse
    apply foldl_max_le _ 816 obsAll 0 (by omega)
    intro x hx
    have hsp_rng : rspFrame.toNat - 624 ≤ (x.1.regs.get .rsp).toNat ∧ (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat + 184 := by
      rw [hobsAll] at hx
      rcases List.mem_append.mp hx with hx12 | hx3
      · rcases List.mem_append.mp hx12 with hx1 | hx2
        · exact hspPro x hx1
        · exact hspLoop x hx2
      · exact hspEpi x hx3
    have hxlo : rspFrame.toNat - 624 ≤ (x.1.regs.get .rsp).toNat := hsp_rng.1
    have hxhi : (x.1.regs.get .rsp).toNat ≤ rspFrame.toNat + 184 := hsp_rng.2
    rw [hRsp0Eq]; bv_omega

  refine ⟨trAll, f, hrunAll, hclAll, ?_, ?_, hAllReads, hAllWrites, hAllCalls, rfl, hAllSteps⟩
  · exact
      { result := ⟨by simp [fnProject, Status.OK, hraxf], hdigf⟩
        writes := by
          simp only [fnProject, spec, DepositTreeRoot.spec]
          intro p hp
          left
          change p ∈ fnDataBytes e true obsAll at hp
          rw [hobsAll, fnDataBytes_append, fnDataBytes_append, hwritesPro, hwritesLoop, List.nil_append, List.nil_append] at hp
          exact hwritesInEpi p hp
        reads := by
          simp only [fnProject, spec, DepositTreeRoot.spec, DepositTreeRoot.readable]
          intro p hp
          left
          change p ∈ fnDataBytes e false obsAll at hp
          rw [hAllReads, List.mem_append, List.mem_append] at hp
          rcases hp with (hp1 | hp2) | hp3
          · have hp1' : p ∈ ((List.range 8).map (fun j => addr (a.tree + j))) := (List.mem_filter.mp hp1).1
            simp only [List.mem_map, List.mem_range] at hp1'
            rcases hp1' with ⟨j, hj, rfl⟩; unfold Fits at hTreeFit; unfold Within
            rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨by omega, by omega⟩
          · exact loopReads_within e m a hTreeFit 32 0 (by omega) p hp2
          · have hp3' : p ∈ ((List.range 8).map (fun j => addr (a.tree + j))) := (List.mem_filter.mp hp3).1
            simp only [List.mem_map, List.mem_range] at hp3'
            rcases hp3' with ⟨j, hj, rfl⟩; unfold Fits at hTreeFit; unfold Within
            rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨by omega, by omega⟩
        unchanged := by
          intro p hnOut _ hnStk
          change f.mem.read p = m p
          have hnStk' : ¬Within (rspFrame.toNat - 624) 816 p := fun hstk => hnStk ((hStackIff p).2 hstk)
          rw [hpresf p hnOut hnStk', hadm.memory]
        rollback := fun _ p hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := by
          intro c hc
          dsimp only [fnProject] at hc; change c ∈ calls e obsAll at hc
          rw [hAllCalls, List.mem_append] at hc
          rcases hc with hc1 | hc2
          · rcases mem_loopCalls 32 c hc1 with rfl | rfl <;> simp [spec, DepositTreeRoot.spec]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
            rcases hc2 with rfl | rfl <;> simp [spec, DepositTreeRoot.spec]
        stack := by
          dsimp only [fnProject, spec, DepositTreeRoot.spec]; rw [← hBound]; exact hAllStack
        steps := by
          dsimp only [fnProject]; rw [hAllSteps]
          unfold stepBound
          have hle := loopSteps_le m a 32 0
          omega
        effects := rfl }
  · exact ⟨hripf, hrspf, hsavedf, hdff⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨tr, f, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, fnProject e f tr, tr, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hpub hpubMem hex1 hex2
  obtain ⟨tr1', f1', hrun1, hcl1, _, _, hreads1, hwrites1, hcalls1, heff1, hsteps1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨tr2', f2', hrun2, hcl2, _, _, hreads2, hwrites2, hcalls2, heff2, hsteps2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨t1, hr1, hc1, hp1⟩
  rcases hex2 with ⟨t2, hr2, hc2, hp2⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr1 hc1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr2 hc2
  rw [hp1, hp2]
  dsimp only [fnProject]
  have heqTree : ∀ p, Within a.tree 1032 p → m₁ p = m₂ p :=
    fun p hw => hpubMem p hw (by simp [spec, DepositTreeRoot.spec])
  have hpf := pubFilter_eq hpub
  have hrsp := hpub.2.2.2.2.2.1
  have hTreeFit : Fits a.tree 1032 := hent1.2.1
  have hcnt : countAt m₁ a.tree = countAt m₂ a.tree := countAt_congr m₁ m₂ a heqTree hTreeFit
  have hloop : (loopRun m₁ a.tree 32).1 = (loopRun m₂ a.tree 32).1 :=
    congrArg Prod.fst (loopRun_congr m₁ m₂ a heqTree hTreeFit 32 (Nat.le_refl 32))
  refine ⟨?_, ?_, hcalls1.trans hcalls2.symm, heff1.trans heff2.symm, ?_⟩
  · rw [hreads1, hreads2, loopReads_pub_eq e₁ e₂ m₁ m₂ a hTreeFit heqTree hpf 32 0 (by omega), hpf]
  · rw [hwrites1, hwrites2]
    have hwa :
        writeAccesses (Crypto.X86_64.callEvents 0#64
          { (default : Cpu) with
            regs := ((Regs.set default .rdi (addr ((e₁.cpu.regs.get .rsp - 184#64).toNat - 104))).set .rsi (addr a.out)).set .rsp (addr ((e₁.cpu.regs.get .rsp - 184#64).toNat - 120)) }
          ⟨88, 24, (loopRun m₁ a.tree 32).1 ++ u64WordBytes (countAt m₁ a.tree)⟩) =
        writeAccesses (Crypto.X86_64.callEvents 0#64
          { (default : Cpu) with
            regs := ((Regs.set default .rdi (addr ((e₂.cpu.regs.get .rsp - 184#64).toNat - 104))).set .rsi (addr a.out)).set .rsp (addr ((e₂.cpu.regs.get .rsp - 184#64).toNat - 120)) }
          ⟨88, 24, (loopRun m₂ a.tree 32).1 ++ u64WordBytes (countAt m₂ a.tree)⟩) := by
      rw [hloop, hcnt]
      exact writeAccesses_callEvents_indep_base 0#64 0#64 _ _ _ _
        (by simp [Regs.get_set_same, hrsp])
        (by simp [Regs.get_set_same, Regs.get_set_ne, hrsp])
        (by simp [Regs.get_set_same, Regs.get_set_ne])
        rfl (by simp only [ByteArray.size_append, (loopRun_sizes m₂ a.tree 32).1, u64WordBytes_size])
    rw [hwa]
    change List.filter (pubFilter e₁) _ = List.filter (pubFilter e₂) _
    rw [hpf]
  · rw [hsteps1, hsteps2, loopSteps_eq m₁ m₂ a hTreeFit heqTree 32 0]

section Witness

private def wBase : Val := 0x100000#64
private def wE1Base : Val := 0x100800#64
private def wShaBase : Val := 0x101000#64
private def wDisp0 : Val := wE1Base - (wBase + 117#64)
private def wDisp1 : Val := wE1Base - (wBase + 159#64)
private def wDisp2 : Val := wE1Base - (wBase + 247#64)
private def wE1Disp : Val := wShaBase - (wE1Base + 95#64)
private def wTextSize : Nat := 0x2000
private def wRsp : Val := 0x300008#64
private def wRet : Val := 0x400000#64
private def wArgs : Args := ⟨0x200000, 0x201000⟩
private def wShaBytes : ByteArray := ByteArray.mk Crypto.X86_64.image

private theorem wShaBytes_size : wShaBytes.size = 1200 := by
  change Crypto.X86_64.image.size = 1200; exact shaImage_size

private theorem wShaBytes_getElem (i : Nat) (hi : i < 1200) :
    wShaBytes[i]'(by rw [wShaBytes_size]; exact hi) = Crypto.X86_64.image[i]'(by rw [shaImage_size]; exact hi) :=
  rfl

private theorem canon_lt47 (x : Val) (hlt : x.toNat < 2 ^ 47) : canonical x = true := by
  have hsh : x >>> 47 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
  simp [canonical, hsh]

private def mkTriCodeMem (b1 : Val) (c1 : ByteArray) (b2 : Val) (c2 : ByteArray) (b3 : Val) (c3 : ByteArray) : Mem :=
  { bytes :=
      (List.finRange c1.size).map (fun j => (b1 + BitVec.ofNat 64 j.val, BitVec.ofNat 8 c1[j.val].toNat)) ++
      (List.finRange c2.size).map (fun j => (b2 + BitVec.ofNat 64 j.val, BitVec.ofNat 8 c2[j.val].toNat)) ++
      (List.finRange c3.size).map (fun j => (b3 + BitVec.ofNat 64 j.val, BitVec.ofNat 8 c3[j.val].toNat)) }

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
        intro haddr; apply heq; apply Fin.ext
        have ht := congrArg BitVec.toNat ((BitVec.add_right_inj b).mp haddr)
        have ha : a.val < 2 ^ 64 := by have := a.isLt; omega
        have hk' : k.val < 2 ^ 64 := by have := k.isLt; omega
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk'] at ht
        exact ht
      rw [hne]
      exact ih (List.mem_of_ne_of_mem (Ne.symm heq) hk)

private theorem find?_finRange_disj_none {c : ByteArray} {b q : Val}
    (_hfit : b.toNat + c.size ≤ 2 ^ 64)
    (hdisj : ∀ j : Fin c.size, b + BitVec.ofNat 64 j.val ≠ q) :
    ((List.finRange c.size).map (fun j => (b + BitVec.ofNat 64 j.val, BitVec.ofNat 8 c[j.val].toNat))).find?
      (fun p => p.1 == q) = none := by
  rw [List.find?_eq_none]
  rintro ⟨a, v⟩ hm hbeq
  simp only [List.mem_map, List.mem_finRange, true_and] at hm
  rcases hm with ⟨j, hj⟩
  have ha : a = b + BitVec.ofNat 64 j.val := congrArg Prod.fst hj.symm
  rw [beq_iff_eq] at hbeq
  exact hdisj j (ha.symm.trans hbeq)

private def wMem0 : Mem :=
  mkTriCodeMem wBase (linkedBytes wDisp0 wDisp1 wDisp2) wE1Base (e1Bytes wE1Disp) wShaBase wShaBytes

private def wMem : Mem := wMem0.writeSize .q wRsp wRet

private theorem mkTri_bytesLoadedC :
    bytesLoaded (linkedBytes wDisp0 wDisp1 wDisp2) wBase wMem := by
  have hfit1 : wBase.toNat + (linkedBytes wDisp0 wDisp1 wDisp2).size ≤ 2 ^ 64 := by
    rw [linkedBytes_size]; decide
  have hload0 : bytesLoaded (linkedBytes wDisp0 wDisp1 wDisp2) wBase wMem0 := by
    refine ⟨hfit1, fun k => ⟨?_, ?_⟩⟩
    · have hk : k.val < 267 := by simpa [linkedBytes_size] using k.isLt
      have hk64 : k.val < 2 ^ 64 := by omega
      apply canon_lt47
      have h0 : (0x100000#64 : Val).toNat = 0x100000 := rfl
      change (0x100000#64 + BitVec.ofNat 64 k.val).toNat < 2 ^ 47
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [Mem.read, wMem0, mkTriCodeMem, List.append_assoc, List.find?_append]
      rw [find?_finRange_bytes_mem hfit1 _ k (List.mem_finRange k)]; simp
  apply bytesLoaded_preserved _ _ _ _ hload0
  intro p hp
  have hwr_eq : wRsp = addr wRsp.toNat := rfl
  rw [wMem, Mem.writeSize, Size.bytes, hwr_eq]
  apply writeSize_q_unchanged _ wRsp.toNat wRet (by unfold Fits; decide)
  rintro ⟨h1, h2⟩
  have hlt : (p - wBase).toNat < 267 := by simpa [linkedBytes_size] using hp
  change (p - 0x100000#64).toNat < 267 at hlt
  change (0x300008#64 : Val).toNat ≤ p.toNat at h1
  change p.toNat < (0x300008#64 : Val).toNat + 8 at h2
  bv_omega

private theorem mkTri_bytesLoadedE1 :
    bytesLoaded (e1Bytes wE1Disp) wE1Base wMem := by
  have hfit2 : wE1Base.toNat + (e1Bytes wE1Disp).size ≤ 2 ^ 64 := by
    rw [e1Bytes_size]; decide
  have hload0 : bytesLoaded (e1Bytes wE1Disp) wE1Base wMem0 := by
    refine ⟨hfit2, fun k => ⟨?_, ?_⟩⟩
    · have hk : k.val < 100 := by simpa [e1Bytes_size] using k.isLt
      have hk64 : k.val < 2 ^ 64 := by omega
      apply canon_lt47
      have h0 : (0x100800#64 : Val).toNat = 0x100800 := rfl
      change (0x100800#64 + BitVec.ofNat 64 k.val).toNat < 2 ^ 47
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [Mem.read, wMem0, mkTriCodeMem, List.find?_append]
      have hn1 : ((List.finRange (linkedBytes wDisp0 wDisp1 wDisp2).size).map
          (fun j => (wBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (linkedBytes wDisp0 wDisp1 wDisp2)[j.val].toNat))).find?
          (fun p => p.1 == wE1Base + BitVec.ofNat 64 k.val) = none := by
        apply find?_finRange_disj_none (by rw [linkedBytes_size]; decide)
        intro j heq
        have hj : j.val < 267 := by simpa [linkedBytes_size] using j.isLt
        have hk : k.val < 100 := by simpa [e1Bytes_size] using k.isLt
        have ht := congrArg BitVec.toNat heq
        change (0x100000 + j.val % 2 ^ 64) % 2 ^ 64 = (0x100800 + k.val % 2 ^ 64) % 2 ^ 64 at ht
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
      have hn2 : ((List.finRange (e1Bytes wE1Disp).size).map
          (fun j => (wE1Base + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (e1Bytes wE1Disp)[j.val].toNat))).find?
          (fun p => p.1 == wE1Base + BitVec.ofNat 64 k.val) =
          some (wE1Base + BitVec.ofNat 64 k.val, BitVec.ofNat 8 (e1Bytes wE1Disp)[k.val].toNat) :=
        find?_finRange_bytes_mem hfit2 _ k (List.mem_finRange k)
      rw [hn1, hn2]; simp
  apply bytesLoaded_preserved _ _ _ _ hload0
  intro p hp
  have hwr_eq : wRsp = addr wRsp.toNat := rfl
  rw [wMem, Mem.writeSize, Size.bytes, hwr_eq]
  apply writeSize_q_unchanged _ wRsp.toNat wRet (by unfold Fits; decide)
  rintro ⟨h1, h2⟩
  have hlt : (p - wE1Base).toNat < 100 := by simpa [e1Bytes_size] using hp
  change (p - 0x100800#64).toNat < 100 at hlt
  change (0x300008#64 : Val).toNat ≤ p.toNat at h1
  change p.toNat < (0x300008#64 : Val).toNat + 8 at h2
  bv_omega

private theorem mkTri_imageLoaded :
    Crypto.X86_64.ImageLoaded wShaBase wMem := by
  have hload0 : Crypto.X86_64.ImageLoaded wShaBase wMem0 := by
    intro i hi
    have hi1200 : i < 1200 := by rw [← shaImage_size]; exact hi
    have hi' : i < wShaBytes.size := by rw [wShaBytes_size]; exact hi1200
    let k : Fin wShaBytes.size := ⟨i, hi'⟩
    simp only [Mem.read, wMem0, mkTriCodeMem, List.find?_append]
    have hn1 : ((List.finRange (linkedBytes wDisp0 wDisp1 wDisp2).size).map
        (fun j => (wBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (linkedBytes wDisp0 wDisp1 wDisp2)[j.val].toNat))).find?
        (fun p => p.1 == wShaBase + BitVec.ofNat 64 i) = none := by
      apply find?_finRange_disj_none (by rw [linkedBytes_size]; decide)
      intro j heq
      have hj : j.val < 267 := by simpa [linkedBytes_size] using j.isLt
      have ht := congrArg BitVec.toNat heq
      change (0x100000 + j.val % 2 ^ 64) % 2 ^ 64 = (0x101000 + i % 2 ^ 64) % 2 ^ 64 at ht
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
    have hn2 : ((List.finRange (e1Bytes wE1Disp).size).map
        (fun j => (wE1Base + BitVec.ofNat 64 j.val, BitVec.ofNat 8 (e1Bytes wE1Disp)[j.val].toNat))).find?
        (fun p => p.1 == wShaBase + BitVec.ofNat 64 i) = none := by
      apply find?_finRange_disj_none (by rw [e1Bytes_size]; decide)
      intro j heq
      have hj : j.val < 100 := by simpa [e1Bytes_size] using j.isLt
      have ht := congrArg BitVec.toNat heq
      change (0x100800 + j.val % 2 ^ 64) % 2 ^ 64 = (0x101000 + i % 2 ^ 64) % 2 ^ 64 at ht
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; omega
    have hn3 : ((List.finRange wShaBytes.size).map
        (fun j => (wShaBase + BitVec.ofNat 64 j.val, BitVec.ofNat 8 wShaBytes[j.val].toNat))).find?
        (fun p => p.1 == wShaBase + BitVec.ofNat 64 k.val) =
        some (wShaBase + BitVec.ofNat 64 k.val, BitVec.ofNat 8 wShaBytes[k.val].toNat) :=
      find?_finRange_bytes_mem (by rw [wShaBytes_size]; decide) _ k (List.mem_finRange k)
    rw [hn1, hn2]
    dsimp [k] at hn3
    rw [hn3]
    simp only [Option.or]
    rw [wShaBytes_getElem i hi1200, getElem!_pos Crypto.X86_64.image i hi]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _)]; rfl
  apply imageLoaded_preserved _ _ _ (by rw [shaImage_size]; decide) hload0
  intro p hp
  have hwr_eq : wRsp = addr wRsp.toNat := rfl
  rw [wMem, Mem.writeSize, Size.bytes, hwr_eq]
  apply writeSize_q_unchanged _ wRsp.toNat wRet (by unfold Fits; decide)
  rintro ⟨h1, h2⟩
  dsimp only [Crypto.X86_64.imageRegion] at hp; rw [shaImage_size] at hp
  change (0x101000#64 : Val).toNat ≤ p.toNat ∧ p.toNat < (0x101000#64 : Val).toNat + 1200 at hp
  change (0x300008#64 : Val).toNat ≤ p.toNat at h1
  change p.toNat < (0x300008#64 : Val).toNat + 8 at h2
  bv_omega

private def wCpu : Cpu :=
  { (default : Cpu) with
    rip := wBase
    regs := (((Regs.set default .rdi (addr wArgs.tree)).set .rsi (addr wArgs.out)).set .rsp wRsp)
    mem := wMem
    ms := none
    flags := { (default : Flags) with df := false } }

private def wFetch : Cpu → Option Instr :=
  combinedFetch wDisp0 wDisp1 wDisp2 wE1Disp wBase wE1Base wShaBase

private def wEnv : Env :=
  { base := wBase
    textSize := wTextSize
    fetch := wFetch
    loaded := fun mem =>
      bytesLoaded (linkedBytes wDisp0 wDisp1 wDisp2) wBase mem ∧
      bytesLoaded (e1Bytes wE1Disp) wE1Base mem ∧
      Crypto.X86_64.ImageLoaded wShaBase mem
    valid := True
    calleeName := fun p =>
      if p = wE1Base then "lantern_e1_hash2"
      else if p = wShaBase then "crypto_sha256"
      else ""
    cpu := wCpu
    authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
    bound := 816
    entryOffset := 0 }

private def wMemory : Lantern.Reference.Memory := fun p => wMem.read p

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_⟩
  · change entry wMemory wArgs
    unfold entry Fits Apart wArgs
    decide
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨rfl, rfl, by decide, wE1Base, wShaBase, rfl, ?_, by decide, by decide, ?_, ?_,
        by decide, by decide, by decide, by decide, rfl, rfl⟩
      · dsimp only [wEnv]; decide
      · dsimp only [wEnv]; rw [shaImage_size]; decide
      · intro p hp
        apply canon_lt47
        have hs0 : wShaBase.toNat = 0x101000 := rfl
        have h1 : 0x101000 ≤ p.toNat := by rw [← hs0]; exact hp.1
        have h2 : p.toNat < 0x101000 + 1200 := by
          have := hp.2; dsimp only [Crypto.X86_64.imageRegion] at this; rw [hs0, shaImage_size] at this; exact this
        omega
    · refine
        { valid := trivial
          loaded := ⟨mkTri_bytesLoadedC, mkTri_bytesLoadedE1, mkTri_imageLoaded⟩
          live := rfl
          pc := by change wBase = wBase + 0#64; simp
          memory := fun _ => rfl
          argCount := by unfold argsList DepositTreeRoot.argsList; decide
          argFit := by unfold argsList DepositTreeRoot.argsList wArgs; decide
          argValues := ?_
          direction := rfl
          aligned := by dsimp only [wEnv, wCpu]; decide
          stackFits := by dsimp only [wEnv, wCpu]; decide
          returnCanonical := ?_
          stackApart := ?_
          dataApart := ?_
          codePerm := fun _ _ => ⟨trivial, trivial⟩
          stackPerm := fun _ _ => ⟨trivial, trivial⟩
          readPerm := fun _ _ => trivial
          writePerm := fun _ _ => ⟨trivial, trivial⟩ }
      · intro i hi
        simp only [argsList, DepositTreeRoot.argsList, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp [wEnv, wCpu, sysvArgRegs, argsList, DepositTreeRoot.argsList, Regs.get, Regs.set]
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
        rw [hret_read]; decide
      · intro p hstk
        change (p - (wRsp + 8#64 - 816#64)).toNat < 816 at hstk
        have hp_range : 0x2ffce0 ≤ p.toNat ∧ p.toNat < 0x300010 := by
          change (p - (0x300008#64 + 8#64 - 816#64)).toNat < 816 at hstk
          bv_omega
        refine ⟨?_, ?_, ?_⟩
        · intro hcd
          change (p - wBase).toNat < wTextSize at hcd
          change (p - 0x100000#64).toNat < 0x2000 at hcd
          bv_omega
        · change ¬Within wArgs.tree 1032 p
          unfold Within wArgs; dsimp only; omega
        · change ¬Within wArgs.out 32 p
          unfold Within wArgs; dsimp only; omega
      · intro p hw hcd
        change Within wArgs.out 32 p at hw
        unfold Within wArgs at hw; dsimp only at hw
        change (p - wBase).toNat < wTextSize at hcd
        change (p - 0x100000#64).toNat < 0x2000 at hcd
        bv_omega
    · rfl

end Lantern.Proofs.X86_64.lantern_deposit_tree_root

namespace Lantern.X86_64.lantern_deposit_tree_root

abbrev machine : Lantern.Contract.Machine Lantern.Reference.DepositTreeRoot.Args :=
  Lantern.Proofs.X86_64.lantern_deposit_tree_root.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.DepositTreeRoot.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_deposit_tree_root.stepBound

abbrev equal :
    Lantern.Reference.DepositTreeRoot.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_deposit_tree_root.equal

abbrev publicTrace :
    Lantern.Reference.DepositTreeRoot.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_deposit_tree_root.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.DepositTreeRoot.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_deposit_tree_root.nonVacuity

end Lantern.X86_64.lantern_deposit_tree_root
